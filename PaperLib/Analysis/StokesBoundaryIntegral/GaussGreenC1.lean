/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.StokesBoundaryIntegral.TangentAlignedChart

import PaperLib.Analysis.StokesOseenExterior.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.GraphFlattening.Basic
import TauCeti.Analysis.Calculus.GraphFlattening.Direction
import TauCeti.Analysis.Calculus.GraphFlattening.Extension
import TauCeti.Analysis.Calculus.GraphFlattening.Mollification
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.MeasureTheory.Function.AreaFormula.Graph

/-!
# The $C^1$ Gauss–Green Divergence Theorem and Boundary Integration by Parts

This module proves the classical Gauss–Green divergence theorem on bounded $C^1$ domains
(`IsBoundedCkHolderDomain k γ Ω`, covering all $k \ge 1$, $\gamma \in [0, 1]$, $d \ge 2$) for both
vector fields extending $C^1$ across $\overline{\Omega}$ and vector fields in
$C^0(\overline{\Omega}) \cap C^1(\Omega)$ with $L^1(\Omega)$ divergence, together with finiteness
of the Euclidean surface measure and coordinate and scalar integration-by-parts corollaries:

1. **Smooth-$C^1$ epigraph divergence identity (`setIntegral_normalEpigraph_pointwiseDiv`)**:
   flattening $\{w \in \mathbb{R} \times E : \gamma(w_2) < w_1\}$ via `TauCeti.graphFlattening`,
   decomposing $\mathrm{div}\,\Psi$ into a vertical derivative plus a tangential compactly
   supported divergence on $E$, and applying Fubini + `HasCompactSupport.integral_Ioi_deriv_eq` +
   `integral_pointwiseDiv_eq_zero_of_hasCompactSupport`.
2. **Chart localization and partition of unity
   (`integral_pointwiseDiv_eq_boundary_integral_of_open`)**:
   glues interior and chart-supported pieces via `SmoothPartitionOfUnity.exists_isSubordinate` and
   matches the graph integral with `euclideanSurfaceMeasure` via
   `TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul`.
3. **Interior exhaustion up to $\partial\Omega$ (`integral_pointwiseDiv_eq_boundary_integral`)**:
   extends Gauss–Green to $F \in C^0(\overline{\Omega}) \cap C^1(\Omega)$ with
   `IntegrableOn (pointwiseDiv F) Ω` by translating localized pieces vertically by $+\delta$ inside
   shortened boundary graph cylinders and passing to $\delta \downarrow 0^+$ via dominated
   convergence.

## Main declarations

* `TauCeti.PDE.IsBoundedCkHolderDomain.isFiniteMeasure_euclideanSurfaceMeasure`:
  finiteness of the surface measure $\mathcal{H}^{d-1}\llcorner\partial\Omega$ on a bounded
  $C^{k,\gamma}$ domain.
* `TauCeti.PDE.IsBoundedCkHolderDomain.integrableOn_pointwiseDiv_of_open`,
  `TauCeti.PDE.IsBoundedCkHolderDomain.integrable_inner_domainOutwardUnitNormal`:
  volume integrability of `pointwiseDiv F` and boundary integrability of
  `x ↦ ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ`.
* `TauCeti.PDE.IsBoundedCkHolderDomain.integral_pointwiseDiv_eq_boundary_integral_of_open`:
  Gauss–Green for $F \in C^1(U)$ on an open neighborhood $U \supseteq \overline{\Omega}$.
* `TauCeti.PDE.IsBoundedCkHolderDomain.integral_pointwiseDiv_eq_boundary_integral`:
  Gauss–Green for $F \in C^0(\overline{\Omega}) \cap C^1(\Omega)$ with
  `IntegrableOn (pointwiseDiv F) Ω`.
* `TauCeti.PDE.IsBoundedCkHolderDomain.integral_fderiv_coord_eq_boundary_integral`,
  `TauCeti.PDE.IsBoundedCkHolderDomain.integral_fderiv_coord_eq_boundary_integral_of_open`:
  coordinate integration by parts
  $\int_\Omega \partial_j u = \int_{\partial\Omega} u \nu_j\,d\sigma$.
* `TauCeti.PDE.IsBoundedCkHolderDomain.integral_inner_gradient_eq_boundary_sub_div`:
  scalar-vector integration by parts
  $\int_\Omega \langle \nabla\varphi, F\rangle =
    \int_{\partial\Omega} \varphi \langle F, \nu\rangle\,d\sigma -
    \int_\Omega \varphi\,\mathrm{div}\,F$.

## References

* Arjun Vijaywargiya, Guosheng Fu, Stanley Osher, Wuchen Li, *Efficient Computation of Mean
  field Control based Barycenters from Reaction-Diffusion Systems*, arXiv:2404.01586 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Manifold NNReal RealInnerProductSpace

/-! ### 1. Trace Decomposition, Measure Preservation, and $C^1$ Epigraph Divergence -/

section EpigraphDivergence

private lemma trace_withLp_prod_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (L : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :
    LinearMap.trace ℝ (WithLp 2 (ℝ × E)) L.toLinearMap =
      (L (WithLp.toLp 2 (1, 0))).fst +
        ∑ i : ι, ⟪(L (WithLp.toLp 2 (0, b i))).snd, b i⟫_ℝ := by
  let bR : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  let B : OrthonormalBasis (Unit ⊕ ι) ℝ (WithLp 2 (ℝ × E)) := bR.prod b
  rw [LinearMap.trace_eq_sum_inner L.toLinearMap B, Fintype.sum_sum_type, Fintype.sum_unique]
  congr 1
  · simp [B, bR, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [B, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply, real_inner_comm]

private lemma affineIsometryEquiv_eq_add_linear {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (e : F₁ ≃ᵃⁱ[ℝ] F₂) : (e : F₁ → F₂) = fun z ↦ e 0 + e.linearIsometryEquiv z :=
  funext fun z ↦ by simpa [vadd_eq_add, add_comm] using e.map_vadd (0 : F₁) z

private lemma contDiff_affineIsometryEquiv {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (e : F₁ ≃ᵃⁱ[ℝ] F₂) : ContDiff ℝ ∞ e := by
  rw [affineIsometryEquiv_eq_add_linear e]; exact contDiff_const.add e.linearIsometryEquiv.contDiff

private lemma measurePreserving_affineIsometryEquiv {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [MeasurableSpace F₁] [BorelSpace F₁] [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]
    [FiniteDimensional ℝ F₂] [MeasurableSpace F₂] [BorelSpace F₂]
    (e : F₁ ≃ᵃⁱ[ℝ] F₂) : MeasurePreserving e volume volume := by
  have hr := e.linearIsometryEquiv.toLinearEquiv.finrank_eq
  have h := e.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (Module.finrank ℝ F₁)
  rwa [euclideanHausdorffMeasure_eq_volume, hr, euclideanHausdorffMeasure_eq_volume] at h

private lemma pointwiseDiv_conj_affineIsometryEquiv {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (e : F₁ ≃ᵃⁱ[ℝ] F₂) {u : F₁ → F₁} {w : F₂} (hu : DifferentiableAt ℝ u (e.symm w)) :
    pointwiseDiv (fun z ↦ e.linearIsometryEquiv (u (e.symm z))) w = pointwiseDiv u (e.symm w) := by
  have he_symm : HasFDerivAt e.symm e.symm.linearIsometryEquiv.toContinuousLinearMap w := by
    rw [affineIsometryEquiv_eq_add_linear e.symm]
    exact e.symm.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt.const_add (e.symm 0)
  have hcomp : HasFDerivAt (fun z ↦ e.linearIsometryEquiv (u (e.symm z)))
      (e.linearIsometryEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ u (e.symm w)).comp e.symm.linearIsometryEquiv.toContinuousLinearMap)) w :=
    e.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt.comp w
      (hu.hasFDerivAt.comp w he_symm)
  rw [pointwiseDiv_apply, pointwiseDiv_apply, hcomp.fderiv]
  change LinearMap.trace ℝ F₂
    (e.linearIsometryEquiv.toLinearEquiv.conj (fderiv ℝ u (e.symm w)).toLinearMap) = _
  exact LinearMap.trace_conj' (fderiv ℝ u (e.symm w)).toLinearMap
    e.linearIsometryEquiv.toLinearEquiv

private lemma pointwiseDiv_sheared_eq {n : ℕ}
    {γ : EuclideanSpace ℝ (Fin n) → ℝ} (hγ : ContDiff ℝ 1 γ)
    {Ψ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))}
    (hΨ : ContDiff ℝ 1 Ψ) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    pointwiseDiv Ψ (WithLp.toLp 2 (s + γ y, y)) =
      deriv (fun t : ℝ ↦ ⟪Ψ (WithLp.toLp 2 (t + γ y, y)),
          WithLp.toLp 2 (1, -∇ γ y)⟫_ℝ) s +
        pointwiseDiv (fun z ↦ (Ψ (WithLp.toLp 2 (s + γ z, z))).snd) y := by
  let E := EuclideanSpace ℝ (Fin n)
  set w : WithLp 2 (ℝ × E) := WithLp.toLp 2 (s + γ y, y)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hΨ_diff : DifferentiableAt ℝ Ψ w := (hΨ.differentiable one_ne_zero) w
  have hγ_diff : DifferentiableAt ℝ γ y := (hγ.differentiable one_ne_zero) y
  let e1 : ℝ →L[ℝ] WithLp 2 (ℝ × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ ℝ E)
  have he1_apply : ∀ t : ℝ, e1 t = WithLp.toLp 2 (t, 0) := fun t ↦ by simp [e1]
  have hray_hd : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (t + γ y, y))
      (WithLp.toLp 2 (1, (0 : E))) s := by
    have hfn : (fun t : ℝ ↦ WithLp.toLp 2 (t + γ y, y)) =
        fun t : ℝ ↦ WithLp.toLp 2 (γ y, y) + e1 t := by
      funext t
      exact (WithLp.ext_iff 2).mpr (Prod.ext (by simp [he1_apply, add_comm]) (by simp [he1_apply]))
    rw [hfn, ← he1_apply 1]
    simpa using (e1.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).const_add
      (WithLp.toLp 2 (γ y, y))
  have hΨ_ray : HasDerivAt (fun t : ℝ ↦ Ψ (WithLp.toLp 2 (t + γ y, y)))
      (fderiv ℝ Ψ w (WithLp.toLp 2 (1, 0))) s :=
    hΨ_diff.hasFDerivAt.comp_hasDerivAt s hray_hd
  have hq_hd : HasDerivAt (fun t : ℝ ↦ ⟪Ψ (WithLp.toLp 2 (t + γ y, y)),
      WithLp.toLp 2 (1, -∇ γ y)⟫_ℝ)
      ((fderiv ℝ Ψ w (WithLp.toLp 2 (1, 0))).fst -
        ⟪(fderiv ℝ Ψ w (WithLp.toLp 2 (1, 0))).snd, ∇ γ y⟫_ℝ) s := by
    refine (hΨ_ray.inner ℝ (hasDerivAt_const s (WithLp.toLp 2 (1, -∇ γ y)))).congr_deriv ?_
    simp only [WithLp.prod_inner_apply, inner_zero_right, zero_add, inner_neg_right,
      ← sub_eq_add_neg]
    change 1 * ((fderiv ℝ Ψ w) (WithLp.toLp 2 (1, 0))).fst - _ = _
    rw [one_mul]; rfl
  let sndL : WithLp 2 (ℝ × E) →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ ℝ E).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap
  let liftL : ℝ × E →L[ℝ] WithLp 2 (ℝ × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap
  have hemb_hd : HasFDerivAt (fun z : E ↦ WithLp.toLp 2 (s + γ z, z))
      (liftL.comp ((fderiv ℝ γ y).prod (ContinuousLinearMap.id ℝ E))) y :=
    liftL.hasFDerivAt.comp y ((hγ_diff.hasFDerivAt.const_add s).prodMk (hasFDerivAt_id y))
  have hGs_hd : HasFDerivAt (fun z : E ↦ (Ψ (WithLp.toLp 2 (s + γ z, z))).snd)
      (sndL.comp ((fderiv ℝ Ψ w).comp
        (liftL.comp ((fderiv ℝ γ y).prod (ContinuousLinearMap.id ℝ E))))) y :=
    sndL.hasFDerivAt.comp y (hΨ_diff.hasFDerivAt.comp y hemb_hd)
  have hdiv_Gs : pointwiseDiv (fun z : E ↦ (Ψ (WithLp.toLp 2 (s + γ z, z))).snd) y =
      ⟪(fderiv ℝ Ψ w (WithLp.toLp 2 (1, 0))).snd, ∇ γ y⟫_ℝ +
        ∑ i : Fin n, ⟪(fderiv ℝ Ψ w (WithLp.toLp 2 (0, b i))).snd, b i⟫_ℝ := by
    rw [pointwiseDiv_apply, hGs_hd.fderiv, LinearMap.trace_eq_sum_inner _ b]
    have hterm : ∀ i : Fin n,
        ⟪b i, (sndL.comp ((fderiv ℝ Ψ w).comp
          (liftL.comp ((fderiv ℝ γ y).prod (ContinuousLinearMap.id ℝ E))))) (b i)⟫_ℝ =
          (fderiv ℝ γ y (b i)) * ⟪(fderiv ℝ Ψ w (WithLp.toLp 2 (1, 0))).snd, b i⟫_ℝ +
            ⟪(fderiv ℝ Ψ w (WithLp.toLp 2 (0, b i))).snd, b i⟫_ℝ := fun i ↦ by
      have hsplit : WithLp.toLp 2 (fderiv ℝ γ y (b i), b i) =
          (fderiv ℝ γ y (b i)) • WithLp.toLp 2 (1, (0 : E)) + WithLp.toLp 2 (0, b i) := by
        refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
        · change fderiv ℝ γ y (b i) = fderiv ℝ γ y (b i) * 1 + 0; ring
        · change b i = fderiv ℝ γ y (b i) • (0 : E) + b i; rw [smul_zero, zero_add]
      rw [real_inner_comm]
      change ⟪(fderiv ℝ Ψ w (WithLp.toLp 2 (fderiv ℝ γ y (b i), b i))).snd, b i⟫_ℝ = _
      rw [hsplit, map_add, map_smul, WithLp.add_snd, WithLp.smul_snd, inner_add_left,
        real_inner_smul_left]
    have hsum_eq : (∑ i : Fin n,
        ⟪b i, ((sndL.comp ((fderiv ℝ Ψ w).comp
          (liftL.comp ((fderiv ℝ γ y).prod (ContinuousLinearMap.id ℝ E))))).toLinearMap)
            (b i)⟫_ℝ) =
        ∑ i : Fin n, ((fderiv ℝ γ y (b i)) * ⟪(fderiv ℝ Ψ w (WithLp.toLp 2 (1, 0))).snd, b i⟫_ℝ +
          ⟪(fderiv ℝ Ψ w (WithLp.toLp 2 (0, b i))).snd, b i⟫_ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    rw [hsum_eq, Finset.sum_add_distrib]
    congr 1
    conv_rhs => rw [← b.sum_repr (∇ γ y), inner_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
    rw [real_inner_smul_right, b.repr_apply_apply, real_inner_comm (∇ γ y) (b i),
      inner_gradient_left]
  rw [pointwiseDiv_apply]
  change LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ Ψ w).toLinearMap = _
  rw [trace_withLp_prod_eq b (fderiv ℝ Ψ w), hq_hd.deriv, hdiv_Gs]
  ring

private lemma setIntegral_normalEpigraph_pointwiseDiv {n : ℕ}
    {γ : EuclideanSpace ℝ (Fin n) → ℝ} (hγ : ContDiff ℝ 1 γ)
    {Ψ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))}
    (hΨ : ContDiff ℝ 1 Ψ) (hΨ_cpt : HasCompactSupport Ψ) :
    ∫ w in (TauCeti.normalEpigraph ⟨γ, hγ.continuous⟩ :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))), pointwiseDiv Ψ w =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ⟪Ψ (WithLp.toLp 2 (γ y, y)), WithLp.toLp 2 (-1, ∇ γ y)⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin n)
  let Φ := TauCeti.graphFlattening γ hγ.continuous
  have hmp_symm : MeasurePreserving Φ.symm volume volume :=
    TauCeti.measurePreserving_graphFlattening_symm γ hγ.continuous
  have himg : Φ.symm '' {w : WithLp 2 (ℝ × E) | 0 < w.fst} =
      (TauCeti.normalEpigraph ⟨γ, hγ.continuous⟩ : Set (WithLp 2 (ℝ × E))) := by
    rw [TauCeti.coe_normalEpigraph, ← TauCeti.graphFlattening_image_lt γ hγ.continuous]
    exact Φ.symm_image_image _
  rw [← himg, hmp_symm.setIntegral_image_emb Φ.symm.measurableEmbedding]
  have hmp_to : MeasurePreserving (WithLp.toLp 2 : ℝ × E → WithLp 2 (ℝ × E))
      (volume.prod volume) volume := WithLp.volume_preserving_toLp ℝ E
  have hto_img : (WithLp.toLp 2 : ℝ × E → WithLp 2 (ℝ × E)) '' (Ioi (0 : ℝ) ×ˢ univ) =
      {w : WithLp 2 (ℝ × E) | 0 < w.fst} := by
    ext w; constructor
    · rintro ⟨⟨s, y⟩, ⟨hs, _⟩, rfl⟩; exact hs
    · intro hw; exact ⟨(w.fst, w.snd), ⟨hw, mem_univ _⟩, rfl⟩
  rw [← hto_img, hmp_to.setIntegral_image_emb
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toHomeomorph.measurableEmbedding]
  obtain ⟨R_Ψ, hR_Ψ⟩ := hΨ_cpt.isCompact.isBounded.subset_closedBall 0
  let R₀ : ℝ := max R_Ψ 0
  obtain ⟨M_γ, hM_γ⟩ :=
    (isCompact_closedBall (0 : E) R₀).exists_bound_of_continuousOn hγ.continuous.continuousOn
  let K_prod : Set (ℝ × E) := closedBall 0 (R₀ + max M_γ 0) ×ˢ closedBall 0 R₀
  have hK_cpt : IsCompact K_prod := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hsupp_in_K : ∀ p : ℝ × E, WithLp.toLp 2 (p.1 + γ p.2, p.2) ∈ tsupport Ψ → p ∈ K_prod := by
    intro ⟨s, y⟩ hp
    have hnorm := mem_closedBall_zero_iff.mp (hR_Ψ hp)
    have hy_le : ‖y‖ ≤ R₀ := by
      have h1 : ‖y‖ ≤ ‖WithLp.toLp 2 (s + γ y, y)‖ := by
        simpa [WithLp.prod_norm_eq_of_L2] using
          Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (s + γ y)])
      exact h1.trans (hnorm.trans (le_max_left R_Ψ 0))
    have hs_le : ‖s‖ ≤ R₀ + max M_γ 0 := by
      have h1 : |s + γ y| ≤ R₀ := by
        have hsq : |s + γ y| ≤ ‖WithLp.toLp 2 (s + γ y, y)‖ := by
          simpa [WithLp.prod_norm_eq_of_L2] using
            Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖y‖, sq_abs (s + γ y)])
        exact hsq.trans (hnorm.trans (le_max_left R_Ψ 0))
      have h2 : |γ y| ≤ max M_γ 0 := by
        have hb := hM_γ y (mem_closedBall_zero_iff.mpr hy_le)
        rw [Real.norm_eq_abs] at hb
        exact hb.trans (le_max_left _ _)
      rw [Real.norm_eq_abs]
      have htri : |s| ≤ |s + γ y| + |γ y| := by simpa using abs_sub (s + γ y) (γ y)
      linarith
    exact ⟨mem_closedBall_zero_iff.mpr hs_le, mem_closedBall_zero_iff.mpr hy_le⟩
  let f₁ : ℝ × E → ℝ := fun p ↦
    deriv (fun t : ℝ ↦ ⟪Ψ (WithLp.toLp 2 (t + γ p.2, p.2)),
      WithLp.toLp 2 (1, -∇ γ p.2)⟫_ℝ) p.1
  let f₂ : ℝ × E → ℝ := fun p ↦
    pointwiseDiv (fun z : E ↦ (Ψ (WithLp.toLp 2 (p.1 + γ z, z))).snd) p.2
  have hf₁_eq : ∀ p : ℝ × E, f₁ p =
      ⟪fderiv ℝ Ψ (WithLp.toLp 2 (p.1 + γ p.2, p.2)) (WithLp.toLp 2 (1, 0)),
        WithLp.toLp 2 (1, -∇ γ p.2)⟫_ℝ := fun ⟨s, y⟩ ↦ by
    let e1 : ℝ →L[ℝ] WithLp 2 (ℝ × E) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ ℝ E)
    have hray : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (t + γ y, y))
        (WithLp.toLp 2 (1, (0 : E))) s := by
      have hfn : (fun t : ℝ ↦ WithLp.toLp 2 (t + γ y, y)) =
          fun t : ℝ ↦ WithLp.toLp 2 (γ y, y) + e1 t := by
        funext t
        exact (WithLp.ext_iff 2).mpr (Prod.ext (by simp [e1, add_comm]) (by simp [e1]))
      rw [hfn]
      simpa [e1] using (e1.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).const_add
        (WithLp.toLp 2 (γ y, y))
    have hΨd := ((hΨ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s hray
    have hd_in := (hΨd.inner ℝ (hasDerivAt_const s (WithLp.toLp 2 (1, -∇ γ y)))).deriv
    rw [inner_zero_right, zero_add] at hd_in
    exact hd_in
  have hsh_cont : Continuous (fun p : ℝ × E ↦ WithLp.toLp 2 (p.1 + γ p.2, p.2)) :=
    (WithLp.prod_continuous_toLp 2 ℝ E).comp
      ((continuous_fst.add (hγ.continuous.comp continuous_snd)).prodMk continuous_snd)
  have hf₁_cont : Continuous f₁ := by
    rw [funext hf₁_eq]
    have hc1 : Continuous (fun p : ℝ × E ↦
        fderiv ℝ Ψ (WithLp.toLp 2 (p.1 + γ p.2, p.2)) (WithLp.toLp 2 (1, 0))) :=
      ((hΨ.continuous_fderiv one_ne_zero).comp hsh_cont).clm_apply continuous_const
    have hc2 : Continuous (fun p : ℝ × E ↦ WithLp.toLp 2 ((1 : ℝ), -∇ γ p.2)) :=
      (WithLp.prod_continuous_toLp 2 ℝ E).comp'
        (continuous_const.prodMk ((hγ.continuous_gradient one_ne_zero).comp continuous_snd).neg)
    exact hc1.inner hc2
  have hf₁_cpt : HasCompactSupport f₁ := by
    refine HasCompactSupport.of_support_subset_isCompact hK_cpt fun p hp ↦ hsupp_in_K p ?_
    rw [Function.mem_support, hf₁_eq] at hp
    by_contra hnot
    have hfd0 : fderiv ℝ Ψ (WithLp.toLp 2 (p.1 + γ p.2, p.2)) = 0 :=
      ((notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq).trans (by simp)
    simp [hfd0] at hp
  have hf_sum : ∀ p : ℝ × E,
      pointwiseDiv Ψ (Φ.symm (WithLp.toLp 2 p)) = f₁ p + f₂ p := fun ⟨s, y⟩ ↦ by
    have hsymm : Φ.symm (WithLp.toLp 2 (s, y)) = WithLp.toLp 2 (s + γ y, y) := by simp [Φ]
    rw [hsymm]
    exact pointwiseDiv_sheared_eq hγ hΨ s y
  have hdiv_cont : Continuous (pointwiseDiv Ψ) := by
    rw [← continuousOn_univ]; exact continuousOn_pointwiseDiv isOpen_univ hΨ.contDiffOn
  have hf₂_cont : Continuous f₂ := by
    have hfn : f₂ = (fun p ↦ pointwiseDiv Ψ (Φ.symm (WithLp.toLp 2 p))) - f₁ :=
      funext fun p ↦ eq_sub_of_add_eq' (hf_sum p).symm
    rw [hfn]
    exact (hdiv_cont.comp (Φ.symm.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ E))).sub hf₁_cont
  have hf₂_cpt : HasCompactSupport f₂ := by
    refine HasCompactSupport.of_support_subset_isCompact hK_cpt fun ⟨s, y⟩ hp ↦ hsupp_in_K (s, y) ?_
    rw [Function.mem_support] at hp
    by_contra hnot
    have hc_z : Continuous (fun z : E ↦ WithLp.toLp 2 (s + γ z, z)) :=
      (WithLp.prod_continuous_toLp 2 ℝ E).comp
        ((continuous_const.add hγ.continuous).prodMk continuous_id)
    have hev0 : (fun z : E ↦ (Ψ (WithLp.toLp 2 (s + γ z, z))).snd) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
        hc_z.continuousAt.tendsto] with z hz
      simp [Function.comp_apply] at hz; simp [hz]
    exact hp (by dsimp only [f₂]; rw [pointwiseDiv_apply, hev0.fderiv_eq]; simp)
  have hf₁_int : IntegrableOn f₁ (Ioi (0 : ℝ) ×ˢ (univ : Set E)) (volume.prod volume) :=
    (hf₁_cont.integrable_of_hasCompactSupport hf₁_cpt).integrableOn
  have hf₂_int : IntegrableOn f₂ (Ioi (0 : ℝ) ×ˢ (univ : Set E)) (volume.prod volume) :=
    (hf₂_cont.integrable_of_hasCompactSupport hf₂_cpt).integrableOn
  change ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set E),
      pointwiseDiv Ψ (Φ.symm (WithLp.toLp 2 p)) ∂(volume.prod volume) = _
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) (fun p _ ↦ hf_sum p),
    integral_add hf₁_int hf₂_int]
  have hint2_eq_zero : ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set E), f₂ p ∂(volume.prod volume) = 0 := by
    rw [setIntegral_prod f₂ hf₂_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [setIntegral_univ]
    let Gs : E → E := fun z ↦ (Ψ (WithLp.toLp 2 (s + γ z, z))).snd
    have hGs_cd : ContDiff ℝ 1 Gs :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).contDiff.snd).comp
        (hΨ.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.comp
          ((contDiff_const.add hγ).prodMk contDiff_id)))
    have hGs_cpt : HasCompactSupport Gs := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R₀)
        fun z hz ↦ ?_
      rw [Function.mem_support] at hz
      have hts : WithLp.toLp 2 (s + γ z, z) ∈ tsupport Ψ :=
        subset_tsupport Ψ (Function.mem_support.mpr fun h0 ↦ hz (by simp [Gs, h0]))
      exact (hsupp_in_K (s, z) hts).2
    exact integral_pointwiseDiv_eq_zero_of_hasCompactSupport hGs_cd hGs_cpt
  have hint1_eq : ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set E), f₁ p ∂(volume.prod volume) =
      ∫ y : E, ⟪Ψ (WithLp.toLp 2 (γ y, y)), WithLp.toLp 2 (-1, ∇ γ y)⟫_ℝ := by
    have hf₁_int' : Integrable f₁ ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      simpa [IntegrableOn, ← Measure.prod_restrict (Ioi (0 : ℝ)) (univ : Set E)] using hf₁_int
    rw [← Measure.prod_restrict (Ioi (0 : ℝ)) (univ : Set E), Measure.restrict_univ,
      integral_prod_symm f₁ hf₁_int']
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    let qy : ℝ → ℝ := fun t ↦ ⟪Ψ (WithLp.toLp 2 (t + γ y, y)), WithLp.toLp 2 (1, -∇ γ y)⟫_ℝ
    have hqy_cd : ContDiff ℝ 1 qy :=
      (hΨ.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.comp
        ((contDiff_id.add contDiff_const).prodMk contDiff_const))).inner ℝ contDiff_const
    have hqy_cpt : HasCompactSupport qy := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : ℝ) (R₀ + max M_γ 0)) fun t ht ↦ ?_
      rw [Function.mem_support] at ht
      have hts : WithLp.toLp 2 (t + γ y, y) ∈ tsupport Ψ :=
        subset_tsupport Ψ (Function.mem_support.mpr fun h0 ↦ ht (by simp [qy, h0]))
      exact (hsupp_in_K (t, y) hts).1
    change ∫ s in Ioi (0 : ℝ), deriv qy s = _
    rw [hqy_cpt.integral_Ioi_deriv_eq hqy_cd 0]
    simp only [qy, zero_add, ← inner_neg_right]
    congr 2; exact (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp))
  rw [hint2_eq_zero, add_zero, hint1_eq]

end EpigraphDivergence

/-! ### 2. Single-Chart Gauss–Green and Finite Surface Measure -/

section ChartAndSurfaceMeasure

variable {d k : ℕ} {γ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private def chartSplitIso {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d) :
    EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
  (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-C.center)).trans
    (C.rotation.toAffineIsometryEquiv.trans (euclideanSplitEquiv hd).toAffineIsometryEquiv)

private lemma chartSplitIso_apply {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    (x : EuclideanSpace ℝ (Fin d)) :
    chartSplitIso hd C x =
      WithLp.toLp 2 (verticalCoord (C.toCoord x), tangentialCoord (C.toCoord x)) := by
  change euclideanSplitEquiv hd (C.rotation ((-C.center) +ᵥ x)) = _
  rw [vadd_eq_add, add_comm, ← sub_eq_add_neg, ← BoundaryGraphChart.toCoord_apply,
    euclideanSplitEquiv_def]

private lemma chartSplitIso_symm_apply {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
    (chartSplitIso hd C).symm w = C.fromCoord (@euclideanSplitJoin d w.snd w.fst) := by
  apply (chartSplitIso hd C).injective
  rw [AffineIsometryEquiv.apply_symm_apply, chartSplitIso_apply, C.toCoord_fromCoord,
    verticalCoord_euclideanSplitJoin hd, tangentialCoord_euclideanSplitJoin]
  rfl

private lemma chartSplitIso_linear_apply {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    (v : EuclideanSpace ℝ (Fin d)) :
    (chartSplitIso hd C).linearIsometryEquiv v =
      WithLp.toLp 2 (verticalCoord (C.rotation v), tangentialCoord (C.rotation v)) := by
  change euclideanSplitEquiv hd (C.rotation v) = _
  exact euclideanSplitEquiv_def hd (C.rotation v)

/-- **Finiteness of the surface measure $\mathcal{H}^{d-1}\llcorner\partial\Omega$** on every
bounded $C^{k,\gamma}$ domain $\Omega \subset \mathbb{R}^d$. -/
theorem IsBoundedCkHolderDomain.isFiniteMeasure_euclideanSurfaceMeasure
    (hΩ : IsBoundedCkHolderDomain k γ Ω) :
    IsFiniteMeasure (euclideanSurfaceMeasure Ω) := by
  classical
  rcases isBoundedCkHolderDomain_iff.mp hΩ.isBoundedCkHolderDomain_one_zero with
    ⟨hd, hbdd, _, r₀, M, hck⟩
  have hd0 : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd
  rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  have hK : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose C_fn hcent _ hcd hbd _ hmatch using fun z : frontier Ω ↦ hcharts z.val z.property
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun z : frontier Ω ↦ ball z.val r₀)
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hr₀⟩)
  refine ⟨?_⟩
  rw [euclideanSurfaceMeasure_apply Ω MeasurableSet.univ, univ_inter]
  have hsub : frontier Ω ⊆ ⋃ z ∈ t, frontier Ω ∩ ball z.val r₀ := fun x hx ↦ by
    rcases mem_iUnion₂.mp (ht_cov hx) with ⟨z, hzt, hxb⟩
    exact mem_iUnion₂.mpr ⟨z, hzt, hx, hxb⟩
  refine lt_of_le_of_lt ((measure_mono hsub).trans (measure_biUnion_finset_le t _)) ?_
  refine ENNReal.sum_lt_top.mpr fun z _ ↦ ?_
  set C := C_fn z
  let e := chartSplitIso hd0 C
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have hsub_img : frontier Ω ∩ ball z.val r₀ ⊆
      e.symm '' (TauCeti.normalGraphEmbedding C.profile '' ball (0 : E) r₀) := by
    intro x ⟨hxfr, hxb⟩
    rw [← hcent z] at hxb
    have hmem : x ∈ ball C.center r₀ ∩ frontier Ω := ⟨hxb, hxfr⟩
    rw [C.inter_ball_frontier_eq (hmatch z) hr₀ hM.le, mem_ofPred_eq] at hmem
    have hcyl := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hxb
    refine ⟨e x, ⟨tangentialCoord (C.toCoord x), ?_, ?_⟩, e.symm_apply_apply x⟩
    · rw [mem_ball_zero_iff]; exact (mem_boundaryCylinder.mp hcyl).1
    · rw [chartSplitIso_apply, hmem.2]
      exact ((WithLp.ext_iff 2).mpr (Prod.ext (TauCeti.normalGraphEmbedding_fst _ _)
        (TauCeti.normalGraphEmbedding_snd _ _)))
  have hlip : LipschitzWith ⟨M, hM.le⟩ C.profile :=
    lipschitzWith_of_nnNorm_fderiv_le ((hcd z).differentiable one_ne_zero) fun y ↦ by
      rw [← norm_toNNReal, ← norm_iteratedFDeriv_one]
      exact Real.toNNReal_le_iff_le_coe.mpr (hbd z 1 le_rfl y)
  have heq_m : μHE[d - 1] (e.symm '' (TauCeti.normalGraphEmbedding C.profile '' ball (0 : E) r₀)) =
      μHE[Module.finrank ℝ E] (TauCeti.normalGraphEmbedding C.profile '' ball (0 : E) r₀) := by
    rw [finrank_euclideanSpace_fin]
    exact e.symm.isometry.euclideanHausdorffMeasure_image _
  calc μHE[d - 1] (frontier Ω ∩ ball z.val r₀)
      ≤ μHE[d - 1] (e.symm '' (TauCeti.normalGraphEmbedding C.profile '' ball (0 : E) r₀)) :=
        measure_mono hsub_img
    _ = μHE[Module.finrank ℝ E] (TauCeti.normalGraphEmbedding C.profile '' ball (0 : E) r₀) :=
        heq_m
    _ ≤ (↑(⟨M, hM.le⟩ + (1 : ℝ≥0)) : ℝ≥0∞) ^ Module.finrank ℝ E * volume (ball (0 : E) r₀) :=
        hlip.euclideanHausdorffMeasure_normalGraphEmbedding_image_le _
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) measure_ball_lt_top

private lemma normalGraphEmbedding_eq {E : Type*} (φ : E → ℝ) (y : E) :
    TauCeti.normalGraphEmbedding φ y = WithLp.toLp 2 (φ y, y) :=
  (WithLp.ext_iff 2).mpr (Prod.ext (TauCeti.normalGraphEmbedding_fst φ y)
    (TauCeti.normalGraphEmbedding_snd φ y))

private lemma chart_gauss_green_c1 (hd : 2 ≤ d) (hΩ_open : IsOpen Ω)
    {r₀ M : ℝ}
    {C : BoundaryGraphChart d} (hcd : ContDiff ℝ 1 C.profile)
    (hmatch : C.MatchesCylinder r₀ M Ω)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (hF_cpt : HasCompactSupport F)
    (hF_supp : tsupport F ⊆ C.toCoord ⁻¹' boundaryCylinder d r₀ M) :
    ∫ x in Ω, pointwiseDiv F x =
      ∫ x, ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let e := chartSplitIso hd0 C
  let Ψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun w ↦ e.linearIsometryEquiv (F (e.symm w))
  have he_symm_cd : ContDiff ℝ 1 e.symm :=
    (contDiff_affineIsometryEquiv e.symm).of_le (by simp)
  have hΨ_cd : ContDiff ℝ 1 Ψ :=
    e.linearIsometryEquiv.contDiff.comp (hF.comp he_symm_cd)
  have hΨ_cpt : HasCompactSupport Ψ :=
    (hF_cpt.comp_homeomorph e.symm.toHomeomorph).comp_left (map_zero _)
  have hΨ_supp : tsupport Ψ ⊆ TauCeti.normalCylinder ((2 * M + 2) * r₀) r₀ := by
    intro w hw
    have hmem : e.symm w ∈ tsupport F := by
      by_contra hnot
      have hev : Ψ =ᶠ[𝓝 w] 0 := by
        filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
          e.symm.continuous.continuousAt.tendsto] with z hz
        simp only [Function.comp_apply, Pi.zero_apply] at hz
        simp [Ψ, hz]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hw
    have hcyl := hF_supp hmem
    rw [mem_preimage, chartSplitIso_symm_apply, C.toCoord_fromCoord, mem_boundaryCylinder,
      tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hd0] at hcyl
    rw [TauCeti.mem_normalCylinder]
    exact ⟨(abs_lt.mp hcyl.2).1, (abs_lt.mp hcyl.2).2, hcyl.1⟩
  have hdiv_Ψ : ∀ w, pointwiseDiv Ψ w = pointwiseDiv F (e.symm w) := fun w ↦
    pointwiseDiv_conj_affineIsometryEquiv e ((hF.differentiable one_ne_zero) (e.symm w))
  -- 1. Volume integral = epigraph integral.
  rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨hm_Ω, hm_fr⟩
  have hmp_e : MeasurePreserving e volume volume := measurePreserving_affineIsometryEquiv e
  have hvol_eq_epi : ∫ x in Ω, pointwiseDiv F x =
      ∫ w in (TauCeti.normalEpigraph ⟨C.profile, hcd.continuous⟩ : Set (WithLp 2 (ℝ × E))),
        pointwiseDiv Ψ w := by
    have hcongr_F : pointwiseDiv F = fun x ↦ pointwiseDiv Ψ (e x) :=
      funext fun x ↦ by rw [hdiv_Ψ, e.symm_apply_apply]
    have hmeas_epi : MeasurableSet
        (TauCeti.normalEpigraph ⟨C.profile, hcd.continuous⟩ : Set (WithLp 2 (ℝ × E))) :=
      (TauCeti.normalEpigraph ⟨C.profile, hcd.continuous⟩).isOpen.measurableSet
    have hmeas_img : MeasurableSet (e '' Ω) :=
      (e.toHomeomorph.isOpenMap Ω hΩ_open).measurableSet
    rw [hcongr_F, ← hmp_e.setIntegral_image_emb e.toHomeomorph.measurableEmbedding (pointwiseDiv Ψ),
      ← integral_indicator hmeas_img, ← integral_indicator hmeas_epi]
    congr 1; ext w
    by_cases hwcyl : w ∈ TauCeti.normalCylinder ((2 * M + 2) * r₀) r₀
    · have hiff : w ∈ e '' Ω ↔ w ∈ TauCeti.normalEpigraph ⟨C.profile, hcd.continuous⟩ := by
        rw [TauCeti.mem_normalCylinder] at hwcyl
        have hbc : @euclideanSplitJoin d w.snd w.fst ∈ boundaryCylinder d r₀ M := by
          rw [mem_boundaryCylinder, tangentialCoord_euclideanSplitJoin,
            verticalCoord_euclideanSplitJoin hd0]
          exact ⟨hwcyl.2.2, abs_lt.mpr ⟨hwcyl.1, hwcyl.2.1⟩⟩
        constructor
        · rintro ⟨x, hxΩ, rfl⟩
          have hm : C.toCoord x ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M :=
            ⟨⟨x, hxΩ, rfl⟩, by
              rw [chartSplitIso_apply] at hbc
              simpa [euclideanSplitJoin_tangentialCoord_verticalCoord] using hbc⟩
          rw [hm_Ω, mem_ofPred_eq] at hm
          rw [TauCeti.mem_normalEpigraph, chartSplitIso_apply]
          exact hm.2
        · intro hepi
          rw [TauCeti.mem_normalEpigraph] at hepi
          have hm : @euclideanSplitJoin d w.snd w.fst ∈
              {v | v ∈ boundaryCylinder d r₀ M ∧ C.profile (tangentialCoord v) < verticalCoord v} :=
            ⟨hbc, by
              rwa [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hd0]⟩
          rw [← hm_Ω, mem_inter_iff, C.mem_image_toCoord] at hm
          exact ⟨e.symm w, by rw [chartSplitIso_symm_apply]; exact hm.1, e.apply_symm_apply w⟩
      by_cases hw : w ∈ e '' Ω
      · rw [indicator_of_mem hw, indicator_of_mem (hiff.mp hw)]
      · rw [indicator_of_notMem hw, indicator_of_notMem (hw ∘ hiff.mpr)]
    · have hw_not : w ∉ tsupport Ψ := fun hts ↦ hwcyl (hΨ_supp hts)
      have hdiv0 : pointwiseDiv Ψ w = 0 := by
        rw [pointwiseDiv_apply, (notMem_tsupport_iff_eventuallyEq.mp hw_not).fderiv_eq]; simp
      have h1 : (e '' Ω).indicator (pointwiseDiv Ψ) w = 0 :=
        indicator_apply_eq_zero.mpr fun _ ↦ hdiv0
      have h2 : (TauCeti.normalEpigraph ⟨C.profile, hcd.continuous⟩ : Set _).indicator
          (pointwiseDiv Ψ) w = 0 := indicator_apply_eq_zero.mpr fun _ ↦ hdiv0
      rw [h1, h2]
  -- 2. Apply `setIntegral_normalEpigraph_pointwiseDiv` and restrict to `S₀`.
  rw [hvol_eq_epi, setIntegral_normalEpigraph_pointwiseDiv hcd hΨ_cd hΨ_cpt]
  let S₀ : Set E := {y ∈ ball (0 : E) r₀ | |C.profile y| < (2 * M + 2) * r₀}
  have hS₀_open : IsOpen S₀ :=
    isOpen_ball.inter (isOpen_lt (continuous_abs.comp hcd.continuous) continuous_const)
  have hrestrict_S₀ : (∫ y : E, ⟪Ψ (WithLp.toLp 2 (C.profile y, y)),
        WithLp.toLp 2 (-1, ∇ C.profile y)⟫_ℝ) =
      ∫ y in S₀, ⟪Ψ (WithLp.toLp 2 (C.profile y, y)),
        WithLp.toLp 2 (-1, ∇ C.profile y)⟫_ℝ := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    have hnot_cyl : WithLp.toLp 2 (C.profile y, y) ∉
        TauCeti.normalCylinder ((2 * M + 2) * r₀) r₀ := by
      intro hcyl
      rw [TauCeti.mem_normalCylinder] at hcyl
      exact hy ⟨mem_ball_zero_iff.mpr hcyl.2.2, abs_lt.mpr ⟨hcyl.1, hcyl.2.1⟩⟩
    have hΨ0 : Ψ (WithLp.toLp 2 (C.profile y, y)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hts ↦ hnot_cyl (hΨ_supp hts)
    simp [hΨ0]
  rw [hrestrict_S₀]
  -- 3. Match the integrand on `S₀` with the normal graph surface formula.
  let g_surf : WithLp 2 (ℝ × E) → ℝ :=
    fun w ↦ ⟪F (e.symm w), domainOutwardUnitNormal Ω (e.symm w)⟫_ℝ
  have hmatch_on_S₀ : ∀ y ∈ S₀,
      ⟪Ψ (WithLp.toLp 2 (C.profile y, y)), WithLp.toLp 2 (-1, ∇ C.profile y)⟫_ℝ =
        Real.sqrt (1 + ‖fderiv ℝ C.profile y‖ ^ 2) •
          g_surf (TauCeti.normalGraphEmbedding C.profile y) := by
    intro y hy
    rcases mem_ofPred_eq.mp hy with ⟨hy_ball, hy_vert⟩
    have hsymm_y : e.symm (TauCeti.normalGraphEmbedding C.profile y) =
        C.center + C.rotation.symm (@euclideanSplitJoin d y (C.profile y)) := by
      rw [chartSplitIso_symm_apply, BoundaryGraphChart.fromCoord_apply, normalGraphEmbedding_eq]
      rfl
    have hout := domainOutwardUnitNormal_boundaryGraphChart hd hmatch hcd.contDiffOn
      hy_ball hy_vert
    have helin : e.linearIsometryEquiv
        (domainOutwardUnitNormal Ω (e.symm (TauCeti.normalGraphEmbedding C.profile y))) =
        (Real.sqrt (1 + ‖∇ C.profile y‖ ^ 2))⁻¹ • WithLp.toLp 2 (-1, ∇ C.profile y) := by
      rw [hsymm_y, hout, chartSplitIso_linear_apply, C.rotation.apply_symm_apply,
        ← euclideanSplitJoin_smul, verticalCoord_euclideanSplitJoin hd0,
        tangentialCoord_euclideanSplitJoin]
      exact (WithLp.ext_iff 2).mpr (Prod.ext (by simp [mul_comm]) (by simp))
    have hnorm_fd : ‖fderiv ℝ C.profile y‖ = ‖∇ C.profile y‖ := by
      rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
    dsimp only [g_surf, smul_eq_mul]
    rw [← e.linearIsometryEquiv.inner_map_map, helin, real_inner_smul_right, hnorm_fd]
    have hpos : Real.sqrt (1 + ‖∇ C.profile y‖ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hΨ_emb : e.linearIsometryEquiv (F (e.symm (TauCeti.normalGraphEmbedding C.profile y))) =
        Ψ (WithLp.toLp 2 (C.profile y, y)) := by
      rw [normalGraphEmbedding_eq]
    rw [hΨ_emb, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  rw [setIntegral_congr_fun hS₀_open.measurableSet hmatch_on_S₀,
    ← TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
      hS₀_open.measurableSet (fun y _ ↦ (hcd.differentiable one_ne_zero) y) g_surf]
  -- 4. Push forward `μHE[d - 1]` along `e.symm` to `euclideanSurfaceMeasure Ω`.
  have hmp_surf : MeasurePreserving e.symm μHE[d - 1] μHE[d - 1] :=
    e.symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (d - 1)
  rw [finrank_euclideanSpace_fin]
  have hpush_surf : (∫ w in TauCeti.normalGraphEmbedding C.profile '' S₀, g_surf w ∂μHE[d - 1]) =
      ∫ x in e.symm '' (TauCeti.normalGraphEmbedding C.profile '' S₀),
        ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ ∂μHE[d - 1] := by
    rw [hmp_surf.setIntegral_image_emb e.symm.toHomeomorph.measurableEmbedding]
  have hset_eq : e.symm '' (TauCeti.normalGraphEmbedding C.profile '' S₀) =
      (C.toCoord ⁻¹' boundaryCylinder d r₀ M) ∩ frontier Ω := by
    ext x; constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      rcases mem_ofPred_eq.mp hy with ⟨hy_ball, hy_vert⟩
      have hto_eq : C.toCoord (e.symm (TauCeti.normalGraphEmbedding C.profile y)) =
          @euclideanSplitJoin d y (C.profile y) := by
        rw [chartSplitIso_symm_apply, C.toCoord_fromCoord, normalGraphEmbedding_eq]; rfl
      have hcyl : @euclideanSplitJoin d y (C.profile y) ∈ boundaryCylinder d r₀ M := by
        rw [mem_boundaryCylinder, tangentialCoord_euclideanSplitJoin,
          verticalCoord_euclideanSplitJoin hd0]
        exact ⟨mem_ball_zero_iff.mp hy_ball, hy_vert⟩
      refine ⟨by rwa [mem_preimage, hto_eq], ?_⟩
      have hm : @euclideanSplitJoin d y (C.profile y) ∈
          {v | v ∈ boundaryCylinder d r₀ M ∧ verticalCoord v = C.profile (tangentialCoord v)} :=
        ⟨hcyl, by rw [verticalCoord_euclideanSplitJoin hd0, tangentialCoord_euclideanSplitJoin]⟩
      rw [← hm_fr, mem_inter_iff, C.mem_image_toCoord] at hm
      rw [chartSplitIso_symm_apply, normalGraphEmbedding_eq]; exact hm.1
    · rintro ⟨hxcyl, hxfr⟩
      rw [mem_preimage] at hxcyl
      have hm : C.toCoord x ∈ C.toCoord '' frontier Ω ∩ boundaryCylinder d r₀ M :=
        ⟨⟨x, hxfr, rfl⟩, hxcyl⟩
      rw [hm_fr, mem_ofPred_eq] at hm
      set y := tangentialCoord (C.toCoord x)
      have hy_S₀ : y ∈ S₀ := by
        rcases mem_boundaryCylinder.mp hxcyl with ⟨ht, hv⟩
        rw [hm.2] at hv
        exact ⟨mem_ball_zero_iff.mpr ht, hv⟩
      refine ⟨e x, ⟨y, hy_S₀, ?_⟩, e.symm_apply_apply x⟩
      rw [chartSplitIso_apply, hm.2, normalGraphEmbedding_eq]
  have hmeas_cyl : MeasurableSet (C.toCoord ⁻¹' boundaryCylinder d r₀ M) :=
    ((isOpen_boundaryCylinder hd0 r₀ M).preimage
      (continuous_boundaryGraphChart_toCoord C)).measurableSet
  rw [hpush_surf, hset_eq, ← Measure.restrict_restrict hmeas_cyl, ← euclideanSurfaceMeasure_def]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have hF0 : F x = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hx (hF_supp hts)
  simp [hF0]

end ChartAndSurfaceMeasure

/-! ### 3. Partition of Unity, Global $C^1$ Gauss–Green, and Integration by Parts -/

section GlobalGaussGreen

variable {d k : ℕ} {γ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Shortened open boundary cylinder $\{x : \|\mathrm{tang}(C.\mathrm{toCoord}\,x)\| < r_0 \land
|\mathrm{vert}(C.\mathrm{toCoord}\,x)| < (M + 1) r_0\}$, within which any $+\delta$ vertical shift
with $0 < \delta < r_0$ stays inside `boundaryCylinder d r₀ M`. -/
private def shortChartCyl {d : ℕ} (C : BoundaryGraphChart d) (r₀ M : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ‖tangentialCoord (C.toCoord x)‖ < r₀ ∧ |verticalCoord (C.toCoord x)| < (M + 1) * r₀}

private lemma isOpen_shortChartCyl {d : ℕ} (hd0 : 0 < d) (C : BoundaryGraphChart d) (r₀ M : ℝ) :
    IsOpen (shortChartCyl C r₀ M) :=
  (isOpen_lt (continuous_norm.comp ((contDiff_tangentialCoord hd0).continuous.comp
    (continuous_boundaryGraphChart_toCoord C))) continuous_const).inter
    (isOpen_lt (continuous_abs.comp ((continuous_verticalCoord d).comp
      (continuous_boundaryGraphChart_toCoord C))) continuous_const)

private lemma shortChartCyl_subset_preimage {d : ℕ} (C : BoundaryGraphChart d) {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) :
    shortChartCyl C r₀ M ⊆ C.toCoord ⁻¹' boundaryCylinder d r₀ M := fun _ hx ↦ by
  rw [mem_preimage, mem_boundaryCylinder]
  exact ⟨hx.1, hx.2.trans (by nlinarith)⟩

private lemma isBounded_shortChartCyl {d : ℕ} (hd0 : 0 < d) (C : BoundaryGraphChart d)
    (r₀ M : ℝ) : Bornology.IsBounded (shortChartCyl C r₀ M) := by
  refine ((chartSplitIso hd0 C).antilipschitzWith.isBounded_preimage
    (TauCeti.isBounded_normalCylinder ((M + 1) * r₀) r₀)).subset fun x hx ↦ ?_
  rw [mem_preimage, chartSplitIso_apply, TauCeti.mem_normalCylinder]
  exact ⟨(abs_lt.mp hx.2).1, (abs_lt.mp hx.2).2, hx.1⟩

private lemma exists_chart_partitionOfUnity (hΩ : IsBoundedCkHolderDomain k γ Ω) :
    ∃ (r₀ M : ℝ) (n : ℕ) (C : Fin n → BoundaryGraphChart d)
      (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ψ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
      2 ≤ d ∧ IsOpen Ω ∧ 0 < r₀ ∧ 0 < M ∧
      (∀ i, ContDiff ℝ 1 (C i).profile ∧ (C i).MatchesCylinder r₀ M Ω) ∧
      ContDiff ℝ ∞ ψ₀ ∧ range ψ₀ ⊆ Icc 0 1 ∧ HasCompactSupport ψ₀ ∧ tsupport ψ₀ ⊆ Ω ∧
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ range (ψ i) ⊆ Icc 0 1 ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ shortChartCyl (C i) r₀ M) ∧
      (∀ᶠ x in 𝓝ˢ (closure Ω), ψ₀ x + ∑ i : Fin n, ψ i x = 1) := by
  classical
  rcases isBoundedCkHolderDomain_iff.mp hΩ.isBoundedCkHolderDomain_one_zero with
    ⟨hd, hbdd, _, r₀, M, hck⟩
  have hd0 : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd
  rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hM, hopen, hcharts⟩
  have hK_fr : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose C_fn hcent _ hcd _ _ hmatch using fun z : frontier Ω ↦ hcharts z.val z.property
  have hz_in_short : ∀ z : frontier Ω, z.val ∈ shortChartCyl (C_fn z) r₀ M := fun z ↦ by
    have h0 : (C_fn z).toCoord z.val = 0 := by simp [BoundaryGraphChart.toCoord_apply, hcent z]
    refine ⟨?_, ?_⟩
    · rw [h0]
      have ht0 : tangentialCoord (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
        ext i; simp [tangentialCoord_apply]
      rw [ht0, norm_zero]; exact hr₀
    · rw [h0, verticalCoord_apply_of_pos hd0, PiLp.zero_apply, abs_zero]; positivity
  obtain ⟨t, ht_cov⟩ := hK_fr.elim_finite_subcover
    (fun z : frontier Ω ↦ shortChartCyl (C_fn z) r₀ M)
    (fun z ↦ isOpen_shortChartCyl hd0 (C_fn z) r₀ M)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hz_in_short ⟨x, hx⟩⟩)
  let eqv : Fin t.card ≃ t := (Finset.equivFin t).symm
  let C_arr : Fin t.card → BoundaryGraphChart d := fun i ↦ C_fn (eqv i).val
  let U : Option (Fin t.card) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun o ↦ o.elim Ω fun i ↦ shortChartCyl (C_arr i) r₀ M
  have hU_open : ∀ o, IsOpen (U o) := by
    rintro (_ | i)
    · exact hopen
    · exact isOpen_shortChartCyl hd0 (C_arr i) r₀ M
  have hU_bdd : ∀ o, Bornology.IsBounded (U o) := by
    rintro (_ | i)
    · exact hbdd
    · exact isBounded_shortChartCyl hd0 (C_arr i) r₀ M
  let W : Set (EuclideanSpace ℝ (Fin d)) := ⋃ o, U o
  have hW_open : IsOpen W := isOpen_iUnion hU_open
  have hcl_sub_W : closure Ω ⊆ W := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact mem_iUnion.mpr ⟨none, hxΩ⟩
    · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hopen.interior_eq]⟩
      rcases mem_iUnion₂.mp (ht_cov hxfr) with ⟨z, hzt, hxz⟩
      refine mem_iUnion.mpr ⟨some (eqv.symm ⟨z, hzt⟩), ?_⟩
      simpa [U, C_arr] using hxz
  obtain ⟨χ_W, _, _, hχ_one, hχ_cpt, hχ_tsupp⟩ :=
    hbdd.isCompact_closure.exists_contDiff_cutoff hW_open hcl_sub_W
  let L : Set (EuclideanSpace ℝ (Fin d)) := tsupport χ_W
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (isClosed_tsupport χ_W) U hU_open
    (fun x hx ↦ hχ_tsupp hx)
  have hρ_cd : ∀ o, ContDiff ℝ ∞ (ρ o) := fun o ↦ (ρ o).contMDiff.contDiff
  have hρ_rng : ∀ o, range (ρ o) ⊆ Icc 0 1 := by
    rintro o _ ⟨x, rfl⟩; exact ⟨ρ.nonneg o x, ρ.le_one o x⟩
  have hρ_cpt : ∀ o, HasCompactSupport (ρ o) := fun o ↦
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hU_bdd o).subset (hρ_sub o))
  refine ⟨r₀, M, t.card, C_arr, ρ none, fun i ↦ ρ (some i), hd, hopen, hr₀, hM,
    fun i ↦ ⟨hcd _, hmatch _⟩,
    hρ_cd none, hρ_rng none, hρ_cpt none, hρ_sub none,
    fun i ↦ ⟨hρ_cd (some i), hρ_rng (some i), hρ_cpt (some i), hρ_sub (some i)⟩, ?_⟩
  have hint_nhds : interior (χ_W ⁻¹' {1}) ∈ 𝓝ˢ (closure Ω) :=
    isOpen_interior.mem_nhdsSet.mpr hχ_one
  filter_upwards [hint_nhds] with x hx
  have hxL : x ∈ L := subset_tsupport χ_W (by
    have h1 : χ_W x = 1 := interior_subset hx
    simp [Function.mem_support, h1])
  rw [← ρ.sum_eq_one hxL, finsum_eq_sum_of_fintype, Fintype.sum_option]

private lemma integrableOn_pointwiseDiv_of_hasCompactSupport {G : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)} (hG_cd : ContDiff ℝ 1 G) (hG_cpt : HasCompactSupport G) :
    IntegrableOn (pointwiseDiv G) Ω := by
  have hc : Continuous (pointwiseDiv G) := by
    rw [← continuousOn_univ]; exact continuousOn_pointwiseDiv isOpen_univ hG_cd.contDiffOn
  have hcpt : HasCompactSupport (pointwiseDiv G) :=
    HasCompactSupport.of_support_subset_isCompact hG_cpt.isCompact fun x hx ↦ by
      rw [Function.mem_support] at hx
      by_contra hnot
      exact hx (by
        rw [pointwiseDiv_apply, (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq]; simp)
  exact (hc.integrable_of_hasCompactSupport hcpt).integrableOn

private lemma integrable_continuousOn_surfaceMeasure (hΩ : IsBoundedCkHolderDomain k γ Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (frontier Ω)) :
    Integrable g (euclideanSurfaceMeasure Ω) := by
  rcases isBoundedCkHolderDomain_iff.mp hΩ.isBoundedCkHolderDomain_one_zero with
    ⟨_, hbdd, _, _, _, _⟩
  have : IsFiniteMeasure (euclideanSurfaceMeasure Ω) := hΩ.isFiniteMeasure_euclideanSurfaceMeasure
  have hK : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg
  refine Integrable.mono' (integrable_const (max B 0)) ?_ ?_
  · rw [euclideanSurfaceMeasure_def]; exact hg.aestronglyMeasurable isClosed_frontier.measurableSet
  · rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Eventually.of_forall fun x hx ↦ (hB x hx).trans (le_max_left _ _)

/-- **Gauss–Green Divergence Theorem on bounded $C^1$ domains ($C^1$ neighborhood version).**
For any bounded $C^{k,\gamma}$ domain $\Omega \subset \mathbb{R}^d$ ($k \ge 1$,
$\gamma \in [0, 1]$, $d \ge 2$), any open neighborhood $U \supseteq \overline{\Omega}$, and any
$F \in C^1(U, \mathbb{R}^d)$,
$$\int_\Omega \mathrm{div}\,F(x)\,dx =
  \int_{\partial\Omega} \langle F(x), \nu_\Omega(x)\rangle\,d\sigma(x).$$ -/
theorem IsBoundedCkHolderDomain.integral_pointwiseDiv_eq_boundary_integral_of_open
    (hΩ : IsBoundedCkHolderDomain k γ Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hU_sub : closure Ω ⊆ U)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in Ω, pointwiseDiv F x =
      ∫ x, ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) := by
  rcases isBoundedCkHolderDomain_iff.mp hΩ.isBoundedCkHolderDomain_one_zero with
    ⟨_, hbdd, _, _, _, _⟩
  obtain ⟨r₀, M, n, C, ψ₀, ψ, hd, hopen, hr₀, hM, hC,
    hψ₀_cd, _, hψ₀_cpt, hψ₀_supp, hψ, hsum_nhds⟩ := exists_chart_partitionOfUnity hΩ
  obtain ⟨χ_U, hχU_cd, _, hχU_one, hχU_cpt, hχU_supp⟩ :=
    hbdd.isCompact_closure.exists_contDiff_cutoff_eventuallyEq_one hU hU_sub
  let F_ext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ χ_U x • F x
  have hFext_cd : ContDiff ℝ 1 F_ext :=
    hF.contDiff_smul_of_tsupport_subset hU (hχU_cd.of_le (by simp)).contDiffOn hχU_supp
  have hFext_cpt : HasCompactSupport F_ext := hχU_cpt.smul_right
  let F₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ ψ₀ x • F_ext x
  let F_i : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun i x ↦ ψ i x • F_ext x
  have hF₀_cd : ContDiff ℝ 1 F₀ := (hψ₀_cd.of_le (by simp)).smul hFext_cd
  have hF₀_cpt : HasCompactSupport F₀ := hψ₀_cpt.smul_right
  have hFi_cd : ∀ i, ContDiff ℝ 1 (F_i i) :=
    fun i ↦ ((hψ i).1.of_le (by simp)).smul hFext_cd
  have hFi_cpt : ∀ i, HasCompactSupport (F_i i) := fun i ↦ (hψ i).2.2.1.smul_right
  have heq_nhds : (fun x ↦ F₀ x + ∑ i : Fin n, F_i i x) =ᶠ[𝓝ˢ (closure Ω)] F := by
    have hχ_nhds : ∀ᶠ x in 𝓝ˢ (closure Ω), χ_U x = 1 :=
      eventually_nhdsSet_iff_forall.mpr hχU_one
    filter_upwards [hsum_nhds, hχ_nhds] with x hsum hχ1
    simp only [F₀, F_i, F_ext, hχ1, one_smul, ← Finset.sum_smul, ← add_smul, hsum]
  have hvol_F₀ : ∫ x in Ω, pointwiseDiv F₀ x = 0 := by
    have hsupp_div : Function.support (pointwiseDiv F₀) ⊆ Ω := fun x hx ↦ by
      rw [Function.mem_support] at hx
      refine hψ₀_supp (by_contra fun hnot ↦ hx ?_)
      have hev : F₀ =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
        simp [F₀, hz]
      rw [pointwiseDiv_apply, hev.fderiv_eq]; simp
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ Function.notMem_support.mp (hx ∘ (fun h ↦ hsupp_div h)))]
    exact integral_pointwiseDiv_eq_zero_of_hasCompactSupport hF₀_cd hF₀_cpt
  have hbdy_F₀ : ∫ x, ⟪F₀ x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) = 0 := by
    rw [euclideanSurfaceMeasure_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hx_not_Ω : x ∉ Ω := by rw [hopen.frontier_eq] at hx; exact hx.2
    have hψ0 : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport (hx_not_Ω ∘ (fun h ↦ hψ₀_supp h))
    simp [F₀, hψ0]
  have hchart_i : ∀ i : Fin n,
      ∫ x in Ω, pointwiseDiv (F_i i) x =
        ∫ x, ⟪F_i i x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) := fun i ↦
    chart_gauss_green_c1 hd hopen (hC i).1 (hC i).2 (hFi_cd i) (hFi_cpt i)
      ((tsupport_smul_subset_left _ _).trans
        ((hψ i).2.2.2.trans (shortChartCyl_subset_preimage (C i) hr₀ hM)))
  have hvol_eq : ∫ x in Ω, pointwiseDiv F x =
      (∫ x in Ω, pointwiseDiv F₀ x) + ∑ i : Fin n, ∫ x in Ω, pointwiseDiv (F_i i) x := by
    have hcongr : EqOn (pointwiseDiv F)
        (fun x ↦ pointwiseDiv F₀ x + ∑ i : Fin n, pointwiseDiv (F_i i) x) Ω := fun x hx ↦ by
      have hev_x : (fun z ↦ F₀ z + ∑ i : Fin n, F_i i z) =ᶠ[𝓝 x] F :=
        (eventually_nhdsSet_iff_forall.mp heq_nhds) x (subset_closure hx)
      have hfd_sum : HasFDerivAt (fun z ↦ F₀ z + ∑ i : Fin n, F_i i z)
          (fderiv ℝ F₀ x + ∑ i : Fin n, fderiv ℝ (F_i i) x) x :=
        ((hF₀_cd.differentiable one_ne_zero x).hasFDerivAt).add
          (HasFDerivAt.fun_sum fun i _ ↦ ((hFi_cd i).differentiable one_ne_zero x).hasFDerivAt)
      have htr_eq : TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ F x) =
          TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ F₀ x + ∑ i : Fin n, fderiv ℝ (F_i i) x) := by
        rw [← hev_x.fderiv_eq, hfd_sum.fderiv]
      simpa [pointwiseDiv_apply, map_add, map_sum] using htr_eq
    rw [setIntegral_congr_fun hopen.measurableSet hcongr,
      integral_add (integrableOn_pointwiseDiv_of_hasCompactSupport hF₀_cd hF₀_cpt)
        (integrable_finsetSum _ fun i _ ↦
          integrableOn_pointwiseDiv_of_hasCompactSupport (hFi_cd i) (hFi_cpt i)),
      integral_finsetSum _ fun i _ ↦
        integrableOn_pointwiseDiv_of_hasCompactSupport (hFi_cd i) (hFi_cpt i)]
  have hbdy_eq : ∫ x, ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) =
      (∫ x, ⟪F₀ x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω)) +
        ∑ i : Fin n,
          ∫ x, ⟪F_i i x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) := by
    have hcongr : ∀ᵐ x ∂(euclideanSurfaceMeasure Ω),
        ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ =
          ⟪F₀ x, domainOutwardUnitNormal Ω x⟫_ℝ +
            ∑ i : Fin n, ⟪F_i i x, domainOutwardUnitNormal Ω x⟫_ℝ := by
      rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
      exact Eventually.of_forall fun x hx ↦ by
        have hx_eq : F₀ x + ∑ i : Fin n, F_i i x = F x :=
          ((eventually_nhdsSet_iff_forall.mp heq_nhds) x (frontier_subset_closure hx)).self_of_nhds
        rw [← hx_eq, inner_add_left, sum_inner]
    have hb₀ := integrable_continuousOn_surfaceMeasure hΩ
      (hF₀_cd.continuous.continuousOn.inner hΩ.continuousOn_domainOutwardUnitNormal)
    have hbi := fun i ↦ integrable_continuousOn_surfaceMeasure hΩ
      ((hFi_cd i).continuous.continuousOn.inner hΩ.continuousOn_domainOutwardUnitNormal)
    rw [integral_congr_ae hcongr, integral_add hb₀ (integrable_finsetSum _ fun i _ ↦ hbi i),
      integral_finsetSum _ fun i _ ↦ hbi i]
  rw [hvol_eq, hbdy_eq, hvol_F₀, hbdy_F₀, zero_add, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ hchart_i i

/-- Inside a shortened chart cylinder, shifting any point of $\overline{\Omega}$ upward by
$\delta \in (0, r_0)$ along the chart vertical vector lands strictly inside $\Omega$. -/
private lemma shift_mem_of_closure_inter_shortChartCyl (hd0 : 0 < d)
    {C : BoundaryGraphChart d} {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (hcd : ContDiff ℝ 1 C.profile) (hmatch : C.MatchesCylinder r₀ M Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx_cl : x ∈ closure Ω) (hx_sh : x ∈ shortChartCyl C r₀ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ < r₀) :
    x + δ • C.rotation.symm (@euclideanSplitJoin d 0 1) ∈ Ω := by
  rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨hm_Ω, _⟩
  have hle : C.profile (tangentialCoord (C.toCoord x)) ≤ verticalCoord (C.toCoord x) := by
    by_contra hgt
    have hgt' : verticalCoord (C.toCoord x) < C.profile (tangentialCoord (C.toCoord x)) :=
      lt_of_not_ge hgt
    let g := fun z ↦ verticalCoord (C.toCoord z) - C.profile (tangentialCoord (C.toCoord z))
    have hg_cont : Continuous g :=
      ((continuous_verticalCoord d).comp (continuous_boundaryGraphChart_toCoord C)).sub
        (hcd.continuous.comp ((contDiff_tangentialCoord hd0).continuous.comp
          (continuous_boundaryGraphChart_toCoord C)))
    have hnhds : {z | z ∈ C.toCoord ⁻¹' boundaryCylinder d r₀ M ∧ g z < 0} ∈ 𝓝 x :=
      Filter.inter_mem
        (((isOpen_boundaryCylinder hd0 r₀ M).preimage
          (continuous_boundaryGraphChart_toCoord C)).mem_nhds
          (shortChartCyl_subset_preimage C hr₀ hM hx_sh))
        (hg_cont.continuousAt.eventually (Iio_mem_nhds (by dsimp [g]; linarith)))
    obtain ⟨z, ⟨hz_cyl, hz_lt⟩, hz_Ω⟩ := mem_closure_iff_nhds.mp hx_cl _ hnhds
    have hm : C.toCoord z ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M := ⟨⟨z, hz_Ω, rfl⟩, hz_cyl⟩
    rw [hm_Ω, mem_ofPred_eq] at hm
    dsimp [g] at hz_lt
    linarith [hm.2]
  set v := C.rotation.symm (@euclideanSplitJoin d 0 1)
  have hto_shift : C.toCoord (x + δ • v) = C.toCoord x + @euclideanSplitJoin d 0 δ := by
    simp only [BoundaryGraphChart.toCoord_apply, v]
    rw [show x + δ • C.rotation.symm (@euclideanSplitJoin d 0 1) - C.center =
      (x - C.center) + δ • C.rotation.symm (@euclideanSplitJoin d 0 1) by abel,
      map_add, map_smul, C.rotation.apply_symm_apply, ← euclideanSplitJoin_smul, smul_zero,
      mul_one]
  have hcyl_shift : C.toCoord (x + δ • v) ∈ boundaryCylinder d r₀ M := by
    rw [hto_shift, mem_boundaryCylinder, tangentialCoord_add, verticalCoord_add,
      tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hd0, add_zero]
    refine ⟨hx_sh.1, ?_⟩
    exact (abs_add_le _ _).trans_lt (by rw [abs_of_pos hδ0]; nlinarith [hx_sh.2])
  have hm : C.toCoord (x + δ • v) ∈
      {w | w ∈ boundaryCylinder d r₀ M ∧ C.profile (tangentialCoord w) < verticalCoord w} := by
    refine ⟨hcyl_shift, ?_⟩
    rw [hto_shift, tangentialCoord_add, verticalCoord_add, tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin hd0, add_zero]
    linarith
  rw [← hm_Ω, mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord] at hm
  exact hm.1

/-- **Gauss–Green Divergence Theorem on bounded $C^1$ domains ($C^0(\overline{\Omega}) \cap
C^1(\Omega)$ with $L^1(\Omega)$ divergence).** For any bounded $C^{k,\gamma}$ domain
$\Omega \subset \mathbb{R}^d$ ($k \ge 1$, $\gamma \in [0, 1]$, $d \ge 2$) and any vector field
$F \in C^0(\overline{\Omega}, \mathbb{R}^d) \cap C^1(\Omega, \mathbb{R}^d)$ with
`IntegrableOn (pointwiseDiv F) Ω`,
$$\int_\Omega \mathrm{div}\,F(x)\,dx =
  \int_{\partial\Omega} \langle F(x), \nu_\Omega(x)\rangle\,d\sigma(x).$$ -/
theorem IsBoundedCkHolderDomain.integral_pointwiseDiv_eq_boundary_integral
    (hΩ : IsBoundedCkHolderDomain k γ Ω)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF_cont : ContinuousOn F (closure Ω))
    (hF_c1 : ContDiffOn ℝ 1 F Ω)
    (hdiv_int : IntegrableOn (pointwiseDiv F) Ω) :
    ∫ x in Ω, pointwiseDiv F x =
      ∫ x, ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) := by
  rcases isBoundedCkHolderDomain_iff.mp hΩ.isBoundedCkHolderDomain_one_zero with
    ⟨_, hbdd, _, _, _, _⟩
  obtain ⟨r₀, M, n, C, ψ₀, ψ, hd, hopen, hr₀, hM, hC,
    hψ₀_cd, hψ₀_rng, hψ₀_cpt, hψ₀_supp, hψ, hsum_nhds⟩ := exists_chart_partitionOfUnity hΩ
  have hd0 : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono subset_closure) hbdd.isCompact_closure.measure_lt_top⟩
  have : IsFiniteMeasure (euclideanSurfaceMeasure Ω) :=
    hΩ.isFiniteMeasure_euclideanSurfaceMeasure
  obtain ⟨B_F, hB_F⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hF_cont
  let M_F : ℝ := max B_F 0
  have hMF_bound : ∀ x ∈ closure Ω, ‖F x‖ ≤ M_F :=
    fun x hx ↦ (hB_F x hx).trans (le_max_left _ _)
  -- 1. Interior piece `ψ₀`: `∫_Ω (⟨∇ψ₀, F⟩ + ψ₀ div F) = 0`.
  have hF_int_Ω : IntegrableOn F Ω :=
    (hF_cont.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hgrad_F_int : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      IntegrableOn (fun x ↦ ⟪∇ g x, F x⟫_ℝ) Ω := fun g hg hg_cpt ↦ by
    obtain ⟨B_g, hB_g⟩ := (hg_cpt.fderiv ℝ).exists_bound_of_continuous
      (hg.continuous_fderiv (by simp))
    refine Integrable.mono' (integrable_const (max B_g 0 * M_F)) ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable
        (((hg.of_le (by simp)).continuous_gradient one_ne_zero).continuousOn.inner
          (hF_cont.mono subset_closure)) hopen.measurableSet
    · rw [ae_restrict_iff' hopen.measurableSet]
      exact Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_eq_abs]
        have hng : ‖∇ g x‖ ≤ max B_g 0 := by
          rw [← (toDual ℝ _).norm_map, toDual_gradient]
          exact (hB_g x).trans (le_max_left _ _)
        calc |⟪∇ g x, F x⟫_ℝ| ≤ ‖∇ g x‖ * ‖F x‖ := abs_real_inner_le_norm _ _
          _ ≤ max B_g 0 * M_F := mul_le_mul hng (hMF_bound x (subset_closure hx))
              (norm_nonneg _) (le_max_right _ _)
  have hsmul_div_int : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ g →
      range g ⊆ Icc 0 1 → IntegrableOn (fun x ↦ g x * pointwiseDiv F x) Ω :=
    fun g hg hrng ↦ by
      refine Integrable.mono hdiv_int ?_ ?_
      · exact ((hg.continuous.continuousOn.aestronglyMeasurable hopen.measurableSet).smul
          hdiv_int.aestronglyMeasurable)
      · rw [ae_restrict_iff' hopen.measurableSet]
        exact Eventually.of_forall fun x _ ↦ by
          rcases hrng ⟨x, rfl⟩ with ⟨hg0, hg1⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg0, ← Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg (pointwiseDiv F x)) hg1
  have hint_zero : (∫ x in Ω, (⟪∇ ψ₀ x, F x⟫_ℝ + ψ₀ x * pointwiseDiv F x)) = 0 := by
    let F₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ ψ₀ x • F x
    have hF₀_cd : ContDiff ℝ 1 F₀ :=
      hF_c1.contDiff_smul_of_tsupport_subset hopen (hψ₀_cd.of_le (by simp)).contDiffOn hψ₀_supp
    have hF₀_cpt : HasCompactSupport F₀ := hψ₀_cpt.smul_right
    have h0 : ∫ x, pointwiseDiv F₀ x = 0 :=
      integral_pointwiseDiv_eq_zero_of_hasCompactSupport hF₀_cd hF₀_cpt
    have hsupp_in_Ω : ∀ x ∉ Ω, pointwiseDiv F₀ x = 0 := fun x hx ↦ by
      have hnot : x ∉ tsupport ψ₀ := hx ∘ (fun h ↦ hψ₀_supp h)
      have hev : F₀ =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
        simp [F₀, hz]
      rw [pointwiseDiv_apply, hev.fderiv_eq]; simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_in_Ω] at h0
    rw [← h0]
    refine setIntegral_congr_fun hopen.measurableSet fun x hx ↦ ?_
    exact (pointwiseDiv_smul ((hψ₀_cd.of_le (by simp)).differentiable one_ne_zero x)
      ((hF_c1.contDiffAt (hopen.mem_nhds hx)).differentiableAt one_ne_zero)).symm
  -- 2. Each boundary chart piece `ψ i`: vertical shift `+ δ_m • v_i` and limit `m → ∞`.
  have hchart_lim : ∀ i : Fin n,
      ∫ x in Ω, (⟪∇ (ψ i) x, F x⟫_ℝ + ψ i x * pointwiseDiv F x) =
        ∫ x, ψ i x * ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) := by
    intro i
    rcases hψ i with ⟨hψi_cd, hψi_rng, hψi_cpt, hψi_supp⟩
    let v_i : EuclideanSpace ℝ (Fin d) :=
      (C i).rotation.symm (@euclideanSplitJoin d 0 1)
    let δ : ℕ → ℝ := fun m ↦ (r₀ / 2) * (1 / ((m : ℝ) + 1))
    have hδ_pos : ∀ m, 0 < δ m := fun m ↦ mul_pos (half_pos hr₀) (by positivity)
    have hδ_lt : ∀ m, δ m < r₀ := fun m ↦ by
      have hm_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hm_ge (by positivity)
      calc δ m = (r₀ / 2) * (1 / ((m : ℝ) + 1)) := rfl
        _ ≤ (r₀ / 2) * 1 := mul_le_mul_of_nonneg_left h1 (half_pos hr₀).le
        _ < r₀ := by linarith
    have hδ_tend : Tendsto δ atTop (𝓝 0) := by
      simpa [δ, one_div] using
        (tendsto_const_nhds (x := r₀ / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    let G : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun m z ↦ ψ i z • F (z + δ m • v_i)
    have hshift_in_Ω : ∀ m x, x ∈ closure Ω → x ∈ tsupport (ψ i) → x + δ m • v_i ∈ Ω :=
      fun m x hx hts ↦ shift_mem_of_closure_inter_shortChartCyl hd0 hr₀ hM (hC i).1 (hC i).2
        hx (hψi_supp hts) (hδ_pos m) (hδ_lt m)
    -- Apply `integral_pointwiseDiv_eq_boundary_integral_of_open` to `G m` for each `m`.
    have hGG_m : ∀ m : ℕ,
        ∫ x in Ω, pointwiseDiv (G m) x =
          ∫ x, ⟪G m x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) := fun m ↦ by
      let V : Set (EuclideanSpace ℝ (Fin d)) :=
        (tsupport (ψ i))ᶜ ∪ {z | z + δ m • v_i ∈ Ω}
      have hV_open : IsOpen V :=
        (isClosed_tsupport (ψ i)).isOpen_compl.union
          (hopen.preimage (continuous_id.add continuous_const))
      have hcl_V : closure Ω ⊆ V := fun x hx ↦ by
        by_cases hts : x ∈ tsupport (ψ i)
        · exact Or.inr (hshift_in_Ω m x hx hts)
        · exact Or.inl hts
      have hGm_cd : ContDiffOn ℝ 1 (G m) V := fun z hz ↦ by
        rcases hz with hz_out | hz_in
        · have hev : G m =ᶠ[𝓝 z] 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz_out] with w hw
            simp [G, hw]
          exact ((contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin d)))).congr_of_eventuallyEq
            hev).contDiffWithinAt
        · exact (((hψi_cd.of_le (by simp)).contDiffAt).smul
            ((hF_c1.contDiffAt (hopen.mem_nhds hz_in)).comp z
              (contDiff_id.add contDiff_const).contDiffAt)).contDiffWithinAt
      exact hΩ.integral_pointwiseDiv_eq_boundary_integral_of_open hV_open hcl_V hGm_cd
    -- Decompose `pointwiseDiv (G m)` on `Ω`.
    have hdiv_Gm_on : ∀ m, EqOn (pointwiseDiv (G m))
        (fun x ↦ ⟪∇ (ψ i) x, F (x + δ m • v_i)⟫_ℝ +
          ψ i x * pointwiseDiv F (x + δ m • v_i)) Ω := fun m x hx ↦ by
      by_cases hts : x ∈ tsupport (ψ i)
      · have hx_sh : x + δ m • v_i ∈ Ω := hshift_in_Ω m x (subset_closure hx) hts
        have hF_diff : DifferentiableAt ℝ F (x + δ m • v_i) :=
          (hF_c1.contDiffAt (hopen.mem_nhds hx_sh)).differentiableAt one_ne_zero
        have htr_hd : HasFDerivAt (fun z ↦ F (z + δ m • v_i))
            (fderiv ℝ F (x + δ m • v_i)) x := by
          convert hF_diff.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (δ m • v_i)) using 1
          · rfl
          · simp
        rw [pointwiseDiv_smul ((hψi_cd.of_le (by simp)).differentiable one_ne_zero x)
          htr_hd.differentiableAt, pointwiseDiv_apply, htr_hd.fderiv, ← pointwiseDiv_apply]
      · have hev_ψ : ψ i =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hts
        have hev_G : G m =ᶠ[𝓝 x] 0 := by
          filter_upwards [hev_ψ] with w hw; simp [G, hw]
        have hgrad0 : ∇ (ψ i) x = 0 := by
          rw [Filter.EventuallyEq.gradient_eq hev_ψ]; simp
        have hψ0 : ψ i x = 0 := hev_ψ.self_of_nhds
        dsimp only
        rw [pointwiseDiv_apply, hev_G.fderiv_eq, hgrad0, hψ0]; simp
    -- Pass to `m → ∞` on the boundary integral (RHS).
    have htend_rhs : Tendsto
        (fun m ↦ ∫ x, ⟪G m x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω))
        atTop
        (𝓝 (∫ x, ψ i x * ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_F) ?_ (integrable_const M_F) ?_ ?_
      · intro m
        rw [euclideanSurfaceMeasure_def]
        refine ContinuousOn.aestronglyMeasurable ?_ isClosed_frontier.measurableSet
        intro x hx
        by_cases hts : x ∈ tsupport (ψ i)
        · have hx_sh : x + δ m • v_i ∈ Ω := hshift_in_Ω m x (frontier_subset_closure hx) hts
          have hcF : ContinuousAt (fun z ↦ F (z + δ m • v_i)) x :=
            ((hF_c1.contDiffAt (hopen.mem_nhds hx_sh)).comp x
              (contDiff_id.add contDiff_const).contDiffAt).continuousAt
          exact ((hψi_cd.continuous.continuousAt.smul hcF).continuousWithinAt).inner
            (hΩ.continuousOn_domainOutwardUnitNormal x hx)
        · have hev : (fun z ↦ ⟪G m z, domainOutwardUnitNormal Ω z⟫_ℝ) =ᶠ[𝓝 x] 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hts] with z hz
            simp [G, hz]
          exact ((continuousAt_const (y := (0 : ℝ))).congr hev.symm).continuousWithinAt
      · intro m
        rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
        exact Eventually.of_forall fun x hx ↦ by
          rcases hψi_rng ⟨x, rfl⟩ with ⟨h0, h1⟩
          by_cases hts : x ∈ tsupport (ψ i)
          · have hx_sh : x + δ m • v_i ∈ closure Ω :=
              subset_closure (hshift_in_Ω m x (frontier_subset_closure hx) hts)
            rw [Real.norm_eq_abs]
            calc |⟪G m x, domainOutwardUnitNormal Ω x⟫_ℝ|
                ≤ ‖G m x‖ * ‖domainOutwardUnitNormal Ω x‖ := abs_real_inner_le_norm _ _
              _ = |ψ i x| * ‖F (x + δ m • v_i)‖ := by
                  rw [hΩ.norm_domainOutwardUnitNormal hx, mul_one, norm_smul, Real.norm_eq_abs]
              _ ≤ 1 * M_F := mul_le_mul (by rwa [abs_of_nonneg h0]) (hMF_bound _ hx_sh)
                  (norm_nonneg _) zero_le_one
              _ = M_F := one_mul M_F
          · have hψ0 : ψ i x = 0 := image_eq_zero_of_notMem_tsupport hts
            dsimp only [G]
            rw [hψ0, zero_smul, inner_zero_left, norm_zero]
            exact le_max_right B_F 0
      · rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
        exact Eventually.of_forall fun x hx ↦ by
          by_cases hts : x ∈ tsupport (ψ i)
          · have hmem_m : ∀ m, x + δ m • v_i ∈ closure Ω := fun m ↦
              subset_closure (hshift_in_Ω m x (frontier_subset_closure hx) hts)
            have ht_pt : Tendsto (fun m ↦ x + δ m • v_i) atTop (𝓝[closure Ω] x) :=
              tendsto_nhdsWithin_iff.mpr
                ⟨by simpa using tendsto_const_nhds.add (hδ_tend.smul_const v_i),
                  Eventually.of_forall hmem_m⟩
            have ht_F : Tendsto (fun m ↦ F (x + δ m • v_i)) atTop (𝓝 (F x)) :=
              (hF_cont x (frontier_subset_closure hx)).tendsto.comp ht_pt
            simpa [G, real_inner_smul_left] using
              (ht_F.inner tendsto_const_nhds).const_mul (ψ i x)
          · have hψ0 : ψ i x = 0 := image_eq_zero_of_notMem_tsupport hts
            simp [G, hψ0]
    -- Pass to `m → ∞` on `∫_Ω ⟨∇(ψ i), F (· + δ m • v_i)⟩`.
    obtain ⟨B_g, hB_g⟩ := (hψi_cpt.fderiv ℝ).exists_bound_of_continuous
      (hψi_cd.continuous_fderiv (by simp))
    let M_g : ℝ := max B_g 0
    have haesm_1 : ∀ m, AEStronglyMeasurable
        (fun x ↦ ⟪∇ (ψ i) x, F (x + δ m • v_i)⟫_ℝ) (volume.restrict Ω) := fun m ↦ by
      refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) hopen.measurableSet
      by_cases hts : x ∈ tsupport (ψ i)
      · have hx_sh : x + δ m • v_i ∈ Ω := hshift_in_Ω m x (subset_closure hx) hts
        have hcF : ContinuousAt (fun z ↦ F (z + δ m • v_i)) x :=
          ((hF_c1.contDiffAt (hopen.mem_nhds hx_sh)).comp x
            (contDiff_id.add contDiff_const).contDiffAt).continuousAt
        exact ((((hψi_cd.of_le (by simp)).continuous_gradient one_ne_zero).continuousAt.inner
          hcF)).continuousWithinAt
      · have hev : (fun z ↦ ⟪∇ (ψ i) z, F (z + δ m • v_i)⟫_ℝ) =ᶠ[𝓝 x] 0 := by
          have hev_ψ := notMem_tsupport_iff_eventuallyEq.mp hts
          filter_upwards [eventually_eventuallyEq_nhds.mpr hev_ψ] with z hz
          rw [Filter.EventuallyEq.gradient_eq hz]; simp
        exact ((continuousAt_const (y := (0 : ℝ))).congr hev.symm).continuousWithinAt
    have hbound_1 : ∀ m, ∀ᵐ x ∂(volume.restrict Ω),
        ‖⟪∇ (ψ i) x, F (x + δ m • v_i)⟫_ℝ‖ ≤ M_g * M_F := fun m ↦ by
      rw [ae_restrict_iff' hopen.measurableSet]
      exact Eventually.of_forall fun x hx ↦ by
        by_cases hts : x ∈ tsupport (ψ i)
        · have hx_sh : x + δ m • v_i ∈ closure Ω :=
            subset_closure (hshift_in_Ω m x (subset_closure hx) hts)
          have hng : ‖∇ (ψ i) x‖ ≤ M_g := by
            rw [← (toDual ℝ _).norm_map, toDual_gradient]
            exact (hB_g x).trans (le_max_left _ _)
          rw [Real.norm_eq_abs]
          calc |⟪∇ (ψ i) x, F (x + δ m • v_i)⟫_ℝ|
              ≤ ‖∇ (ψ i) x‖ * ‖F (x + δ m • v_i)‖ := abs_real_inner_le_norm _ _
            _ ≤ M_g * M_F := mul_le_mul hng (hMF_bound _ hx_sh) (norm_nonneg _)
                (le_max_right _ _)
        · have hgrad0 : ∇ (ψ i) x = 0 := by
            rw [Filter.EventuallyEq.gradient_eq (notMem_tsupport_iff_eventuallyEq.mp hts)]; simp
          rw [hgrad0, inner_zero_left, norm_zero]
          exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
    have htend_lhs1 : Tendsto (fun m ↦ ∫ x in Ω, ⟪∇ (ψ i) x, F (x + δ m • v_i)⟫_ℝ) atTop
        (𝓝 (∫ x in Ω, ⟪∇ (ψ i) x, F x⟫_ℝ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_g * M_F) haesm_1
        (integrable_const _) hbound_1 ?_
      rw [ae_restrict_iff' hopen.measurableSet]
      exact Eventually.of_forall fun x hx ↦ by
        have ht_x : Tendsto (fun m ↦ x + δ m • v_i) atTop (𝓝 x) := by
          simpa using tendsto_const_nhds.add (hδ_tend.smul_const v_i)
        have ht_F : Tendsto (fun m ↦ F (x + δ m • v_i)) atTop (𝓝 (F x)) :=
          (hF_c1.continuousOn.continuousAt (hopen.mem_nhds hx)).tendsto.comp ht_x
        exact tendsto_const_nhds.inner ht_F
    -- Pass to `m → ∞` on `∫_Ω ψ i x * pointwiseDiv F (x + δ m • v_i)` via `z = x + δ m • v_i`.
    let S_sh : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦ {z | z - δ m • v_i ∈ Ω}
    have hmem_Ω_of_ne : ∀ m z, z ∈ S_sh m → ψ i (z - δ m • v_i) ≠ 0 → z ∈ Ω :=
      fun m z hz hne ↦ by
        simpa using hshift_in_Ω m (z - δ m • v_i) (subset_closure hz)
          (subset_tsupport (ψ i) (Function.mem_support.mpr hne))
    let h_tr : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m ↦
      (S_sh m).indicator (fun z ↦ ψ i (z - δ m • v_i) * pointwiseDiv F z)
    have haesm_htr : ∀ m, AEStronglyMeasurable (h_tr m) volume := fun m ↦ by
      have hm_set : MeasurableSet (S_sh m) :=
        (hopen.preimage (continuous_id.sub continuous_const)).measurableSet
      have h_eq : h_tr m = (S_sh m).indicator
          (fun z ↦ ψ i (z - δ m • v_i) * Ω.indicator (pointwiseDiv F) z) := by
        ext z; dsimp only [h_tr]
        by_cases hz : z ∈ S_sh m
        · rw [indicator_of_mem hz, indicator_of_mem hz]
          by_cases hψ0 : ψ i (z - δ m • v_i) = 0
          · simp [hψ0]
          · rw [indicator_of_mem (hmem_Ω_of_ne m z hz hψ0)]
        · rw [indicator_of_notMem hz, indicator_of_notMem hz]
      rw [h_eq]
      exact AEStronglyMeasurable.indicator
        (((hψi_cd.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).smul
          ((aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr
            hdiv_int.aestronglyMeasurable)) hm_set
    have hbound_htr : ∀ m, ∀ᵐ z ∂volume,
        ‖h_tr m z‖ ≤ Ω.indicator (fun z ↦ ‖pointwiseDiv F z‖) z := fun m ↦
      Eventually.of_forall fun z ↦ by
        dsimp only [h_tr]
        by_cases hz : z ∈ S_sh m
        · rw [indicator_of_mem hz]
          by_cases hψ0 : ψ i (z - δ m • v_i) = 0
          · rw [hψ0, zero_mul, norm_zero]; exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) z
          · rcases hψi_rng ⟨z - δ m • v_i, rfl⟩ with ⟨h0, h1⟩
            rw [indicator_of_mem (hmem_Ω_of_ne m z hz hψ0), Real.norm_eq_abs, abs_mul,
              abs_of_nonneg h0, ← Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg (pointwiseDiv F z)) h1
        · rw [indicator_of_notMem hz, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) z
    have h_shift_eq : ∀ m,
        (∫ x in Ω, ψ i x * pointwiseDiv F (x + δ m • v_i)) = ∫ z, h_tr m z := fun m ↦ by
      rw [← integral_indicator hopen.measurableSet,
        ← integral_sub_right_eq_self (Ω.indicator fun x ↦ ψ i x * pointwiseDiv F (x + δ m • v_i))
          (δ m • v_i)]
      congr 1; ext z; dsimp only [h_tr]
      by_cases hz : z ∈ S_sh m
      · have hz' : z - δ m • v_i ∈ Ω := hz
        rw [indicator_of_mem hz', indicator_of_mem hz, sub_add_cancel]
      · have hz' : z - δ m • v_i ∉ Ω := hz
        rw [indicator_of_notMem hz', indicator_of_notMem hz]
    have htend_lhs2 : Tendsto (fun m ↦ ∫ x in Ω, ψ i x * pointwiseDiv F (x + δ m • v_i)) atTop
        (𝓝 (∫ z in Ω, ψ i z * pointwiseDiv F z)) := by
      simp_rw [h_shift_eq]
      rw [← integral_indicator hopen.measurableSet]
      refine tendsto_integral_of_dominated_convergence
        (Ω.indicator fun z ↦ ‖pointwiseDiv F z‖) haesm_htr
        ((integrable_indicator_iff hopen.measurableSet).mpr hdiv_int.norm) hbound_htr ?_
      exact Eventually.of_forall fun z ↦ by
        have ht_sub : Tendsto (fun m ↦ z - δ m • v_i) atTop (𝓝 z) := by
          simpa using tendsto_const_nhds.sub (hδ_tend.smul_const v_i)
        by_cases hzΩ : z ∈ Ω
        · rw [indicator_of_mem hzΩ]
          refine ((hψi_cd.continuous.continuousAt.tendsto.comp ht_sub).mul
            tendsto_const_nhds).congr' ?_
          filter_upwards [ht_sub.eventually (hopen.mem_nhds hzΩ)] with m hm
          dsimp only [h_tr, Function.comp_apply]
          rw [indicator_of_mem (show z ∈ S_sh m from hm)]
        · rw [indicator_of_notMem hzΩ]
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
          dsimp only [h_tr]
          by_cases hm : z ∈ S_sh m
          · rw [indicator_of_mem hm]
            by_cases hψ0 : ψ i (z - δ m • v_i) = 0
            · simp [hψ0]
            · exact (hzΩ (hmem_Ω_of_ne m z hm hψ0)).elim
          · rw [indicator_of_notMem hm]
    have hint_1_m : ∀ m, IntegrableOn (fun x ↦ ⟪∇ (ψ i) x, F (x + δ m • v_i)⟫_ℝ) Ω :=
      fun m ↦ Integrable.mono' (integrable_const (M_g * M_F)) (haesm_1 m) (hbound_1 m)
    have hint_2_m : ∀ m, IntegrableOn (fun x ↦ ψ i x * pointwiseDiv F (x + δ m • v_i)) Ω :=
      fun m ↦ by
        rw [← integrable_indicator_iff hopen.measurableSet]
        have hint_htr : Integrable (h_tr m) volume :=
          Integrable.mono' ((integrable_indicator_iff hopen.measurableSet).mpr hdiv_int.norm)
            (haesm_htr m) (hbound_htr m)
        refine (hint_htr.comp_add_right (δ m • v_i)).congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only [h_tr]
        by_cases hx : x ∈ Ω
        · have hx' : x + δ m • v_i ∈ S_sh m := by dsimp [S_sh]; rwa [add_sub_cancel_right]
          rw [indicator_of_mem hx', indicator_of_mem hx, add_sub_cancel_right]
        · have hx' : x + δ m • v_i ∉ S_sh m := by dsimp [S_sh]; rwa [add_sub_cancel_right]
          rw [indicator_of_notMem hx', indicator_of_notMem hx]
    have htend_lhs : Tendsto (fun m ↦ ∫ x in Ω, pointwiseDiv (G m) x) atTop
        (𝓝 (∫ x in Ω, (⟪∇ (ψ i) x, F x⟫_ℝ + ψ i x * pointwiseDiv F x))) := by
      have hcongr_m : ∀ m, (∫ x in Ω, pointwiseDiv (G m) x) =
          (∫ x in Ω, ⟪∇ (ψ i) x, F (x + δ m • v_i)⟫_ℝ) +
            ∫ x in Ω, ψ i x * pointwiseDiv F (x + δ m • v_i) := fun m ↦ by
        rw [setIntegral_congr_fun hopen.measurableSet (hdiv_Gm_on m),
          integral_add (hint_1_m m) (hint_2_m m)]
      simp_rw [hcongr_m]
      rw [integral_add (hgrad_F_int (ψ i) hψi_cd hψi_cpt) (hsmul_div_int (ψ i) hψi_cd hψi_rng)]
      exact htend_lhs1.add htend_lhs2
    exact tendsto_nhds_unique htend_lhs (htend_rhs.congr fun m ↦ (hGG_m m).symm)
  -- 3. Sum over `ψ₀` and `ψ i` using `ψ₀ + ∑ i, ψ i = 1` on a neighborhood of `closure Ω`.
  have hsum_vol : ∫ x in Ω, pointwiseDiv F x =
      (∫ x in Ω, (⟪∇ ψ₀ x, F x⟫_ℝ + ψ₀ x * pointwiseDiv F x)) +
        ∑ i : Fin n, ∫ x in Ω, (⟪∇ (ψ i) x, F x⟫_ℝ + ψ i x * pointwiseDiv F x) := by
    have hint_0 : IntegrableOn (fun x ↦ ⟪∇ ψ₀ x, F x⟫_ℝ + ψ₀ x * pointwiseDiv F x) Ω :=
      (hgrad_F_int ψ₀ hψ₀_cd hψ₀_cpt).add (hsmul_div_int ψ₀ hψ₀_cd hψ₀_rng)
    have hint_i : ∀ i, IntegrableOn (fun x ↦ ⟪∇ (ψ i) x, F x⟫_ℝ + ψ i x * pointwiseDiv F x) Ω :=
      fun i ↦ (hgrad_F_int (ψ i) (hψ i).1 (hψ i).2.2.1).add
        (hsmul_div_int (ψ i) (hψ i).1 (hψ i).2.1)
    rw [← integral_finsetSum _ fun i _ ↦ hint_i i,
      ← integral_add hint_0 (integrable_finsetSum _ fun i _ ↦ hint_i i)]
    refine setIntegral_congr_fun hopen.measurableSet fun x hx ↦ ?_
    have hev_one : (fun z ↦ ψ₀ z + ∑ i : Fin n, ψ i z) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      (eventually_nhdsSet_iff_forall.mp hsum_nhds) x (subset_closure hx)
    have hsum_x : ψ₀ x + ∑ i : Fin n, ψ i x = 1 := hev_one.self_of_nhds
    have hgrad_sum : ∇ ψ₀ x + ∑ i : Fin n, ∇ (ψ i) x = 0 := by
      have hg_hd : HasGradientAt (fun z ↦ ψ₀ z + ∑ i : Fin n, ψ i z)
          (∇ ψ₀ x + ∑ i : Fin n, ∇ (ψ i) x) x := by
        rw [hasGradientAt_iff_hasFDerivAt, map_add, map_sum]
        simp_rw [toDual_gradient]
        exact ((hψ₀_cd.of_le (by simp)).differentiable one_ne_zero x).hasFDerivAt.add
          (HasFDerivAt.fun_sum fun i _ ↦
            (((hψ i).1.of_le (by simp)).differentiable one_ne_zero x).hasFDerivAt)
      have hg_const : ∇ (fun z ↦ ψ₀ z + ∑ i : Fin n, ψ i z) x = 0 := by
        rw [Filter.EventuallyEq.gradient_eq hev_one]; simp
      exact hg_hd.gradient.symm.trans hg_const
    calc pointwiseDiv F x
        = ⟪(0 : EuclideanSpace ℝ (Fin d)), F x⟫_ℝ +
            (ψ₀ x + ∑ i : Fin n, ψ i x) * pointwiseDiv F x := by rw [hsum_x]; simp
      _ = ⟪∇ ψ₀ x + ∑ i : Fin n, ∇ (ψ i) x, F x⟫_ℝ +
            (ψ₀ x * pointwiseDiv F x + ∑ i : Fin n, ψ i x * pointwiseDiv F x) := by
          rw [hgrad_sum, add_mul, Finset.sum_mul]
      _ = (⟪∇ ψ₀ x, F x⟫_ℝ + ψ₀ x * pointwiseDiv F x) +
            ∑ i : Fin n, (⟪∇ (ψ i) x, F x⟫_ℝ + ψ i x * pointwiseDiv F x) := by
          rw [inner_add_left, sum_inner, add_add_add_comm, Finset.sum_add_distrib]
  have hbdy_i_int : ∀ i, Integrable
      (fun x ↦ ψ i x * ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ) (euclideanSurfaceMeasure Ω) := fun i ↦
    integrable_continuousOn_surfaceMeasure hΩ
      ((hψ i).1.continuous.continuousOn.mul
        ((hF_cont.mono frontier_subset_closure).inner hΩ.continuousOn_domainOutwardUnitNormal))
  have hsum_bdy : ∫ x, ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) =
      ∑ i : Fin n,
        ∫ x, ψ i x * ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) := by
    rw [← integral_finsetSum _ fun i _ ↦ hbdy_i_int i]
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, euclideanSurfaceMeasure_def,
      ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Eventually.of_forall fun x hx ↦ by
      have hx_not_Ω : x ∉ Ω := by rw [hopen.frontier_eq] at hx; exact hx.2
      have hψ0 : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport (hx_not_Ω ∘ fun h ↦ hψ₀_supp h)
      have hsum_x : ψ₀ x + ∑ i : Fin n, ψ i x = 1 :=
        ((eventually_nhdsSet_iff_forall.mp hsum_nhds) x (frontier_subset_closure hx)).self_of_nhds
      rw [hψ0, zero_add] at hsum_x
      rw [← Finset.sum_mul, hsum_x, one_mul]
  rw [hsum_vol, hint_zero, zero_add, hsum_bdy]
  exact Finset.sum_congr rfl fun i _ ↦ hchart_lim i

/-- For any bounded $C^{k,\gamma}$ domain $\Omega \subset \mathbb{R}^d$, open neighborhood
$U \supseteq \overline{\Omega}$, and $F \in C^1(U, \mathbb{R}^d)$, $\mathrm{div}\,F$ is
Lebesgue integrable on $\Omega$. -/
theorem IsBoundedCkHolderDomain.integrableOn_pointwiseDiv_of_open
    (hΩ : IsBoundedCkHolderDomain k γ Ω)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hU_sub : closure Ω ⊆ U)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiffOn ℝ 1 F U) :
    IntegrableOn (pointwiseDiv F) Ω :=
  (((continuousOn_pointwiseDiv hU hF).mono hU_sub).integrableOn_compact
    hΩ.isBounded.isCompact_closure).mono_set subset_closure

/-- For any bounded $C^{k,\gamma}$ domain $\Omega \subset \mathbb{R}^d$ and continuous vector field
$F \in C^0(\overline{\Omega}, \mathbb{R}^d)$, $x \mapsto \langle F(x), \nu_\Omega(x)\rangle$ is
integrable with respect to $(d-1)$-dimensional surface measure on $\partial\Omega$. -/
theorem IsBoundedCkHolderDomain.integrable_inner_domainOutwardUnitNormal
    (hΩ : IsBoundedCkHolderDomain k γ Ω)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF_cont : ContinuousOn F (closure Ω)) :
    Integrable (fun x ↦ ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ) (euclideanSurfaceMeasure Ω) :=
  integrable_continuousOn_surfaceMeasure hΩ
    ((hF_cont.mono frontier_subset_closure).inner hΩ.continuousOn_domainOutwardUnitNormal)

/-- **Coordinate integration by parts on bounded $C^1$ domains.** For any bounded $C^{k,\gamma}$
domain $\Omega \subset \mathbb{R}^d$ and any $u \in C^0(\overline{\Omega}) \cap C^1(\Omega)$ with
$j$-th partial derivative integrable on $\Omega$,
$$\int_\Omega \partial_j u(x)\,dx = \int_{\partial\Omega} u(x) \nu_\Omega(x)_j\,d\sigma(x).$$ -/
theorem IsBoundedCkHolderDomain.integral_fderiv_coord_eq_boundary_integral
    (hΩ : IsBoundedCkHolderDomain k γ Ω) (j : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω))
    (hu_c1 : ContDiffOn ℝ 1 u Ω)
    (hdu_int : IntegrableOn (fun x ↦ fderiv ℝ u x (EuclideanSpace.single j 1)) Ω) :
    ∫ x in Ω, fderiv ℝ u x (EuclideanSpace.single j 1) =
      ∫ x, u x * (domainOutwardUnitNormal Ω x).ofLp j ∂(euclideanSurfaceMeasure Ω) := by
  let e_j : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ u x • e_j
  have hdiv_on : EqOn (pointwiseDiv F) (fun x ↦ fderiv ℝ u x e_j) Ω := fun x hx ↦ by
    have hud : DifferentiableAt ℝ u x :=
      (hu_c1.contDiffAt (hΩ.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    rw [pointwiseDiv_smul hud (differentiableAt_const e_j), pointwiseDiv_const, mul_zero,
      add_zero, inner_gradient_left]
  have hdiv_int : IntegrableOn (pointwiseDiv F) Ω :=
    hdu_int.congr_fun hdiv_on.symm hΩ.isOpen.measurableSet
  have hgg := hΩ.integral_pointwiseDiv_eq_boundary_integral (F := F)
    (hu_cont.smul continuousOn_const) (hu_c1.smul contDiffOn_const) hdiv_int
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hdiv_on] at hgg
  rw [hgg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [F, e_j, real_inner_smul_left, EuclideanSpace.inner_single_left]

/-- **Coordinate integration by parts on bounded $C^1$ domains ($C^1$ neighborhood version).** -/
theorem IsBoundedCkHolderDomain.integral_fderiv_coord_eq_boundary_integral_of_open
    (hΩ : IsBoundedCkHolderDomain k γ Ω) (j : Fin d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hU_sub : closure Ω ⊆ U)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 1 u U) :
    ∫ x in Ω, fderiv ℝ u x (EuclideanSpace.single j 1) =
      ∫ x, u x * (domainOutwardUnitNormal Ω x).ofLp j ∂(euclideanSurfaceMeasure Ω) := by
  refine hΩ.integral_fderiv_coord_eq_boundary_integral j (hu.continuousOn.mono hU_sub)
    (hu.mono (subset_closure.trans hU_sub)) ?_
  have hc : ContinuousOn (fun x ↦ fderiv ℝ u x (EuclideanSpace.single j 1)) U :=
    (hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  exact ((hc.mono hU_sub).integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
    subset_closure

/-- **Scalar-vector integration by parts on bounded $C^1$ domains:**
$\int_\Omega \langle \nabla\varphi(x), F(x)\rangle\,dx =
\int_{\partial\Omega} \varphi(x) \langle F(x), \nu_\Omega(x)\rangle\,d\sigma(x) -
\int_\Omega \varphi(x)\,\mathrm{div}\,F(x)\,dx$. -/
theorem IsBoundedCkHolderDomain.integral_inner_gradient_eq_boundary_sub_div
    (hΩ : IsBoundedCkHolderDomain k γ Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_c1 : ContDiffOn ℝ 1 φ Ω)
    (hF_cont : ContinuousOn F (closure Ω)) (hF_c1 : ContDiffOn ℝ 1 F Ω)
    (hgrad_int : IntegrableOn (fun x ↦ ⟪∇ φ x, F x⟫_ℝ) Ω)
    (hdiv_int : IntegrableOn (fun x ↦ φ x * pointwiseDiv F x) Ω) :
    ∫ x in Ω, ⟪∇ φ x, F x⟫_ℝ =
      (∫ x, φ x * ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω)) -
        ∫ x in Ω, φ x * pointwiseDiv F x := by
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ φ x • F x
  have hdiv_G : EqOn (pointwiseDiv G) (fun x ↦ ⟪∇ φ x, F x⟫_ℝ + φ x * pointwiseDiv F x) Ω :=
    fun x hx ↦ pointwiseDiv_smul
      ((hφ_c1.contDiffAt (hΩ.isOpen.mem_nhds hx)).differentiableAt one_ne_zero)
      ((hF_c1.contDiffAt (hΩ.isOpen.mem_nhds hx)).differentiableAt one_ne_zero)
  have hG_div_int : IntegrableOn (pointwiseDiv G) Ω :=
    (hgrad_int.add hdiv_int).congr_fun hdiv_G.symm hΩ.isOpen.measurableSet
  have hgg := hΩ.integral_pointwiseDiv_eq_boundary_integral (F := G)
    (hφ_cont.smul hF_cont) (hφ_c1.smul hF_c1) hG_div_int
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hdiv_G, integral_add hgrad_int hdiv_int] at hgg
  have hbdy : (∫ x, ⟪G x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω)) =
      ∫ x, φ x * ⟪F x, domainOutwardUnitNormal Ω x⟫_ℝ ∂(euclideanSurfaceMeasure Ω) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by simp [G, real_inner_smul_left])
  linarith

end GlobalGaussGreen

end TauCeti.PDE
end
