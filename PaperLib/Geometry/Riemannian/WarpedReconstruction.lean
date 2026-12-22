/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic

import TauCeti.Geometry.Manifold.Diffeomorph.ChartLinear
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive.OpenCover
import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
import TauCeti.Geometry.Manifold.RegularValue.Level.CylindricalGraph
import TauCeti.Geometry.Manifold.RegularValue.Level.Graph
import TauCeti.Geometry.Manifold.RegularValue.Level.Open
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.IntegralCurve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Dual

/-!
# Local Warped-Product Reconstruction from a Unit Umbilic Foliation

Pure standard Lean axioms formalization of the local warped-product reconstruction theorem for
smooth Riemannian manifolds carrying a unit-length totally umbilic foliation whose mean curvature is
constant along orthogonal leaves, together with a non-flat curved witness on the punctured Euclidean
plane `ℝ² \ {0}`.

## Main declarations

* `Manifold.isWarpedProduct_warpedProdTangentSpace`: installing
  `g₁.warpedProdTangentSpace f hf hf₀ g₂` on `M × N` makes it an `IsWarpedProduct I J N f`.
* `Manifold.exists_local_warpedProduct_of_unit_umbilic_foliation`: given a smooth unit
  vector field `E₁` on an open set `W₀ ⊆ M` satisfying `∇_u E₁ = κ (u - ⟪u, E₁⟫ E₁)` and
  `dκ(u) = 0` for `u ⊥ E₁`, constructs an open interval `J = (a, b)` containing `0`, a connected
  smooth `n`-dimensional Hausdorff Riemannian manifold `(N, gN)`, a smooth positive warping function
  `μ : J → ℝ` with `μ(0) = 1`, an open neighborhood `W ⊆ W₀` of `p₀`, and a smooth Riemannian
  isometry `Φ : J ×_μ N ≃ W` sending `∂_t` to `E₁` and satisfying `μ'(t) / μ(t) = κ(Φ(t, y))`.
* `Manifold.puncturedEuclideanPlane`, `Manifold.radialUnitField`,
  `Manifold.radialMeanCurvature`,
  `Manifold.exists_local_warpedProduct_puncturedPlane`: concrete non-flat witness on
  `ℝ² \ {0}` (`E₁(x) = ‖x‖⁻¹ • x`, `κ(x) = ‖x‖⁻¹`).

## References

* Muhittin Evren Aydin, Adela Mihai, Cihan Özgür, *Rectifying submanifolds of Riemannian
  manifolds with anti-torqued axis*, arXiv:2404.16788 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Manifold

universe u

/-! ### 1. Warped-product predicate for `ContMDiffRiemannianMetric.warpedProdTangentSpace` -/

section WarpedProdBridge

/-- Installing `g₁.warpedProdTangentSpace f hf hf₀ g₂` on `M × N` alongside `g₁` on `M` and
`g₂` on `N` yields `IsWarpedProduct I J N f`. -/
theorem isWarpedProduct_warpedProdTangentSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    {n : ℕ∞ω}
    (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) n f) (hf₀ : ∀ x, f x ≠ 0) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p) :=
      ⟨(g₁.warpedProdTangentSpace f hf hf₀ g₂).toRiemannianMetric⟩
    IsWarpedProduct I J N f := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₂.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p) :=
    ⟨(g₁.warpedProdTangentSpace f hf hf₀ g₂).toRiemannianMetric⟩
  exact ⟨fun p v w ↦
    ContMDiffRiemannianMetric.warpedProdTangentSpace_inner g₁ f hf hf₀ g₂ p v w⟩

end WarpedProdBridge

/-! ### 2. Local potential and regular zero-level slice -/

section LocalPotentialAndSlice

private structure ZeroLevelSlice {M : Type u} (b : M → ℝ) : Type u where
  toSubtype : {x : M // b x = 0}

private instance instTopologicalSpaceZeroLevelSlice {M : Type u} [TopologicalSpace M]
    {b : M → ℝ} : TopologicalSpace (ZeroLevelSlice b) :=
  TopologicalSpace.induced ZeroLevelSlice.toSubtype inferInstance

private def zeroLevelSliceHomeomorph {M : Type u} [TopologicalSpace M] (b : M → ℝ) :
    ZeroLevelSlice b ≃ₜ {x : M // b x = 0} where
  toFun := ZeroLevelSlice.toSubtype
  invFun := ZeroLevelSlice.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private theorem exists_connected_open_chartBall
    {n : ℕ} {F₀ : Type u} [TopologicalSpace F₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) F₀]
    (y₀ : F₀) {U_F : Set F₀} (hU_open : IsOpen U_F) (hy₀ : y₀ ∈ U_F) :
    ∃ V_F : Opens F₀, y₀ ∈ V_F ∧ V_F.carrier ⊆ U_F ∧ ConnectedSpace V_F := by
  let c := chartAt (EuclideanSpace ℝ (Fin n)) y₀
  have hmem_src : y₀ ∈ c.source := mem_chart_source _ y₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (c.continuousOn_symm.isOpen_inter_preimage c.open_target hU_open) (c y₀)
    ⟨c.map_source hmem_src, by simpa only [mem_preimage, c.left_inv hmem_src] using hy₀⟩
  let V_F : Opens F₀ :=
    ⟨c.source ∩ c ⁻¹' Metric.ball (c y₀) r,
      c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball⟩
  have hsub : V_F.carrier ⊆ U_F := fun y hy ↦ by
    simpa only [mem_inter_iff, mem_preimage, c.left_inv hy.1] using (hball hy.2).2
  let e_ball : V_F ≃ₜ Metric.ball (c y₀) r :=
    { toFun := fun y ↦ ⟨c y.val, y.property.2⟩
      invFun := fun z ↦ ⟨c.symm z.val, c.map_target (hball z.property).1, by
        change c (c.symm z.val) ∈ Metric.ball (c y₀) r
        rw [c.right_inv (hball z.property).1]; exact z.property⟩
      left_inv := fun y ↦ Subtype.ext (c.left_inv y.property.1)
      right_inv := fun z ↦ Subtype.ext (c.right_inv (hball z.property).1)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuousOn_iff_continuous_domRestrict.mp (c.continuousOn.mono fun _ hy ↦ hy.1)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuousOn_iff_continuous_domRestrict.mp
          (c.continuousOn_symm.mono fun _ hz ↦ (hball hz).1) }
  exact ⟨V_F, ⟨hmem_src, mem_ball_self hr⟩, hsub, e_ball.symm.connectedSpace_iff.mp
    (Subtype.connectedSpace ((convex_ball (c y₀) r).isConnected ⟨c y₀, mem_ball_self hr⟩))⟩

private theorem contMDiff_innerSL_section
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {E₁ : Π x : M, TangentSpace I x} (hE₁_sm : CMDiff ∞ (T% E₁)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (innerSL ℝ (E₁ y))) := by
  have hRiem : IsContMDiffRiemannianBundle I ∞ E (fun z : M ↦ TangentSpace I z) := inferInstance
  obtain ⟨g, hg, heq⟩ := hRiem.exists_contMDiff
  have hd := hg.clm_bundle_apply (F₂ := E →L[ℝ] ℝ)
    (E₂ := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) hE₁_sm
  have hdual (z : M) (v : TangentSpace I z) : g z v = innerSL ℝ v :=
    ContinuousLinearMap.ext fun w ↦ (heq z v w).symm
  simpa only [hdual] using hd

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
private theorem mextDeriv_innerSL_eq_zero_of_umbilic
    {E₁ : Π x : M, TangentSpace I x} (hE₁_sm : CMDiff ∞ (T% E₁)) {κ : M → ℝ} {W₀ : Set M}
    (hE₁_cov : ∀ x ∈ W₀, ∀ u : TangentSpace I x,
      leviCivitaConnection I M E₁ x u = κ x • (u - inner ℝ u (E₁ x) • E₁ x))
    {x : M} (hx : x ∈ W₀) :
    mextDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1)
      (innerSL ℝ (E₁ y))) x = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have ht : (leviCivitaConnection I M).torsion x = 0 := by
    rw [torsion_leviCivitaConnection_eq_zero I]; rfl
  rw [(leviCivitaConnection I M).mextDeriv_ofSubsingleton_eq_zero_iff ht
    ((contMDiff_innerSL_section hE₁_sm x).mdifferentiableAt (by simp))]
  intro u v; have hE₁d := (hE₁_sm x).mdifferentiableAt (by simp)
  rw [(isMetricCompatible_leviCivitaConnection I).hom_trivial_innerSL hE₁d u,
    (isMetricCompatible_leviCivitaConnection I).hom_trivial_innerSL hE₁d v]
  simp only [innerSL_apply_apply]
  rw [hE₁_cov x hx u, hE₁_cov x hx v, real_inner_smul_left, real_inner_smul_left,
    inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm v u, real_inner_comm u (E₁ x), real_inner_comm v (E₁ x)]; ring

private theorem exists_local_potential_of_unit_umbilic
    {p₀ : M} {W₀ : Set M} (hW₀ : IsOpen W₀) (hp₀ : p₀ ∈ W₀)
    {E₁ : Π x : M, TangentSpace I x} (hE₁_sm : CMDiff ∞ (T% E₁))
    {κ : M → ℝ}
    (hE₁_cov : ∀ x ∈ W₀, ∀ u : TangentSpace I x,
      leviCivitaConnection I M E₁ x u = κ x • (u - inner ℝ u (E₁ x) • E₁ x)) :
    ∃ (U₀ : Opens M) (s : M → ℝ), p₀ ∈ U₀ ∧ U₀.carrier ⊆ W₀ ∧ ContMDiff I 𝓘(ℝ) ∞ s ∧ s p₀ = 0 ∧
      ∀ y ∈ U₀, ∀ v : TangentSpace I y, mvfderiv I s y v = inner ℝ (E₁ y) v := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let η : RoughForm I M ℝ 1 := fun y ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (innerSL ℝ (E₁ y))
  have hη_sm : IsSmoothForm I (⊤ : ℕ∞) η :=
    isSmoothForm_ofSubsingleton_iff.mpr ((contMDiff_innerSL_section hE₁_sm).of_le (by simp))
  have hclosed : ∀ᶠ y in 𝓝 p₀, mextDeriv η y = 0 :=
    Filter.eventually_of_mem (hW₀.mem_nhds hp₀) fun y hy ↦
      mextDeriv_innerSL_eq_zero_of_umbilic hE₁_sm hE₁_cov hy
  obtain ⟨U_prim, hU_prim, ψ, hψ_sm, hdψ⟩ :=
    exists_mextDeriv_eq_nhds (r := (⊤ : ℕ∞)) le_top hη_sm hclosed
  rw [RoughForm.eq_ofFunction ψ] at hψ_sm hdψ
  let s₀ : M → ℝ := fun y ↦ ψ y 0
  have hs₀_sm : ContMDiff I 𝓘(ℝ) ∞ s₀ := isSmoothForm_ofFunction_iff.mp hψ_sm
  let s : M → ℝ := fun y ↦ s₀ y - s₀ p₀
  have hs_sm : ContMDiff I 𝓘(ℝ) ∞ s := hs₀_sm.sub contMDiff_const
  let U₀ : Opens M := ⟨W₀ ∩ interior U_prim, hW₀.inter isOpen_interior⟩
  refine ⟨U₀, s, ⟨hp₀, mem_interior_iff_mem_nhds.mpr hU_prim⟩, inter_subset_left, hs_sm,
    sub_self _, fun y hy v ↦ ?_⟩
  have h0 := congrArg (fun f : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ ↦ f ![v])
    (hdψ y (interior_subset hy.2))
  rw [mextDeriv_ofFunction_apply] at h0; change mvfderiv I s₀ y v = _ at h0
  have hmv_eq : mvfderiv I s y = mvfderiv I s₀ y := by
    rw [show s = s₀ + fun _ ↦ -s₀ p₀ from funext fun z ↦ sub_eq_add_neg _ _,
      mvfderiv_add ((hs₀_sm y).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const, add_zero]
  simpa only [hmv_eq, η, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero, innerSL_apply_apply] using h0

private theorem exists_zeroLevelSlice_structure [I.Boundaryless]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {b : M → ℝ} (hb_sm : ContMDiff I 𝓘(ℝ) ∞ b) (hreg : IsRegularValue I 𝓘(ℝ) b 0) :
    ∃ (F₀ : Type u) (_ : TopologicalSpace F₀) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) F₀)
      (_ : T2Space F₀) (_ : IsManifold (𝓡 n) ∞ F₀)
      (_ : RiemannianBundle (fun y : F₀ ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : F₀ ↦ TangentSpace (𝓡 n) y))
      (ι : F₀ → M) (e0 : {x : M // b x = 0} ≃ F₀),
      (∀ y : F₀, ι y = (e0.symm y).val) ∧
      ContMDiff (𝓡 n) I ∞ ι ∧
      (∀ (y : F₀) (w₁ w₂ : TangentSpace (𝓡 n) y),
        inner ℝ w₁ w₂ = inner ℝ (mfderiv (𝓡 n) I ι y w₁) (mfderiv (𝓡 n) I ι y w₂)) ∧
      (∀ {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
          (f : X → F₀), ContMDiff I I ∞ (ι ∘ f) → ContMDiff I (𝓡 n) ∞ f) := by
  have hn : Module.finrank ℝ E - Module.finrank ℝ ℝ = n := by rw [hdim, Module.finrank_self]; omega
  let N₀ := {x : M // b x = 0}
  let cs₀ : ChartedSpace (Fin n → ℝ) N₀ :=
    regularLevelChartedSpace (fun x _ ↦ (hb_sm x).of_le (by simp)) hreg hn
  have him₀ : @IsManifold ℝ _ (Fin n → ℝ) _ _ (Fin n → ℝ) _ 𝓘(ℝ, Fin n → ℝ) ∞ N₀ _ cs₀ :=
    isManifold_regularLevel (by simp) (fun x _ ↦ hb_sm x) hreg hn
  let L_euc := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let Φ_euc : (Fin n → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℝ), 𝓡 n⟯ EuclideanSpace ℝ (Fin n) := L_euc.toDiffeomorph
  let eWrap : ZeroLevelSlice b ≃ₜ N₀ := zeroLevelSliceHomeomorph b
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (ZeroLevelSlice b) :=
    let _ := cs₀
    let _ := Φ_euc.toHomeomorph.chartedSpaceComp N₀
    eWrap.pullbackChartedSpace
  have hManN : IsManifold (𝓡 n) ∞ (ZeroLevelSlice b) := by
    let _ := cs₀; have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N₀ := him₀
    let _ := Φ_euc.toHomeomorph.chartedSpaceComp N₀
    have _ : IsManifold (𝓡 n) ∞ N₀ := Φ_euc.isManifold_chartedSpaceComp N₀
    exact eWrap.pullback_isManifold (𝓡 n) ∞
  have hchart_lin : ∀ p : N₀, ∀ᶠ q in 𝓝 p,
      chartAt (EuclideanSpace ℝ (Fin n)) (eWrap.symm p) (eWrap.symm q) =
        L_euc (@chartAt (Fin n → ℝ) _ N₀ _ cs₀ p q) := fun p ↦ Eventually.of_forall fun q ↦ by
    let _ := Φ_euc.toHomeomorph.chartedSpaceComp N₀
    rw [Homeomorph.pullbackChartedSpace_chartAt, Homeomorph.transOpenPartialHomeomorph_apply,
      Homeomorph.apply_symm_apply, Homeomorph.chartAt_chartedSpaceComp]
    rfl
  let toSlice := let _ := cs₀; Homeomorph.toDiffeomorphOfChartAt eWrap.symm L_euc hchart_lin ∞
  let ι : ZeroLevelSlice b → M := fun y ↦ y.toSubtype.val
  have hι_eq : ι = (Subtype.val : N₀ → M) ∘ toSlice.symm := funext fun y ↦ by
    have hto : toSlice.toHomeomorph = eWrap.symm := by
      let _ := cs₀; exact eWrap.symm.toHomeomorph_toDiffeomorphOfChartAt L_euc hchart_lin ∞
    change y.toSubtype.val = (toSlice.toHomeomorph.symm y).val; rw [hto]; rfl
  have hι_sm : ContMDiff (𝓡 n) I ∞ ι := by
    let _ := cs₀; rw [hι_eq]
    exact (isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hb_sm x)
      hreg hn).isImmersion.contMDiff.comp toSlice.symm.contMDiff
  have hι_inj : ∀ y : ZeroLevelSlice b, Function.Injective (mfderiv (𝓡 n) I ι y) := fun y ↦ by
    let _ := cs₀; have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N₀ := him₀
    have hval := isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hb_sm x) hreg hn
    rw [hι_eq, mfderiv_comp y (hval.isImmersion.contMDiff.mdifferentiable (by simp) _)
      (toSlice.symm.contMDiff.mdifferentiable (by simp) y)]
    have heq := Diffeomorph.mfderivToContinuousLinearEquiv_coe (toSlice.symm) (by simp) (x := y)
    exact (hval.isImmersion.mfderiv_injective (by simp) _).comp
      (heq ▸ (toSlice.symm.mfderivToContinuousLinearEquiv (by simp) y).injective)
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  let gN := gM.pullback ι (by simpa using hι_sm) hι_inj
  let _ : RiemannianBundle (fun y : ZeroLevelSlice b ↦ TangentSpace (𝓡 n) y) :=
    ⟨gN.toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : ZeroLevelSlice b ↦ TangentSpace (𝓡 n) y) :=
    Bundle.instIsContMDiffRiemannianBundle gN
  have hinner_N : ∀ (y : ZeroLevelSlice b) (w₁ w₂ : TangentSpace (𝓡 n) y),
      inner ℝ w₁ w₂ = inner ℝ (mfderiv (𝓡 n) I ι y w₁) (mfderiv (𝓡 n) I ι y w₂) := fun y w₁ w₂ ↦ by
    rw [ContMDiffRiemannianMetric.inner_riemannianBundle gN,
      ContMDiffRiemannianMetric.pullback_inner,
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl
  have hlift : ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
      (f : X → ZeroLevelSlice b), ContMDiff I I ∞ (ι ∘ f) → ContMDiff I (𝓡 n) ∞ f := by
    intro X _ _ f hf
    let _ := cs₀; have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N₀ := him₀
    have hval := isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hb_sm x) hreg hn
    have hf0 : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ (toSlice.symm ∘ f) := by
      rw [hval.contMDiff_iff_comp]
      exact (show (Subtype.val : N₀ → M) ∘ (toSlice.symm ∘ f) = ι ∘ f by rw [hι_eq]; rfl) ▸ hf
    exact (funext fun x ↦ by simp : f = toSlice ∘ (toSlice.symm ∘ f)) ▸ toSlice.contMDiff.comp hf0
  exact ⟨ZeroLevelSlice b, inferInstance, inferInstance, eWrap.isEmbedding.t2Space, hManN,
    inferInstance, inferInstance, ι, eWrap.symm.toEquiv, fun _ ↦ rfl, hι_sm, hinner_N, hlift⟩

end LocalPotentialAndSlice

/-! ### 3. Main local warped-product reconstruction theorem -/

section MainTheorem

private theorem curveVelocity_cast_eq_of_eq {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {c : ℝ → M} {p₀ : M} {v : TangentSpace I p₀} (hp₀ : c 0 = p₀)
    (hv : HEq v (curveVelocity I c 0)) {h : N → M} {γ : ℝ → N} {y : N}
    {w : TangentSpace (𝓡 n) y} (hc : c = h ∘ γ) (hh : MDifferentiableAt (𝓡 n) I h y)
    (hγ0 : γ 0 = y) (hγ : ContMDiffAt 𝓘(ℝ) (𝓡 n) ∞ γ 0)
    (hvel : curveVelocity (𝓡 n) γ 0 = w) :
    tangentSpaceCastModel I p₀ v = tangentSpaceCastModel I (h y) (mfderiv (𝓡 n) I h y w) := by
  subst hp₀; cases hv; subst hc
  rw [← curveVelocityWithin_univ,
    curveVelocityWithin_map (hγ0 ▸ hh) uniqueDiffWithinAt_univ
      (hγ.mdifferentiableAt (by simp)).mdifferentiableWithinAt,
    curveVelocityWithin_univ, hvel]
  subst hγ0; rfl

private theorem inner_eq_of_cast_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x₁ x₂ : M} (hx : x₁ = x₂) {u₁ v₁ : TangentSpace I x₁} {u₂ v₂ : TangentSpace I x₂}
    (hu : tangentSpaceCastModel I x₁ u₁ = tangentSpaceCastModel I x₂ u₂)
    (hv : tangentSpaceCastModel I x₁ v₁ = tangentSpaceCastModel I x₂ v₂) :
    inner ℝ u₁ v₁ = inner ℝ u₂ v₂ := by
  subst hx
  have hu' : u₁ = u₂ := (tangentSpaceCastModel I x₁).injective hu
  have hv' : v₁ = v₂ := (tangentSpaceCastModel I x₁).injective hv
  rw [hu', hv']

private theorem hasDerivAt_inner_variation_of_integralCurve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {E₁ : Π x : M, TangentSpace I x} {γ₀ : ℝ → M} {F₁ F₂ : ℝ → ℝ → M}
    (hF₁0 : F₁ 0 = γ₀) (hF₂0 : F₂ 0 = γ₀)
    (V₁ : ∀ s', TangentSpace I (γ₀ s')) (V₂ : ∀ s', TangentSpace I (γ₀ s'))
    (hV₁ : ∀ s', HEq (V₁ s') (curveVelocity I (fun r ↦ F₁ r s') 0))
    (hV₂ : ∀ s', HEq (V₂ s') (curveVelocity I (fun r ↦ F₂ r s') 0))
    {s' : ℝ} (hγ₀_d : MDifferentiableAt 𝓘(ℝ) I γ₀ s')
    (hF₁_sm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F₁ z.1 z.2) (0, s'))
    (hF₂_sm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F₂ z.1 z.2) (0, s'))
    (hE₁_d : MDiffAt (T% E₁) (γ₀ s'))
    (hc₁ : ∀ᶠ r in 𝓝 (0 : ℝ), curveVelocity I (F₁ r) s' = E₁ (F₁ r s'))
    (hc₂ : ∀ᶠ r in 𝓝 (0 : ℝ), curveVelocity I (F₂ r) s' = E₁ (F₂ r s')) :
    HasDerivAt (fun r ↦ inner ℝ (V₁ r) (V₂ r))
      (inner ℝ (leviCivitaConnection I M E₁ (γ₀ s') (V₁ s')) (V₂ s') +
        inner ℝ (V₁ s') (leviCivitaConnection I M E₁ (γ₀ s') (V₂ s'))) s' := by
  have htor : (leviCivitaConnection I M).IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr
      (torsion_leviCivitaConnection_eq_zero I)
  have hbridge {F : ℝ → ℝ → M} (hF0 : F 0 = γ₀) (V : ∀ s', TangentSpace I (γ₀ s'))
      (hV : ∀ s', HEq (V s') (curveVelocity I (fun r ↦ F r s') 0))
      (hF_sm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, s'))
      (hc : ∀ᶠ r in 𝓝 (0 : ℝ), curveVelocity I (F r) s' = E₁ (F r s')) :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ₀ V (γ₀ s')) s' ∧
        alongCurve (leviCivitaConnection I M) γ₀ V s' =
          leviCivitaConnection I M E₁ (γ₀ s') (V s') := by
    have h1 : ∀ (γ₁ : ℝ → M) (hγ : γ₁ = γ₀) (W₁ : ∀ r, TangentSpace I (γ₁ r))
        (hW : ∀ r, HEq (W₁ r) (V r)),
        DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ₁ W₁ (γ₀ s')) s' →
        alongCurve (leviCivitaConnection I M) γ₁ W₁ s' =
          leviCivitaConnection I M E₁ (γ₁ s') (W₁ s') →
        DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ₀ V (γ₀ s')) s' ∧
          alongCurve (leviCivitaConnection I M) γ₀ V s' =
            leviCivitaConnection I M E₁ (γ₀ s') (V s') := by
      intro γ₁ hγ W₁ hW hda hca; subst hγ
      have hWeq : W₁ = V := funext fun r ↦ eq_of_heq (hW r)
      subst hWeq; exact ⟨hda, hca⟩
    exact h1 (F 0) hF0 (fun r ↦ curveVelocity I (fun q ↦ F q r) 0) (fun r ↦ (hV r).symm)
      (hF_sm.differentiableAt_sectionCoord_curveVelocity_fst (x := γ₀ s')
        (hF0 ▸ FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ₀ s')))
      (alongCurve_curveVelocity_eq_covariantDerivative
        (leviCivitaConnection I M) htor hF_sm (hF0 ▸ hE₁_d) hc)
  have ⟨hV₁_d, hcov₁⟩ := hbridge hF₁0 V₁ hV₁ hF₁_sm hc₁
  have ⟨hV₂_d, hcov₂⟩ := hbridge hF₂0 V₂ hV₂ hF₂_sm hc₂
  have hprod := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
    hγ₀_d hV₁_d hV₂_d
  rwa [hcov₁, hcov₂] at hprod

private theorem hasDerivAt_integral_of_contDiffOn {κ₀ : ℝ → ℝ} {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (hκ₀ : ContDiffOn ℝ ∞ κ₀ (Ioo a b))
    {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, κ₀ u) (κ₀ r) r := by
  have hsub : uIcc (0 : ℝ) r ⊆ Ioo a b := fun u hu ↦ by
    rw [mem_uIcc] at hu
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  exact intervalIntegral.integral_hasDerivAt_right
    ((hκ₀.continuousOn.mono hsub).intervalIntegrable)
    (hκ₀.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo r hr)
    (hκ₀.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hr))

private theorem contDiffOn_integral_of_contDiffOn {κ₀ : ℝ → ℝ} {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (hκ₀ : ContDiffOn ℝ ∞ κ₀ (Ioo a b)) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, κ₀ u) (Ioo a b) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun r hr ↦ (hasDerivAt_integral_of_contDiffOn ha hb hκ₀ hr).differentiableAt
      |>.differentiableWithinAt,
    hκ₀.congr fun r hr ↦ (hasDerivAt_integral_of_contDiffOn ha hb hκ₀ hr).deriv⟩

section MainHelpers

private theorem inner_withMetric_warpedProd_eq {n : ℕ}
    {J : Opens ℝ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N]
    (g₁ : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun t : J ↦ TangentSpace 𝓘(ℝ, ℝ) t))
    (gN : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : N ↦ TangentSpace (𝓡 n) y))
    (μ : J → ℝ) (hμ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ μ) (hμ_ne : ∀ t, μ t ≠ 0)
    (q : WithMetric (g₁.warpedProdTangentSpace μ hμ_sm hμ_ne gN))
    (v₁ v₂ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) q) :
    let cast_v := fun v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) q ↦
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) WithMetric.ofWithMetric q v
    inner ℝ v₁ v₂ =
      g₁.inner q.ofWithMetric.1
          (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) q.ofWithMetric (cast_v v₁)).1
          (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) q.ofWithMetric (cast_v v₂)).1 +
      μ q.ofWithMetric.1 ^ 2 *
        gN.inner q.ofWithMetric.2
          (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) q.ofWithMetric (cast_v v₁)).2
          (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) q.ofWithMetric (cast_v v₂)).2 := by
  dsimp only
  rw [WithMetric.inner_def (g := g₁.warpedProdTangentSpace μ hμ_sm hμ_ne gN)]
  exact ContMDiffRiemannianMetric.warpedProdTangentSpace_inner g₁ μ hμ_sm hμ_ne gN _ _ _

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem exists_zero_slice_of_unit_umbilic
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {p₀ : M} {W₀ : Set M} (hW₀ : IsOpen W₀) (hp₀ : p₀ ∈ W₀)
    {E₁ : Π x : M, TangentSpace I x} (hE₁_sm : CMDiff ∞ (T% E₁))
    {κ : M → ℝ} (hE₁_norm : ∀ x ∈ W₀, ‖E₁ x‖ = 1)
    (hE₁_cov : ∀ x ∈ W₀, ∀ u : TangentSpace I x,
      leviCivitaConnection I M E₁ x u = κ x • (u - inner ℝ u (E₁ x) • E₁ x)) :
    ∃ (U₀ : Opens M) (s : M → ℝ)
      (F₀ : Type u) (_ : TopologicalSpace F₀) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) F₀)
      (_ : T2Space F₀) (_ : IsManifold (𝓡 n) ∞ F₀)
      (_ : RiemannianBundle (fun y : F₀ ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : F₀ ↦ TangentSpace (𝓡 n) y))
      (ι : F₀ → M) (π_F : ∀ x : M, x ∈ U₀ → s x = 0 → F₀) (y₀ : F₀),
      p₀ ∈ U₀ ∧ U₀.carrier ⊆ W₀ ∧ ContMDiff I 𝓘(ℝ) ∞ s ∧ s p₀ = 0 ∧
      (∀ y ∈ U₀, ∀ v : TangentSpace I y, mvfderiv I s y v = inner ℝ (E₁ y) v) ∧
      ι y₀ = p₀ ∧ ContMDiff (𝓡 n) I ∞ ι ∧ (∀ y : F₀, ι y ∈ U₀ ∧ s (ι y) = 0) ∧
      (∀ (x : M) (hx : x ∈ U₀) (hsx : s x = 0), ι (π_F x hx hsx) = x) ∧
      (∀ (y : F₀) (hx : ι y ∈ U₀) (hsx : s (ι y) = 0), π_F (ι y) hx hsx = y) ∧
      (∀ (y : F₀) (w₁ w₂ : TangentSpace (𝓡 n) y),
        inner ℝ w₁ w₂ = inner ℝ (mfderiv (𝓡 n) I ι y w₁) (mfderiv (𝓡 n) I ι y w₂)) ∧
      (∀ {X : Type u} [TopologicalSpace X] [ChartedSpace H X] (f : X → F₀),
        ContMDiff I I ∞ (ι ∘ f) → ContMDiff I (𝓡 n) ∞ f) := by
  obtain ⟨U₀, s, hp₀U₀, hU₀W₀, hs_sm, hs_p₀, hs_deriv⟩ :=
    exists_local_potential_of_unit_umbilic hW₀ hp₀ hE₁_sm hE₁_cov
  let gU₀ := contMDiffRiemannianMetricOpen (I := I) (n := ∞) U₀
  let M₀ := WithMetric gU₀
  let _ : T2Space M₀ := (WithMetric.homeomorph gU₀).symm.t2Space
  let s_U : M₀ → ℝ := fun x ↦ s x.ofWithMetric.val
  have hs_U_sm : ContMDiff I 𝓘(ℝ) ∞ s_U :=
    hs_sm.comp ((contMDiff_subtypeVal (n := ∞)).comp WithMetric.contMDiff_ofWithMetric)
  have hreg : IsRegularValue I 𝓘(ℝ) s_U 0 := by
    rw [isRegularValue_iff]; intro x _; rw [isRegularPoint_iff_mvfderiv_ne_zero]; intro h0
    let y : M := x.ofWithMetric.val
    have hyU₀ : y ∈ U₀ := x.ofWithMetric.property
    let v₀ := (tangentSpaceOpenEquiv (I := I) x.ofWithMetric).symm (E₁ x.ofWithMetric.val)
    let u := mfderiv I I (WithMetric.toWithMetric gU₀) x.ofWithMetric v₀
    have hmu : mfderiv I I WithMetric.ofWithMetric x u = v₀ := by
      have hx : x = WithMetric.toWithMetric gU₀ x.ofWithMetric := rfl
      rw [hx]; exact WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x.ofWithMetric v₀
    have hmv : mvfderiv I s_U x u = 1 := by
      change mvfderiv I ((s ∘ Subtype.val) ∘ WithMetric.ofWithMetric) x u = 1
      rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, hmu]
      have hs_val := hs_sm.mdifferentiable (by simp) x.ofWithMetric.val
      have hsub := (contMDiff_subtypeVal (I := I) (U := U₀) (n := ∞)).mdifferentiable
        (by simp) x.ofWithMetric
      change mvfderiv I (s ∘ Subtype.val) x.ofWithMetric v₀ = 1
      rw [mvfderiv_comp_apply x.ofWithMetric hs_val hsub v₀, mfderiv_subtype_val]
      simp only [v₀, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
      rw [hs_deriv _ x.ofWithMetric.property _, real_inner_self_eq_norm_sq,
        hE₁_norm _ (hU₀W₀ x.ofWithMetric.property), one_pow]
    have hz : mvfderiv I s_U x u = 0 := by rw [h0, zero_apply]
    linarith
  obtain ⟨F₀, _, _, hT2F₀, hManF₀, _, _, ι₀, e₀, hι₀_val, hι₀_sm, hι₀_inner, hliftF₀⟩ :=
    exists_zeroLevelSlice_structure hdim hs_U_sm hreg
  let ι : F₀ → M := fun y ↦ (ι₀ y).ofWithMetric.val
  have hι_sm : ContMDiff (𝓡 n) I ∞ ι :=
    ((contMDiff_subtypeVal (n := ∞)).comp WithMetric.contMDiff_ofWithMetric).comp hι₀_sm
  have hι_inner : ∀ (y : F₀) (w₁ w₂ : TangentSpace (𝓡 n) y),
      inner ℝ w₁ w₂ = inner ℝ (mfderiv (𝓡 n) I ι y w₁) (mfderiv (𝓡 n) I ι y w₂) := by
    intro y w₁ w₂
    rw [hι₀_inner y w₁ w₂, WithMetric.inner_def, contMDiffRiemannianMetricOpen_inner]
    have hsub := (contMDiff_subtypeVal (I := I) (U := U₀) (n := ∞)).mdifferentiable (by simp)
      (ι₀ y).ofWithMetric
    have hof := (WithMetric.contMDiff_ofWithMetric (k := ∞)).mdifferentiable (by simp) (ι₀ y)
    have hι₀ := hι₀_sm.mdifferentiable (by simp) y
    have hc (w : TangentSpace (𝓡 n) y) : mfderiv (𝓡 n) I ι y w =
        tangentSpaceOpenEquiv (I := I) (ι₀ y).ofWithMetric
          (mfderiv I I WithMetric.ofWithMetric (ι₀ y) (mfderiv (𝓡 n) I ι₀ y w)) := by
      change mfderiv (𝓡 n) I ((Subtype.val ∘ WithMetric.ofWithMetric) ∘ ι₀) y w = _
      rw [mfderiv_comp_apply y (hsub.comp (ι₀ y) hof) hι₀ w,
        mfderiv_comp_apply (ι₀ y) hsub hof, mfderiv_subtype_val]; rfl
    rw [hc w₁, hc w₂]; rfl
  let π_F : ∀ x : M, x ∈ U₀ → s x = 0 → F₀ := fun x hx hsx ↦
    e₀ ⟨WithMetric.toWithMetric gU₀ ⟨x, hx⟩, hsx⟩
  have hι_π : ∀ (x : M) (hx : x ∈ U₀) (hsx : s x = 0), ι (π_F x hx hsx) = x := fun x hx hsx ↦ by
    change (ι₀ (e₀ ⟨WithMetric.toWithMetric gU₀ ⟨x, hx⟩, hsx⟩)).ofWithMetric.val = x
    rw [hι₀_val, Equiv.symm_apply_apply]
  have hπ_ι : ∀ (y : F₀) (hx : ι y ∈ U₀) (hsx : s (ι y) = 0), π_F (ι y) hx hsx = y :=
    fun y hx hsx ↦ e₀.symm.injective <| Subtype.ext <| by rw [Equiv.symm_apply_apply, ← hι₀_val y]
  have hlift : ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace H X] (f : X → F₀),
      ContMDiff I I ∞ (ι ∘ f) → ContMDiff I (𝓡 n) ∞ f := fun {X} _ _ f hf ↦ by
    refine hliftF₀ f ?_
    rw [show ι₀ ∘ f =
      fun x ↦ WithMetric.toWithMetric gU₀ ⟨(ι ∘ f) x, (ι₀ (f x)).ofWithMetric.property⟩
      from rfl]
    exact WithMetric.contMDiff_toWithMetric.comp ((ContMDiff.subtypeVal_comp_iff U₀ _).mp hf)
  exact ⟨U₀, s, F₀, inferInstance, inferInstance, hT2F₀, hManF₀, inferInstance, inferInstance,
    ι, π_F, π_F p₀ hp₀U₀ hs_p₀, hp₀U₀, hU₀W₀, hs_sm, hs_p₀, hs_deriv, hι_π p₀ hp₀U₀ hs_p₀, hι_sm,
    fun y ↦ ⟨(ι₀ y).ofWithMetric.property, by
      change s_U (ι₀ y) = 0; rw [hι₀_val]; exact (e₀.symm y).property⟩,
    hι_π, hπ_ι, hι_inner, hlift⟩

private theorem exists_flow_chart_diffeo
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {p₀ : M} {W₀ : Set M} (hW₀ : IsOpen W₀) (hp₀ : p₀ ∈ W₀)
    {E₁ : Π x : M, TangentSpace I x} (hE₁_sm : CMDiff ∞ (T% E₁))
    {κ : M → ℝ} (hE₁_norm : ∀ x ∈ W₀, ‖E₁ x‖ = 1)
    (hE₁_cov : ∀ x ∈ W₀, ∀ u : TangentSpace I x,
      leviCivitaConnection I M E₁ x u = κ x • (u - inner ℝ u (E₁ x) • E₁ x)) :
    ∃ (a b : ℝ) (ha : a < 0) (hb : 0 < b)
      (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 n) ∞ N)
      (gN : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (W : Opens M) (U₁ : Set M) (ε₀ : ℝ)
      (Ψ₀ : ((⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) × N) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 n), I⟯ W),
      p₀ ∈ W ∧ W.carrier ⊆ W₀ ∧ IsOpen U₁ ∧ p₀ ∈ U₁ ∧ 0 < ε₀ ∧
      (∀ t ∈ Ioo a b, t ∈ Ioo (-ε₀) ε₀) ∧
      (∀ t ∈ Ioo (-ε₀) ε₀, ∀ x ∈ U₁, (t, x) ∈ flowDomain E₁) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ flowOf E₁ p.1 p.2)
        (Ioo (-ε₀) ε₀ ×ˢ U₁) ∧
      (∃ y₀ : N, (Ψ₀ (⟨0, ha, hb⟩, y₀)).val = p₀) ∧
      (∀ y : N, (Ψ₀ (⟨0, ha, hb⟩, y)).val ∈ U₁) ∧
      (∀ (t : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) (y : N),
        (Ψ₀ (t, y)).val = flowOf E₁ t.val (Ψ₀ (⟨0, ha, hb⟩, y)).val) ∧
      (∀ (y : N) (w₁ w₂ : TangentSpace (𝓡 n) y),
        gN.inner y w₁ w₂ =
          inner ℝ (mfderiv (𝓡 n) I (fun z : N ↦ (Ψ₀ (⟨0, ha, hb⟩, z)).val) y w₁)
            (mfderiv (𝓡 n) I (fun z : N ↦ (Ψ₀ (⟨0, ha, hb⟩, z)).val) y w₂)) ∧
      (∀ (t : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) (y : N) (s₁ : TangentSpace 𝓘(ℝ, ℝ) t),
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I (Subtype.val ∘ Ψ₀) (t, y)
            ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (t, y)).symm (s₁, 0)) =
          (tangentSpaceCastModel 𝓘(ℝ, ℝ) t s₁) • E₁ (Ψ₀ (t, y)).val) ∧
      (∀ (t : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) (y : N) (w : TangentSpace (𝓡 n) y),
        inner ℝ (E₁ (Ψ₀ (t, y)).val)
          (mfderiv (𝓡 n) I (fun z : N ↦ (Ψ₀ (t, z)).val) y w) = 0) := by
  classical
  obtain ⟨U₀, s, F₀, _, _, hT2F₀, hManF₀, _, _, ι, π_F, y₀_F, hp₀U₀, hU₀W₀, hs_sm, hs_p₀,
      hs_deriv, hι_y₀, hι_sm, hι_prop, hι_π, hπ_ι, hι_inner, hliftF₀⟩ :=
    exists_zero_slice_of_unit_umbilic hdim hW₀ hp₀ hE₁_sm hE₁_norm hE₁_cov
  have hE₁_1 : CMDiff 1 (T% E₁) := hE₁_sm.of_le (by simp)
  have hdom_open : IsOpen (flowDomain E₁) := isOpen_flowDomain hE₁_1
  have hflow_on : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I (⊤ : ℕ∞)
      (fun p : ℝ × M ↦ flowOf E₁ p.1 p.2) (flowDomain E₁) :=
    contMDiffOn_flowOf (n := (⊤ : ℕ∞)) (by norm_num) hE₁_sm
  have h0p₀_dom : ((0 : ℝ), p₀) ∈ flowDomain E₁ := mem_flowDomain_zero (hE₁_1 p₀)
  have hmem_nhds :
      flowDomain E₁ ∩ (fun p : ℝ × M ↦ flowOf E₁ p.1 p.2) ⁻¹' U₀.carrier ∈ 𝓝 ((0 : ℝ), p₀) :=
    inter_mem (hdom_open.mem_nhds h0p₀_dom)
      ((hflow_on.continuousOn.continuousAt (hdom_open.mem_nhds h0p₀_dom)).preimage_mem_nhds
        (U₀.isOpen.mem_nhds (by simpa [flowOf_zero] using hp₀U₀)))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem_nhds
  obtain ⟨B₁, hB₁, A₁, hA₁, hBA₁⟩ := hmem_nhds
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.mem_nhds_iff.mp hB₁
  obtain ⟨U₁, hU₁_sub, hU₁_open, hp₀_U₁⟩ := mem_nhds_iff.mp hA₁
  have hIoo_dom : ∀ t ∈ Ioo (-ε₀) ε₀, ∀ x ∈ U₁, (t, x) ∈ flowDomain E₁ := fun t ht x hx ↦
    (hBA₁ (mk_mem_prod (hε₀_ball (by simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using ht))
      (hU₁_sub hx))).1
  have hU₁_U₀ : U₁ ⊆ U₀.carrier := fun x hx ↦ by
    simpa only [mem_preimage, flowOf_zero] using
      (hBA₁ (mk_mem_prod (hε₀_ball (mem_ball_self hε₀_pos)) (hU₁_sub hx))).2
  have hflow_U₀ : ∀ t ∈ Ioo (-ε₀) ε₀, ∀ x ∈ U₁, flowOf E₁ t x ∈ U₀.carrier := fun t ht x hx ↦
    (hBA₁ (mk_mem_prod (hε₀_ball (by simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using ht))
      (hU₁_sub hx))).2
  have hΦ_on : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M ↦ flowOf E₁ p.1 p.2) (Ioo (-ε₀) ε₀ ×ˢ U₁) :=
    (hflow_on.of_le (by simp)).mono fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ hIoo_dom t ht x hx
  have hs_flow : ∀ x ∈ U₁, ∀ t ∈ Ioo (-ε₀) ε₀, s (flowOf E₁ t x) = s x + t := by
    intro x hx t ht
    let f : ℝ → ℝ := fun τ ↦ s (flowOf E₁ τ x) - τ
    have hf0 : ∀ τ ∈ Ioo (-ε₀) ε₀, HasDerivAt f 0 τ := fun τ hτ ↦ by
      have hds := hasDerivAt_comp_flowOf hE₁_1 (hIoo_dom τ hτ x hx)
        (hs_sm.mdifferentiable (by simp) _)
      rw [hs_deriv _ (hflow_U₀ τ hτ x hx), real_inner_self_eq_norm_sq,
        hE₁_norm _ (hU₀W₀ (hflow_U₀ τ hτ x hx)), one_pow] at hds
      exact (hds.sub (hasDerivAt_id τ)).congr_deriv (sub_self (1 : ℝ))
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun τ hτ ↦ (hf0 τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hf0 τ hτ).deriv) ht ⟨neg_lt_zero.mpr hε₀_pos, hε₀_pos⟩
    have hf0_val : f 0 = s x := by simp only [f, flowOf_zero, sub_zero]
    linarith [hconst, hf0_val]
  let U_dom : Opens M :=
    ⟨U₁ ∩ s ⁻¹' Ioo (-ε₀) ε₀, hU₁_open.inter (isOpen_Ioo.preimage hs_sm.continuous)⟩
  have hp₀_dom : p₀ ∈ U_dom :=
    ⟨hp₀_U₁, by simp only [mem_preimage, hs_p₀]; exact ⟨neg_lt_zero.mpr hε₀_pos, hε₀_pos⟩⟩
  have hneg : ∀ {r ε' : ℝ}, r ∈ Ioo (-ε') ε' → -r ∈ Ioo (-ε') ε' := fun hr ↦
    ⟨neg_lt_neg hr.2, neg_lt.mp hr.1⟩
  let proj₀ : U_dom → F₀ := fun x ↦
    π_F (flowOf E₁ (-s x.val) x.val) (hflow_U₀ (-s x.val) (hneg x.property.2) x.val x.property.1)
      (by rw [hs_flow x.val x.property.1 (-s x.val) (hneg x.property.2), add_neg_cancel])
  have hι_proj₀ : ∀ x : U_dom, ι (proj₀ x) = flowOf E₁ (-s x.val) x.val := fun x ↦ hι_π _ _ _
  have hproj₀_sm : ContMDiff I (𝓡 n) ∞ proj₀ := hliftF₀ proj₀ <| by
    rw [show ι ∘ proj₀ = fun x : U_dom ↦ flowOf E₁ (-s x.val) x.val from funext hι_proj₀]
    exact hΦ_on.comp_contMDiff
      ((hs_sm.comp (contMDiff_subtypeVal (n := ∞))).neg.prodMk (contMDiff_subtypeVal (n := ∞)))
      fun x ↦ ⟨hneg x.property.2, x.property.1⟩
  let G : F₀ × ℝ → M := fun q ↦ flowOf E₁ q.2 (ι q.1)
  have hG_at : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ)) I ∞ G (y₀_F, (0 : ℝ)) :=
    (hΦ_on.contMDiffAt ((isOpen_Ioo.prod hU₁_open).mem_nhds
      ⟨⟨neg_lt_zero.mpr hε₀_pos, hε₀_pos⟩, by change ι y₀_F ∈ U₁; rwa [hι_y₀]⟩)).comp
      (y₀_F, 0) (contMDiffAt_snd.prodMk (hι_sm.contMDiffAt.comp (y₀_F, (0 : ℝ)) contMDiffAt_fst))
  have hG_nhds : G ⁻¹' U_dom.carrier ∩ ((ι ⁻¹' U₁) ×ˢ Ioo (-ε₀) ε₀) ∈ 𝓝 (y₀_F, (0 : ℝ)) := by
    refine inter_mem (hG_at.continuousAt.preimage_mem_nhds (U_dom.isOpen.mem_nhds ?_)) ?_
    · change G (y₀_F, (0 : ℝ)) ∈ U_dom.carrier
      rw [show G (y₀_F, (0 : ℝ)) = p₀ by simp only [G, hι_y₀, flowOf_zero]]; exact hp₀_dom
    · rw [nhds_prod_eq]
      exact Filter.prod_mem_prod ((hU₁_open.preimage hι_sm.continuous).mem_nhds
          (by simpa only [mem_preimage, hι_y₀] using hp₀_U₁))
        (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₀_pos, hε₀_pos⟩)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hG_nhds
  obtain ⟨A₂, hA₂, B₂, hB₂, hAB₂⟩ := hG_nhds
  obtain ⟨U_F, hUF_sub, hUF_open, hy₀_UF⟩ := mem_nhds_iff.mp hA₂
  obtain ⟨ε₁, hε₁_pos, hε₁_ball⟩ := Metric.mem_nhds_iff.mp hB₂
  let ε : ℝ := min ε₁ ε₀
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₀_pos
  have hε_le : ε ≤ ε₀ := min_le_right _ _
  have hUF_U₁ : ∀ y ∈ U_F, ι y ∈ U₁ := fun y hy ↦
    (hAB₂ (mk_mem_prod (hUF_sub hy) (hε₁_ball (mem_ball_self hε₁_pos)))).2.1
  have hG_dom : ∀ y ∈ U_F, ∀ t ∈ Ioo (-ε) ε, flowOf E₁ t (ι y) ∈ U_dom := fun y hy t ht ↦
    (hAB₂ (mk_mem_prod (hUF_sub hy) (hε₁_ball (by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1, min_le_left ε₁ ε₀], by linarith [ht.2, min_le_left ε₁ ε₀]⟩)))).1
  obtain ⟨V_F, hy₀_VF, hVF_sub, hConn_VF⟩ :=
    exists_connected_open_chartBall (n := n) y₀_F hUF_open hy₀_UF
  let a : ℝ := -ε
  let b : ℝ := ε
  have ha : a < 0 := neg_lt_zero.mpr hε_pos
  have hb : 0 < b := hε_pos
  let _ : ConnectedSpace (↥V_F) := hConn_VF
  let W_sub_dom : Set U_dom := {x : U_dom | s x.val ∈ Ioo a b ∧ proj₀ x ∈ V_F.carrier}
  have hW_sub_open : IsOpen W_sub_dom :=
    (isOpen_Ioo.preimage (hs_sm.continuous.comp continuous_subtypeVal)).inter
      (V_F.isOpen.preimage hproj₀_sm.continuous)
  let W : Opens M :=
    ⟨Subtype.val '' W_sub_dom, U_dom.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hW_sub_open⟩
  have hWW₀ : W.carrier ⊆ W₀ := fun x ⟨x', _, hx'⟩ ↦ hx' ▸ hU₀W₀ (hU₁_U₀ x'.property.1)
  have hπ_eq : ∀ (x : M) (hx : x ∈ U₀) (hsx : s x = 0) (y : M) (hy : y ∈ U₀) (hsy : s y = 0),
      x = y → π_F x hx hsx = π_F y hy hsy := by rintro x hx hsx y hy hsy rfl; rfl
  have hp₀W : p₀ ∈ W := ⟨⟨p₀, hp₀_dom⟩,
    ⟨by rw [hs_p₀]; exact ⟨ha, hb⟩, by
      have hpj : proj₀ ⟨p₀, hp₀_dom⟩ = y₀_F := by
        dsimp only [proj₀]
        rw [← hπ_ι y₀_F (hι_prop y₀_F).1 (hι_prop y₀_F).2]
        exact hπ_eq _ _ _ _ _ _ (by rw [hι_y₀, hs_p₀, neg_zero, flowOf_zero])
      rwa [hpj]⟩, rfl⟩
  have hIoo_le : ∀ t ∈ Ioo a b, t ∈ Ioo (-ε₀) ε₀ := fun _ ht ↦
    ⟨by linarith [ht.1, hε_le], by linarith [ht.2, hε_le]⟩
  let J : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  let Ψ_M : J × ↥V_F → M := fun q ↦ flowOf E₁ q.1.val (ι q.2.val)
  have hΨ_M_dom : ∀ q : J × ↥V_F, Ψ_M q ∈ U_dom :=
    fun ⟨t, y⟩ ↦ hG_dom y.val (hVF_sub y.property) t.val t.property
  have hs_Ψ_M : ∀ q : J × ↥V_F, s (Ψ_M q) = q.1.val := fun ⟨t, y⟩ ↦ by
    change s (flowOf E₁ t.val (ι y.val)) = t.val
    rw [hs_flow (ι y.val) (hUF_U₁ y.val (hVF_sub y.property)) t.val (hIoo_le t.val t.property),
      (hι_prop y.val).2, zero_add]
  have hproj_Ψ_M : ∀ q : J × ↥V_F, proj₀ ⟨Ψ_M q, hΨ_M_dom q⟩ = q.2.val := fun ⟨t, y⟩ ↦ by
    have hfl : flowOf E₁ (-s (Ψ_M (t, y))) (Ψ_M (t, y)) = ι y.val := by
      change flowOf E₁ (-s (Ψ_M (t, y))) (flowOf E₁ t.val (ι y.val)) = ι y.val
      rw [hs_Ψ_M (t, y)]
      exact flowOf_neg_flowOf hE₁_1
        (hIoo_dom t.val (hIoo_le t.val t.property) (ι y.val) (hUF_U₁ y.val (hVF_sub y.property)))
    rw [← hπ_ι y.val (hι_prop y.val).1 (hι_prop y.val).2]
    exact hπ_eq _ _ _ _ _ _ hfl
  have hΨ_M_W : ∀ q : J × ↥V_F, Ψ_M q ∈ W.carrier := fun q ↦
    ⟨⟨Ψ_M q, hΨ_M_dom q⟩, ⟨by rw [hs_Ψ_M]; exact q.1.property,
      by rw [hproj_Ψ_M]; exact q.2.property⟩, rfl⟩
  let Ψ_to : J × ↥V_F → W := fun q ↦ ⟨Ψ_M q, hΨ_M_W q⟩
  let Θ_to : W → J × ↥V_F := fun x ↦
    (⟨s x.val, by obtain ⟨x', hx', hx'eq⟩ := x.property; rw [← hx'eq]; exact hx'.1⟩,
     ⟨proj₀ ⟨x.val, by obtain ⟨x', _, hx'⟩ := x.property; exact hx' ▸ x'.property⟩, by
       obtain ⟨x', hx', hx'eq⟩ := x.property
       have hx_eq : (⟨x.val, hx'eq ▸ x'.property⟩ : U_dom) = x' := Subtype.ext hx'eq.symm
       rw [hx_eq]; exact hx'.2⟩)
  have hΨ_to_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) I ∞ Ψ_to := by
    rw [← ContMDiff.subtypeVal_comp_iff W]
    exact hΦ_on.comp_contMDiff
      ((contMDiff_subtypeVal (n := ∞)).comp contMDiff_fst |>.prodMk
        ((hι_sm.comp (contMDiff_subtypeVal (n := ∞))).comp contMDiff_snd))
      fun ⟨t, y⟩ ↦ ⟨hIoo_le t.val t.property, hUF_U₁ y.val (hVF_sub y.property)⟩
  have hΘ_to_sm : ContMDiff I (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ Θ_to := by
    refine ContMDiff.prodMk ?_ ?_
    · rw [← ContMDiff.subtypeVal_comp_iff J]; exact hs_sm.comp (contMDiff_subtypeVal (n := ∞))
    · rw [← ContMDiff.subtypeVal_comp_iff V_F]
      have hinc : ContMDiff I I ∞ (fun x : W ↦ (⟨x.val, by
          obtain ⟨x', _, hx'⟩ := x.property; exact hx' ▸ x'.property⟩ : U_dom)) := by
        rw [← ContMDiff.subtypeVal_comp_iff U_dom]; exact contMDiff_subtypeVal
      exact hproj₀_sm.comp hinc
  let Ψ₀ : (J × ↥V_F) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 n), I⟯ W :=
    { toFun := Ψ_to
      invFun := Θ_to
      left_inv := fun ⟨t, y⟩ ↦ Prod.ext (Subtype.ext (hs_Ψ_M (t, y)))
        (Subtype.ext (hproj_Ψ_M (t, y)))
      right_inv := fun x ↦ Subtype.ext <| by
        have hx_dom : x.val ∈ U_dom := by obtain ⟨x', _, hx'⟩ := x.property; exact hx' ▸ x'.property
        change flowOf E₁ (s x.val) (ι (proj₀ ⟨x.val, hx_dom⟩)) = x.val
        rw [hι_proj₀ ⟨x.val, hx_dom⟩]
        have h := flowOf_neg_flowOf hE₁_1 (hIoo_dom (-s x.val) (hneg hx_dom.2) x.val hx_dom.1)
        simpa only [neg_neg] using h
      contMDiff_toFun := hΨ_to_sm
      contMDiff_invFun := hΘ_to_sm }
  have hΨ_zero : ∀ y : ↥V_F, (Ψ₀ (⟨0, ha, hb⟩, y)).val = ι y.val := fun _ ↦ flowOf_zero E₁ _
  have hΨ_M_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) I ∞ Ψ_M :=
    (contMDiff_subtypeVal (n := ∞)).comp hΨ_to_sm
  let gN := contMDiffRiemannianMetricOpen (I := 𝓡 n) (n := ∞) V_F
  refine ⟨a, b, ha, hb, ↥V_F, inferInstance, inferInstance, inferInstance, hConn_VF, inferInstance,
    gN, W, U₁, ε₀, Ψ₀, hp₀W, hWW₀, hU₁_open, hp₀_U₁, hε₀_pos, hIoo_le, hIoo_dom, hΦ_on,
    ⟨⟨y₀_F, hy₀_VF⟩, by rw [hΨ_zero, hι_y₀]⟩,
    fun y ↦ by rw [hΨ_zero]; exact hUF_U₁ y.val (hVF_sub y.property),
    fun t y ↦ by rw [hΨ_zero]; rfl, ?_, ?_, ?_⟩
  · intro y w₁ w₂
    rw [contMDiffRiemannianMetricOpen_inner]
    have h_g (a b : TangentSpace (𝓡 n) y.val) :
        (RiemannianBundle.g (E := fun x : F₀ ↦ TangentSpace (𝓡 n) x)).inner y.val a b =
          inner ℝ a b := rfl
    rw [h_g, hι_inner y.val]
    let t0 : J := ⟨0, ha, hb⟩
    have hcomp1 : ι ∘ (Subtype.val : ↥V_F → F₀) = fun z : ↥V_F ↦ (Ψ₀ (t0, z)).val :=
      (funext hΨ_zero).symm
    have hsub_d : MDifferentiableAt (𝓡 n) (𝓡 n) (Subtype.val : ↥V_F → F₀) y :=
      (contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp) y
    have hι_d := hι_sm.mdifferentiable (by simp) y.val
    have h_mf (w : TangentSpace (𝓡 n) y) : tangentSpaceCastModel I (ι y.val)
        (mfderiv (𝓡 n) I ι y.val (tangentSpaceOpenEquiv (I := 𝓡 n) y w)) =
        tangentSpaceCastModel I (Ψ₀ (t0, y)).val
          (mfderiv (𝓡 n) I (fun z : ↥V_F ↦ (Ψ₀ (t0, z)).val) y w) := by
      have c1 : mfderiv (𝓡 n) I ι y.val (tangentSpaceOpenEquiv (I := 𝓡 n) y w) =
          mfderiv (𝓡 n) I (ι ∘ Subtype.val) y w := by
        rw [mfderiv_comp_apply y hι_d hsub_d w, mfderiv_subtype_val]; rfl
      have h_cast : ∀ (f₁ f₂ : ↥V_F → M), f₁ = f₂ →
          tangentSpaceCastModel I (f₁ y) (mfderiv (𝓡 n) I f₁ y w) =
            tangentSpaceCastModel I (f₂ y) (mfderiv (𝓡 n) I f₂ y w) := by
        intro f₁ f₂ hf; subst hf; rfl
      exact (congrArg (tangentSpaceCastModel I (ι y.val)) c1).trans (h_cast _ _ hcomp1)
    exact inner_eq_of_cast_eq (hΨ_zero y).symm (h_mf w₁) (h_mf w₂)
  · intro t y s₁
    let f₁ : J → J × ↥V_F := fun r ↦ (r, y)
    have hf₁ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) f₁ t
        ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] TangentSpace (𝓡 n) y)) :=
      (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const y t)
    have hf₁_eq : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) f₁ t s₁ =
        (tangentSpaceProdEquiv (t, y)).symm (s₁, 0) := by
      rw [hf₁.mfderiv, tangentSpaceProdEquiv_symm_apply]; rfl
    rw [show (Subtype.val ∘ ⇑Ψ₀) = Ψ_M from rfl, ← hf₁_eq,
      ← mfderiv_comp_apply t (hΨ_M_sm.mdifferentiable (by simp) (t, y)) hf₁.mdifferentiableAt]
    have hcurve : HasMFDerivAt 𝓘(ℝ) I (fun r : ℝ ↦ flowOf E₁ r (ι y.val)) t.val
        ((1 : ℝ →L[ℝ] ℝ).smulRight (E₁ (flowOf E₁ t.val (ι y.val)))) :=
      ((isMIntegralCurveOn_flowOf hE₁_1 (ι y.val)).isMIntegralCurveAt
        ((hdom_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds
          (hIoo_dom t.val (hIoo_le t.val t.property) (ι y.val)
            (hUF_U₁ y.val (hVF_sub y.property))))).hasMFDerivAt
    rw [show Ψ_M ∘ f₁ = (fun r : ℝ ↦ flowOf E₁ r (ι y.val)) ∘ Subtype.val from rfl,
      mfderiv_comp_apply t hcurve.mdifferentiableAt
        ((contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp) t),
      hcurve.mfderiv, mfderiv_subtype_val]
    simp only [ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply]; rfl
  · intro t y w
    have hdiff_sl : MDifferentiableAt (𝓡 n) I (fun z : ↥V_F ↦ (Ψ₀ (t, z)).val) y :=
      (hΨ_M_sm.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).mdifferentiable (by simp) y
    have h0 : mvfderiv (𝓡 n) (fun z : ↥V_F ↦ s (Ψ₀ (t, z)).val) y w = 0 := by
      rw [show (fun z : ↥V_F ↦ s (Ψ₀ (t, z)).val) = fun _ ↦ t.val from funext fun z ↦ hs_Ψ_M (t, z),
        mvfderiv_const, zero_apply]
    change mvfderiv (𝓡 n) (s ∘ fun z : ↥V_F ↦ (Ψ₀ (t, z)).val) y w = 0 at h0
    rw [mvfderiv_comp_apply y (hs_sm.mdifferentiable (by simp) _) hdiff_sl w] at h0
    have hmem_U₀ : (Ψ₀ (t, y)).val ∈ U₀ :=
      hflow_U₀ t.val (hIoo_le t.val t.property) (ι y.val) (hUF_U₁ y.val (hVF_sub y.property))
    rwa [hs_deriv _ hmem_U₀] at h0

private theorem exists_warping_and_vertical_metric
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    {n : ℕ} {p₀ : M} {W₀ : Set M} {E₁ : Π x : M, TangentSpace I x}
    (hE₁_sm : CMDiff ∞ (T% E₁)) {κ : M → ℝ} (hκ_sm : ContMDiff I 𝓘(ℝ) ∞ κ)
    (hE₁_cov : ∀ x ∈ W₀, ∀ u : TangentSpace I x,
      leviCivitaConnection I M E₁ x u = κ x • (u - inner ℝ u (E₁ x) • E₁ x))
    (hκ_orth : ∀ x ∈ W₀, ∀ u : TangentSpace I x,
      inner ℝ u (E₁ x) = 0 → mvfderiv I κ x u = 0)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [ConnectedSpace N] [IsManifold (𝓡 n) ∞ N]
    (gN : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : N ↦ TangentSpace (𝓡 n) y))
    {W : Opens M} {U₁ : Set M} {ε₀ : ℝ}
    (Ψ₀ : ((⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) × N) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 n), I⟯ W)
    (hWW₀ : W.carrier ⊆ W₀) (hU₁_open : IsOpen U₁) (hp₀_U₁ : p₀ ∈ U₁)
    (hIoo_le : ∀ t ∈ Ioo a b, t ∈ Ioo (-ε₀) ε₀)
    (hIoo_dom : ∀ t ∈ Ioo (-ε₀) ε₀, ∀ x ∈ U₁, (t, x) ∈ flowDomain E₁)
    (hΦ_on : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ flowOf E₁ p.1 p.2)
      (Ioo (-ε₀) ε₀ ×ˢ U₁))
    {y₀ : N} (hy₀_p₀ : (Ψ₀ (⟨0, ha, hb⟩, y₀)).val = p₀)
    (hΨ_zero_U₁ : ∀ y : N, (Ψ₀ (⟨0, ha, hb⟩, y)).val ∈ U₁)
    (hΨ_flow : ∀ (t : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) (y : N),
      (Ψ₀ (t, y)).val = flowOf E₁ t.val (Ψ₀ (⟨0, ha, hb⟩, y)).val)
    (hgN_inner : ∀ (y : N) (w₁ w₂ : TangentSpace (𝓡 n) y),
      gN.inner y w₁ w₂ =
        inner ℝ (mfderiv (𝓡 n) I (fun z : N ↦ (Ψ₀ (⟨0, ha, hb⟩, z)).val) y w₁)
          (mfderiv (𝓡 n) I (fun z : N ↦ (Ψ₀ (⟨0, ha, hb⟩, z)).val) y w₂))
    (horth : ∀ (t : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) (y : N) (w : TangentSpace (𝓡 n) y),
      inner ℝ (E₁ (Ψ₀ (t, y)).val)
        (mfderiv (𝓡 n) I (fun z : N ↦ (Ψ₀ (t, z)).val) y w) = 0) :
    ∃ (μ : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) → ℝ)
      (_ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ μ) (_ : ∀ t, 0 < μ t),
      μ ⟨0, ha, hb⟩ = 1 ∧
      (∀ (t : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) (y : N),
        mvfderiv 𝓘(ℝ, ℝ) μ t ((tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm 1) / μ t =
          κ (Ψ₀ (t, y)).val) ∧
      (∀ (t : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) (y : N) (w₁ w₂ : TangentSpace (𝓡 n) y),
        inner ℝ (mfderiv (𝓡 n) I (fun z : N ↦ (Ψ₀ (t, z)).val) y w₁)
            (mfderiv (𝓡 n) I (fun z : N ↦ (Ψ₀ (t, z)).val) y w₂) =
          μ t ^ 2 * gN.inner y w₁ w₂) := by
  classical
  let J : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  let ι_N : N → M := fun y ↦ (Ψ₀ (⟨0, ha, hb⟩, y)).val
  have hΨ_M_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) I ∞ (fun q : J × N ↦ (Ψ₀ q).val) :=
    (contMDiff_subtypeVal (n := ∞)).comp (Ψ₀.contMDiff (n := ∞))
  have hι_N_sm : ContMDiff (𝓡 n) I ∞ ι_N := hΨ_M_sm.comp (contMDiff_const.prodMk contMDiff_id)
  let κ₀ : ℝ → ℝ := fun t ↦ κ (flowOf E₁ t p₀)
  have hκ₀_sm : ContDiffOn ℝ ∞ κ₀ (Ioo a b) :=
    contMDiffOn_iff_contDiffOn.mp (hκ_sm.comp_contMDiffOn
      (hΦ_on.comp (contMDiffOn_id.prodMk contMDiffOn_const) fun t ht ↦ ⟨hIoo_le t ht, hp₀_U₁⟩))
  let μ₀ : ℝ → ℝ := fun r ↦ Real.exp (∫ u in (0 : ℝ)..r, κ₀ u)
  have hμ₀_deriv : ∀ r ∈ Ioo a b, HasDerivAt μ₀ (κ₀ r * μ₀ r) r := fun r hr ↦ by
    simpa only [μ₀, mul_comm] using (hasDerivAt_integral_of_contDiffOn ha hb hκ₀_sm hr).exp
  let μ : J → ℝ := fun t ↦ μ₀ t.val
  have hμ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ μ :=
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_integral_of_contDiffOn ha hb hκ₀_sm))
      |>.contMDiffOn.comp_contMDiff (contMDiff_subtypeVal (n := ∞)) fun t ↦ t.property
  have hμ_pos : ∀ t : J, 0 < μ t := fun _ ↦ Real.exp_pos _
  have hκ_slice : ∀ (t : J) (y : N), κ (Ψ₀ (t, y)).val = κ₀ t.val := fun t y ↦ by
    let f : N → ℝ := fun z ↦ κ (Ψ₀ (t, z)).val
    have hmf0 : ∀ z : N, mfderiv (𝓡 n) 𝓘(ℝ) f z = 0 := fun z ↦ by
      ext w
      have hdiff_sl : MDifferentiableAt (𝓡 n) I (fun z' : N ↦ (Ψ₀ (t, z')).val) z :=
        (hΨ_M_sm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) z
      change mvfderiv (𝓡 n) (κ ∘ fun z' : N ↦ (Ψ₀ (t, z')).val) z w = 0
      rw [mvfderiv_comp_apply z (hκ_sm.mdifferentiable (by simp) _) hdiff_sl w]
      refine hκ_orth _ (hWW₀ (Ψ₀ (t, z)).property) _ ?_
      rw [real_inner_comm]; exact horth t z w
    have hconst := ((hκ_sm.comp
      (hΨ_M_sm.comp (contMDiff_const.prodMk contMDiff_id))).mdifferentiable
      (by simp)).apply_eq_of_mfderiv_eq_zero hmf0 y y₀
    change κ (Ψ₀ (t, y)).val = κ (Ψ₀ (t, y₀)).val at hconst
    rw [hconst, hΨ_flow, hy₀_p₀]
  refine ⟨μ, hμ_sm, hμ_pos, by
      change Real.exp (∫ u in (0 : ℝ)..0, κ₀ u) = 1
      rw [intervalIntegral.integral_same, Real.exp_zero],
    fun t y ↦ ?_, fun t y w₁ w₂ ↦ ?_⟩
  · have hμ₀_d : DifferentiableAt ℝ μ₀ t.val := (hμ₀_deriv t.val t.property).differentiableAt
    have hsub_d : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ) t :=
      (contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp) _
    rw [show μ = μ₀ ∘ Subtype.val from rfl,
      mvfderiv_comp_apply t hμ₀_d.mdifferentiableAt hsub_d, mfderiv_subtype_val,
      mvfderiv_eq_fderiv, (hμ₀_deriv _ t.property).hasFDerivAt.fderiv]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    have hcast : NormedSpace.fromTangentSpace t.val
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm 1)) = 1 := by
      rw [tangentSpaceOpenEquiv_apply]; rfl
    rw [hcast, one_smul, show (μ₀ ∘ Subtype.val) t = μ t from rfl, hκ_slice t y]
    exact mul_div_cancel_right₀ _ (hμ_pos t).ne'
  · obtain ⟨γ₁, hγ₁0, hγ₁_sm, hγ₁_vel⟩ :=
      exists_contMDiffAt_curveVelocity_eq (n := ∞) y (BoundarylessManifold.isInteriorPoint) w₁
        (0 : ℝ)
    obtain ⟨γ₂, hγ₂0, hγ₂_sm, hγ₂_vel⟩ :=
      exists_contMDiffAt_curveVelocity_eq (n := ∞) y (BoundarylessManifold.isInteriorPoint) w₂
        (0 : ℝ)
    let γ₀ : ℝ → M := fun s' ↦ flowOf E₁ s' (ι_N y)
    let F₁ : ℝ → ℝ → M := fun r s' ↦ if r = 0 then γ₀ s' else flowOf E₁ s' (ι_N (γ₁ r))
    let F₂ : ℝ → ℝ → M := fun r s' ↦ if r = 0 then γ₀ s' else flowOf E₁ s' (ι_N (γ₂ r))
    have hF₁_eq : F₁ = fun r s' ↦ flowOf E₁ s' (ι_N (γ₁ r)) := funext fun r ↦ funext fun s' ↦ by
      by_cases hr : r = 0 <;> simp [F₁, γ₀, hr, hγ₁0]
    have hF₂_eq : F₂ = fun r s' ↦ flowOf E₁ s' (ι_N (γ₂ r)) := funext fun r ↦ funext fun s' ↦ by
      by_cases hr : r = 0 <;> simp [F₂, γ₀, hr, hγ₂0]
    let V₁ : ∀ s' : ℝ, TangentSpace I (γ₀ s') := fun s' ↦ curveVelocity I (fun r ↦ F₁ r s') 0
    let V₂ : ∀ s' : ℝ, TangentSpace I (γ₀ s') := fun s' ↦ curveVelocity I (fun r ↦ F₂ r s') 0
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hF_sm : ∀ (γ : ℝ → N), ContMDiffAt 𝓘(ℝ) (𝓡 n) ∞ γ 0 →
        ∀ s' ∈ Ioo a b,
          ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ flowOf E₁ z.2 (ι_N (γ z.1))) (0, s') :=
      fun γ hγ s' hs' ↦ by
        have h1 : ContMDiffAt 𝓘(ℝ) I 2 (ι_N ∘ γ) 0 :=
          ((hι_N_sm.contMDiffAt (x := γ 0)).of_le (by simp)).comp 0 (hγ.of_le (by simp))
        have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 ((ι_N ∘ γ) ∘ Prod.fst) (0, s') :=
          h1.comp (0, s')
            (contDiffAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), s')) (n := 2)).contMDiffAt
        have hsub : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) 2
            (fun z : ℝ × ℝ ↦ (z.2, ι_N (γ z.1))) (0, s') :=
          (contDiffAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
            (p := ((0 : ℝ), s')) (n := 2)).contMDiffAt.prodMk hcomp
        exact ((hΦ_on.of_le (by simp)).contMDiffAt ((isOpen_Ioo.prod hU₁_open).mem_nhds
          ⟨hIoo_le s' hs', hΨ_zero_U₁ (γ 0)⟩)).comp (0, s') hsub
    have hF₁_sm : ∀ s' ∈ Ioo a b,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F₁ z.1 z.2) (0, s') := fun s' hs' ↦ by
      rw [hF₁_eq]; exact hF_sm γ₁ hγ₁_sm s' hs'
    have hF₂_sm : ∀ s' ∈ Ioo a b,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F₂ z.1 z.2) (0, s') := fun s' hs' ↦ by
      rw [hF₂_eq]; exact hF_sm γ₂ hγ₂_sm s' hs'
    have hslice_d : ∀ (t' : J),
        MDifferentiableAt (𝓡 n) I (fun z : N ↦ (Ψ₀ (t', z)).val) y := fun t' ↦
      (hΨ_M_sm.comp (contMDiff_const (c := t') |>.prodMk contMDiff_id)).mdifferentiable (by simp) y
    have hE₁_cast {x₁ x₂ : M} (hx : x₁ = x₂) :
        tangentSpaceCastModel I x₁ (E₁ x₁) = tangentSpaceCastModel I x₂ (E₁ x₂) := by subst hx; rfl
    have hV_orth : ∀ (γ : ℝ → N) (F : ℝ → ℝ → M)
        (hF_eq : F = fun r s' ↦ flowOf E₁ s' (ι_N (γ r))) (hF_0 : ∀ s', F 0 s' = γ₀ s')
        (hγ0 : γ 0 = y) (hγ_sm : ContMDiffAt 𝓘(ℝ) (𝓡 n) ∞ γ 0)
        {w : TangentSpace (𝓡 n) y} (hγ_vel : curveVelocity (𝓡 n) γ 0 = w),
        ∀ s' ∈ Ioo a b, inner ℝ (E₁ (γ₀ s')) (curveVelocity I (fun r ↦ F r s') 0) = 0 := by
      intro γ F hF_eq hF_0 hγ0 hγ_sm w hγ_vel s' hs'
      have hcast := curveVelocity_cast_eq_of_eq (c := fun r ↦ F r s') rfl HEq.rfl
        (funext fun r ↦ by rw [hF_eq]; exact (hΨ_flow ⟨s', hs'⟩ (γ r)).symm)
        (hslice_d ⟨s', hs'⟩) hγ0 hγ_sm hγ_vel
      have hpt : F 0 s' = (Ψ₀ (⟨s', hs'⟩, y)).val := hF_0 s' ▸ (hΨ_flow ⟨s', hs'⟩ y).symm
      rw [← hF_0 s', inner_eq_of_cast_eq hpt (hE₁_cast hpt) hcast]; exact horth ⟨s', hs'⟩ y w
    have hF₁_0 : ∀ s', F₁ 0 s' = γ₀ s' := fun s' ↦ by rw [hF₁_eq]; dsimp only; rw [hγ₁0]
    have hF₂_0 : ∀ s', F₂ 0 s' = γ₀ s' := fun s' ↦ by rw [hF₂_eq]; dsimp only; rw [hγ₂0]
    have hV₁_orth := hV_orth γ₁ F₁ hF₁_eq hF₁_0 hγ₁0 hγ₁_sm hγ₁_vel
    have hV₂_orth := hV_orth γ₂ F₂ hF₂_eq hF₂_0 hγ₂0 hγ₂_sm hγ₂_vel
    have hE₁_1 : CMDiff 1 (T% E₁) := hE₁_sm.of_le (by simp)
    have hderiv_inner : ∀ s' ∈ Ioo a b,
        HasDerivAt (fun r ↦ inner ℝ (V₁ r) (V₂ r))
          (2 * κ₀ s' * inner ℝ (V₁ s') (V₂ s')) s' := fun s' hs' ↦ by
      have hγ₀_d : MDifferentiableAt 𝓘(ℝ) I γ₀ s' :=
        mdifferentiableAt_flowOf hE₁_1 (hIoo_dom s' (hIoo_le s' hs') (ι_N y) (hΨ_zero_U₁ y))
      have hc₁ : ∀ᶠ r in 𝓝 (0 : ℝ), curveVelocity I (F₁ r) s' = E₁ (F₁ r s') := by
        rw [hF₁_eq]; exact Eventually.of_forall fun r ↦
          curveVelocity_flowOf hE₁_1 (hIoo_dom s' (hIoo_le s' hs') (ι_N (γ₁ r)) (hΨ_zero_U₁ (γ₁ r)))
      have hc₂ : ∀ᶠ r in 𝓝 (0 : ℝ), curveVelocity I (F₂ r) s' = E₁ (F₂ r s') := by
        rw [hF₂_eq]; exact Eventually.of_forall fun r ↦
          curveVelocity_flowOf hE₁_1 (hIoo_dom s' (hIoo_le s' hs') (ι_N (γ₂ r)) (hΨ_zero_U₁ (γ₂ r)))
      have hprod := hasDerivAt_inner_variation_of_integralCurve (funext hF₁_0) (funext hF₂_0)
        V₁ V₂ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) hγ₀_d (hF₁_sm s' hs') (hF₂_sm s' hs')
        ((hE₁_sm _).mdifferentiableAt (by simp)) hc₁ hc₂
      have hγ₀W₀ : γ₀ s' ∈ W₀ := by
        rw [show γ₀ s' = (Ψ₀ (⟨s', hs'⟩, y)).val from (hΨ_flow ⟨s', hs'⟩ y).symm]
        exact hWW₀ (Ψ₀ (⟨s', hs'⟩, y)).property
      have hκ_eq : κ (γ₀ s') = κ₀ s' := by
        rw [show γ₀ s' = (Ψ₀ (⟨s', hs'⟩, y)).val from (hΨ_flow ⟨s', hs'⟩ y).symm]
        exact hκ_slice ⟨s', hs'⟩ y
      have ho₁ : inner ℝ (V₁ s') (E₁ (γ₀ s')) = 0 := by rw [real_inner_comm]; exact hV₁_orth s' hs'
      have ho₂ : inner ℝ (V₂ s') (E₁ (γ₀ s')) = 0 := by rw [real_inner_comm]; exact hV₂_orth s' hs'
      rw [hE₁_cov _ hγ₀W₀ (V₁ s'), hE₁_cov _ hγ₀W₀ (V₂ s'), hκ_eq, ho₁, zero_smul, sub_zero,
        ho₂, zero_smul, sub_zero, real_inner_smul_left, real_inner_smul_right] at hprod
      refine hprod.congr_deriv (by ring)
    have hconst_inv : ∀ s' ∈ Ioo a b,
        HasDerivAt (fun r ↦ (μ₀ r)⁻¹ ^ 2 * inner ℝ (V₁ r) (V₂ r)) 0 s' := fun s' hs' ↦ by
      have hμ_inv := (hμ₀_deriv s' hs').inv (Real.exp_ne_zero _)
      refine ((hμ_inv.pow 2).mul (hderiv_inner s' hs')).congr_deriv ?_
      have hne : μ₀ s' ≠ 0 := Real.exp_ne_zero _
      dsimp only [Pi.pow_apply, Pi.inv_apply]
      norm_num; field_simp [hne]; ring
    have heq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s' hs' ↦ (hconst_inv s' hs').differentiableAt.differentiableWithinAt)
      (fun s' hs' ↦ (hconst_inv s' hs').deriv) t.property ⟨ha, hb⟩
    have hV_at_0 : inner ℝ (V₁ 0) (V₂ 0) = gN.inner y w₁ w₂ := by
      have hdiff0 : MDifferentiableAt (𝓡 n) I ι_N y := hι_N_sm.mdifferentiable (by simp) y
      rw [inner_eq_of_cast_eq (flowOf_zero E₁ _)
        (curveVelocity_cast_eq_of_eq (c := fun r ↦ F₁ r 0) (v := V₁ 0) (hF₁_0 0) HEq.rfl
          (funext fun r ↦ by rw [hF₁_eq]; exact flowOf_zero E₁ _) hdiff0 hγ₁0 hγ₁_sm hγ₁_vel)
        (curveVelocity_cast_eq_of_eq (c := fun r ↦ F₂ r 0) (v := V₂ 0) (hF₂_0 0) HEq.rfl
          (funext fun r ↦ by rw [hF₂_eq]; exact flowOf_zero E₁ _) hdiff0 hγ₂0 hγ₂_sm hγ₂_vel),
        ← hgN_inner y w₁ w₂]
    have hV_t_inner :
        inner ℝ (V₁ t.val) (V₂ t.val) =
          inner ℝ (mfderiv (𝓡 n) I (fun z : N ↦ (Ψ₀ (t, z)).val) y w₁)
            (mfderiv (𝓡 n) I (fun z : N ↦ (Ψ₀ (t, z)).val) y w₂) :=
      inner_eq_of_cast_eq (hΨ_flow t y).symm
        (curveVelocity_cast_eq_of_eq (c := fun r ↦ F₁ r t.val) (v := V₁ t.val) (hF₁_0 t.val)
          HEq.rfl (funext fun r ↦ by rw [hF₁_eq]; exact (hΨ_flow t (γ₁ r)).symm)
          (hslice_d t) hγ₁0 hγ₁_sm hγ₁_vel)
        (curveVelocity_cast_eq_of_eq (c := fun r ↦ F₂ r t.val) (v := V₂ t.val) (hF₂_0 t.val)
          HEq.rfl (funext fun r ↦ by rw [hF₂_eq]; exact (hΨ_flow t (γ₂ r)).symm)
          (hslice_d t) hγ₂0 hγ₂_sm hγ₂_vel)
    have hμ0_val : μ₀ 0 = 1 := by
      change Real.exp (∫ u in (0 : ℝ)..0, κ₀ u) = 1
      rw [intervalIntegral.integral_same, Real.exp_zero]
    rw [hμ0_val, inv_one, one_pow, one_mul, hV_at_0] at heq
    have hmul := congrArg (fun z : ℝ ↦ μ₀ t.val ^ 2 * z) heq
    have hne : μ₀ t.val ≠ 0 := Real.exp_ne_zero _
    rw [show μ₀ t.val ^ 2 * ((μ₀ t.val)⁻¹ ^ 2 * inner ℝ (V₁ t.val) (V₂ t.val)) =
        inner ℝ (V₁ t.val) (V₂ t.val) by field_simp [hne], hV_t_inner] at hmul
    exact hmul

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private def warpedProdDiffeo {n : ℕ} {J : Opens ℝ} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {W : Opens M}
    (gW_prod : ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (ℝ × EuclideanSpace ℝ (Fin n)) (fun p : J × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) p))
    (gW_M : ContMDiffRiemannianMetric I ∞ E (fun x : W ↦ TangentSpace I x))
    (Ψ₀ : (J × N) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 n), I⟯ W) :
    WithMetric gW_prod ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 n), I⟯ WithMetric gW_M where
  toFun q := WithMetric.toWithMetric gW_M (Ψ₀ q.ofWithMetric)
  invFun x := WithMetric.toWithMetric gW_prod (Ψ₀.symm x.ofWithMetric)
  left_inv q := by simp [WithMetric.toWithMetric_ofWithMetric]
  right_inv x := by simp [WithMetric.toWithMetric_ofWithMetric]
  contMDiff_toFun := WithMetric.contMDiff_toWithMetric.comp
    ((Ψ₀.contMDiff (n := ∞)).comp WithMetric.contMDiff_ofWithMetric)
  contMDiff_invFun := WithMetric.contMDiff_toWithMetric.comp
    ((Ψ₀.symm.contMDiff (n := ∞)).comp WithMetric.contMDiff_ofWithMetric)

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem warpedProdDiffeo_inner_mfderiv [FiniteDimensional ℝ E]
    {n : ℕ} {E₁ : Π x : M, TangentSpace I x}
    {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {J : Opens ℝ}
    (g₁ : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun t : J ↦ TangentSpace 𝓘(ℝ, ℝ) t))
    (hg₁ : ∀ (t : J) (u v : TangentSpace 𝓘(ℝ, ℝ) t),
      g₁.inner t u v = tangentSpaceCastModel 𝓘(ℝ, ℝ) t u * tangentSpaceCastModel 𝓘(ℝ, ℝ) t v)
    (gN : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : N ↦ TangentSpace (𝓡 n) y))
    (μ : J → ℝ) {W : Opens M}
    (gW_prod : ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (ℝ × EuclideanSpace ℝ (Fin n)) (fun p : J × N ↦
        TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) p))
    (hgW_prod : ∀ (q : WithMetric gW_prod) (v₁ v₂ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) q),
      let cast_v := fun v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) q ↦
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) WithMetric.ofWithMetric q v
      inner ℝ v₁ v₂ =
        g₁.inner q.ofWithMetric.1
            (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) q.ofWithMetric (cast_v v₁)).1
            (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) q.ofWithMetric (cast_v v₂)).1 +
          μ q.ofWithMetric.1 ^ 2 *
            gN.inner q.ofWithMetric.2
              (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) q.ofWithMetric (cast_v v₁)).2
              (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) q.ofWithMetric (cast_v v₂)).2)
    (gW_M : ContMDiffRiemannianMetric I ∞ E (fun x : W ↦ TangentSpace I x))
    (hgW_M : ∀ (x : W) (u v : TangentSpace I x),
      gW_M.inner x u v = inner ℝ (mfderiv I I Subtype.val x u) (mfderiv I I Subtype.val x v))
    (Ψ₀ : (J × N) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 n), I⟯ W)
    (hE₁_norm_Ψ : ∀ p : J × N, ‖E₁ (Ψ₀ p).val‖ = 1)
    (Φ_diffeo : WithMetric gW_prod ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 n), I⟯ WithMetric gW_M)
    (hΦ_val : ∀ q, (Φ_diffeo q).ofWithMetric.val = (Ψ₀ q.ofWithMetric).val)
    (hΨ_M_fst : ∀ (t : J) (y : N) (s₁ : TangentSpace 𝓘(ℝ, ℝ) t),
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I (Subtype.val ∘ Ψ₀) (t, y)
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (t, y)).symm (s₁, 0)) =
        (tangentSpaceCastModel 𝓘(ℝ, ℝ) t s₁) • E₁ (Ψ₀ (t, y)).val)
    (horth : ∀ (t : J) (y : N) (w : TangentSpace (𝓡 n) y),
      inner ℝ (E₁ (Ψ₀ (t, y)).val) (mfderiv (𝓡 n) I (fun z : N ↦ (Ψ₀ (t, z)).val) y w) = 0)
    (hvert_inner : ∀ (t : J) (y : N) (w₁ w₂ : TangentSpace (𝓡 n) y),
      inner ℝ (mfderiv (𝓡 n) I (fun z : N ↦ (Ψ₀ (t, z)).val) y w₁)
          (mfderiv (𝓡 n) I (fun z : N ↦ (Ψ₀ (t, z)).val) y w₂) =
        μ t ^ 2 * gN.inner y w₁ w₂)
    (q : WithMetric gW_prod) (v₁ v₂ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) q) :
    inner ℝ (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Φ_diffeo q v₁)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Φ_diffeo q v₂) =
      inner ℝ v₁ v₂ := by
  let Ψ_M : J × N → M := Subtype.val ∘ Ψ₀
  have hΨ_M_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) I ∞ Ψ_M :=
    (contMDiff_subtypeVal (n := ∞)).comp (Ψ₀.contMDiff (n := ∞))
  have hΨ_M_snd : ∀ (t : J) (y : N) (w : TangentSpace (𝓡 n) y),
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Ψ_M (t, y)
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (t, y)).symm (0, w)) =
        mfderiv (𝓡 n) I (fun z : N ↦ (Ψ₀ (t, z)).val) y w := by
    intro t y w
    let f₂ : N → J × N := fun z ↦ (t, z)
    have hf₂ : HasMFDerivAt (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) f₂ y
        ((0 : TangentSpace (𝓡 n) y →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t).prod
          (ContinuousLinearMap.id ℝ _)) := (hasMFDerivAt_const t y).prodMk (hasMFDerivAt_id y)
    have hf₂_eq : mfderiv (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) f₂ y w =
        (tangentSpaceProdEquiv (t, y)).symm (0, w) := by
      rw [hf₂.mfderiv, tangentSpaceProdEquiv_symm_apply]; rfl
    rw [← hf₂_eq, ← mfderiv_comp_apply y (hΨ_M_sm.mdifferentiable (by simp) (t, y))
      hf₂.mdifferentiableAt]; rfl
  refine ((WithMetric.inner_def (Φ_diffeo q) _ _).trans (hgW_M _ _ _)).trans ?_
  have hsub := (contMDiff_subtypeVal (I := I) (U := W) (n := ∞)).mdifferentiable
    (by simp) (Φ_diffeo q).ofWithMetric
  have hof_tgt := (WithMetric.contMDiff_ofWithMetric (g := gW_M) (k := ∞)).mdifferentiable
    (by simp) (Φ_diffeo q)
  have hdiff_Φ := Φ_diffeo.contMDiff.mdifferentiable (by simp) q
  have hdiff_Ψ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 n)) I Ψ_M q.ofWithMetric :=
    hΨ_M_sm.mdifferentiable (by simp) q.ofWithMetric
  have hdiff_of := (WithMetric.contMDiff_ofWithMetric (g := gW_prod) (k := ∞)).mdifferentiable
    (by simp) q
  let p := q.ofWithMetric
  let cast_v (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) q) : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) p :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) WithMetric.ofWithMetric q v
  have hdv (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) q) :
      tangentSpaceCastModel I ((Φ_diffeo q).ofWithMetric : M)
          (mfderiv I I Subtype.val (Φ_diffeo q).ofWithMetric
            (mfderiv I I WithMetric.ofWithMetric (Φ_diffeo q)
              (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Φ_diffeo q v))) =
        tangentSpaceCastModel I (Ψ_M p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Ψ_M p (cast_v v)) := by
    have c1 := (mfderiv_comp_apply (I := I) (I' := I) (I'' := I) (Φ_diffeo q) hsub hof_tgt
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Φ_diffeo q v)).symm
    have c2 := (mfderiv_comp_apply (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) (I' := I) (I'' := I)
      q (hsub.comp (Φ_diffeo q) hof_tgt) hdiff_Φ v).symm
    have c3 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) (I' := 𝓘(ℝ, ℝ).prod (𝓡 n)) (I'' := I)
      q hdiff_Ψ hdiff_of v
    have h_cast : ∀ (f₁ f₂ : WithMetric gW_prod → M), f₁ = f₂ →
        tangentSpaceCastModel I (f₁ q) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I f₁ q v) =
          tangentSpaceCastModel I (f₂ q) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I f₂ q v) := by
      intro f₁ f₂ hf; subst hf; rfl
    exact (congrArg (tangentSpaceCastModel I _) (c1.trans c2)).trans
      ((h_cast _ _ (funext hΦ_val)).trans (congrArg (tangentSpaceCastModel I _) c3))
  rw [inner_eq_of_cast_eq (hΦ_val q) (hdv v₁) (hdv v₂)]
  set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) p
  have hw (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) q) :
      cast_v v = e.symm ((e (cast_v v)).1, 0) + e.symm (0, (e (cast_v v)).2) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]; exact (e.symm_apply_apply _).symm
  have hp_eq : p = (p.1, p.2) := Prod.ext rfl rfl
  have h_comm : inner ℝ ((mfderiv (𝓡 n) I (fun z : N ↦ (Ψ₀ (p.1, z)).val) p.2) (e (cast_v v₁)).2)
      (E₁ (Ψ₀ (p.1, p.2)).val) = 0 := by rw [real_inner_comm]; exact horth p.1 p.2 _
  rw [hw v₁, hw v₂, hp_eq, map_add, map_add, hΨ_M_fst p.1 p.2, hΨ_M_snd p.1 p.2,
    hΨ_M_fst p.1 p.2, hΨ_M_snd p.1 p.2, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hE₁_norm_Ψ (p.1, p.2), one_pow, mul_one, real_inner_smul_left, horth p.1 p.2,
    mul_zero, real_inner_smul_right, h_comm, mul_zero, hvert_inner p.1 p.2, add_zero, zero_add,
    hgW_prod q v₁ v₂, hg₁]

end MainHelpers

/-- **Local warped-product reconstruction from a unit umbilic foliation**:
on a smooth finite-dimensional Hausdorff boundaryless $(n + 1)$-dimensional Riemannian manifold
$(M, g)$, if $E_1$ is a smooth unit vector field on an open neighborhood $W_0$ of $p_0$ satisfying
the umbilic covariant-derivative law $\nabla_u E_1 = \kappa (u - \langle u, E_1 \rangle E_1)$ and
$d\kappa(u) = 0$ for all $u \perp E_1$, then near $p_0$ there exist an open interval
$J = (a, b) \ni 0$, a connected smooth $n$-dimensional Hausdorff Riemannian manifold $(N, g_N)$, a
smooth positive warping function $\mu : J \to (0, \infty)$ with $\mu(0) = 1$, an open neighborhood
$W \subseteq W_0$ of $p_0$, and a smooth Riemannian isometry
$\Phi : J \times_\mu N \xrightarrow{\sim} W$ mapping $(0, y_0)$ to $p_0$, mapping $\partial_t$ to
$E_1$, and satisfying $\mu'(t)/\mu(t) = \kappa(\Phi(t, y))$. -/
theorem exists_local_warpedProduct_of_unit_umbilic_foliation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {p₀ : M} {W₀ : Set M} (hW₀ : IsOpen W₀) (hp₀ : p₀ ∈ W₀)
    {E₁ : Π x : M, TangentSpace I x} (hE₁_sm : CMDiff ∞ (T% E₁))
    {κ : M → ℝ} (hκ_sm : ContMDiff I 𝓘(ℝ) ∞ κ)
    (hE₁_norm : ∀ x ∈ W₀, ‖E₁ x‖ = 1)
    (hE₁_cov : ∀ x ∈ W₀, ∀ u : TangentSpace I x,
      leviCivitaConnection I M E₁ x u = κ x • (u - inner ℝ u (E₁ x) • E₁ x))
    (hκ_orth : ∀ x ∈ W₀, ∀ u : TangentSpace I x,
      inner ℝ u (E₁ x) = 0 → mvfderiv I κ x u = 0) :
    ∃ (a b : ℝ) (ha : a < 0) (hb : 0 < b)
      (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 n) ∞ N)
      (gN : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (μ : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) → ℝ)
      (hμ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ μ) (hμ_pos : ∀ t, 0 < μ t) (W : Opens M)
      (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I
        (WithMetric ((contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞)
          (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)).warpedProdTangentSpace
          μ hμ_sm (fun t ↦ (hμ_pos t).ne') gN))
        (WithMetric (contMDiffRiemannianMetricOpen (I := I) (n := ∞) W))),
      p₀ ∈ W ∧ W.carrier ⊆ W₀ ∧ μ ⟨0, ha, hb⟩ = 1 ∧
      (∃ y₀ : N, (Φ { ofWithMetric := (⟨0, ha, hb⟩, y₀) }).ofWithMetric.val = p₀) ∧
      ∀ q,
        (Φ q).ofWithMetric.val ∈ W₀ ∧
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I (Subtype.val ∘ WithMetric.ofWithMetric ∘ Φ) q
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) q.ofWithMetric).symm
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.ofWithMetric.1).symm 1, 0)) =
          E₁ ((Φ q).ofWithMetric.val) ∧
        mvfderiv 𝓘(ℝ, ℝ) μ q.ofWithMetric.1
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.ofWithMetric.1).symm 1) / μ q.ofWithMetric.1 =
          κ ((Φ q).ofWithMetric.val) := by
  classical
  obtain ⟨a, b, ha, hb, N, hTN, hCN, hT2N, hConn, hManN, gN, W, U₁, ε₀, Ψ₀,
      hp₀W, hWW₀, hU₁_open, hp₀_U₁, _, hIoo_le, hIoo_dom, hΦ_on, ⟨y₀, hy₀_p₀⟩,
      hΨ_zero_U₁, hΨ_flow, hgN_inner, hΨ_M_fst, horth⟩ :=
    exists_flow_chart_diffeo hdim hW₀ hp₀ hE₁_sm hE₁_norm hE₁_cov
  obtain ⟨μ, hμ_sm, hμ_pos, hμ₀_one, hμ_log_deriv, hvert_inner⟩ :=
    exists_warping_and_vertical_metric hE₁_sm hκ_sm hE₁_cov hκ_orth ha hb gN Ψ₀
      hWW₀ hU₁_open hp₀_U₁ hIoo_le hIoo_dom hΦ_on hy₀_p₀ hΨ_zero_U₁ hΨ_flow hgN_inner horth
  let gJ := contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞)
    (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)
  let gW_prod := gJ.warpedProdTangentSpace μ hμ_sm (fun t ↦ (hμ_pos t).ne') gN
  let gW_M := contMDiffRiemannianMetricOpen (I := I) (n := ∞) W
  have hg₁ (t : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) (u v : TangentSpace 𝓘(ℝ, ℝ) t) :
      gJ.inner t u v = tangentSpaceCastModel 𝓘(ℝ, ℝ) t u * tangentSpaceCastModel 𝓘(ℝ, ℝ) t v := by
    rw [contMDiffRiemannianMetricOpen_inner]
    change inner ℝ (tangentSpaceCastModel 𝓘(ℝ, ℝ) t.val (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t u))
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) t.val (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t v)) = _
    rw [tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_apply, RCLike.inner_apply,
      conj_trivial, mul_comm]; rfl
  have hgW_M (x : W) (u v : TangentSpace I x) :
      gW_M.inner x u v = inner ℝ (mfderiv I I Subtype.val x u) (mfderiv I I Subtype.val x v) := by
    rw [contMDiffRiemannianMetricOpen_inner, mfderiv_subtype_val]
    simp only [ContinuousLinearEquiv.coe_coe]; rfl
  let Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (WithMetric gW_prod) (WithMetric gW_M) :=
    { toDiffeomorph := warpedProdDiffeo gW_prod gW_M Ψ₀
      inner_mfderiv' := fun q v₁ v₂ ↦
        warpedProdDiffeo_inner_mfderiv gJ hg₁ gN μ gW_prod
          (inner_withMetric_warpedProd_eq gJ gN μ hμ_sm (fun t ↦ (hμ_pos t).ne')) gW_M hgW_M Ψ₀
          (fun p ↦ hE₁_norm _ (hWW₀ (Ψ₀ p).property)) (warpedProdDiffeo gW_prod gW_M Ψ₀)
            (fun _ ↦ rfl)
          hΨ_M_fst horth hvert_inner q v₁ v₂ }
  refine ⟨a, b, ha, hb, N, hTN, hCN, hT2N, hConn, hManN, gN, μ, hμ_sm, hμ_pos, W, Φ,
    hp₀W, hWW₀, hμ₀_one, ⟨y₀, by change (Ψ₀ (⟨0, ha, hb⟩, y₀)).val = p₀; exact hy₀_p₀⟩, fun q ↦ ?_⟩
  refine ⟨hWW₀ (Ψ₀ q.ofWithMetric).property, ?_, hμ_log_deriv q.ofWithMetric.1 q.ofWithMetric.2⟩
  let w_arg : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) q :=
    (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) q.ofWithMetric).symm
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.ofWithMetric.1).symm 1, 0)
  have hcomp_mf := mfderiv_comp_apply q
    (((contMDiff_subtypeVal (n := ∞)).comp (Ψ₀.contMDiff (n := ∞))).mdifferentiable (by simp)
      q.ofWithMetric)
    ((WithMetric.contMDiff_ofWithMetric (k := ∞)).mdifferentiable (by simp) q) w_arg
  change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I ((Subtype.val ∘ ⇑Ψ₀) ∘ WithMetric.ofWithMetric) q w_arg =
    E₁ (Ψ₀ q.ofWithMetric).val
  rw [hcomp_mf, WithMetric.mfderiv_ofWithMetric_apply]
  have h1 := hΨ_M_fst q.ofWithMetric.1 q.ofWithMetric.2
    ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.ofWithMetric.1).symm 1)
  simp only [ContinuousLinearEquiv.apply_symm_apply, one_smul] at h1; convert h1

end MainTheorem

/-! ### 4. Concrete non-flat curved witness on `ℝ² \ {0}` -/

section PuncturedPlaneWitness

open scoped TauCeti

/-- The punctured Euclidean plane `ℝ² \ {0}` as an open submanifold of
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def puncturedEuclideanPlane : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 2) | x ≠ 0}, isOpen_ne⟩

/-- Definitional unfolding of `puncturedEuclideanPlane`. -/
theorem puncturedEuclideanPlane_def :
    puncturedEuclideanPlane = ⟨{x : EuclideanSpace ℝ (Fin 2) | x ≠ 0}, isOpen_ne⟩ := rfl

/-- Membership characterization for `puncturedEuclideanPlane`. -/
@[simp, grind =] theorem mem_puncturedEuclideanPlane_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ puncturedEuclideanPlane ↔ x ≠ 0 := Iff.rfl

/-- The unit radial vector field `E₁(x) = ‖x‖⁻¹ • x` on `puncturedEuclideanPlane`. -/
@[expose] def radialUnitField (x : puncturedEuclideanPlane) : TangentSpace (𝓡 2) x :=
  (tangentSpaceCastModel (𝓡 2) x).symm (‖x.val‖⁻¹ • x.val)

/-- Definitional unfolding of `radialUnitField`. -/
theorem radialUnitField_def (x : puncturedEuclideanPlane) :
    radialUnitField x = (tangentSpaceCastModel (𝓡 2) x).symm (‖x.val‖⁻¹ • x.val) := rfl

/-- Model-space reading of `radialUnitField`. -/
@[simp] theorem tangentSpaceCastModel_radialUnitField (x : puncturedEuclideanPlane) :
    tangentSpaceCastModel (𝓡 2) x (radialUnitField x) = ‖x.val‖⁻¹ • x.val := rfl

/-- The radial mean-curvature function `κ(x) = ‖x‖⁻¹` on `puncturedEuclideanPlane`. -/
@[expose] def radialMeanCurvature (x : puncturedEuclideanPlane) : ℝ := ‖x.val‖⁻¹

/-- Definitional unfolding of `radialMeanCurvature`. -/
theorem radialMeanCurvature_def (x : puncturedEuclideanPlane) :
    radialMeanCurvature x = ‖x.val‖⁻¹ := rfl

/-- Evaluation of `radialMeanCurvature`. -/
@[simp] theorem radialMeanCurvature_apply (x : puncturedEuclideanPlane) :
    radialMeanCurvature x = ‖x.val‖⁻¹ := rfl

private def radialUnitAmbient (z : EuclideanSpace ℝ (Fin 2)) : TangentSpace (𝓡 2) z :=
  (tangentSpaceCastModel (𝓡 2) z).symm (‖z‖⁻¹ • z)

private theorem isLocalRiemannianIsometry_puncturedPlane_val :
    IsLocalRiemannianIsometry (𝓡 2) (𝓡 2)
      (Subtype.val : puncturedEuclideanPlane → EuclideanSpace ℝ (Fin 2)) where
  contMDiff := contMDiff_subtypeVal
  isInvertible_mfderiv x := ⟨tangentSpaceOpenEquiv (I := 𝓡 2) x, (mfderiv_subtype_val x).symm⟩
  inner_mfderiv x v w := by
    rw [mfderiv_subtype_val]; symm; exact inner_tangentSpace_open puncturedEuclideanPlane x v w

private theorem radialUnitField_eq_mpullback :
    radialUnitField =
      VectorField.mpullback (𝓡 2) (𝓡 2) Subtype.val radialUnitAmbient := funext fun y ↦ by
  apply isLocalRiemannianIsometry_puncturedPlane_val.mfderiv_injective y
  rw [isLocalRiemannianIsometry_puncturedPlane_val.mfderiv_apply_mpullback, mfderiv_subtype_val]
  simp only [ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply]; rfl

private theorem hasFDerivAt_radialNorm {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    HasFDerivAt (norm : EuclideanSpace ℝ (Fin 2) → ℝ) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hsqrt := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (‖y‖ ^ 2)) = norm from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq (norm_nonneg z)] at hsqrt
  refine hsqrt.congr_fderiv ?_; ext u
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz; field_simp [hnz]

private theorem hasFDerivAt_radialMeanCurvature {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹)
      (-(‖z‖ ^ 2)⁻¹ • (‖z‖⁻¹ • innerSL ℝ z)) z := by
  refine ((hasDerivAt_inv (norm_ne_zero_iff.mpr hz)).comp_hasFDerivAt z
    (hasFDerivAt_radialNorm hz)).congr_fderiv ?_
  ext u; simp only [smul_apply, smul_eq_mul, neg_mul]

private theorem hasFDerivAt_radialUnitAmbient {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    HasFDerivAt (radialUnitAmbient : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (‖z‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (-(‖z‖ ^ 2)⁻¹ • (‖z‖⁻¹ • innerSL ℝ z)).smulRight z) z :=
  HasFDerivAt.smul (hasFDerivAt_radialMeanCurvature hz) (hasFDerivAt_id z)

/-- `radialUnitField` is `C^∞` on `puncturedEuclideanPlane`. -/
theorem contMDiff_radialUnitField : CMDiff ∞ (T% radialUnitField) := fun x ↦ by
  have hcd : ContDiffAt ℝ ∞
      (radialUnitAmbient : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x.val :=
    ((contDiffAt_norm ℝ x.property).inv (norm_ne_zero_iff.mpr x.property)).smul contDiffAt_id
  rw [radialUnitField_eq_mpullback]
  exact ContMDiffAt.mpullback_vectorField_preimage (contMDiffAt_vectorSpace_iff_contDiffAt.mpr hcd)
    isLocalRiemannianIsometry_puncturedPlane_val.contMDiff.contMDiffAt
    (isLocalRiemannianIsometry_puncturedPlane_val.isInvertible_mfderiv x) (by simp)

/-- `radialMeanCurvature` is `C^∞` on `puncturedEuclideanPlane`. -/
theorem contMDiff_radialMeanCurvature : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ radialMeanCurvature := fun x ↦
  (contMDiffAt_iff_contDiffAt.mpr
    ((contDiffAt_norm ℝ x.property).inv (norm_ne_zero_iff.mpr x.property))).comp x
    (contMDiff_subtypeVal (n := ∞)).contMDiffAt

/-- `radialUnitField` has unit Riemannian norm everywhere on `puncturedEuclideanPlane`. -/
theorem norm_radialUnitField (x : puncturedEuclideanPlane) : ‖radialUnitField x‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_tangentSpace_open]
  simp only [tangentSpaceOpenEquiv_apply]
  have hsq : inner ℝ (‖x.val‖⁻¹ • x.val) (‖x.val‖⁻¹ • x.val) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property), one_pow]
  change Real.sqrt (inner ℝ (‖x.val‖⁻¹ • x.val) (‖x.val‖⁻¹ • x.val)) = 1
  rw [hsq, Real.sqrt_one]

/-- Umbilic covariant-derivative law on `puncturedEuclideanPlane`. -/
theorem leviCivitaConnection_radialUnitField (x : puncturedEuclideanPlane)
    (u : TangentSpace (𝓡 2) x) :
    leviCivitaConnection (𝓡 2) puncturedEuclideanPlane radialUnitField x u =
      radialMeanCurvature x • (u - inner ℝ u (radialUnitField x) • radialUnitField x) := by
  let _ : IsManifold (𝓡 2) 2 puncturedEuclideanPlane := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun y : puncturedEuclideanPlane ↦ TangentSpace (𝓡 2) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let hiso := isLocalRiemannianIsometry_puncturedPlane_val
  have hY : MDiffAt (T% radialUnitAmbient) x.val :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.2
      (hasFDerivAt_radialUnitAmbient x.property).differentiableAt
  apply hiso.mfderiv_injective x
  rw [radialUnitField_eq_mpullback, hiso.mfderiv_leviCivitaConnection_mpullback hY u,
    mfderiv_subtype_val]
  simp only [ContinuousLinearEquiv.coe_coe]
  apply (tangentSpaceCastModel (𝓡 2) x.val).injective
  let u' := tangentSpaceCastModel (𝓡 2) x.val (tangentSpaceOpenEquiv (I := 𝓡 2) x u)
  have hcov_amb := leviCivitaConnection_eq_fderiv_model_space (F := EuclideanSpace ℝ (Fin 2))
    (V := radialUnitAmbient) (hasFDerivAt_radialUnitAmbient x.property).differentiableAt u'
  rw [show (tangentSpaceCastModel (𝓡 2) x.val).symm u' = tangentSpaceOpenEquiv (I := 𝓡 2) x u
      from rfl, (hasFDerivAt_radialUnitAmbient x.property).fderiv] at hcov_amb
  have hlhs : tangentSpaceCastModel (𝓡 2) x.val (leviCivitaConnection (𝓡 2)
      (EuclideanSpace ℝ (Fin 2)) radialUnitAmbient x.val (tangentSpaceOpenEquiv (I := 𝓡 2) x u)) =
      ‖x.val‖⁻¹ • u' + (-(‖x.val‖ ^ 2)⁻¹ * (‖x.val‖⁻¹ * inner ℝ x.val u')) • x.val := by
    simpa only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul] using hcov_amb
  have hinner_eq : inner ℝ u (radialUnitField x) = ‖x.val‖⁻¹ * inner ℝ u' x.val := by
    rw [inner_tangentSpace_open, tangentSpaceOpenEquiv_apply (x := x) (v := radialUnitField x)]
    change inner ℝ u' (‖x.val‖⁻¹ • x.val) = _; rw [real_inner_smul_right]
  rw [← radialUnitField_eq_mpullback, hlhs, hinner_eq]
  have hnz : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  have hrhs : tangentSpaceCastModel (𝓡 2) x.val (tangentSpaceOpenEquiv (I := 𝓡 2) x
      (radialMeanCurvature x • (u - (‖x.val‖⁻¹ * inner ℝ u' x.val) • radialUnitField x))) =
      ‖x.val‖⁻¹ • (u' - (‖x.val‖⁻¹ * inner ℝ u' x.val) • (‖x.val‖⁻¹ • x.val)) := by
    rw [map_smul, map_sub, map_smul, map_smul, map_sub, map_smul,
      tangentSpaceOpenEquiv_apply (x := x) (v := radialUnitField x)]; rfl
  change _ = tangentSpaceCastModel (𝓡 2) x.val (tangentSpaceOpenEquiv (I := 𝓡 2) x
    (radialMeanCurvature x • (u - (‖x.val‖⁻¹ * inner ℝ u' x.val) • radialUnitField x)))
  rw [hrhs, smul_sub, smul_smul, smul_smul]; rw [real_inner_comm]
  have hcoeff : -(‖x.val‖ ^ 2)⁻¹ * (‖x.val‖⁻¹ * inner ℝ u' x.val) =
      -(‖x.val‖⁻¹ * (‖x.val‖⁻¹ * inner ℝ u' x.val) * ‖x.val‖⁻¹) := by field_simp [hnz]
  rw [hcoeff, neg_smul, sub_eq_add_neg]

/-- Orthogonality of `d(radialMeanCurvature)` along directions perpendicular to
`radialUnitField`. -/
theorem mvfderiv_radialMeanCurvature_eq_zero_of_orth (x : puncturedEuclideanPlane)
    (u : TangentSpace (𝓡 2) x) (hu : inner ℝ u (radialUnitField x) = 0) :
    mvfderiv (𝓡 2) radialMeanCurvature x u = 0 := by
  have hsub_d : MDifferentiableAt (𝓡 2) (𝓡 2)
      (Subtype.val : puncturedEuclideanPlane → EuclideanSpace ℝ (Fin 2)) x :=
    (contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp) x
  have hamb_d := (hasFDerivAt_radialMeanCurvature x.property).differentiableAt
  rw [show radialMeanCurvature = (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖⁻¹) ∘ Subtype.val from rfl,
    mvfderiv_comp_apply x hamb_d.mdifferentiableAt hsub_d u, mfderiv_subtype_val,
    mvfderiv_eq_fderiv, (hasFDerivAt_radialMeanCurvature x.property).fderiv]
  let u' := tangentSpaceCastModel (𝓡 2) x.val (tangentSpaceOpenEquiv (I := 𝓡 2) x u)
  have hu' : inner ℝ u' x.val = 0 := by
    rw [inner_tangentSpace_open] at hu
    have h_g (a b : TangentSpace (𝓡 2) x.val) : RiemannianBundle.g.inner x.val a b =
        inner ℝ (tangentSpaceCastModel (𝓡 2) x.val a) (tangentSpaceCastModel (𝓡 2) x.val b) := rfl
    rw [h_g, tangentSpaceOpenEquiv_apply (x := x) (v := radialUnitField x)] at hu
    have hrad : tangentSpaceCastModel (𝓡 2) x.val (radialUnitField x) = ‖x.val‖⁻¹ • x.val := rfl
    rw [hrad, real_inner_smul_right, mul_eq_zero] at hu
    exact hu.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr x.property))
  simp only [ContinuousLinearEquiv.coe_coe]
  change -(‖x.val‖ ^ 2)⁻¹ * (‖x.val‖⁻¹ * inner ℝ x.val u') = 0
  rw [real_inner_comm, hu', mul_zero, mul_zero]

/-- **Joint satisfiability witness on `ℝ² \ {0}`**: applying
`exists_local_warpedProduct_of_unit_umbilic_foliation` to `puncturedEuclideanPlane` at `(1, 0)`
yields a non-flat (`κ(p₀) = 1 ≠ 0`) local warped-product reconstruction. -/
theorem exists_local_warpedProduct_puncturedPlane :
    let p₀ : puncturedEuclideanPlane :=
      ⟨EuclideanSpace.single 0 1, by
        intro h; have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp at h0⟩
    radialMeanCurvature p₀ = 1 ∧
    ∃ (a b : ℝ) (ha : a < 0) (hb : 0 < b)
      (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 1) ∞ N)
      (gN : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun y : N ↦ TangentSpace (𝓡 1) y))
      (μ : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) → ℝ)
      (hμ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ μ) (hμ_pos : ∀ t, 0 < μ t)
      (W : Opens puncturedEuclideanPlane)
      (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2)
        (WithMetric ((contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞)
          (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)).warpedProdTangentSpace
          μ hμ_sm (fun t ↦ (hμ_pos t).ne') gN))
        (WithMetric (contMDiffRiemannianMetricOpen (I := 𝓡 2) (n := ∞) W))),
      p₀ ∈ W ∧ μ ⟨0, ha, hb⟩ = 1 ∧
      (∃ y₀ : N, (Φ { ofWithMetric := (⟨0, ha, hb⟩, y₀) }).ofWithMetric.val = p₀) ∧
      ∀ q,
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) (Subtype.val ∘ WithMetric.ofWithMetric ∘ Φ) q
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) q.ofWithMetric).symm
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.ofWithMetric.1).symm 1, 0)) =
          radialUnitField ((Φ q).ofWithMetric.val) ∧
        mvfderiv 𝓘(ℝ, ℝ) μ q.ofWithMetric.1
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.ofWithMetric.1).symm 1) / μ q.ofWithMetric.1 =
          radialMeanCurvature ((Φ q).ofWithMetric.val) := by
  let p₀ : puncturedEuclideanPlane := ⟨EuclideanSpace.single 0 1, by
    intro h; have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp at h0⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1 := by
    rw [finrank_euclideanSpace_fin]
  obtain ⟨a, b, ha, hb, N, hT, hC, hT2, hConn, hMan, gN, μ, hμ_sm, hμ_pos, W, Φ,
      hp₀W, _, hμ₀, hy₀, hq⟩ :=
    exists_local_warpedProduct_of_unit_umbilic_foliation hdim isOpen_univ (mem_univ p₀)
      contMDiff_radialUnitField contMDiff_radialMeanCurvature
      (fun x _ ↦ norm_radialUnitField x) (fun x _ u ↦ leviCivitaConnection_radialUnitField x u)
      (fun x _ u hu ↦ mvfderiv_radialMeanCurvature_eq_zero_of_orth x u hu)
  exact ⟨by rw [radialMeanCurvature_apply]; simp, a, b, ha, hb, N, hT, hC, hT2, hConn, hMan,
    gN, μ, hμ_sm, hμ_pos, W, Φ, hp₀W, hμ₀, hy₀, fun q ↦ ⟨(hq q).2.1, (hq q).2.2⟩⟩

end PuncturedPlaneWitness

end Manifold

end
