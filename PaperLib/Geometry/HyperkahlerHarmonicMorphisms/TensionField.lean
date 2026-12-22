module

public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel

import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Tension Fields, Harmonic Maps, and Harmonic Morphisms on Riemannian Manifolds

We construct the map second fundamental form `∇ dφ` (`TauCeti.Manifold.mapSecondFundamentalForm`)
and tension field `τ(φ)` (`TauCeti.Manifold.tensionField`) on Riemannian manifolds, prove the
Laplace–Beltrami chain rule, define harmonic maps and harmonic morphisms, and prove Christoffel
formulas, scalar/Euclidean bridges, and two-dimensional domain conformal covariance.

## Main declarations

- `TauCeti.Manifold.mapSecondFundamentalForm`, `TauCeti.Manifold.mvfderiv_mapSecondFundamentalForm`,
  `TauCeti.Manifold.mapSecondFundamentalForm_symm`, `TauCeti.Manifold.tensionField`,
  `TauCeti.Manifold.laplaceBeltrami_comp_manifold`, `TauCeti.Manifold.eq_tensionField_iff`.
- `TauCeti.Manifold.tangentSpaceCastModel_tensionField_model_space`,
  `TauCeti.Manifold.tangentSpaceCastModel_tensionField_extChartAt`.
- `TauCeti.Manifold.IsHarmonicMapAt`, `TauCeti.Manifold.IsHarmonicMap`,
  `TauCeti.Manifold.IsHarmonicMorphism`, `TauCeti.Manifold.tensionField_scalar`,
  `TauCeti.Manifold.fromTangentSpace_tensionField_eq_manifoldMeanCurvature`,
  `TauCeti.WithMetric.laplaceBeltrami_comp_ofWithMetric`,
  `TauCeti.WithMetric.tensionField_rescale_of_finrank_eq_two`.
-/

public section
noncomputable section
open Bundle CovariantDerivative Filter Function Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold
section C2Domain

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

section LocalHelpers
private lemma hessian_congr_of_eventuallyEq {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hfg : f =ᶠ[𝓝 x] g) (v w : TangentSpace I x) :
    hessian I f x v w = hessian I g x v w := by
  let _ : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  rw [← I.hessianForm_apply, ← I.hessianForm_apply,
    I.hessianForm_congr_of_eventuallyEq ((contMDiffAt_mgradient (n := 1) hf).mdifferentiableAt
      (by simp)) hfg]

private lemma hessian_add_const_at {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (c : ℝ)
    (v w : TangentSpace I x) : hessian I (f + fun _ ↦ c) x v w = hessian I f x v w := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := 2) (by norm_num)
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := 2) (by simp)
  have hW : MDiffAt (T% (FiberBundle.extend E w)) x := FiberBundle.mdifferentiableAt_extend I E w
  have h1 := hessian_apply_eq_mvfderiv_sub x (hf.add (contMDiffAt_const (c := c)))
    (FiberBundle.extend E v) (FiberBundle.extend E w) hW
  have h2 := hessian_apply_eq_mvfderiv_sub x hf (FiberBundle.extend E v) (FiberBundle.extend E w) hW
  simp only [FiberBundle.extend_apply_self] at h1 h2
  have hev : (fun y ↦ mvfderiv I (f + fun _ ↦ c) y (FiberBundle.extend E w y)) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I f y (FiberBundle.extend E w y) := by
    filter_upwards [ContMDiffAt.eventually_mdifferentiableAt hf (by norm_num)] with y hfy
    rw [mvfderiv_add hfy (mdifferentiableAt_const (c := c)), mvfderiv_const, add_zero]
  rw [h1, h2, hev.mvfderiv_eq, mvfderiv_add (hf.mdifferentiableAt (by simp))
    (mdifferentiableAt_const (c := c)), mvfderiv_const, add_zero]

private lemma hessian_comp_normedSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {û : F → ℝ} {ψ : M → F} {x : M} (hû : ContDiffAt ℝ 2 û (ψ x))
    (hψ : ContMDiffAt I 𝓘(ℝ, F) 2 ψ x) (v w : TangentSpace I x) :
    hessian I (û ∘ ψ) x v w =
      fderiv ℝ (fderiv ℝ û) (ψ x) (mvfderiv I ψ x v) (mvfderiv I ψ x w) +
        fderiv ℝ û (ψ x) (mvfderiv I (fun z ↦ mvfderiv I ψ z (FiberBundle.extend E w z)) x v -
          mvfderiv I ψ x (leviCivitaConnection I M (FiberBundle.extend E w) x v)) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := 2) (by norm_num)
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := 2) (by simp)
  let V := FiberBundle.extend E v; let W := FiberBundle.extend E w
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w
  have hsub := hessian_apply_eq_mvfderiv_sub x (hû.contMDiffAt.comp x hψ) V W hW
  dsimp only [V, W] at hsub; simp only [FiberBundle.extend_apply_self] at hsub
  have hψ1 : MDiffAt ψ x := hψ.mdifferentiableAt (by simp)
  have hev : (fun y ↦ mvfderiv I (û ∘ ψ) y (W y)) =ᶠ[𝓝 x]
      fun y ↦ (fderiv ℝ û (ψ y)) (mvfderiv I ψ y (W y)) := by
    have hev_u := (hû.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
    filter_upwards [hψ.continuousAt.eventually hev_u,
      ContMDiffAt.eventually_mdifferentiableAt hψ (by norm_num)] with y hyu hyψ
    exact TauCeti.mvfderiv_comp_apply_of_differentiableAt hyu hyψ (W y)
  let ev : (F →L[ℝ] ℝ) × F → ℝ := fun p ↦ p.1 p.2
  have hd_fu := (hû.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdpair : MDifferentiableAt I 𝓘(ℝ, (F →L[ℝ] ℝ) × F)
      (fun y ↦ (fderiv ℝ û (ψ y), mvfderiv I ψ y (W y))) x :=
    (hd_fu.mdifferentiableAt.comp x hψ1).prodMk_space
      (TauCeti.mdifferentiableAt_mvfderiv_apply hψ (by simp) hW)
  have hfderiv_ev := (hasFDerivAt_fst.clm_apply
    (x := (fderiv ℝ û (ψ x), mvfderiv I ψ x (W x))) hasFDerivAt_snd).fderiv
  change fderiv ℝ ev (fderiv ℝ û (ψ x), mvfderiv I ψ x (W x)) = _ at hfderiv_ev
  have hf_fst : ContinuousLinearMap.fst ℝ (F →L[ℝ] ℝ) F
      (mvfderiv I (fun y ↦ (fderiv ℝ û (ψ y), mvfderiv I ψ y (W y))) x v) =
      fderiv ℝ (fderiv ℝ û) (ψ x) (mvfderiv I ψ x v) :=
    (ContinuousLinearMap.mvfderiv_comp_apply _ hdpair v).symm.trans
      (TauCeti.mvfderiv_comp_apply_of_differentiableAt hd_fu hψ1 v)
  have hf_snd : ContinuousLinearMap.snd ℝ (F →L[ℝ] ℝ) F
      (mvfderiv I (fun y ↦ (fderiv ℝ û (ψ y), mvfderiv I ψ y (W y))) x v) =
      mvfderiv I (fun y ↦ mvfderiv I ψ y (W y)) x v :=
    (ContinuousLinearMap.mvfderiv_comp_apply _ hdpair v).symm
  rw [hsub, hev.mvfderiv_eq]
  change mvfderiv I (ev ∘ fun y ↦ (fderiv ℝ û (ψ y), mvfderiv I ψ y (W y))) x v - _ = _
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt
      ((differentiable_fst.clm_apply differentiable_snd).differentiableAt) hdpair v,
    hfderiv_ev, TauCeti.mvfderiv_comp_apply_of_differentiableAt (hû.differentiableAt (by norm_num))
      hψ1 (leviCivitaConnection I M W x v)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    hf_fst, hf_snd, W, FiberBundle.extend_apply_self, map_sub]; ring

variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
private def extChartCoordFun (J : ModelWithCorners ℝ F H') (y₀ : N)
    (α : Fin (Module.finrank ℝ F)) (y : N) : ℝ :=
  (Module.finBasis ℝ F).coord α (extChartAt J y₀ y - extChartAt J y₀ y₀)

private lemma contMDiffAt_extChartCoordFun (y₀ : N) (α : Fin (Module.finrank ℝ F)) :
    ContMDiffAt J 𝓘(ℝ) 2 (extChartCoordFun J y₀ α) y₀ :=
  ((Module.finBasis ℝ F).coord α).toContinuousLinearMap.contMDiff.contMDiffAt.comp y₀
    (contMDiffAt_extChartAt.sub contMDiffAt_const)

private lemma mvfderiv_extChartCoordFun_self [IsManifold J 1 N] (y₀ : N)
    (α : Fin (Module.finrank ℝ F)) (z : TangentSpace J y₀) :
    mvfderiv J (extChartCoordFun J y₀ α) y₀ z =
      (Module.finBasis ℝ F).coord α (tangentSpaceCastModel J y₀ z) := by
  have hc := ((Module.finBasis ℝ F).coord α).toContinuousLinearMap.mvfderiv_comp_apply
    ((mdifferentiableAt_extChartAt (mem_chart_source H' y₀)).sub
      (mdifferentiableAt_const (c := extChartAt J y₀ y₀))) z
  have hdiff_sub : mvfderiv J (⇑(extChartAt J y₀) - fun _ : N ↦ extChartAt J y₀ y₀) y₀ z =
      tangentSpaceCastModel J y₀ z := by
    rw [mvfderiv_sub (mdifferentiableAt_extChartAt (mem_chart_source H' y₀))
      mdifferentiableAt_const, mvfderiv_const, sub_zero]
    exact mvfderiv_apply_of_eventuallyEq_extChartAt EventuallyEq.rfl z
  exact hc.trans (congrArg ((Module.finBasis ℝ F).coord α) hdiff_sub)

end LocalHelpers
section TensionAndHarmonicMaps

variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 2 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

variable (I J) in
private def mapSecondFundamentalFormLinear (φ : M → N) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace J (φ x) :=
  let bF := Module.finBasis ℝ F
  LinearMap.mk₂ ℝ
    (fun v w ↦ ∑ α, (hessian I (extChartCoordFun J (φ x) α ∘ φ) x v w -
        hessian J (extChartCoordFun J (φ x) α) (φ x) (mfderiv I J φ x v) (mfderiv I J φ x w)) •
      (tangentSpaceCastModel J (φ x)).symm (bF α))
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [map_add, hessian_add_left]; module)
    (fun _ _ _ ↦ by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [map_smul, hessian_smul_left]; module)
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [map_add, hessian_add_right]; module)
    (fun _ _ _ ↦ by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [map_smul, hessian_smul_right]; module)

variable (I J) in
/-- Pointwise **map second fundamental form** `(∇ dφ)_x : T_x M →L[ℝ] T_x M →L[ℝ] T_{φ(x)} N`,
vanishing when `¬ ContMDiffAt I J 2 φ x` and satisfying `mvfderiv_mapSecondFundamentalForm`. -/
def mapSecondFundamentalForm (φ : M → N) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace J (φ x) := by
  classical exact if ContMDiffAt I J 2 φ x then
    let _ : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    (mapSecondFundamentalFormLinear I J φ x).toContinuousBilinearMap else 0

/-- Preferred-chart expansion of `TauCeti.Manifold.mapSecondFundamentalForm` when `φ` is `C²`. -/
theorem mapSecondFundamentalForm_def {φ : M → N} {x : M} (hφ : ContMDiffAt I J 2 φ x)
    (v w : TangentSpace I x) :
    mapSecondFundamentalForm I J φ x v w =
      ∑ α, (hessian I ((fun y ↦ (Module.finBasis ℝ F).coord α
            (extChartAt J (φ x) y - extChartAt J (φ x) (φ x))) ∘ φ) x v w -
          hessian J (fun y ↦ (Module.finBasis ℝ F).coord α
            (extChartAt J (φ x) y - extChartAt J (φ x) (φ x))) (φ x)
            (mfderiv I J φ x v) (mfderiv I J φ x w)) •
        (tangentSpaceCastModel J (φ x)).symm (Module.finBasis ℝ F α) := by
  classical
  have hdite : mapSecondFundamentalForm I J φ x =
      (let _ : FiniteDimensional ℝ (TangentSpace I x) :=
         VectorBundle.finiteDimensional ℝ E (TangentSpace I) x;
       (mapSecondFundamentalFormLinear I J φ x).toContinuousBilinearMap) := by
    simp [mapSecondFundamentalForm, hφ]
  rw [hdite]; dsimp only
  rw [LinearMap.toContinuousBilinearMap_apply, mapSecondFundamentalFormLinear, LinearMap.mk₂_apply]
  rfl

/-- `TauCeti.Manifold.mapSecondFundamentalForm` vanishes when `φ` is not `C²` at `x`. -/
theorem mapSecondFundamentalForm_of_not_contMDiffAt {φ : M → N} {x : M}
    (hφ : ¬ ContMDiffAt I J 2 φ x) : mapSecondFundamentalForm I J φ x = 0 := by
  classical simp [mapSecondFundamentalForm, hφ]

/-- **Second-order Hessian chain rule:** on a boundaryless target `N`,
`du_{φ(x)}((∇ dφ)_x(v, w)) = Hess_M(u ∘ φ)_x(v, w) - Hess_N u_{φ(x)}(dφ_x v, dφ_x w)`. -/
theorem mvfderiv_mapSecondFundamentalForm [J.Boundaryless] {φ : M → N} {x : M}
    (hφ : ContMDiffAt I J 2 φ x) {u : N → ℝ} (hu : ContMDiffAt J 𝓘(ℝ) 2 u (φ x))
    (v w : TangentSpace I x) :
    mvfderiv J u (φ x) (mapSecondFundamentalForm I J φ x v w) =
      hessian I (u ∘ φ) x v w - hessian J u (φ x) (mfderiv I J φ x v) (mfderiv I J φ x w) := by
  let ψ := extChartAt J (φ x); let bF := Module.finBasis ℝ F
  have hψ_at : ContMDiffAt J 𝓘(ℝ, F) 2 ψ (φ x) := contMDiffAt_extChartAt
  set A : F :=
    (mvfderiv I (fun z ↦ mvfderiv I (⇑ψ ∘ φ) z (FiberBundle.extend E w z)) x v -
      mvfderiv I (⇑ψ ∘ φ) x (leviCivitaConnection I M (FiberBundle.extend E w) x v)) -
    (mvfderiv J (fun y ↦ mvfderiv J ⇑ψ y (FiberBundle.extend F (mfderiv I J φ x w) y))
        (φ x) (mfderiv I J φ x v) -
      mvfderiv J ⇑ψ (φ x) (leviCivitaConnection J N
        (FiberBundle.extend F (mfderiv I J φ x w)) (φ x) (mfderiv I J φ x v)))
  have hdiff_chart {g : N → ℝ} (hg : ContMDiffAt J 𝓘(ℝ) 2 g (φ x)) :
      hessian I (g ∘ φ) x v w - hessian J g (φ x) (mfderiv I J φ x v) (mfderiv I J φ x w) =
        fderiv ℝ (g ∘ ψ.symm) (ψ (φ x)) A := by
    have hĝ : ContDiffAt ℝ 2 (g ∘ ψ.symm) (ψ (φ x)) := hg.contDiffAt_comp_extChartAt_symm
    have hg_ev : g =ᶠ[𝓝 (φ x)] (g ∘ ψ.symm) ∘ ⇑ψ := by
      filter_upwards [extChartAt_source_mem_nhds (I := J) (φ x)] with y hy
      exact congrArg g (ψ.left_inv hy).symm
    have hgφ_ev : g ∘ φ =ᶠ[𝓝 x] (g ∘ ψ.symm) ∘ (⇑ψ ∘ φ) :=
      (hφ.continuousAt.eventually hg_ev).mono fun _ hz ↦ hz
    have hmv_ψ (z : TangentSpace I x) :
        mvfderiv I (⇑ψ ∘ φ) x z = mvfderiv J ⇑ψ (φ x) (mfderiv I J φ x z) :=
      mvfderiv_comp_apply x (hψ_at.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp)) z
    rw [hessian_congr_of_eventuallyEq (hg.comp x hφ) hgφ_ev,
      hessian_congr_of_eventuallyEq hg hg_ev,
      hessian_comp_normedSpace (I := I) (ψ := ⇑ψ ∘ φ) hĝ (hψ_at.comp x hφ) v w,
      hessian_comp_normedSpace (I := J) (ψ := ⇑ψ) hĝ hψ_at (mfderiv I J φ x v) (mfderiv I J φ x w),
      hmv_ψ v, hmv_ψ w]
    simp only [A, Function.comp_apply, map_sub]; ring
  have hcoord_diff (α) :
      hessian I (extChartCoordFun J (φ x) α ∘ φ) x v w -
        hessian J (extChartCoordFun J (φ x) α) (φ x) (mfderiv I J φ x v) (mfderiv I J φ x w) =
      bF.coord α A := by
    rw [hdiff_chart (contMDiffAt_extChartCoordFun (φ x) α)]
    have h_id : fderiv ℝ (extChartCoordFun J (φ x) α ∘ ψ.symm) (ψ (φ x)) =
        (bF.coord α).toContinuousLinearMap := by
      rw [← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
      ext z; exact mvfderiv_extChartCoordFun_self (φ x) α z
    rw [h_id]; rfl
  have hdu_basis (α) :
      mvfderiv J u (φ x) ((tangentSpaceCastModel J (φ x)).symm (bF α)) =
        fderiv ℝ (u ∘ ψ.symm) (ψ (φ x)) (bF α) := by
    rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
    exact congrArg _ ((tangentSpaceCastModel J (φ x)).apply_symm_apply (bF α))
  rw [hdiff_chart hu, mapSecondFundamentalForm_def hφ, map_sum]
  conv_rhs => rw [← bF.sum_repr A, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  change mvfderiv J u (φ x) ((hessian I (extChartCoordFun J (φ x) α ∘ φ) x v w -
      hessian J (extChartCoordFun J (φ x) α) (φ x) (mfderiv I J φ x v) (mfderiv I J φ x w)) •
      (tangentSpaceCastModel J (φ x)).symm (bF α)) = _
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hcoord_diff α, hdu_basis α, bF.coord_apply]

/-- Gradient-pairing form of `TauCeti.Manifold.mvfderiv_mapSecondFundamentalForm`. -/
theorem inner_mgradient_mapSecondFundamentalForm [J.Boundaryless] {φ : M → N} {x : M}
    (hφ : ContMDiffAt I J 2 φ x) {u : N → ℝ} (hu : ContMDiffAt J 𝓘(ℝ) 2 u (φ x))
    (v w : TangentSpace I x) :
    inner ℝ (mgradient J u (φ x)) (mapSecondFundamentalForm I J φ x v w) =
      hessian I (u ∘ φ) x v w - hessian J u (φ x) (mfderiv I J φ x v) (mfderiv I J φ x w) := by
  rw [inner_mgradient, mvfderiv_mapSecondFundamentalForm hφ hu]

/-- **Symmetry of the map second fundamental form:** `(∇ dφ)_x(v, w) = (∇ dφ)_x(w, v)`. -/
theorem mapSecondFundamentalForm_symm (φ : M → N) (x : M) (v w : TangentSpace I x) :
    mapSecondFundamentalForm I J φ x v w = mapSecondFundamentalForm I J φ x w v := by
  by_cases hφ : ContMDiffAt I J 2 φ x
  · rw [mapSecondFundamentalForm_def hφ, mapSecondFundamentalForm_def hφ]
    refine Finset.sum_congr rfl fun α _ ↦ congrArg (· • _) ?_
    have hN := contMDiffAt_extChartCoordFun (J := J) (φ x) α
    exact congrArg₂ Sub.sub (hessian_symm x (hN.comp x hφ) v w)
      (hessian_symm (φ x) hN (mfderiv I J φ x v) (mfderiv I J φ x w))
  · simp [mapSecondFundamentalForm_of_not_contMDiffAt hφ]

/-- **Vector-field directional-derivative formula for `mapSecondFundamentalForm`.** -/
theorem mvfderiv_mapSecondFundamentalForm_vectorField [J.Boundaryless] {φ : M → N} {x : M}
    (hφ : ContMDiffAt I J 2 φ x) {u : N → ℝ} (hu : ContMDiffAt J 𝓘(ℝ) 2 u (φ x))
    (X : Π z : M, TangentSpace I z) {Y : Π z : M, TangentSpace I z} (hY : MDiffAt (T% Y) x)
    {Z : Π y : N, TangentSpace J y} (hZ : MDiffAt (T% Z) (φ x))
    (hZY : Z (φ x) = mfderiv I J φ x (Y x)) :
    mvfderiv J u (φ x) (mapSecondFundamentalForm I J φ x (X x) (Y x)) =
      mvfderiv I (fun z ↦ mvfderiv J u (φ z) (mfderiv I J φ z (Y z))) x (X x) -
        mvfderiv J u (φ x) (mfderiv I J φ x (leviCivitaConnection I M Y x (X x))) -
        (mvfderiv J (fun y ↦ mvfderiv J u y (Z y)) (φ x) (mfderiv I J φ x (X x)) -
          mvfderiv J u (φ x) (leviCivitaConnection J N Z (φ x) (mfderiv I J φ x (X x)))) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := 2) (by norm_num)
  let _ : IsManifold J 1 N := IsManifold.of_le (n := 2) (by norm_num)
  rw [mvfderiv_mapSecondFundamentalForm hφ hu]
  have hM := hessian_apply_eq_mvfderiv_sub x (hu.comp x hφ) X Y hY
  have hN := hessian_apply_eq_mvfderiv_sub (φ x) hu
    (FiberBundle.extend F (mfderiv I J φ x (X x))) Z hZ
  simp only [FiberBundle.extend_apply_self, hZY] at hN
  have hev : (fun z ↦ mvfderiv I (u ∘ φ) z (Y z)) =ᶠ[𝓝 x]
      fun z ↦ mvfderiv J u (φ z) (mfderiv I J φ z (Y z)) := by
    filter_upwards [hφ.continuousAt.eventually
      (ContMDiffAt.eventually_mdifferentiableAt hu (by norm_num)),
      ContMDiffAt.eventually_mdifferentiableAt hφ (by norm_num)] with z huz hφz
    exact mvfderiv_comp_apply z huz hφz (Y z)
  rw [hM, hev.mvfderiv_eq, mvfderiv_comp_apply x (hu.mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (by simp)) (leviCivitaConnection I M Y x (X x)), hN]

variable (I J) in
/-- **Eells–Sampson tension field** `τ(φ)(x) ∈ T_{φ(x)} N` as the trace of `(∇ dφ)_x`. -/
def tensionField (φ : M → N) (x : M) : TangentSpace J (φ x) :=
  ∑ i, mapSecondFundamentalForm I J φ x
    (stdOrthonormalBasis ℝ (TangentSpace I x) i) (stdOrthonormalBasis ℝ (TangentSpace I x) i)

/-- Unfolded trace definition of `TauCeti.Manifold.tensionField`. -/
theorem tensionField_def (φ : M → N) (x : M) :
    tensionField I J φ x = ∑ i, mapSecondFundamentalForm I J φ x
      (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (stdOrthonormalBasis ℝ (TangentSpace I x) i) := by rw [tensionField]

/-- `TauCeti.Manifold.tensionField` vanishes when `φ` is not `C²` at `x`. -/
theorem tensionField_of_not_contMDiffAt {φ : M → N} {x : M} (hφ : ¬ ContMDiffAt I J 2 φ x) :
    tensionField I J φ x = 0 := by
  simp [tensionField_def, mapSecondFundamentalForm_of_not_contMDiffAt hφ]

/-- **Orthonormal-basis independence:** `tensionField I J φ x = ∑ i, (∇ dφ)_x(b i, b i)`. -/
theorem tensionField_eq_sum {φ : M → N} {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    tensionField I J φ x = ∑ i, mapSecondFundamentalForm I J φ x (b i) (b i) := by
  rw [tensionField_def]
  let B : LinearMap.BilinMap ℝ (TangentSpace I x) (TangentSpace J (φ x)) :=
    ContinuousLinearMap.toLinearMap₁₂ (mapSecondFundamentalForm I J φ x)
  exact (LinearMap.BilinMap.metricTrace_eq_sum B
      (stdOrthonormalBasis ℝ (TangentSpace I x))).symm.trans
    (LinearMap.BilinMap.metricTrace_eq_sum B b)

/-- **Second-order Laplace–Beltrami chain rule** for `u ∘ φ` on Riemannian manifolds. -/
theorem laplaceBeltrami_comp_manifold [J.Boundaryless] {φ : M → N} {x : M}
    (hφ : ContMDiffAt I J 2 φ x) {u : N → ℝ} (hu : ContMDiffAt J 𝓘(ℝ) 2 u (φ x))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    laplaceBeltrami I (u ∘ φ) x =
      inner ℝ (mgradient J u (φ x)) (tensionField I J φ x) +
        ∑ i, hessian J u (φ x) (mfderiv I J φ x (b i)) (mfderiv I J φ x (b i)) := by
  rw [laplaceBeltrami_eq_sum_hessian I (u ∘ φ) x b, tensionField_eq_sum b, inner_sum]
  simp only [inner_mgradient_mapSecondFundamentalForm hφ hu, ← Finset.sum_add_distrib,
    sub_add_cancel]

/-- Differential-pairing form of `TauCeti.Manifold.laplaceBeltrami_comp_manifold`. -/
theorem mvfderiv_tensionField [J.Boundaryless] {φ : M → N} {x : M}
    (hφ : ContMDiffAt I J 2 φ x) {u : N → ℝ} (hu : ContMDiffAt J 𝓘(ℝ) 2 u (φ x))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    mvfderiv J u (φ x) (tensionField I J φ x) =
      laplaceBeltrami I (u ∘ φ) x -
        ∑ i, hessian J u (φ x) (mfderiv I J φ x (b i)) (mfderiv I J φ x (b i)) := by
  rw [← inner_mgradient, laplaceBeltrami_comp_manifold hφ hu b, add_sub_cancel_right]

/-- **Uniqueness characterization of `tensionField`** via the Laplace–Beltrami chain rule. -/
theorem eq_tensionField_iff [J.Boundaryless] {φ : M → N} {x : M}
    (hφ : ContMDiffAt I J 2 φ x) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {w : TangentSpace J (φ x)} :
    w = tensionField I J φ x ↔ ∀ u : N → ℝ, ContMDiffAt J 𝓘(ℝ) 2 u (φ x) →
      laplaceBeltrami I (u ∘ φ) x = inner ℝ (mgradient J u (φ x)) w +
        ∑ i, hessian J u (φ x) (mfderiv I J φ x (b i)) (mfderiv I J φ x (b i)) := by
  refine ⟨fun hw u hu ↦ hw ▸ laplaceBeltrami_comp_manifold hφ hu b, fun hw ↦ ?_⟩
  apply (tangentSpaceCastModel J (φ x)).injective
  refine (Module.finBasis ℝ F).ext_elem fun α ↦ ?_
  have hu := contMDiffAt_extChartCoordFun (J := J) (φ x) α
  have hinner : inner ℝ (mgradient J (extChartCoordFun J (φ x) α) (φ x)) w =
      inner ℝ (mgradient J (extChartCoordFun J (φ x) α) (φ x)) (tensionField I J φ x) := by
    linarith [hw _ hu, laplaceBeltrami_comp_manifold hφ hu b]
  rwa [inner_mgradient, inner_mgradient, mvfderiv_extChartCoordFun_self,
    mvfderiv_extChartCoordFun_self] at hinner

variable (I J) in
/-- A map `φ : M → N` is **harmonic at `x ∈ M`** if `φ` is `C²` at `x` and `τ(φ)(x) = 0`. -/
def IsHarmonicMapAt (φ : M → N) (x : M) : Prop :=
  ContMDiffAt I J 2 φ x ∧ tensionField I J φ x = 0

/-- Equivalence characterization of `TauCeti.Manifold.IsHarmonicMapAt`. -/
@[grind =] theorem isHarmonicMapAt_iff {φ : M → N} {x : M} :
    IsHarmonicMapAt I J φ x ↔ ContMDiffAt I J 2 φ x ∧ tensionField I J φ x = 0 := by
  rw [IsHarmonicMapAt]

variable (I J) in
/-- A map `φ : M → N` is a **harmonic map** if `φ` is `C²` on `M` and `τ(φ)(x) = 0` everywhere. -/
def IsHarmonicMap (φ : M → N) : Prop :=
  ContMDiff I J 2 φ ∧ ∀ x, tensionField I J φ x = 0

/-- Equivalence characterization of `TauCeti.Manifold.IsHarmonicMap`. -/
@[grind =] theorem isHarmonicMap_iff {φ : M → N} :
    IsHarmonicMap I J φ ↔ ContMDiff I J 2 φ ∧ ∀ x, tensionField I J φ x = 0 := by
  rw [IsHarmonicMap]

/-- `IsHarmonicMap` is equivalent to `IsHarmonicMapAt` at every point of `M`. -/
theorem isHarmonicMap_iff_forall_isHarmonicMapAt {φ : M → N} :
    IsHarmonicMap I J φ ↔ ∀ x, IsHarmonicMapAt I J φ x := by
  simp only [isHarmonicMap_iff, isHarmonicMapAt_iff, forall_and]; rfl

/-- Pointwise specialization of `TauCeti.Manifold.IsHarmonicMap`. -/
theorem IsHarmonicMap.isHarmonicMapAt {φ : M → N} (h : IsHarmonicMap I J φ) (x : M) :
    IsHarmonicMapAt I J φ x := ⟨h.1 x, h.2 x⟩

variable (I J) in
/-- A continuous map `φ : M → N` is a **harmonic morphism** if it pulls back local `C²` harmonic
functions to `C²` harmonic functions. -/
def IsHarmonicMorphism (φ : M → N) : Prop :=
  Continuous φ ∧ ∀ (V : Set N), IsOpen V → ∀ (u : N → ℝ), ContMDiffOn J 𝓘(ℝ) 2 u V →
    (∀ y ∈ V, laplaceBeltrami J u y = 0) →
    ContMDiffOn I 𝓘(ℝ) 2 (u ∘ φ) (φ ⁻¹' V) ∧ ∀ x ∈ φ ⁻¹' V, laplaceBeltrami I (u ∘ φ) x = 0

/-- Equivalence characterization of `TauCeti.Manifold.IsHarmonicMorphism`. -/
@[grind =] theorem isHarmonicMorphism_iff {φ : M → N} :
    IsHarmonicMorphism I J φ ↔
      Continuous φ ∧ ∀ (V : Set N), IsOpen V → ∀ (u : N → ℝ), ContMDiffOn J 𝓘(ℝ) 2 u V →
        (∀ y ∈ V, laplaceBeltrami J u y = 0) →
        ContMDiffOn I 𝓘(ℝ) 2 (u ∘ φ) (φ ⁻¹' V) ∧
          ∀ x ∈ φ ⁻¹' V, laplaceBeltrami I (u ∘ φ) x = 0 := by rw [IsHarmonicMorphism]

/-- The identity map on a Riemannian manifold is a harmonic morphism. -/
theorem IsHarmonicMorphism.id : IsHarmonicMorphism I I (id : M → M) :=
  ⟨continuous_id, fun _ _ _ hu hΔ ↦ ⟨hu, hΔ⟩⟩

/-- Any composite `ψ ∘ φ` of harmonic morphisms is a harmonic morphism. -/
theorem IsHarmonicMorphism.comp {G H'' P : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
    [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 2 P]
    [RiemannianBundle (fun z : P ↦ TangentSpace K z)]
    [IsContMDiffRiemannianBundle K 1 G (fun z : P ↦ TangentSpace K z)]
    {ψ : N → P} {φ : M → N} (hψ : IsHarmonicMorphism J K ψ) (hφ : IsHarmonicMorphism I J φ) :
    IsHarmonicMorphism I K (ψ ∘ φ) :=
  ⟨hψ.1.comp hφ.1, fun W hW u hu hΔ ↦
    let ⟨huψ, hΔψ⟩ := hψ.2 W hW u hu hΔ
    hφ.2 (ψ ⁻¹' W) (hW.preimage hψ.1) (u ∘ ψ) huψ hΔψ⟩

/-- Constant maps have vanishing second fundamental form everywhere. -/
@[simp] theorem mapSecondFundamentalForm_const (y₀ : N) (x : M) :
    mapSecondFundamentalForm I J (fun _ : M ↦ y₀) x = 0 := by
  ext v w; rw [mapSecondFundamentalForm_def contMDiffAt_const]
  simp only [Function.comp_def, hessian_const, mfderiv_const, zero_apply, hessian_zero_left,
    sub_self, zero_smul, Finset.sum_const_zero]

/-- Constant maps have vanishing tension field everywhere. -/
@[simp] theorem tensionField_const (y₀ : N) (x : M) :
    tensionField I J (fun _ : M ↦ y₀) x = 0 := by simp [tensionField_def, zero_apply]

/-- Every constant map `M → N` between Riemannian manifolds is harmonic at every point. -/
theorem isHarmonicMapAt_const (y₀ : N) (x : M) : IsHarmonicMapAt I J (fun _ : M ↦ y₀) x :=
  ⟨contMDiffAt_const, tensionField_const y₀ x⟩

/-- Every constant map `M → N` between Riemannian manifolds is a harmonic map. -/
theorem isHarmonicMap_const (y₀ : N) : IsHarmonicMap I J (fun _ : M ↦ y₀) :=
  ⟨contMDiff_const, tensionField_const y₀⟩

/-- Every constant map `M → N` between Riemannian manifolds is a harmonic morphism. -/
theorem isHarmonicMorphism_const (y₀ : N) : IsHarmonicMorphism I J (fun _ : M ↦ y₀) :=
  ⟨continuous_const, fun _ _ u _ _ ↦ ⟨contMDiffOn_const (c := u y₀), fun x _ ↦
    laplaceBeltrami_const I (u y₀) x⟩⟩

/-- The identity map on any Riemannian manifold has vanishing second fundamental form. -/
@[simp] theorem mapSecondFundamentalForm_id (x : M) :
    mapSecondFundamentalForm I I (id : M → M) x = 0 := by
  ext v w; rw [mapSecondFundamentalForm_def contMDiffAt_id, zero_apply, zero_apply]
  simp only [Function.comp_id, id_eq, mfderiv_id, ContinuousLinearMap.id_apply, sub_self,
    zero_smul, Finset.sum_const_zero]

/-- The identity map on any Riemannian manifold has vanishing tension field. -/
@[simp] theorem tensionField_id (x : M) : tensionField I I (id : M → M) x = 0 := by
  rw [tensionField_def]; exact Finset.sum_eq_zero fun _ _ ↦ by rw [mapSecondFundamentalForm_id]; rfl

/-- The identity map on any Riemannian manifold is a harmonic map. -/
theorem isHarmonicMap_id : IsHarmonicMap I I (id : M → M) := ⟨contMDiff_id, tensionField_id⟩

end TensionAndHarmonicMaps
section CoordinatesAndFlatBridges
private lemma basis_coord_sum_add_sum {F ι : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] [Fintype ι] (c : Fin (Module.finrank ℝ F) → ℝ) (g : ι → F)
    (α : Fin (Module.finrank ℝ F)) :
    (Module.finBasis ℝ F).coord α (∑ β, c β • Module.finBasis ℝ F β + ∑ i, g i) =
      c α + ∑ i, (Module.finBasis ℝ F).coord α (g i) := by
  let bF := Module.finBasis ℝ F
  rw [map_add, map_sum, map_sum]; congr 1
  rw [Finset.sum_eq_single α (fun β _ hβα ↦ by
      rw [map_smul, smul_eq_mul, bF.coord_apply, bF.repr_self,
        Finsupp.single_eq_of_ne hβα.symm, mul_zero])
    (fun hα ↦ False.elim (hα (Finset.mem_univ α)))]
  simp

/-- **Linear-coordinate Christoffel formula** for `tensionField` on a normed-space target `F`. -/
theorem tangentSpaceCastModel_tensionField_model_space {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [RiemannianBundle (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, F) 1 F (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y)]
    {g : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hg : ∀ y (v w : TangentSpace 𝓘(ℝ, F) y),
      inner ℝ v w = g y (tangentSpaceCastModel 𝓘(ℝ, F) y v) (tangentSpaceCastModel 𝓘(ℝ, F) y w))
    {φ : M → F} {x : M} (hφ : ContMDiffAt I 𝓘(ℝ, F) 2 φ x) (hgx : DifferentiableAt ℝ g (φ x))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    tangentSpaceCastModel 𝓘(ℝ, F) (φ x) (tensionField I 𝓘(ℝ, F) φ x) =
      ∑ α, laplaceBeltrami I ((Module.finBasis ℝ F).coord α ∘ φ) x • Module.finBasis ℝ F α +
        ∑ i, christoffelSecondKind g (φ x) (mvfderiv I φ x (b i)) (mvfderiv I φ x (b i)) := by
  have _ := hgx
  set bF := Module.finBasis ℝ F; refine bF.ext_elem fun α ↦ ?_
  let L : F →L[ℝ] ℝ := (bF.coord α).toContinuousLinearMap
  have hchain := mvfderiv_tensionField hφ (L.contMDiff (n := 2)).contMDiffAt b
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, L.fderiv] at hchain
  have hHess (i : ι) :
      hessian 𝓘(ℝ, F) L (φ x) (mfderiv I 𝓘(ℝ, F) φ x (b i)) (mfderiv I 𝓘(ℝ, F) φ x (b i)) =
        -bF.coord α (christoffelSecondKind g (φ x)
          (mvfderiv I φ x (b i)) (mvfderiv I φ x (b i))) := by
    have hmodel := hessian_model_space_eq_fderiv_sub_christoffelSecondKind (x := φ x) hg
      L.contDiff.contDiffAt (mvfderiv I φ x (b i)) (mvfderiv I φ x (b i))
    have hcast : (tangentSpaceCastModel 𝓘(ℝ, F) (φ x)).symm (mvfderiv I φ x (b i)) =
        mfderiv I 𝓘(ℝ, F) φ x (b i) := by
      rw [mvfderiv, ContinuousLinearMap.comp_apply]
      exact (tangentSpaceCastModel 𝓘(ℝ, F) (φ x)).symm_apply_apply _
    rw [hcast] at hmodel
    rw [hmodel, show fderiv ℝ L = fun _ ↦ L from funext fun _ ↦ L.fderiv, fderiv_const_apply,
      zero_apply, zero_apply, zero_sub]; rfl
  rw [← bF.coord_apply, ← bF.coord_apply, basis_coord_sum_add_sum,
    show bF.coord α (tangentSpaceCastModel 𝓘(ℝ, F) (φ x) (tensionField I 𝓘(ℝ, F) φ x)) = _
      from hchain, show L ∘ φ = bF.coord α ∘ φ from rfl]
  simp only [hHess, Finset.sum_neg_distrib, sub_neg_eq_add]; rfl

/-- **Preferred-chart `christoffelSecondKind` formula** for `tensionField` in `extChartAt`. -/
theorem tangentSpaceCastModel_tensionField_extChartAt {F H' N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I J 2 φ x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    tangentSpaceCastModel J (φ x) (tensionField I J φ x) =
      ∑ α, laplaceBeltrami I ((Module.finBasis ℝ F).coord α ∘ extChartAt J (φ x) ∘ φ) x •
          Module.finBasis ℝ F α +
        ∑ i, christoffelSecondKind
          ((ContMDiffNondegenerateMetric.ofRiemannianBundle J N).chartMetric (φ x))
          (extChartAt J (φ x) (φ x))
          (mvfderiv I (extChartAt J (φ x) ∘ φ) x (b i))
          (mvfderiv I (extChartAt J (φ x) ∘ φ) x (b i)) := by
  let _ : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  set bF := Module.finBasis ℝ F; set ψ := extChartAt J (φ x)
  refine bF.ext_elem fun α ↦ ?_
  have hchain := mvfderiv_tensionField hφ (contMDiffAt_extChartCoordFun (J := J) (φ x) α) b
  rw [mvfderiv_extChartCoordFun_self] at hchain
  have hΔ_shift : laplaceBeltrami I (extChartCoordFun J (φ x) α ∘ φ) x =
      laplaceBeltrami I (bF.coord α ∘ ψ ∘ φ) x := by
    let g₁ : M → ℝ := bF.coord α ∘ ψ ∘ φ
    have hg₁ : ContMDiffAt I 𝓘(ℝ) 2 g₁ x :=
      ((bF.coord α).toContinuousLinearMap.contMDiff.contMDiffAt.comp (φ x)
        contMDiffAt_extChartAt).comp x hφ
    have heq : extChartCoordFun J (φ x) α ∘ φ = g₁ + fun _ ↦ -bF.coord α (ψ (φ x)) :=
      funext fun z ↦ by
        change bF.coord α (ψ (φ z) - ψ (φ x)) = bF.coord α (ψ (φ z)) + -bF.coord α (ψ (φ x))
        rw [map_sub, sub_eq_add_neg]
    rw [heq, laplaceBeltrami_eq_sum_hessian I _ x b, laplaceBeltrami_eq_sum_hessian I g₁ x b]
    exact Finset.sum_congr rfl fun i _ ↦ hessian_add_const_at hg₁ _ _ _
  have hLC :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection J N
  have hHess (i : ι) :
      hessian J (extChartCoordFun J (φ x) α) (φ x) (mfderiv I J φ x (b i)) (mfderiv I J φ x (b i)) =
        -bF.coord α (christoffelSecondKind
          ((ContMDiffNondegenerateMetric.ofRiemannianBundle J N).chartMetric (φ x)) (ψ (φ x))
          (mvfderiv I (ψ ∘ φ) x (b i)) (mvfderiv I (ψ ∘ φ) x (b i))) := by
    let w := mfderiv I J φ x (b i); let W : (y : N) → TangentSpace J y := FiberBundle.extend F w
    have hsub := hessian_apply_eq_mvfderiv_sub (φ x) (contMDiffAt_extChartCoordFun (φ x) α) W W
      (FiberBundle.mdifferentiableAt_extend J F w)
    dsimp only [W] at hsub; simp only [FiberBundle.extend_apply_self] at hsub
    have hev : (fun y ↦ mvfderiv J (extChartCoordFun J (φ x) α) y (FiberBundle.extend F w y))
        =ᶠ[𝓝 (φ x)] fun _ ↦ bF.coord α (tangentSpaceCastModel J (φ x) w) := by
      filter_upwards [chart_source_mem_nhds H' (φ x)] with y hy
      have hc := (bF.coord α).toContinuousLinearMap.mvfderiv_comp_apply
        ((mdifferentiableAt_extChartAt hy).sub (mdifferentiableAt_const (c := ψ (φ x))))
        (FiberBundle.extend F w y)
      have hmv_sub : mvfderiv J (⇑ψ - fun _ : N ↦ ψ (φ x)) y (FiberBundle.extend F w y) =
          tangentSpaceCastModel J (φ x) w := by
        rw [mvfderiv_sub (mdifferentiableAt_extChartAt hy) mdifferentiableAt_const,
          mvfderiv_const, sub_zero, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
          NormedSpace.fromTangentSpace_apply]
        exact mfderiv_extChartAt_extend w hy
      exact hc.trans (congrArg (bF.coord α) hmv_sub)
    have hmv_w : tangentSpaceCastModel J (φ x) w = mvfderiv I (ψ ∘ φ) x (b i) := by
      have hc := mvfderiv_comp_apply x (mdifferentiableAt_extChartAt (mem_chart_source H' (φ x)))
        (hφ.mdifferentiableAt (by simp)) (b i)
      rw [mvfderiv_apply_of_eventuallyEq_extChartAt EventuallyEq.rfl] at hc; exact hc.symm
    have hΓ := covariantDerivative_extend_eq_christoffelMap (cov := leviCivitaConnection J N) bF w w
    rw [hsub, hev.mvfderiv_eq, mvfderiv_const, zero_apply, zero_sub, hΓ,
      mvfderiv_extChartCoordFun_self (φ x) α
        (christoffelMap bF ((leviCivitaConnection J N).isCovariantDerivativeOn
          (s := (trivializationAt F (TangentSpace J) (φ x)).baseSet)) (φ x) w w)]
    exact congrArg (fun v ↦ -bF.coord α v) (by
      rw [← hmv_w]
      exact hLC.christoffelMap_apply_eq_christoffelSecondKind bF (mem_extChartAt_source (φ x))
        (by simp [J.range_eq_univ]) w w)
  rw [← bF.coord_apply, ← bF.coord_apply, basis_coord_sum_add_sum,
    show bF.coord α (tangentSpaceCastModel J (φ x) (tensionField I J φ x)) = _ from hchain,
    hΔ_shift]
  simp only [hHess, Finset.sum_neg_distrib, sub_neg_eq_add]; rfl

section FlatInnerProductTarget

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
private lemma hessian_innerSL_eq_zero (z y : F) (v w : TangentSpace 𝓘(ℝ, F) y) :
    hessian 𝓘(ℝ, F) (innerSL ℝ z) y v w = 0 := by
  have hgrad : DifferentiableAt ℝ (gradient (innerSL ℝ z : F → ℝ)) y := by
    rw [show gradient (innerSL ℝ z : F → ℝ) = fun _ ↦ z from funext fun _ ↦
      ((hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ)).2 (innerSL ℝ z).hasFDerivAt).gradient]
    exact differentiableAt_const z
  rw [hessian_eq_iteratedFDeriv_model_space hgrad, iteratedFDeriv_two_apply,
    show fderiv ℝ (innerSL ℝ z : F → ℝ) = fun _ ↦ innerSL ℝ z from
      funext fun _ ↦ (innerSL ℝ z).fderiv, fderiv_const_apply, zero_apply, zero_apply]

/-- **Flat inner-product target second-fundamental-form pairing.** -/
theorem inner_mapSecondFundamentalForm_vectorSpace {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (v w : TangentSpace I x) (z : F) :
    inner ℝ z (NormedSpace.fromTangentSpace (f x) (mapSecondFundamentalForm I 𝓘(ℝ, F) f x v w)) =
      hessian I (fun y ↦ inner ℝ z (f y)) x v w := by
  have hc := mvfderiv_mapSecondFundamentalForm hf ((innerSL ℝ z).contMDiff (n := 2)).contMDiffAt v w
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, (innerSL ℝ z).fderiv,
    hessian_innerSL_eq_zero, sub_zero] at hc
  exact hc

/-- **Flat inner-product target pairing bridge** for `tensionField`. -/
theorem inner_tensionField_vectorSpace {f : M → F} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (w : F) :
    inner ℝ w (NormedSpace.fromTangentSpace (f x) (tensionField I 𝓘(ℝ, F) f x)) =
      laplaceBeltrami I (fun y ↦ inner ℝ w (f y)) x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [tensionField_def, map_sum, inner_sum, laplaceBeltrami_eq_sum_hessian I _ x b]
  exact Finset.sum_congr rfl fun i _ ↦ inner_mapSecondFundamentalForm_vectorSpace hf (b i) (b i) w

/-- **Orthonormal-basis Laplace–Beltrami expansion** for flat inner-product targets. -/
theorem tensionField_vectorSpace_eq_sum {f : M → F} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    {κ : Type*} [Fintype κ] (bF : OrthonormalBasis κ ℝ F) :
    NormedSpace.fromTangentSpace (f x) (tensionField I 𝓘(ℝ, F) f x) =
      ∑ α, laplaceBeltrami I (fun y ↦ inner ℝ (f y) (bF α)) x • bF α := by
  conv_lhs => rw [← bF.sum_repr (NormedSpace.fromTangentSpace (f x) (tensionField I 𝓘(ℝ, F) f x))]
  refine Finset.sum_congr rfl fun α _ ↦ by
    simp only [bF.repr_apply_apply, inner_tensionField_vectorSpace hf (bF α), real_inner_comm]

/-- Harmonic-map criterion for maps into a flat inner product space `F`. -/
theorem isHarmonicMap_vectorSpace_iff {κ : Type*} [Fintype κ] (bF : OrthonormalBasis κ ℝ F)
    {f : M → F} :
    IsHarmonicMap I 𝓘(ℝ, F) f ↔
      ContMDiff I 𝓘(ℝ, F) 2 f ∧ ∀ x α, laplaceBeltrami I (fun y ↦ inner ℝ (f y) (bF α)) x = 0 :=
  isHarmonicMap_iff.trans <| and_congr_right fun hf ↦
    ⟨fun hτ x α ↦ by
       rw [show (fun y ↦ inner ℝ (f y) (bF α)) = fun y ↦ inner ℝ (bF α) (f y) from
         funext fun y ↦ real_inner_comm (bF α) (f y), ← inner_tensionField_vectorSpace (hf x),
         hτ x, map_zero, inner_zero_right],
     fun hΔ x ↦ (NormedSpace.fromTangentSpace (f x)).injective <| by
       simp [tensionField_vectorSpace_eq_sum (hf x) bF, hΔ x]⟩

end FlatInnerProductTarget

/-- **Scalar target bridge for `mapSecondFundamentalForm`:** `(∇ df)_x = Hess_M f_x`. -/
theorem mapSecondFundamentalForm_scalar {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (v w : TangentSpace I x) :
    NormedSpace.fromTangentSpace (f x) (mapSecondFundamentalForm I 𝓘(ℝ) f x v w) =
      hessian I f x v w := by simpa using inner_mapSecondFundamentalForm_vectorSpace hf v w (1 : ℝ)

/-- **Scalar target bridge for `tensionField`:** `τ(f)(x) = Δ_M f(x)` when `f` is `C²` at `x`. -/
theorem tensionField_scalar {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    NormedSpace.fromTangentSpace (f x) (tensionField I 𝓘(ℝ) f x) = laplaceBeltrami I f x := by
  simpa using inner_tensionField_vectorSpace hf (1 : ℝ)

/-- Pointwise harmonicity of `f : M → ℝ` at `x` iff `C²` at `x` and `laplaceBeltrami I f x = 0`. -/
theorem isHarmonicMapAt_scalar_iff {f : M → ℝ} {x : M} :
    IsHarmonicMapAt I 𝓘(ℝ) f x ↔ ContMDiffAt I 𝓘(ℝ) 2 f x ∧ laplaceBeltrami I f x = 0 :=
  isHarmonicMapAt_iff.trans <| and_congr_right fun hf ↦
    ⟨fun hτ ↦ by rw [← tensionField_scalar hf, hτ, map_zero],
     fun hΔ ↦ (NormedSpace.fromTangentSpace (f x)).injective (by simp [tensionField_scalar hf, hΔ])⟩

/-- **Scalar harmonic-map equivalence:** `f : M → ℝ` is harmonic iff `C²` and `Δ_M f = 0`. -/
theorem isHarmonicMap_scalar_iff {f : M → ℝ} :
    IsHarmonicMap I 𝓘(ℝ) f ↔ ContMDiff I 𝓘(ℝ) 2 f ∧ ∀ x, laplaceBeltrami I f x = 0 := by
  simp only [isHarmonicMap_iff_forall_isHarmonicMapAt, isHarmonicMapAt_scalar_iff, forall_and]; rfl

end CoordinatesAndFlatBridges
end C2Domain

section ExtrinsicSecondFundamentalFormBridge

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Extrinsic second fundamental form bridge** to `manifoldSecondFundamentalForm`. -/
theorem fromTangentSpace_mapSecondFundamentalForm_eq_manifoldSecondFundamentalForm
    (f : M → F) (x : M) (v w : TangentSpace I x) :
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    NormedSpace.fromTangentSpace (f x) (mapSecondFundamentalForm I 𝓘(ℝ, F) f x v w) =
      CovariantDerivative.manifoldSecondFundamentalForm I f x v w := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  dsimp only
  by_cases hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x
  · refine ext_inner_left ℝ fun z ↦ ?_
    rw [inner_mapSecondFundamentalForm_vectorSpace hf v w z]
    have hW : MDiffAt (T% (FiberBundle.extend E w)) x := FiberBundle.mdifferentiableAt_extend I E w
    have hH := hessian_apply_eq_mvfderiv_sub x ((innerSL ℝ z).contMDiff.contMDiffAt.comp x hf)
      (FiberBundle.extend E v) (FiberBundle.extend E w) hW
    have hII := CovariantDerivative.manifoldSecondFundamentalForm_apply_of_mdifferentiableAt hf v hW
    simp only [FiberBundle.extend_apply_self] at hH hII
    have hev : (fun y ↦ mvfderiv I ((innerSL ℝ z) ∘ f) y (FiberBundle.extend E w y)) =ᶠ[𝓝 x]
        (innerSL ℝ z) ∘ fun y ↦ mvfderiv I f y (FiberBundle.extend E w y) :=
      (ContMDiffAt.eventually_mdifferentiableAt hf (by norm_num)).mono fun y hfy ↦
        (innerSL ℝ z).mvfderiv_comp_apply hfy _
    change hessian I ((innerSL ℝ z) ∘ f) x v w = _
    rw [hH, hev.mvfderiv_eq,
      (innerSL ℝ z).mvfderiv_comp_apply (TauCeti.mdifferentiableAt_mvfderiv_apply hf (by simp) hW)
        v,
      (innerSL ℝ z).mvfderiv_comp_apply (hf.mdifferentiableAt (by simp))
        (leviCivitaConnection I M (FiberBundle.extend E w) x v), hII, inner_sub_right]; rfl
  · rw [mapSecondFundamentalForm_of_not_contMDiffAt hf,
      CovariantDerivative.manifoldSecondFundamentalForm_of_not_contMDiffAt hf]; rfl

/-- **Extrinsic mean-curvature bridge** to `CovariantDerivative.manifoldMeanCurvature`. -/
theorem fromTangentSpace_tensionField_eq_manifoldMeanCurvature (f : M → F) (x : M) :
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    NormedSpace.fromTangentSpace (f x) (tensionField I 𝓘(ℝ, F) f x) =
      CovariantDerivative.manifoldMeanCurvature I f x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  simpa only [tensionField_def, CovariantDerivative.manifoldMeanCurvature_def, map_sum] using
    Finset.sum_congr rfl fun _ _ ↦
      fromTangentSpace_mapSecondFundamentalForm_eq_manifoldSecondFundamentalForm f x _ _
end ExtrinsicSecondFundamentalFormBridge

section NonVacuityWitnesses

/-- Positive witness: `id : ℝ → ℝ` is both a harmonic map and a harmonic morphism. -/
theorem isHarmonicMap_and_isHarmonicMorphism_id_real :
    IsHarmonicMap 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) ∧ IsHarmonicMorphism 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) :=
  ⟨isHarmonicMap_id, IsHarmonicMorphism.id⟩

/-- Explicit tension-field calculation on `ℝ`: `t ↦ t ^ 2` has constant tension field `2`. -/
theorem tensionField_sq_real (x : ℝ) :
    NormedSpace.fromTangentSpace (x ^ 2) (tensionField 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ t ^ 2) x) = 2 := by
  have hf : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (fun t : ℝ ↦ t ^ 2) x :=
    ((contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2).contMDiff.contMDiffAt
  rw [tensionField_scalar hf, show (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ ‖t‖ ^ 2 from funext (by simp),
    laplaceBeltrami_norm_sq, Module.finrank_self, Nat.cast_one, mul_one]

/-- Negative witness on `ℝ`: `t ↦ t ^ 2` is neither harmonic nor a harmonic morphism. -/
theorem not_isHarmonicMap_and_not_isHarmonicMorphism_sq_real :
    ¬ IsHarmonicMapAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ t ^ 2) 0 ∧
      ¬ IsHarmonicMap 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ t ^ 2) ∧
      ¬ IsHarmonicMorphism 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ t ^ 2) := by
  have hnotAt : ¬ IsHarmonicMapAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ t ^ 2) 0 := fun ⟨_, h0⟩ ↦ by
    have h2 := tensionField_sq_real 0; rw [h0, map_zero] at h2; norm_num at h2
  refine ⟨hnotAt, fun h ↦ hnotAt (h.isHarmonicMapAt 0), fun hmorph ↦ ?_⟩
  have hid : ∀ y ∈ (Set.univ : Set ℝ), laplaceBeltrami 𝓘(ℝ) (id : ℝ → ℝ) y = 0 := fun y _ ↦ by
    simpa [tensionField_id] using
      (tensionField_scalar (I := 𝓘(ℝ)) (f := id) (x := y) contMDiffAt_id).symm
  have hpull := (hmorph.2 Set.univ isOpen_univ id contMDiff_id.contMDiffOn hid).2 0 (mem_univ 0)
  have hf : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (fun t : ℝ ↦ t ^ 2) 0 :=
    ((contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2).contMDiff.contMDiffAt
  have h2 := (tensionField_scalar hf).symm.trans (tensionField_sq_real 0)
  change laplaceBeltrami 𝓘(ℝ) (fun t : ℝ ↦ t ^ 2) 0 = 0 at hpull; linarith

/-- Non-vacuity witness for two-dimensional domain conformal invariance on `ℝ²`. -/
theorem exists_finrank_eq_two_harmonic_witness :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧ ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsHarmonicMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) φ ∧ ¬ Function.Injective φ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨finrank_euclideanSpace_fin, innerSL ℝ e₀, isHarmonicMap_scalar_iff.2
    ⟨(innerSL ℝ e₀).contMDiff, fun x ↦ by
      rw [laplaceBeltrami_eq_sum_hessian _ _ x (stdOrthonormalBasis ℝ _)]
      exact Finset.sum_eq_zero fun _ _ ↦ hessian_innerSL_eq_zero e₀ x _ _⟩, fun hinj ↦ ?_⟩
  have h01 : (0 : EuclideanSpace ℝ (Fin 2)) = e₁ :=
    hinj (by simp [e₀, e₁, PiLp.inner_apply, PiLp.single_apply])
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h01
  norm_num [e₁, PiLp.single_apply] at h1

end NonVacuityWitnesses
end TauCeti.Manifold

namespace TauCeti.WithMetric
section LaplaceBeltramiWithMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- Transport of the Laplace–Beltrami operator from a metric-indexed copy `WithMetric g` to the
underlying manifold `M` carrying the same `Cⁿ` (`1 ≤ n`) Riemannian metric `g`. -/
theorem laplaceBeltrami_comp_ofWithMetric {n : WithTop ℕ∞}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    (let _ : IsContMDiffRiemannianBundle I 1 E (fun z : WithMetric g ↦ TangentSpace I z) :=
        IsContMDiffRiemannianBundle.of_le hn;
      TauCeti.Manifold.laplaceBeltrami I (u ∘ ofWithMetric) (toWithMetric g x)) =
    (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
        let _ : IsContMDiffRiemannianBundle I n E (fun z : M ↦ TangentSpace I z) :=
          Bundle.instIsContMDiffRiemannianBundle g
        IsContMDiffRiemannianBundle.of_le hn;
      TauCeti.Manifold.laplaceBeltrami I u x) := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
    let _ : IsContMDiffRiemannianBundle I n E (fun z : M ↦ TangentSpace I z) :=
      Bundle.instIsContMDiffRiemannianBundle g
    IsContMDiffRiemannianBundle.of_le hn
  let _ : IsContMDiffRiemannianBundle I 1 E (fun z : WithMetric g ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.of_le hn
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let e : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I (toWithMetric g x) :=
    (LinearEquiv.refl ℝ E).isometryOfInner fun v w ↦ by
      let v' : TangentSpace I (toWithMetric g x) := v
      let w' : TangentSpace I (toWithMetric g x) := w
      change @inner ℝ (TangentSpace I (toWithMetric g x)) _ v' w' = g.inner x v w
      rw [WithMetric.inner_def (toWithMetric g x) v' w',
        mfderiv_ofWithMetric_apply (toWithMetric g x) v',
        mfderiv_ofWithMetric_apply (toWithMetric g x) w']
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian I (u ∘ ofWithMetric)
      (toWithMetric g x) (b.map e),
    TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian I u x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (b.map e) i = mfderiv I I (toWithMetric g) x (b i) by
    rw [mfderiv_toWithMetric_apply]; rfl]
  exact hessian_comp_ofWithMetric hn hu (b i) (b i)

end LaplaceBeltramiWithMetric

section DomainConformalInvariance

variable {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J 2 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- **Two-dimensional domain conformal covariance of `tensionField` (`C¹` metric).** -/
theorem tensionField_rescale_of_finrank_eq_two (hdim : Module.finrank ℝ E = 2)
    (g : ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hf_pos : ∀ x, 0 < f x) (φ : M → N) (x : M) :
    TauCeti.Manifold.tensionField I J (φ ∘ ofWithMetric)
        (toWithMetric (g.rescale f hf hf_pos) x) =
      (f x)⁻¹ • TauCeti.Manifold.tensionField I J (φ ∘ ofWithMetric) (toWithMetric g x) := by
  set g' := g.rescale f hf hf_pos
  have hcont_iff (h : ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x)) :
      ContMDiffAt I J 2 (φ ∘ ofWithMetric) (toWithMetric h x) ↔ ContMDiffAt I J 2 φ x :=
    ⟨fun hc ↦ hc.comp x (contMDiff_toWithMetric (g := h)).contMDiffAt,
      fun hc ↦ hc.comp (toWithMetric h x) contMDiff_ofWithMetric.contMDiffAt⟩
  by_cases hφ : ContMDiffAt I J 2 φ x
  · have hφ' := (hcont_iff g').2 hφ; have hφg := (hcont_iff g).2 hφ
    let bg := stdOrthonormalBasis ℝ (TangentSpace I (toWithMetric g x))
    let s : ℝ := (Real.sqrt (f x))⁻¹
    have hs_pos : 0 < s := inv_pos.2 (Real.sqrt_pos.2 (hf_pos x))
    have hss : s * s = (f x)⁻¹ := by
      dsimp only [s]; rw [← mul_inv, Real.mul_self_sqrt (hf_pos x).le]
    let e_lin : TangentSpace I (toWithMetric g x) ≃ₗ[ℝ] TangentSpace I (toWithMetric g' x) :=
      { toFun := fun v ↦ s • v, invFun := fun v ↦ s⁻¹ • v, map_add' := smul_add s
        map_smul' := smul_comm s, left_inv := inv_smul_smul₀ hs_pos.ne'
        right_inv := smul_inv_smul₀ hs_pos.ne' }
    let bg' := bg.map <| e_lin.isometryOfInner fun v w ↦ by
      have hlhs := WithMetric.inner_def (toWithMetric g' x) (e_lin v) (e_lin w)
      have hrhs := WithMetric.inner_def (toWithMetric g x) v w
      rw [mfderiv_ofWithMetric_apply (toWithMetric g' x) (e_lin v),
        mfderiv_ofWithMetric_apply (toWithMetric g' x) (e_lin w)] at hlhs
      rw [mfderiv_ofWithMetric_apply (toWithMetric g x) v,
        mfderiv_ofWithMetric_apply (toWithMetric g x) w] at hrhs
      let vx : TangentSpace I x := v; let wx : TangentSpace I x := w
      refine hlhs.trans (((ContMDiffRiemannianMetric.rescale_inner g f hf hf_pos x (s • vx)
        (s • wx)).trans ?_).trans hrhs.symm)
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
        show f x * (s * (s * g.inner x vx wx)) = (f x * (s * s)) * g.inner x vx wx by ring,
        hss, mul_inv_cancel₀ (hf_pos x).ne', one_mul]
    symm; rw [TauCeti.Manifold.eq_tensionField_iff hφ' bg']; intro u hu
    change TauCeti.Manifold.laplaceBeltrami I ((u ∘ φ) ∘ ofWithMetric) (toWithMetric g' x) = _
    have huφ : ContMDiffAt I 𝓘(ℝ) 2 (u ∘ φ) x := hu.comp x hφ
    have h1 := laplaceBeltrami_comp_ofWithMetric g' (le_refl 1) huφ
    have h2 := laplaceBeltrami_comp_ofWithMetric g (le_refl 1) huφ
    have hlap_eq : TauCeti.Manifold.laplaceBeltrami I ((u ∘ φ) ∘ ofWithMetric) (toWithMetric g' x) =
        (f x)⁻¹ * TauCeti.Manifold.laplaceBeltrami I ((u ∘ φ) ∘ ofWithMetric)
          (toWithMetric g x) := by
      dsimp only at h1 h2; rw [h1, h2]
      refine (g.laplaceBeltrami_rescale (le_refl 1) hf hf_pos huφ).trans ?_
      rw [hdim]; simp only [Nat.cast_ofNat, sub_self, zero_div, zero_mul, add_zero]
    rw [hlap_eq]
    change (f x)⁻¹ *
        TauCeti.Manifold.laplaceBeltrami I (u ∘ (φ ∘ ofWithMetric)) (toWithMetric g x) = _
    rw [TauCeti.Manifold.laplaceBeltrami_comp_manifold hφg hu bg, real_inner_smul_right, mul_add,
      Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdφ : mfderiv I J (φ ∘ ofWithMetric) (toWithMetric g' x) (bg' i) =
        s • mfderiv I J (φ ∘ ofWithMetric) (toWithMetric g x) (bg i) := by
      have hc1 := DFunLike.congr_fun
        (mfderiv_comp_ofWithMetric (I' := J) φ (toWithMetric g' x)) (bg' i)
      have hc2 := DFunLike.congr_fun
        (mfderiv_comp_ofWithMetric (I' := J) φ (toWithMetric g x)) (bg i)
      rw [ContinuousLinearMap.comp_apply,
        mfderiv_ofWithMetric_apply (toWithMetric g' x) (bg' i)] at hc1
      rw [ContinuousLinearMap.comp_apply,
        mfderiv_ofWithMetric_apply (toWithMetric g x) (bg i)] at hc2
      exact hc1.trans ((map_smul (mfderiv I J φ x) s (bg i : TangentSpace I x)).trans
        (congrArg (s • ·) hc2.symm))
    change (f x)⁻¹ * TauCeti.Manifold.hessian J u (φ x) _ _ =
      TauCeti.Manifold.hessian J u (φ x)
        (mfderiv I J (φ ∘ ofWithMetric) (toWithMetric g' x) (bg' i))
        (mfderiv I J (φ ∘ ofWithMetric) (toWithMetric g' x) (bg' i))
    rw [hdφ, TauCeti.Manifold.hessian_smul_left, TauCeti.Manifold.hessian_smul_right, ← hss]; ring
  · rw [TauCeti.Manifold.tensionField_of_not_contMDiffAt (mt (hcont_iff g').1 hφ),
      TauCeti.Manifold.tensionField_of_not_contMDiffAt (mt (hcont_iff g).1 hφ), smul_zero]

/-- **Pointwise conformal invariance of harmonicity in domain dimension two (`C¹` metric).** -/
theorem isHarmonicMapAt_rescale_iff_of_finrank_eq_two (hdim : Module.finrank ℝ E = 2)
    (g : ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hf_pos : ∀ x, 0 < f x) {φ : M → N} {x : M} :
    TauCeti.Manifold.IsHarmonicMapAt I J (φ ∘ ofWithMetric)
        (toWithMetric (g.rescale f hf hf_pos) x) ↔
      TauCeti.Manifold.IsHarmonicMapAt I J (φ ∘ ofWithMetric) (toWithMetric g x) := by
  rw [TauCeti.Manifold.isHarmonicMapAt_iff, TauCeti.Manifold.isHarmonicMapAt_iff,
    tensionField_rescale_of_finrank_eq_two hdim g hf hf_pos φ x,
    smul_eq_zero_iff_right (inv_ne_zero (hf_pos x).ne')]
  exact and_congr_left fun _ ↦
    ⟨fun h ↦ (h.comp x (contMDiff_toWithMetric (g := g.rescale f hf hf_pos)).contMDiffAt).comp
      (toWithMetric g x) contMDiff_ofWithMetric.contMDiffAt,
     fun h ↦ (h.comp x (contMDiff_toWithMetric (g := g)).contMDiffAt).comp
      (toWithMetric (g.rescale f hf hf_pos) x) contMDiff_ofWithMetric.contMDiffAt⟩

/-- **Global conformal invariance of harmonic maps in domain dimension two (`C¹` metric).** -/
theorem isHarmonicMap_rescale_iff_of_finrank_eq_two (hdim : Module.finrank ℝ E = 2)
    (g : ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hf_pos : ∀ x, 0 < f x) {φ : M → N} :
    TauCeti.Manifold.IsHarmonicMap I J (φ ∘ ofWithMetric : WithMetric (g.rescale f hf hf_pos) → N) ↔
      TauCeti.Manifold.IsHarmonicMap I J (φ ∘ ofWithMetric : WithMetric g → N) := by
  simp only [TauCeti.Manifold.isHarmonicMap_iff_forall_isHarmonicMapAt]
  exact ⟨fun h p ↦ (isHarmonicMapAt_rescale_iff_of_finrank_eq_two hdim g hf hf_pos).1
      (by simpa using h (toWithMetric _ p.ofWithMetric)),
    fun h p ↦ (isHarmonicMapAt_rescale_iff_of_finrank_eq_two hdim g hf hf_pos).2
      (by simpa using h (toWithMetric g p.ofWithMetric))⟩

end DomainConformalInvariance
end TauCeti.WithMetric
end
end

