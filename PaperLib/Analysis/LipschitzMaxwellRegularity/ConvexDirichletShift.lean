module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.ChartSobolevMap
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev

import PaperLib.Analysis.ConvexPolyhedronSobolev.BochnerReilly
import PaperLib.Analysis.LipschitzMaxwellRegularity.ConvexExhaustion
import PaperLib.Analysis.LipschitzMaxwellRegularity.HalfSpaceReflection
import PaperLib.Analysis.LipschitzMaxwellRegularity.InterfaceChartMeasure
import PaperLib.Analysis.LipschitzMaxwellRegularity.OddReflectionApprox
import PaperLib.Analysis.LipschitzMaxwellRegularity.OuterBoundaryShift
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.DirichletProblem.Poincare
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Global $H^2$ Dirichlet Poisson Shift on Bounded Convex Domains in $\mathbb{R}^3$

This module proves Grisvard's global $H^2$ shift theorem (Grisvard 2011, Thm. 3.2.1.2) for the
Dirichlet Poisson equation $-\mathrm{div}(\kappa \nabla u) = f$ on every bounded open convex
domain $\Omega \subset \mathbb{R}^3$ with constant conductivity $\kappa > 0$:

1. **Smooth convex sublevel Bochner--Reilly inequality**:
   On every smooth convex sublevel domain $\Omega = \{\varphi < 0\}$ equipped with uniform $C^3$
   graph charts whose outward normals match $\|\nabla \varphi\|^{-1} \nabla \varphi$, every
   $u \in C^3(\mathbb{R}^3)$ vanishing on $\partial\Omega$ satisfies
   $\int_\Omega \|D(\nabla u)\|_{\mathrm{HS}}^2 \le \int_\Omega (\Delta u)^2$.
2. **$W^{2,2} \cap H^1_0$ passage by odd-reflection approximation**:
   Approximating $W \in W^{2,2}(\Omega) \cap H^1_0(\Omega)$ via
   `MeasureTheory.exists_contDiff_three_zero_frontier_wkp_two_approx` transfers the
   Bochner--Reilly inequality to strong $W^{2,2}$ solutions of $-\Delta W = f$ on smooth convex
   sublevels.
3. **Smooth convex inner exhaustion**:
   Exhausting any bounded open convex domain $\Omega \subset \mathbb{R}^3$ by smooth convex
   sublevels $\Omega_k \uparrow \Omega$ from `MeasureTheory.exists_smooth_convex_exhaustion`,
   solving $-\Delta v_k = f|_{\Omega_k}$ in $H^1_0(\Omega_k)$, passing to the limit via Dirichlet
   orthogonality $\nabla \tilde v_k \to \nabla u$ in $L^2(\Omega)$, and lifting the distributional
   Hessian bounds yields `MeasureTheory.exists_convex_dirichlet_poisson_wkp_two_shift`.

## Main declarations

* `MeasureTheory.exists_convex_dirichlet_poisson_wkp_two_shift`
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace MeasureTheory

/-! ### Bochner--Reilly inequality on smooth convex sublevels -/

section SmoothConvexBochnerReilly

private lemma fderivDiv_eq_tr_ns {F : Euclid3 → Euclid3} (hF : Differentiable ℝ F)
    (x : Euclid3) :
    fderivDivergence F x = LinearMap.trace ℝ Euclid3 (fderiv ℝ F x).toLinearMap := by
  rw [fderivDivergence_apply,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj j
  have hproj : HasFDerivAt (fun y : Euclid3 ↦ F y j) (pj.comp (fderiv ℝ F x)) x :=
    pj.hasFDerivAt.comp x (hF x).hasFDerivAt
  rw [hproj.fderiv]
  simp [pj, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, LinearMap.toMatrix_apply]

private lemma cont_fderivDiv_ns {F : Euclid3 → Euclid3} (hF : ContDiff ℝ 1 F) :
    Continuous (fderivDivergence F) := by
  have heq : fderivDivergence F =
      fun x ↦ TauCeti.traceCLM ℝ Euclid3 (fderiv ℝ F x) := funext fun x ↦ by
    rw [fderivDiv_eq_tr_ns (hF.differentiable one_ne_zero) x, TauCeti.traceCLM_apply]
  rw [heq]
  exact (TauCeti.traceCLM ℝ Euclid3).continuous.comp (hF.continuous_fderiv one_ne_zero)

private lemma setIntegral_fderivDivergence_eq_zero_of_tsupport_subset {Ω : Set Euclid3}
    {F : Euclid3 → Euclid3} (hF : ContDiff ℝ 1 F) (hFs : HasCompactSupport F)
    (hFsub : tsupport F ⊆ Ω) :
    ∫ x in Ω, fderivDivergence F x = 0 := by
  have hzero : ∀ x ∉ Ω, fderivDivergence F x = 0 := fun x hx ↦ by
    have hxnot : x ∉ tsupport F := fun hm ↦ hx (hFsub hm)
    have hfev : F =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hxnot
    rw [fderivDiv_eq_tr_ns (hF.differentiable one_ne_zero) x, hfev.fderiv_eq]
    simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have heq : fderivDivergence F = fun x ↦ TauCeti.traceCLM ℝ Euclid3 (fderiv ℝ F x) :=
    funext fun x ↦ by
      rw [fderivDiv_eq_tr_ns (hF.differentiable one_ne_zero) x, TauCeti.traceCLM_apply]
  rw [heq]
  have hint : Integrable (fderiv ℝ F) volume :=
    (hF.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hFs.fderiv (𝕜 := ℝ))
  rw [(TauCeti.traceCLM ℝ Euclid3).integral_comp_comm hint,
    TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport hF hFs, map_zero]

private lemma bochnerReilly_hessian_le_laplacian_of_smooth_convex_sublevel
    {Ω : Set Euclid3} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {φ : Euclid3 → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_conv : ConvexOn ℝ univ φ)
    (hfr_eq : frontier Ω = {x : Euclid3 | φ x = 0})
    (hgrad_ne : ∀ z ∈ frontier Ω, ∇ φ z ≠ 0)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (hcharts : ∀ z ∈ frontier Ω, ∃ C : BoundaryGraphChart 3,
      C.center = z ∧ C.profile 0 = 0 ∧ ContDiff ℝ 3 C.profile ∧
      (∀ m ≤ 2, ∀ y' : NsEuc2, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M) ∧
      C.MatchesCylinder r₀ M Ω ∧
      ∀ y' ∈ ball (0 : NsEuc2) r₀,
        nsChartOutNormal C y' =
          ‖∇ φ (chartGraphMap C y')‖⁻¹ • ∇ φ (chartGraphMap C y'))
    {u : Euclid3 → ℝ} (hu_cd : ContDiff ℝ 3 u) (hu0 : ∀ z ∈ frontier Ω, u z = 0) :
    ∫ x in Ω, (TauCeti.iteratedGradientChain u 1 x).hilbertSchmidtNorm ^ 2 ≤
      ∫ x in Ω, (Δ u x) ^ 2 := by
  let F : Euclid3 → Euclid3 := TauCeti.bochnerReillyField u
  have hF_cd : ContDiff ℝ 1 F := TauCeti.contDiff_bochnerReillyField hu_cd
  have hF_diff : Differentiable ℝ F := hF_cd.differentiable one_ne_zero
  -- Cover compact `frontier Ω` with finitely many `C^3` chart cylinders.
  have hfr_cpt : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_cov : frontier Ω ⊆ ⋃ z : frontier Ω, Metric.ball z.val (r₀ / (M + 2)) :=
    fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨t, ht_cov⟩ :=
    hfr_cpt.elim_finite_subcover (fun z : frontier Ω ↦ Metric.ball z.val (r₀ / (M + 2)))
      (fun _ ↦ Metric.isOpen_ball) hfr_cov
  let N : ℕ := t.card
  let eFin : Fin N ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  choose C_of hC_center hC_zero hC_cd hC_bd hC_match hC_norm using
    fun z (hz : z ∈ frontier Ω) ↦ hcharts z hz
  let C : Fin N → BoundaryGraphChart 3 := fun j ↦ C_of (eFin j).val.val (eFin j).val.property
  have hC_lip : ∀ j : Fin N, ∀ a b : NsEuc2,
      |(C j).profile a - (C j).profile b| ≤ M * ‖a - b‖ := fun j ↦ by
    have hdiff := (hC_cd (eFin j).val.val (eFin j).val.property).differentiable (by norm_num)
    have hL : LipschitzWith ⟨M, hM.le⟩ (C j).profile :=
      lipschitzWith_of_nnNorm_fderiv_le hdiff fun a ↦ by
        change ‖fderiv ℝ (C j).profile a‖ ≤ M
        simpa [norm_iteratedFDeriv_one] using
          hC_bd (eFin j).val.val (eFin j).val.property 1 (by omega) a
    intro a b
    have h := hL.dist_le_mul a b
    rw [Real.dist_eq, dist_eq_norm] at h
    exact h
  let U : Fin (N + 1) → Set Euclid3 :=
    Fin.cases Ω (fun j ↦ chartUnflatten (C j) '' flatCylinder r₀)
  have hU_open : ∀ i : Fin (N + 1), IsOpen (U i) := by
    refine Fin.cases hΩ fun j ↦ ?_
    have hEq : chartUnflatten (C j) '' flatCylinder r₀ =
        chartFlatten (C j) ⁻¹' flatCylinder r₀ := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; simpa [mem_preimage] using hy
      · intro hx; exact ⟨chartFlatten (C j) x, hx, chartUnflatten_chartFlatten (C j) x⟩
    rw [show U j.succ = chartUnflatten (C j) '' flatCylinder r₀ from rfl, hEq]
    exact (isOpen_flatCylinder r₀).preimage
      (contDiff_chartFlatten (C j) (hC_cd (eFin j).val.val (eFin j).val.property)).continuous
  have hcl_cov : closure Ω ⊆ ⋃ i : Fin (N + 1), U i := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact mem_iUnion.2 ⟨0, hxΩ⟩
    · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.interior_eq]⟩
      obtain ⟨z, hz_t, hx_ball⟩ := mem_iUnion₂.1 (ht_cov hxfr)
      let j : Fin N := eFin.symm ⟨z, hz_t⟩
      have hzj : (eFin j).val.val = z.val :=
        congrArg (fun p : t ↦ p.val.val) (eFin.apply_symm_apply ⟨z, hz_t⟩)
      have hx_ball' : x ∈ Metric.ball (C j).center (r₀ / (M + 2)) := by
        rw [hC_center (eFin j).val.val (eFin j).val.property, hzj]
        exact hx_ball
      have hflat_mem := chartFlatten_mapsTo_flatCylinder_of_ball (C j) hr₀ hM.le
        (hC_zero (eFin j).val.val (eFin j).val.property) (hC_lip j) hx_ball'
      exact mem_iUnion.2 ⟨j.succ, ⟨chartFlatten (C j) x, hflat_mem,
        chartUnflatten_chartFlatten (C j) x⟩⟩
  obtain ⟨θ, hθ_cd, hθ_supp, hθ_sub, hθ_nn, hθ_sum⟩ :=
    exists_smooth_partition_of_unity_openCover hbdd.isCompact_closure hU_open hcl_cov
  let G : Fin (N + 1) → Euclid3 → Euclid3 := fun i x ↦ θ i x • F x
  have hG_cd : ∀ i, ContDiff ℝ 1 (G i) := fun i ↦
    ((hθ_cd i).of_le (by simp)).smul hF_cd
  have hG_supp : ∀ i, HasCompactSupport (G i) := fun i ↦ (hθ_supp i).smul_right
  have hG_sub : ∀ i, tsupport (G i) ⊆ U i := fun i ↦
    (tsupport_smul_subset_left (f := θ i) (g := F)).trans (hθ_sub i)
  have hdiv_sum : ∀ x ∈ Ω,
      fderivDivergence F x = ∑ i : Fin (N + 1), fderivDivergence (G i) x := by
    intro x hx
    have hev : F =ᶠ[𝓝 x] fun y ↦ ∑ i : Fin (N + 1), G i y := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      simp only [G, ← Finset.sum_smul, hθ_sum y (subset_closure hy), one_smul]
    rw [fderivDiv_eq_tr_ns hF_diff x, hev.fderiv_eq]
    have hfd_sum : fderiv ℝ (fun y ↦ ∑ i : Fin (N + 1), G i y) x =
        ∑ i : Fin (N + 1), fderiv ℝ (G i) x :=
      (HasFDerivAt.fun_sum fun i _ ↦
        ((hG_cd i).differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [hfd_sum, ContinuousLinearMap.toLinearMap_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (fderivDiv_eq_tr_ns ((hG_cd i).differentiable one_ne_zero) x).symm
  have hG_int : ∀ i, IntegrableOn (fderivDivergence (G i)) Ω volume := fun i ↦
    ((cont_fderivDiv_ns (hG_cd i)).continuousOn.integrableOn_compact
      hbdd.isCompact_closure).mono_set subset_closure
  have hint_nonneg : 0 ≤ ∫ x in Ω, fderivDivergence F x := by
    rw [setIntegral_congr_fun hΩ.measurableSet hdiv_sum,
      integral_finsetSum Finset.univ (fun i _ ↦ hG_int i)]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hsub0 : tsupport (G 0) ⊆ Ω := hG_sub 0
      rw [setIntegral_fderivDivergence_eq_zero_of_tsupport_subset (hG_cd 0) (hG_supp 0) hsub0]
    · rw [setIntegral_fderivDivergence_eq_chartGraph hΩ (C j) hM.le
        (hC_zero (eFin j).val.val (eFin j).val.property)
        ((hC_cd (eFin j).val.val (eFin j).val.property).of_le (by norm_num))
        (hC_bd (eFin j).val.val (eFin j).val.property)
        (hC_match (eFin j).val.val (eFin j).val.property)
        (hG_cd j.succ) (hG_supp j.succ) (hG_sub j.succ)]
      refine setIntegral_nonneg measurableSet_ball fun y' hy' ↦ ?_
      have hy_cyl : @euclideanSplitJoin 3 y' 0 ∈ flatCylinder r₀ := by
        rw [mem_flatCylinder]
        refine ⟨by simpa using hy', ?_⟩
        simpa [abs_zero] using hr₀
      have hxfr : chartGraphMap (C j) y' ∈ frontier Ω := by
        rw [← chartUnflatten_splitJoin_zero]
        exact (chartUnflatten_mem_iff_of_matchesCylinder (C j) hM.le
          (hC_zero (eFin j).val.val (eFin j).val.property) (hC_lip j)
          (hC_match (eFin j).val.val (eFin j).val.property) hy_cyl).2.2 (by simp)
      have hφ0 : φ (chartGraphMap (C j) y') = 0 := by
        simpa [hfr_eq] using hxfr
      have hbr_nn : 0 ≤ ⟪F (chartGraphMap (C j) y'),
          ‖∇ φ (chartGraphMap (C j) y')‖⁻¹ • ∇ φ (chartGraphMap (C j) y')⟫_ℝ :=
        TauCeti.inner_bochnerReillyField_nonneg_of_convexOn_levelSet isOpen_univ (mem_univ _)
          ((hφ_cd.of_le (by simp)).contDiffOn) hφ_conv hφ0
          (hgrad_ne _ hxfr) ((hu_cd.of_le (by norm_num)).contDiffOn)
          (fun z _ hz ↦ hu0 z (by simpa [hfr_eq] using hz))
      rw [hC_norm (eFin j).val.val (eFin j).val.property y' hy']
      simp only [G, real_inner_smul_left]
      exact mul_nonneg (mul_nonneg (hθ_nn j.succ _) hbr_nn) (chartSurfaceJacobian_pos (C j) y').le
  have hdiv_pt : ∀ x, fderivDivergence F x =
      (Δ u x) ^ 2 - (TauCeti.iteratedGradientChain u 1 x).hilbertSchmidtNorm ^ 2 := fun x ↦ by
    rw [fderivDiv_eq_tr_ns hF_diff x]
    exact TauCeti.trace_fderiv_bochnerReillyField hu_cd.contDiffAt
  have hchain_cd : ContDiff ℝ 1 (TauCeti.iteratedGradientChain u 1) :=
    contDiff_iff_contDiffAt.2 fun x ↦
      TauCeti.contDiffAt_iteratedGradientChain hu_cd.contDiffAt 1 (by norm_num)
  have hcont_hs :
      Continuous (fun x ↦ (TauCeti.iteratedGradientChain u 1 x).hilbertSchmidtNorm ^ 2) := by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have heq : (fun x ↦ (TauCeti.iteratedGradientChain u 1 x).hilbertSchmidtNorm ^ 2) =
        fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          ⟪b j, TauCeti.iteratedGradientChain u 1 x (b i)⟫_ℝ ^ 2 :=
      funext fun x ↦ TauCeti.sq_hilbertSchmidtNorm_eq_sum _ b
    rw [heq]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_const.inner (hchain_cd.continuous.clm_apply continuous_const)).pow 2
  have hcont_Δ : Continuous (fun x ↦ (Δ u x) ^ 2) := by
    have heq : (fun x ↦ (Δ u x) ^ 2) =
        fun x ↦ (TauCeti.traceCLM ℝ Euclid3 (TauCeti.iteratedGradientChain u 1 x)) ^ 2 :=
      funext fun x ↦ by
        rw [TauCeti.traceCLM_apply, TauCeti.laplacian_eq_trace_iteratedGradientChain_one]
    rw [heq]
    exact ((TauCeti.traceCLM ℝ Euclid3).continuous.comp hchain_cd.continuous).pow 2
  have hint_Δ : IntegrableOn (fun x ↦ (Δ u x) ^ 2) Ω volume :=
    (hcont_Δ.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hint_hs :
      IntegrableOn (fun x ↦ (TauCeti.iteratedGradientChain u 1 x).hilbertSchmidtNorm ^ 2)
        Ω volume :=
    (hcont_hs.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  simp_rw [hdiv_pt] at hint_nonneg
  rw [integral_sub hint_Δ hint_hs] at hint_nonneg
  linarith

private lemma integral_sq_hilbertSchmidtNorm_eq_sum_compLp {Ω : Set Euclid3}
    (A : Lp (Euclid3 →L[ℝ] Euclid3) 2 (volume.restrict Ω)) :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let entryCLM : Fin 3 → Fin 3 → (Euclid3 →L[ℝ] Euclid3) →L[ℝ] ℝ :=
      fun i j ↦ (innerSL ℝ (b j)).comp (ContinuousLinearMap.apply ℝ Euclid3 (b i))
    ∫ x in Ω, (A x).hilbertSchmidtNorm ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ‖(entryCLM i j).compLpL 2 (volume.restrict Ω) A‖ ^ 2 := by
  intro b entryCLM
  have hterm : ∀ i j : Fin 3,
      ∫ x in Ω, ⟪b j, A x (b i)⟫_ℝ ^ 2 =
        ‖(entryCLM i j).compLpL 2 (volume.restrict Ω) A‖ ^ 2 := fun i j ↦ by
    have hnorm : ‖(entryCLM i j).compLpL 2 (volume.restrict Ω) A‖ ^ 2 =
        ∫ x in Ω, (((entryCLM i j).compLpL 2 (volume.restrict Ω) A :
          Euclid3 → ℝ) x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (entryCLM i j) A] with x hx
    rw [hx]
    simp [entryCLM]
  have hint_ij : ∀ i j : Fin 3,
      IntegrableOn (fun x ↦ ⟪b j, A x (b i)⟫_ℝ ^ 2) Ω volume := fun i j ↦ by
    have hmem := Lp.memLp ((entryCLM i j).compLpL 2 (volume.restrict Ω) A)
    refine hmem.integrable_sq.congr ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (entryCLM i j) A] with x hx
    rw [hx]
    simp [entryCLM]
  simp_rw [← hterm]
  have hpt : ∀ x, (A x).hilbertSchmidtNorm ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ⟪b j, A x (b i)⟫_ℝ ^ 2 := fun x ↦
    TauCeti.sq_hilbertSchmidtNorm_eq_sum (A x) b
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j

private lemma integral_sq_trace_eq_norm_compLp {Ω : Set Euclid3}
    (A : Lp (Euclid3 →L[ℝ] Euclid3) 2 (volume.restrict Ω)) :
    ∫ x in Ω, (LinearMap.trace ℝ Euclid3 (A x : Euclid3 →ₗ[ℝ] Euclid3)) ^ 2 =
      ‖(TauCeti.traceCLM ℝ Euclid3).compLpL 2 (volume.restrict Ω) A‖ ^ 2 := by
  have hnorm : ‖(TauCeti.traceCLM ℝ Euclid3).compLpL 2 (volume.restrict Ω) A‖ ^ 2 =
      ∫ x in Ω, (((TauCeti.traceCLM ℝ Euclid3).compLpL 2 (volume.restrict Ω) A :
        Euclid3 → ℝ) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (TauCeti.traceCLM ℝ Euclid3) A] with x hx
  rw [hx, TauCeti.traceCLM_apply]

private lemma bochnerReilly_wkp_hessian_le_trace_of_smooth_convex_sublevel
    {Ω : Set Euclid3} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {φ : Euclid3 → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_conv : ConvexOn ℝ univ φ)
    (hfr_eq : frontier Ω = {x : Euclid3 | φ x = 0})
    (hgrad_ne : ∀ z ∈ frontier Ω, ∇ φ z ≠ 0)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (hcharts : ∀ z ∈ frontier Ω, ∃ C : BoundaryGraphChart 3,
      C.center = z ∧ C.profile 0 = 0 ∧ ContDiff ℝ 3 C.profile ∧
      (∀ m ≤ 2, ∀ y' : NsEuc2, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M) ∧
      C.MatchesCylinder r₀ M Ω ∧
      ∀ y' ∈ ball (0 : NsEuc2) r₀,
        nsChartOutNormal C y' =
          ‖∇ φ (chartGraphMap C y')‖⁻¹ • ∇ φ (chartGraphMap C y'))
    (W : TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 2)
    (hW0 : TauCeti.Wkp.lowerOrder 1 W ∈ TauCeti.w1p0Submodule volume ⟨Ω, hΩ⟩ 2) :
    ∫ x in Ω, (TauCeti.Wkp.iteratedGradient 1 W x).hilbertSchmidtNorm ^ 2 ≤
      ∫ x in Ω, (LinearMap.trace ℝ Euclid3
        (TauCeti.Wkp.iteratedGradient 1 W x : Euclid3 →ₗ[ℝ] Euclid3)) ^ 2 := by
  have hC3 : ∀ z ∈ frontier Ω, ∃ C : BoundaryGraphChart 3,
      C.center = z ∧ C.profile 0 = 0 ∧ ContDiff ℝ 3 C.profile ∧
      (∀ m ≤ 2, ∀ a : NsEuc2, ‖iteratedFDeriv ℝ m C.profile a‖ ≤ M) ∧
      C.MatchesCylinder r₀ M Ω := fun z hz ↦ by
    obtain ⟨C, h1, h2, h3, h4, h5, -⟩ := hcharts z hz
    exact ⟨C, h1, h2, h3, h4, h5⟩
  obtain ⟨u, Wm, hu_cd, hu_zero, hWm_ae, hWm_tend⟩ :=
    exists_contDiff_three_zero_frontier_wkp_two_approx hΩ hbdd hr₀ hM hC3 W hW0
  have hH_tend : Tendsto (fun m ↦ TauCeti.Wkp.iteratedGradient 1 (Wm m)) atTop
      (𝓝 (TauCeti.Wkp.iteratedGradient 1 W)) := by
    let L := TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := ⟨Ω, hΩ⟩) (p := 2) 1
    have h : Tendsto (fun m ↦ L (Wm m)) atTop (𝓝 (L W)) :=
      (L.continuous.tendsto W).comp hWm_tend
    simpa only [show ∀ x, L x = TauCeti.Wkp.iteratedGradient 1 x from
      TauCeti.Wkp.iteratedGradientL_apply 1] using h
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let entryCLM : Fin 3 → Fin 3 → (Euclid3 →L[ℝ] Euclid3) →L[ℝ] ℝ :=
    fun i j ↦ (innerSL ℝ (b j)).comp (ContinuousLinearMap.apply ℝ Euclid3 (b i))
  have hLHS_cont : Continuous
      (fun A : Lp (Euclid3 →L[ℝ] Euclid3) 2 (volume.restrict Ω) ↦
        ∑ i : Fin 3, ∑ j : Fin 3, ‖(entryCLM i j).compLpL 2 (volume.restrict Ω) A‖ ^ 2) :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (((entryCLM i j).compLpL 2 (volume.restrict Ω)).continuous.norm).pow 2
  have hRHS_cont : Continuous
      (fun A : Lp (Euclid3 →L[ℝ] Euclid3) 2 (volume.restrict Ω) ↦
        ‖(TauCeti.traceCLM ℝ Euclid3).compLpL 2 (volume.restrict Ω) A‖ ^ 2) :=
    (((TauCeti.traceCLM ℝ Euclid3).compLpL 2 (volume.restrict Ω)).continuous.norm).pow 2
  have hLHS_tend : Tendsto
      (fun m ↦ ∫ x in Ω, (TauCeti.Wkp.iteratedGradient 1 (Wm m) x).hilbertSchmidtNorm ^ 2)
      atTop (𝓝 (∫ x in Ω, (TauCeti.Wkp.iteratedGradient 1 W x).hilbertSchmidtNorm ^ 2)) := by
    simp_rw [integral_sq_hilbertSchmidtNorm_eq_sum_compLp]
    exact (hLHS_cont.tendsto _).comp hH_tend
  have hRHS_tend : Tendsto
      (fun m ↦ ∫ x in Ω, (LinearMap.trace ℝ Euclid3
        (TauCeti.Wkp.iteratedGradient 1 (Wm m) x : Euclid3 →ₗ[ℝ] Euclid3)) ^ 2)
      atTop (𝓝 (∫ x in Ω, (LinearMap.trace ℝ Euclid3
        (TauCeti.Wkp.iteratedGradient 1 W x : Euclid3 →ₗ[ℝ] Euclid3)) ^ 2)) := by
    simp_rw [integral_sq_trace_eq_norm_compLp]
    exact (hRHS_cont.tendsto _).comp hH_tend
  refine le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (Eventually.of_forall fun m ↦ ?_)
  dsimp only
  have hHm_ae := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 (Wm m)
    ((hu_cd m).of_le (by norm_num)).contDiffOn (hWm_ae m)
  have hL_eq : ∫ x in Ω, (TauCeti.Wkp.iteratedGradient 1 (Wm m) x).hilbertSchmidtNorm ^ 2 =
      ∫ x in Ω, (TauCeti.iteratedGradientChain (u m) 1 x).hilbertSchmidtNorm ^ 2 :=
    integral_congr_ae (hHm_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hR_eq : ∫ x in Ω, (LinearMap.trace ℝ Euclid3
      (TauCeti.Wkp.iteratedGradient 1 (Wm m) x : Euclid3 →ₗ[ℝ] Euclid3)) ^ 2 =
      ∫ x in Ω, (Δ (u m) x) ^ 2 :=
    integral_congr_ae (hHm_ae.mono fun x hx ↦ by
      dsimp only
      rw [hx, TauCeti.laplacian_eq_trace_iteratedGradientChain_one])
  rw [hL_eq, hR_eq]
  exact bochnerReilly_hessian_le_laplacian_of_smooth_convex_sublevel hΩ hbdd hφ_cd hφ_conv
    hfr_eq hgrad_ne hr₀ hM hcharts (hu_cd m) (hu_zero m)

end SmoothConvexBochnerReilly

/-! ### Distributional Hessian bound on smooth convex sublevels and convex exhaustion -/

section ConvexExhaustionLimit

private lemma matrixBilinearForm_one_eq_inner (η ξ : Euclid3) :
    TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 3) (Fin 3) ℝ) η ξ = ⟪η, ξ⟫_ℝ := by
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by simp
  rw [h1, TauCeti.PDE.matrixBilinearForm_smul_one_apply, one_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [dotProduct]

private lemma energyFormH1_one_eq_inner_gradient {Ω : Opens Euclid3}
    (u v : TauCeti.W1p volume Ω 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 u v =
      ⟪TauCeti.W1p.gradient v, TauCeti.W1p.gradient u⟫_ℝ := by
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact matrixBilinearForm_one_eq_inner _ _

private lemma abs_integral_lineDeriv_gradient_le_of_wkp_hs_bound
    {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (f : Lp ℝ 2 (volume.restrict Ω))
    (u : TauCeti.W1p0 volume ⟨Ω, hΩ⟩ 2)
    (W : TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 2)
    (hW_low : TauCeti.Wkp.lowerOrder 1 W = (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2))
    (hhs_le : ∫ x in Ω,
      (TauCeti.Wkp.iteratedGradient 1 W x).hilbertSchmidtNorm ^ 2 ≤ ‖f‖ ^ 2) :
    ∀ (i j : Fin 3) (ψ : 𝓓(⟨Ω, hΩ⟩, ℝ)),
      |∫ x, lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x,
            EuclideanSpace.single j 1⟫_ℝ| ≤
        ‖f‖ * (eLpNorm (ψ : Euclid3 → ℝ) 2 volume).toReal := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let entryCLM : Fin 3 → Fin 3 → (Euclid3 →L[ℝ] Euclid3) →L[ℝ] ℝ :=
    fun i j ↦ (innerSL ℝ (b j)).comp (ContinuousLinearMap.apply ℝ Euclid3 (b i))
  have hb_eq : ∀ k : Fin 3, b k = EuclideanSpace.single k 1 := fun k ↦ by
    ext l; simp [b, PiLp.single_apply, eq_comm]
  let HW : Lp (Euclid3 →L[ℝ] Euclid3) 2 (volume.restrict Ω) :=
    TauCeti.Wkp.iteratedGradient 1 W
  have hhs_eq : ∫ x in Ω, (HW x).hilbertSchmidtNorm ^ 2 =
      ∑ i' : Fin 3, ∑ j' : Fin 3,
        ‖(entryCLM i' j').compLpL 2 (volume.restrict Ω) HW‖ ^ 2 :=
    integral_sq_hilbertSchmidtNorm_eq_sum_compLp HW
  intro i j ψ
  have hentry_norm : ‖(entryCLM i j).compLpL 2 (volume.restrict Ω) HW‖ ≤ ‖f‖ := by
    let term : Fin 3 → Fin 3 → ℝ :=
      fun i' j' ↦ ‖(entryCLM i' j').compLpL 2 (volume.restrict Ω) HW‖ ^ 2
    have hsq : term i j ≤ ‖f‖ ^ 2 := by
      have hle1 : term i j ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, term i' j' := by
        refine (Finset.single_le_sum (f := fun j' ↦ term i j')
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans ?_
        exact Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin 3, term i' j')
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hle2 : ∑ i' : Fin 3, ∑ j' : Fin 3, term i' j' ≤ ‖f‖ ^ 2 := by
        rw [← hhs_eq]; exact hhs_le
      exact hle1.trans hle2
    dsimp only [term] at hsq
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt
  have hwd_j : TauCeti.HasWeakLineDerivOn volume ⟨Ω, hΩ⟩
      (fun x ↦ ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x,
        EuclideanSpace.single j 1⟫_ℝ)
      ((entryCLM i j).compLpL 2 (volume.restrict Ω) HW)
      (EuclideanSpace.single i 1) := by
    obtain ⟨d, hd_val, hd_grad⟩ :=
      TauCeti.Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq W
        (EuclideanSpace.single j 1)
    have hval_u : TauCeti.HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ (TauCeti.Wkp.value 2 W)
        (fun x ↦ ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x,
          EuclideanSpace.single j 1⟫_ℝ) (EuclideanSpace.single j 1) := by
      have h := (TauCeti.W1p.hasWeakFDerivOn
        (TauCeti.Wkp.lowerOrder 1 W)).hasWeakLineDerivOn (EuclideanSpace.single j 1)
      rw [TauCeti.Wkp.value_lowerOrder_one, hW_low] at h
      simpa only [innerSL_apply_apply] using h
    have hd_eq : (TauCeti.W1p.value d : Euclid3 → ℝ) =ᵐ[volume.restrict Ω]
        fun x ↦ ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x,
          EuclideanSpace.single j 1⟫_ℝ := hd_val.ae_eq hval_u
    have hd_i : TauCeti.HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ (TauCeti.W1p.value d)
        (fun x ↦ ⟪HW x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ)
        (EuclideanSpace.single i 1) := by
      have h := (TauCeti.W1p.hasWeakFDerivOn d).hasWeakLineDerivOn (EuclideanSpace.single i 1)
      simpa only [innerSL_apply_apply] using h.congr_ae_deriv (hd_grad (EuclideanSpace.single i 1))
    have hcomp_eq :
        (fun x ↦ ⟪HW x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) =ᵐ[
          volume.restrict Ω] ((entryCLM i j).compLpL 2 (volume.restrict Ω) HW) := by
      filter_upwards [ContinuousLinearMap.coeFn_compLpL (entryCLM i j) HW] with x hx
      rw [hx]
      simp [entryCLM, hb_eq, real_inner_comm]
    exact (hd_i.congr_ae hd_eq).congr_ae_deriv hcomp_eq
  have hibp := hwd_j.integral_lineDeriv_smul_eq_neg_integral_smul ψ
  simp only [smul_eq_mul] at hibp
  rw [hibp, abs_neg]
  have hL2 : ∫ x, (ψ : Euclid3 → ℝ) x *
      ((entryCLM i j).compLpL 2 (volume.restrict Ω) HW) x =
      ⟪TauCeti.testFunctionLp (mu := volume) 2 ψ,
        (entryCLM i j).compLpL 2 (volume.restrict Ω) HW⟫_ℝ := by
    simp_rw [← smul_eq_mul]
    rw [L2.inner_def, ← TauCeti.setIntegral_smul_eq_integral_smul (w := _) ψ]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (q := 2) ψ] with x hx
    rw [hx, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hL2]
  have hcs := abs_real_inner_le_norm (TauCeti.testFunctionLp (mu := volume) 2 ψ)
    ((entryCLM i j).compLpL 2 (volume.restrict Ω) HW)
  have hnorm_ψ : ‖TauCeti.testFunctionLp (mu := volume) 2 ψ‖ =
      (eLpNorm (ψ : Euclid3 → ℝ) 2 volume).toReal := by
    rw [Lp.norm_def,
      eLpNorm_congr_ae (TauCeti.testFunctionLp_apply_ae (mu := volume) (q := 2) ψ),
      eLpNorm_restrict_eq_of_support_subset ψ.continuous.aestronglyMeasurable
        ((subset_tsupport _).trans ψ.tsupport_subset)]
  rw [hnorm_ψ] at hcs
  calc |⟪TauCeti.testFunctionLp (mu := volume) 2 ψ,
          (entryCLM i j).compLpL 2 (volume.restrict Ω) HW⟫_ℝ|
      ≤ (eLpNorm (ψ : Euclid3 → ℝ) 2 volume).toReal *
          ‖(entryCLM i j).compLpL 2 (volume.restrict Ω) HW‖ := hcs
    _ ≤ (eLpNorm (ψ : Euclid3 → ℝ) 2 volume).toReal * ‖f‖ :=
        mul_le_mul_of_nonneg_left hentry_norm ENNReal.toReal_nonneg
    _ = ‖f‖ * (eLpNorm (ψ : Euclid3 → ℝ) 2 volume).toReal := mul_comm _ _

private lemma abs_integral_lineDeriv_gradient_le_of_smooth_convex_sublevel
    {Ω : Set Euclid3} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {φ : Euclid3 → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_conv : ConvexOn ℝ univ φ)
    (hfr_eq : frontier Ω = {x : Euclid3 | φ x = 0})
    (hgrad_ne : ∀ z ∈ frontier Ω, ∇ φ z ≠ 0)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (hC11 : HasCkHolderBoundary 1 1 r₀ M Ω)
    (hcharts : ∀ z ∈ frontier Ω, ∃ C : BoundaryGraphChart 3,
      C.center = z ∧ C.profile 0 = 0 ∧ ContDiff ℝ 3 C.profile ∧
      (∀ m ≤ 2, ∀ y' : NsEuc2, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M) ∧
      C.MatchesCylinder r₀ M Ω ∧
      ∀ y' ∈ ball (0 : NsEuc2) r₀,
        nsChartOutNormal C y' =
          ‖∇ φ (chartGraphMap C y')‖⁻¹ • ∇ φ (chartGraphMap C y'))
    (f : Lp ℝ 2 (volume.restrict Ω))
    (u : TauCeti.W1p0 volume ⟨Ω, hΩ⟩ 2)
    (hsol : ∀ v : TauCeti.W1p0 volume ⟨Ω, hΩ⟩ 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) (v : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) =
        ∫ x in Ω, f x * TauCeti.W1p.value (v : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x) :
    ∀ (i j : Fin 3) (ψ : 𝓓(⟨Ω, hΩ⟩, ℝ)),
      |∫ x, lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x,
            EuclideanSpace.single j 1⟫_ℝ| ≤
        ‖f‖ * (eLpNorm (ψ : Euclid3 → ℝ) 2 volume).toReal := by
  obtain ⟨_, _, hshift⟩ := exists_c11_dirichlet_poisson_wkp_two_shift hΩ hbdd hC11 one_pos
  obtain ⟨W, hW_low, -⟩ := hshift f u (by simpa only [one_smul] using hsol)
  have htr_ae : (fun x ↦ LinearMap.trace ℝ Euclid3
      (TauCeti.Wkp.iteratedGradient 1 W x : Euclid3 →ₗ[ℝ] Euclid3)) =ᵐ[volume.restrict Ω]
      fun x ↦ -f x := by
    have hloc : LocallyIntegrableOn (fun x ↦ -f x) Ω volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp f).neg.locallyIntegrable one_le_two)
    refine (TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff W hloc).1 fun ψ ↦ ?_
    have hval_eq : TauCeti.Wkp.value 2 W =
        TauCeti.W1p.value (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) := by
      rw [TauCeti.Wkp.value_succ 1 W, TauCeti.Wkp.value_one, hW_low]
    rw [hval_eq]
    have hwd := (TauCeti.W1p.hasWeakFDerivOn (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2))
    rw [hwd.integral_laplacian_smul_eq_neg_integral_inner ψ]
    have htest := hsol ⟨TauCeti.W1p.ofTestFunctionₗ volume ⟨Ω, hΩ⟩ 2 ψ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
    have hlhs : ∫ x, ⟪∇ (ψ : Euclid3 → ℝ) x,
        TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x⟫_ℝ =
        TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2)
          (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ω, hΩ⟩ 2 ψ) := by
      rw [energyFormH1_one_eq_inner_gradient, L2.inner_def]
      have hsupp_g : ∀ x ∉ Ω, ⟪∇ (ψ : Euclid3 → ℝ) x,
          TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x⟫_ℝ = 0 :=
        fun x hx ↦ by
          have hnot : x ∉ tsupport (ψ : Euclid3 → ℝ) := fun hm ↦ hx (ψ.tsupport_subset hm)
          have hev : (ψ : Euclid3 → ℝ) =ᶠ[𝓝 x] 0 :=
            notMem_tsupport_iff_eventuallyEq.1 hnot
          have hgd : ∇ (ψ : Euclid3 → ℝ) x = 0 := by
            simp [gradient, hev.fderiv_eq]
          rw [hgd, inner_zero_left]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_g]
      have hgrad_ψ : (TauCeti.W1p.gradient
          (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ω, hΩ⟩ 2 ψ) : Euclid3 → Euclid3) =ᵐ[
          volume.restrict Ω] fun x ↦ ∇ (ψ : Euclid3 → ℝ) x := by
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
        exact TauCeti.gradientTestFunctionLp_apply_ae 2 ψ
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ψ] with x hx
      rw [hx]
    have hrhs : ∫ x in Ω, f x *
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ω, hΩ⟩ 2 ψ) x =
        ∫ x, (ψ : Euclid3 → ℝ) x • f x := by
      have hsupp_f : ∀ x ∉ Ω, (ψ : Euclid3 → ℝ) x • f x = 0 := fun x hx ↦ by
        have hnot : x ∉ tsupport (ψ : Euclid3 → ℝ) := fun hm ↦ hx (ψ.tsupport_subset hm)
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_f]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ] with x hx
      rw [hx, smul_eq_mul, mul_comm]
    rw [hlhs, htest, hrhs]
    simp only [smul_neg, integral_neg]
  have hbr := bochnerReilly_wkp_hessian_le_trace_of_smooth_convex_sublevel hΩ hbdd hφ_cd hφ_conv
    hfr_eq hgrad_ne hr₀ hM hcharts W (hW_low ▸ u.property)
  have htr_sq : ∫ x in Ω, (LinearMap.trace ℝ Euclid3
      (TauCeti.Wkp.iteratedGradient 1 W x : Euclid3 →ₗ[ℝ] Euclid3)) ^ 2 = ‖f‖ ^ 2 := by
    have h1 : ∫ x in Ω, (LinearMap.trace ℝ Euclid3
        (TauCeti.Wkp.iteratedGradient 1 W x : Euclid3 →ₗ[ℝ] Euclid3)) ^ 2 =
        ∫ x in Ω, (f x) ^ 2 :=
      integral_congr_ae (htr_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, neg_sq])
    rw [h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  exact abs_integral_lineDeriv_gradient_le_of_wkp_hs_bound hΩ f u W hW_low (htr_sq ▸ hbr)

private lemma integral_extendByZeroL_mul_eq {Ω U : Opens Euclid3} (hsub : U ≤ Ω)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set Euclid3)))
    (fU : Lp ℝ 2 (volume.restrict (U : Set Euclid3)))
    (hfU : (fU : Euclid3 → ℝ) =ᵐ[volume.restrict (U : Set Euclid3)] f)
    (w : TauCeti.W1p0 volume U 2) :
    ∫ x in (Ω : Set Euclid3),
        f x * TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hsub w : TauCeti.W1p volume Ω 2) x =
      ∫ x in (U : Set Euclid3), fU x * TauCeti.W1p.value (w : TauCeti.W1p volume U 2) x := by
  have hsub_set : (U : Set Euclid3) ⊆ (Ω : Set Euclid3) := SetLike.coe_subset_coe.2 hsub
  have hval_wt : (TauCeti.W1p.value
      (TauCeti.W1p0.extendByZeroL hsub w : TauCeti.W1p volume Ω 2) : Euclid3 → ℝ) =ᵐ[
      volume.restrict (Ω : Set Euclid3)]
      (U : Set Euclid3).indicator (TauCeti.W1p.value (w : TauCeti.W1p volume U 2)) := by
    rw [TauCeti.W1p0.value_extendByZeroL]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.nullMeasurableSet hsub_set _
  have hstep1 : ∫ x in (Ω : Set Euclid3),
        f x * TauCeti.W1p.value
          (TauCeti.W1p0.extendByZeroL hsub w : TauCeti.W1p volume Ω 2) x =
      ∫ x in (Ω : Set Euclid3), (U : Set Euclid3).indicator
        (fun y ↦ f y * TauCeti.W1p.value (w : TauCeti.W1p volume U 2) y) x := by
    refine integral_congr_ae ?_
    filter_upwards [hval_wt] with x hx
    rw [hx]
    by_cases hx' : x ∈ (U : Set Euclid3)
    · simp [Set.indicator_of_mem hx']
    · simp [Set.indicator_of_notMem hx']
  have hstep2 : ∫ x in (Ω : Set Euclid3), (U : Set Euclid3).indicator
        (fun y ↦ f y * TauCeti.W1p.value (w : TauCeti.W1p volume U 2) y) x =
      ∫ x in (U : Set Euclid3), f x * TauCeti.W1p.value (w : TauCeti.W1p volume U 2) x := by
    rw [integral_indicator U.isOpen.measurableSet,
      Measure.restrict_restrict U.isOpen.measurableSet, Set.inter_eq_left.2 hsub_set]
  have hstep3 : ∫ x in (U : Set Euclid3),
        f x * TauCeti.W1p.value (w : TauCeti.W1p volume U 2) x =
      ∫ x in (U : Set Euclid3), fU x * TauCeti.W1p.value (w : TauCeti.W1p volume U 2) x := by
    refine integral_congr_ae ?_
    filter_upwards [hfU] with x hx
    rw [hx]
  exact hstep1.trans (hstep2.trans hstep3)

private lemma dirichlet_subproblem_best_approx {Ω U : Opens Euclid3} (hsub : U ≤ Ω)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set Euclid3)))
    (fU : Lp ℝ 2 (volume.restrict (U : Set Euclid3)))
    (hfU : (fU : Euclid3 → ℝ) =ᵐ[volume.restrict (U : Set Euclid3)] f)
    (u : TauCeti.W1p0 volume Ω 2) (v : TauCeti.W1p0 volume U 2)
    (hsol : ∀ w : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (u : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) =
        ∫ x in (Ω : Set Euclid3), f x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x)
    (hv : ∀ w : TauCeti.W1p0 volume U 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (v : TauCeti.W1p volume U 2) (w : TauCeti.W1p volume U 2) =
        ∫ x in (U : Set Euclid3), fU x * TauCeti.W1p.value (w : TauCeti.W1p volume U 2) x)
    (w : TauCeti.W1p0 volume U 2) :
    ‖TauCeti.W1p.gradient ((u : TauCeti.W1p volume Ω 2) -
        (TauCeti.W1p0.extendByZeroL hsub v : TauCeti.W1p volume Ω 2))‖ ≤
      ‖TauCeti.W1p.gradient ((u : TauCeti.W1p volume Ω 2) -
        (TauCeti.W1p0.extendByZeroL hsub w : TauCeti.W1p volume Ω 2))‖ := by
  let u1 : TauCeti.W1p volume Ω 2 := u
  let v1 : TauCeti.W1p volume Ω 2 := TauCeti.W1p0.extendByZeroL hsub v
  let w1 : TauCeti.W1p volume Ω 2 := TauCeti.W1p0.extendByZeroL hsub w
  have horth : ∀ z : TauCeti.W1p0 volume U 2,
      ⟪TauCeti.W1p.gradient (u1 - v1),
        TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL hsub z : TauCeti.W1p volume Ω 2)⟫_ℝ =
        0 := by
    intro z
    let zt : TauCeti.W1p0 volume Ω 2 := TauCeti.W1p0.extendByZeroL hsub z
    have hE1 : ⟪TauCeti.W1p.gradient u1,
          TauCeti.W1p.gradient (zt : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ∫ x in (Ω : Set Euclid3), f x * TauCeti.W1p.value (zt : TauCeti.W1p volume Ω 2) x := by
      rw [real_inner_comm, ← energyFormH1_one_eq_inner_gradient]
      exact hsol zt
    have hE2 : ⟪TauCeti.W1p.gradient v1,
          TauCeti.W1p.gradient (zt : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ∫ x in (U : Set Euclid3), fU x * TauCeti.W1p.value (z : TauCeti.W1p volume U 2) x := by
      rw [real_inner_comm, ← energyFormH1_one_eq_inner_gradient]
      dsimp only [v1, zt]
      rw [TauCeti.PDE.energyFormH1_extendByZeroL (fun _ ↦ 1) 0 0 hsub v z]
      exact hv z
    change ⟪TauCeti.W1p.gradient (u1 - v1),
      TauCeti.W1p.gradient (zt : TauCeti.W1p volume Ω 2)⟫_ℝ = 0
    rw [map_sub, inner_sub_left, hE1, hE2,
      integral_extendByZeroL_mul_eq hsub f fU hfU z, sub_self]
  let d := TauCeti.W1p.gradient (u1 - v1)
  let e := TauCeti.W1p.gradient (u1 - w1)
  have hsub_ext :
      (TauCeti.W1p0.extendByZeroL hsub (v - w) : TauCeti.W1p volume Ω 2) = v1 - w1 := by
    rw [map_sub]; rfl
  have hdiff : e - d = TauCeti.W1p.gradient
      (TauCeti.W1p0.extendByZeroL hsub (v - w) : TauCeti.W1p volume Ω 2) := by
    rw [hsub_ext]
    dsimp only [d, e]
    rw [← map_sub TauCeti.W1p.gradient, sub_sub_sub_cancel_left]
  have hsq : ‖d‖ ^ 2 = ⟪d, e⟫_ℝ := by
    have h0 : ⟪d, e - d⟫_ℝ = 0 := by rw [hdiff]; exact horth (v - w)
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at h0
    linarith
  have hcs : ‖d‖ ^ 2 ≤ ‖d‖ * ‖e‖ := by
    rw [hsq]
    exact (le_abs_self _).trans (abs_real_inner_le_norm d e)
  change ‖d‖ ≤ ‖e‖
  by_cases hd0 : ‖d‖ = 0
  · rw [hd0]; exact norm_nonneg e
  · have hdpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
    nlinarith

private lemma exists_extendByZeroL_ofTestFunctionₗ_eq {Ω₁ Ω₂ : Opens Euclid3} (hsub : Ω₁ ≤ Ω₂)
    (ψ : 𝓓(Ω₂, ℝ)) (hts : tsupport (ψ : Euclid3 → ℝ) ⊆ (Ω₁ : Set Euclid3)) :
    ∃ w₁ : TauCeti.W1p0 volume Ω₁ 2,
      (TauCeti.W1p0.extendByZeroL hsub w₁ : TauCeti.W1p volume Ω₂ 2) =
        TauCeti.W1p.ofTestFunctionₗ volume Ω₂ 2 ψ := by
  let ψ₁ : 𝓓(Ω₁, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hts⟩
  let w₁ : TauCeti.W1p0 volume Ω₁ 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω₁ 2 ψ₁,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ₁⟩
  refine ⟨w₁, TauCeti.W1p.ext_value (Lp.ext ?_)⟩
  have hv_eq := TauCeti.W1p0.value_extendByZeroL hsub w₁
  have h1 : (TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hsub w₁ :
      TauCeti.W1p volume Ω₂ 2) : Euclid3 → ℝ) =ᵐ[volume.restrict (Ω₂ : Set Euclid3)]
      (Ω₁ : Set Euclid3).indicator (TauCeti.W1p.value (w₁ : TauCeti.W1p volume Ω₁ 2)) :=
    (congrArg (fun g : Lp ℝ 2 (volume.restrict (Ω₂ : Set Euclid3)) ↦ (g : Euclid3 → ℝ))
      hv_eq).eventuallyEq.trans
      (TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω₁.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.2 hsub) _)
  have h2 := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ₁
  have h3 := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ
  have h2' : ∀ᵐ x ∂volume.restrict (Ω₂ : Set Euclid3), x ∈ (Ω₁ : Set Euclid3) →
      TauCeti.W1p.value (w₁ : TauCeti.W1p volume Ω₁ 2) x = ψ x :=
    ae_restrict_of_ae ((ae_restrict_iff' Ω₁.isOpen.measurableSet).1 h2)
  filter_upwards [h1, h2', h3] with x hx1 hx2 hx3
  refine hx1.trans (Eq.trans ?_ hx3.symm)
  by_cases hx' : x ∈ (Ω₁ : Set Euclid3)
  · rw [Set.indicator_of_mem hx', hx2 hx']
  · have hnot : x ∉ tsupport (ψ : Euclid3 → ℝ) := fun hm ↦ hx' (hts hm)
    rw [Set.indicator_of_notMem hx', image_eq_zero_of_notMem_tsupport hnot]

private lemma tendsto_gradient_exhaustion {Ω : Opens Euclid3}
    (u1 : TauCeti.W1p (volume : Measure Euclid3) Ω 2)
    (hu1 : u1 ∈ TauCeti.w1p0Submodule (volume : Measure Euclid3) Ω 2)
    (vt_k : ℕ → TauCeti.W1p (volume : Measure Euclid3) Ω 2)
    (happrox : ∀ ψ : 𝓓(Ω, ℝ), ∃ k₀, ∀ k ≥ k₀,
      ‖TauCeti.W1p.gradient (u1 - vt_k k)‖ ≤
        ‖TauCeti.W1p.gradient (u1 - TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ)‖) :
    Tendsto (fun k ↦ TauCeti.W1p.gradient (vt_k k)) atTop (𝓝 (TauCeti.W1p.gradient u1)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hu_mem : u1 ∈ closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Ω 2)) := by
    rwa [← TauCeti.coe_w1p0Submodule]
  obtain ⟨w₀, ⟨ψ, rfl⟩, hw₀_dist⟩ := Metric.mem_closure_iff.1 hu_mem ε hε
  obtain ⟨k₀, hk₀⟩ := happrox ψ
  refine ⟨k₀, fun k hk ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, ← map_sub TauCeti.W1p.gradient]
  have h2 : ‖TauCeti.W1p.gradient (u1 - TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ)‖ ≤
      ‖u1 - TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ‖ :=
    TauCeti.W1p.norm_gradient_le _
  have h3 : ‖u1 - TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ‖ < ε := by
    rwa [dist_eq_norm] at hw₀_dist
  exact ((hk₀ k hk).trans h2).trans_lt h3

private lemma tendsto_abs_integral_lineDeriv_of_tendsto_gradient
    {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    {G_k : ℕ → Lp Euclid3 2 ((volume : Measure Euclid3).restrict Ω)}
    {G : Lp Euclid3 2 ((volume : Measure Euclid3).restrict Ω)}
    (hlim : Tendsto G_k atTop (𝓝 G)) (i j : Fin 3) (ψ : 𝓓(⟨Ω, hΩ⟩, ℝ)) :
    Tendsto
      (fun k ↦ |∫ x, lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
          ⟪G_k k x, EuclideanSpace.single j 1⟫_ℝ|)
      atTop (𝓝 |∫ x, lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
          ⟪G x, EuclideanSpace.single j 1⟫_ℝ|) := by
  let g_test : Euclid3 → Euclid3 :=
    fun x ↦ lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) •
      EuclideanSpace.single j 1
  have hg_mem : MemLp g_test 2 (volume.restrict Ω) := by
    have hld_eq : (fun x ↦ lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1)) =
        fun x ↦ fderiv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) :=
      funext fun x ↦ (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    have hgt_eq : g_test = fun x ↦
        fderiv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) •
          EuclideanSpace.single j 1 :=
      funext fun x ↦ by dsimp only [g_test]; rw [congrFun hld_eq x]
    have hcont : Continuous g_test := by
      rw [hgt_eq]
      exact ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).smul
        continuous_const
    have hsupp : HasCompactSupport g_test := by
      have hld : HasCompactSupport
          (fun x ↦ lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1)) := by
        rw [hld_eq]
        exact (ψ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left
          (g := fun L : Euclid3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) (by simp)
      exact hld.smul_right
    exact (hcont.memLp_of_hasCompactSupport (μ := volume) hsupp).restrict Ω
  let g_lp : Lp Euclid3 2 (volume.restrict Ω) := hg_mem.toLp g_test
  have hpair_eq : ∀ H : Lp Euclid3 2 (volume.restrict Ω),
      ∫ x, lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
          ⟪H x, EuclideanSpace.single j 1⟫_ℝ = ⟪g_lp, H⟫_ℝ := fun H ↦ by
    have hsupp0 : ∀ x ∉ Ω, lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
        ⟪H x, EuclideanSpace.single j 1⟫_ℝ = 0 := fun x hx ↦ by
      have hnot : x ∉ tsupport (ψ : Euclid3 → ℝ) := fun hm ↦ hx (ψ.tsupport_subset hm)
      have hev : (ψ : Euclid3 → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      rw [(ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, hev.fderiv_eq]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp0, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp] with x hx
    rw [hx]
    dsimp only [g_test]
    rw [real_inner_smul_left, real_inner_comm]
  simp_rw [hpair_eq]
  exact (((continuous_const.inner continuous_id).abs).tendsto _).comp hlim

private lemma integral_lineDeriv_gradient_extendByZeroL_eq
    {Ω₁ Ω₂ : Opens Euclid3} (hsub : Ω₁ ≤ Ω₂)
    (v : TauCeti.W1p0 (volume : Measure Euclid3) Ω₁ 2)
    (i j : Fin 3) (ψ : 𝓓(Ω₂, ℝ))
    (hts : tsupport (ψ : Euclid3 → ℝ) ⊆ (Ω₁ : Set Euclid3)) :
    ∫ x, lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
        ⟪TauCeti.W1p.gradient
            (TauCeti.W1p0.extendByZeroL hsub v : TauCeti.W1p volume Ω₂ 2) x,
          EuclideanSpace.single j 1⟫_ℝ =
      ∫ x, lineDeriv ℝ
          ((⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hts⟩ : 𝓓(Ω₁, ℝ)) : Euclid3 → ℝ) x
            (EuclideanSpace.single i 1) *
        ⟪TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω₁ 2) x,
          EuclideanSpace.single j 1⟫_ℝ := by
  change ∫ x, lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
      ⟪TauCeti.W1p.gradient
          (TauCeti.W1p0.extendByZeroL hsub v : TauCeti.W1p volume Ω₂ 2) x,
        EuclideanSpace.single j 1⟫_ℝ =
    ∫ x, lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
      ⟪TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω₁ 2) x,
        EuclideanSpace.single j 1⟫_ℝ
  have hsupp_k : ∀ (G : Euclid3 → Euclid3) x, x ∉ (Ω₁ : Set Euclid3) →
      lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
        ⟪G x, EuclideanSpace.single j 1⟫_ℝ = 0 := fun G x hx ↦ by
    have hnot : x ∉ tsupport (ψ : Euclid3 → ℝ) := fun hm ↦ hx (hts hm)
    have hev : (ψ : Euclid3 → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
    rw [(ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, hev.fderiv_eq]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (hsupp_k (TauCeti.W1p.gradient
        (TauCeti.W1p0.extendByZeroL hsub v : TauCeti.W1p volume Ω₂ 2))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (hsupp_k (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω₁ 2)))]
  have hg_eq := TauCeti.W1p0.gradient_extendByZeroL hsub v
  have hg_ext :
      (TauCeti.W1p.gradient
        (TauCeti.W1p0.extendByZeroL hsub v : TauCeti.W1p volume Ω₂ 2) : Euclid3 → Euclid3) =ᵐ[
          volume.restrict (Ω₁ : Set Euclid3)]
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω₁ 2) :=
    ((congrArg (fun g : Lp Euclid3 2 (volume.restrict (Ω₂ : Set Euclid3)) ↦
        (g : Euclid3 → Euclid3)) hg_eq).eventuallyEq.filter_mono
      (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.2 hsub) le_rfl))).trans
      (TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ Ω₁.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.2 hsub) _)
  refine integral_congr_ae ?_
  filter_upwards [hg_ext] with x hx
  rw [hx]

private lemma tendsto_gradient_of_exhaustion_sols
    {Ω : Opens Euclid3} {Ωk : ℕ → Opens Euclid3} (hsub : ∀ k, Ωk k ≤ Ω)
    (hmono : Monotone (fun k ↦ (Ωk k : Set Euclid3)))
    (hexhaust : ∀ K : Set Euclid3, IsCompact K → K ⊆ (Ω : Set Euclid3) →
      ∃ k₀ : ℕ, K ⊆ (Ωk k₀ : Set Euclid3))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set Euclid3)))
    (fk : ∀ k, Lp ℝ 2 (volume.restrict (Ωk k : Set Euclid3)))
    (hfk : ∀ k, (fk k : Euclid3 → ℝ) =ᵐ[volume.restrict (Ωk k : Set Euclid3)] f)
    (u : TauCeti.W1p0 volume Ω 2)
    (v_k : ∀ k, TauCeti.W1p0 volume (Ωk k) 2)
    (hsol : ∀ v : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
        ∫ x in (Ω : Set Euclid3), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x)
    (hv_k : ∀ k (w : TauCeti.W1p0 volume (Ωk k) 2),
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (v_k k : TauCeti.W1p volume (Ωk k) 2) (w : TauCeti.W1p volume (Ωk k) 2) =
        ∫ x in (Ωk k : Set Euclid3),
          fk k x * TauCeti.W1p.value (w : TauCeti.W1p volume (Ωk k) 2) x) :
    Tendsto
      (fun k ↦ TauCeti.W1p.gradient
        (TauCeti.W1p0.extendByZeroL (hsub k) (v_k k) : TauCeti.W1p volume Ω 2))
      atTop (𝓝 (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))) :=
  tendsto_gradient_exhaustion (u : TauCeti.W1p volume Ω 2) u.property
    (fun k ↦ (TauCeti.W1p0.extendByZeroL (hsub k) (v_k k) : TauCeti.W1p volume Ω 2))
    fun ψ ↦
      (hexhaust (tsupport (ψ : Euclid3 → ℝ)) ψ.hasCompactSupport.isCompact
        ψ.tsupport_subset).elim fun k₀ hk₀ ↦
        ⟨k₀, fun k hk ↦
          (exists_extendByZeroL_ofTestFunctionₗ_eq (hsub k) ψ
            (hk₀.trans (hmono hk))).elim fun w_k hext_eq ↦ by
            have h1 := dirichlet_subproblem_best_approx (hsub k) f (fk k) (hfk k) u
              (v_k k) hsol (hv_k k) w_k
            exact hext_eq ▸ h1⟩

private lemma abs_integral_lineDeriv_gradient_le_of_convex_zero_mem
    {Ω : Set Euclid3} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hconv : Convex ℝ Ω) (h0 : (0 : Euclid3) ∈ Ω)
    (f : Lp ℝ 2 (volume.restrict Ω))
    (u : TauCeti.W1p0 volume ⟨Ω, hΩ⟩ 2)
    (hsol : ∀ v : TauCeti.W1p0 volume ⟨Ω, hΩ⟩ 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) (v : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) =
        ∫ x in Ω, f x * TauCeti.W1p.value (v : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x) :
    ∀ (i j : Fin 3) (ψ : 𝓓(⟨Ω, hΩ⟩, ℝ)),
      |∫ x, lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x,
            EuclideanSpace.single j 1⟫_ℝ| ≤
        ‖f‖ * (eLpNorm (ψ : Euclid3 → ℝ) 2 volume).toReal := by
  refine (exists_smooth_convex_exhaustion hΩ hbdd hconv h0).elim fun Ω_k h1 ↦
    h1.elim fun φ_k h2 ↦ ?_
  rcases h2 with ⟨-, hφk, hΩk_props, hmono, hexhaust, hfr_k, hchart_k⟩
  obtain ⟨R, hΩ_ball⟩ := hbdd.subset_ball (0 : Euclid3)
  let Ωo : Opens Euclid3 := ⟨Ω, hΩ⟩
  let Ωko : ℕ → Opens Euclid3 := fun k ↦ ⟨Ω_k k, (hΩk_props k).1⟩
  have hsub_k : ∀ k, Ωko k ≤ Ωo := fun k ↦ subset_closure.trans (hΩk_props k).2.2.2
  have fk_mem : ∀ k, MemLp (f : Euclid3 → ℝ) 2 (volume.restrict (Ω_k k)) := fun k ↦
    (Lp.memLp f).mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.2 (hsub_k k)) le_rfl)
  let fk : ∀ k, Lp ℝ 2 (volume.restrict (Ω_k k)) :=
    fun k ↦ (fk_mem k).toLp (f : Euclid3 → ℝ)
  have hfk_norm : ∀ k, ‖fk k‖ ≤ ‖f‖ := fun k ↦ by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (fk_mem k).coeFn_toLp]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono (SetLike.coe_subset_coe.2 (hsub_k k)) le_rfl))
  have hv_exists : ∀ k, ∃ v : TauCeti.W1p0 (volume : Measure Euclid3) (Ωko k) 2,
      ∀ w : TauCeti.W1p0 (volume : Measure Euclid3) (Ωko k) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
            (v : TauCeti.W1p volume (Ωko k) 2) (w : TauCeti.W1p volume (Ωko k) 2) =
          ∫ x in Ω_k k, fk k x * TauCeti.W1p.value (w : TauCeti.W1p volume (Ωko k) 2) x := fun k ↦
    TauCeti.PDE.exists_energyFormH1_eq_integral_of_subset_ball
      (Omega := Ωko k) ((SetLike.coe_subset_coe.2 (hsub_k k)).trans hΩ_ball) (Lp.memLp (fk k))
  choose v_k hv_k using hv_exists
  have hgrad_tend := tendsto_gradient_of_exhaustion_sols hsub_k hmono hexhaust f fk
    (fun k ↦ (fk_mem k).coeFn_toLp) u v_k hsol hv_k
  intro i j ψ
  refine (hexhaust (tsupport (ψ : Euclid3 → ℝ))
    ψ.hasCompactSupport.isCompact ψ.tsupport_subset).elim fun k₀ hk₀ ↦ ?_
  have hlim := tendsto_abs_integral_lineDeriv_of_tendsto_gradient hΩ hgrad_tend i j ψ
  refine le_of_tendsto hlim (eventually_atTop.2 ⟨k₀, fun k hk ↦ ?_⟩)
  have hts_k : tsupport (ψ : Euclid3 → ℝ) ⊆ Ω_k k := hk₀.trans (hmono hk)
  let ψ_k : 𝓓(Ωko k, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hts_k⟩
  rw [integral_lineDeriv_gradient_extendByZeroL_eq (hsub_k k) (v_k k) i j ψ hts_k]
  refine (hchart_k k).elim fun r₀ h1 ↦ h1.elim fun M h2 ↦ ?_
  rcases h2 with ⟨hr₀, hM, hC11, hcharts⟩
  have hbd_k := abs_integral_lineDeriv_gradient_le_of_smooth_convex_sublevel
    (hΩk_props k).1 (hΩk_props k).2.1 (hφk k).1 (hφk k).2.1 (hfr_k k).1 (hfr_k k).2
    hr₀ hM hC11 hcharts (fk k) (v_k k) (hv_k k) i j ψ_k
  exact hbd_k.trans (mul_le_mul_of_nonneg_right (hfk_norm k) ENNReal.toReal_nonneg)

end ConvexExhaustionLimit

/-! ### Global convex Dirichlet Poisson $H^2$ shift -/

section MainTheorem

private lemma energyFormH1_one_compAffineIsometryEquivL
    {Ω Ω₀ : Opens Euclid3} (x₀ : Euclid3)
    (hUV : (Ω₀ : Set Euclid3) =
      (AffineIsometryEquiv.constVAdd ℝ Euclid3 x₀) ⁻¹' (Ω : Set Euclid3))
    (hVU : (Ω : Set Euclid3) =
      (AffineIsometryEquiv.constVAdd ℝ Euclid3 x₀).symm ⁻¹' (Ω₀ : Set Euclid3))
    (u : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω₀ 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
        (TauCeti.W1p.compAffineIsometryEquivL
          (AffineIsometryEquiv.constVAdd ℝ Euclid3 x₀) hUV u)
        w =
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
        u (TauCeti.W1p.compAffineIsometryEquivL
          (AffineIsometryEquiv.constVAdd ℝ Euclid3 x₀).symm hVU w) := by
  let g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3 := AffineIsometryEquiv.constVAdd ℝ Euclid3 x₀
  have hg_eq : (g : Euclid3 → Euclid3) = fun y ↦ x₀ + y := funext fun _ ↦ rfl
  have hmp_g : MeasurePreserving g volume volume := by
    rw [hg_eq]
    exact measurePreserving_add_left (volume : Measure Euclid3) x₀
  have hmp_res : MeasurePreserving g
      (volume.restrict (Ω₀ : Set Euclid3)) (volume.restrict (Ω : Set Euclid3)) := by
    rw [hUV]
    exact hmp_g.restrict_preimage Ω.isOpen.measurableSet
  let w' : TauCeti.W1p volume Ω 2 := TauCeti.W1p.compAffineIsometryEquivL g.symm hVU w
  have hback : TauCeti.W1p.compAffineIsometryEquivL g hUV w' = w :=
    TauCeti.W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL g.symm hVU hUV w
  have hglin : ∀ v : Euclid3, g.linearIsometryEquiv.symm v = v := fun _ ↦ rfl
  have hu_grad : (TauCeti.W1p.gradient (TauCeti.W1p.compAffineIsometryEquivL g hUV u) :
      Euclid3 → Euclid3) =ᵐ[volume.restrict (Ω₀ : Set Euclid3)]
      fun y ↦ TauCeti.W1p.gradient u (g y) := by
    filter_upwards [TauCeti.W1p.gradient_compAffineIsometryEquivL_ae g hUV u] with y hy
    exact hy.trans (hglin _)
  have hw_grad : (TauCeti.W1p.gradient w : Euclid3 → Euclid3) =ᵐ[
      volume.restrict (Ω₀ : Set Euclid3)]
      fun y ↦ TauCeti.W1p.gradient w' (g y) := by
    rw [← hback]
    filter_upwards [TauCeti.W1p.gradient_compAffineIsometryEquivL_ae g hUV w'] with y hy
    exact hy.trans (hglin _)
  rw [energyFormH1_one_eq_inner_gradient, energyFormH1_one_eq_inner_gradient,
    L2.inner_def, L2.inner_def]
  have h1 : ∫ y in (Ω₀ : Set Euclid3),
        ⟪TauCeti.W1p.gradient w y,
          TauCeti.W1p.gradient (TauCeti.W1p.compAffineIsometryEquivL g hUV u) y⟫_ℝ =
      ∫ y in (Ω₀ : Set Euclid3),
        ⟪TauCeti.W1p.gradient w' (g y), TauCeti.W1p.gradient u (g y)⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hw_grad, hu_grad] with y h1 h2
    rw [h1, h2]
  rw [h1]
  exact hmp_res.integral_comp g.toHomeomorph.measurableEmbedding
    (fun x ↦ ⟪TauCeti.W1p.gradient w' x, TauCeti.W1p.gradient u x⟫_ℝ)

private lemma translate_dirichlet_poisson_sol
    {Ω Ω₀ : Opens Euclid3} (x₀ : Euclid3)
    (hUV : (Ω₀ : Set Euclid3) =
      (AffineIsometryEquiv.constVAdd ℝ Euclid3 x₀) ⁻¹' (Ω : Set Euclid3))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set Euclid3)))
    (u : TauCeti.W1p0 volume Ω 2)
    (hsol : ∀ v : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
        ∫ x in (Ω : Set Euclid3), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) :
    ∃ (f₀ : Lp ℝ 2 (volume.restrict (Ω₀ : Set Euclid3)))
      (u₀ : TauCeti.W1p0 volume Ω₀ 2),
      ‖f₀‖ = ‖f‖ ∧
      (TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume Ω₀ 2) : Euclid3 → Euclid3) =ᵐ[
        volume.restrict (Ω₀ : Set Euclid3)]
        (fun y ↦ TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) (x₀ + y)) ∧
      (∀ w : TauCeti.W1p0 volume Ω₀ 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
            (u₀ : TauCeti.W1p volume Ω₀ 2) (w : TauCeti.W1p volume Ω₀ 2) =
          ∫ y in (Ω₀ : Set Euclid3),
            f₀ y * TauCeti.W1p.value (w : TauCeti.W1p volume Ω₀ 2) y) := by
  let g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3 := AffineIsometryEquiv.constVAdd ℝ Euclid3 x₀
  have hg_eq : (g : Euclid3 → Euclid3) = fun y ↦ x₀ + y := funext fun _ ↦ rfl
  have hVU : (Ω : Set Euclid3) = g.symm ⁻¹' (Ω₀ : Set Euclid3) := by
    ext x
    rw [Set.mem_preimage, hUV, Set.mem_preimage, g.apply_symm_apply]
  have hmp_g : MeasurePreserving g volume volume := by
    rw [hg_eq]
    exact measurePreserving_add_left (volume : Measure Euclid3) x₀
  have hmp_res : MeasurePreserving g
      (volume.restrict (Ω₀ : Set Euclid3)) (volume.restrict (Ω : Set Euclid3)) := by
    rw [hUV]
    exact hmp_g.restrict_preimage Ω.isOpen.measurableSet
  have hf₀_mem : MemLp (fun y ↦ f (g y)) 2 (volume.restrict (Ω₀ : Set Euclid3)) :=
    (Lp.memLp f).comp_measurePreserving hmp_res
  let f₀ : Lp ℝ 2 (volume.restrict (Ω₀ : Set Euclid3)) := hf₀_mem.toLp (fun y ↦ f (g y))
  have hf₀_norm : ‖f₀‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf₀_mem.coeFn_toLp]
    congr 1
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hmp_res
  let u₀_w : TauCeti.W1p volume Ω₀ 2 :=
    TauCeti.W1p.compAffineIsometryEquivL g hUV (u : TauCeti.W1p volume Ω 2)
  let u₀ : TauCeti.W1p0 volume Ω₀ 2 :=
    ⟨u₀_w, TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule g hUV u.property⟩
  have hglin_symm : ∀ v : Euclid3, g.linearIsometryEquiv.symm v = v := fun _ ↦ rfl
  have hu₀_grad : (TauCeti.W1p.gradient u₀_w : Euclid3 → Euclid3) =ᵐ[
      volume.restrict (Ω₀ : Set Euclid3)]
      fun y ↦ TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) (g y) := by
    filter_upwards [TauCeti.W1p.gradient_compAffineIsometryEquivL_ae g hUV
      (u : TauCeti.W1p volume Ω 2)] with y hy
    exact hy.trans (hglin_symm _)
  refine ⟨f₀, u₀, hf₀_norm, hu₀_grad, fun w ↦ ?_⟩
  let w' : TauCeti.W1p0 volume Ω 2 :=
    ⟨TauCeti.W1p.compAffineIsometryEquivL g.symm hVU (w : TauCeti.W1p volume Ω₀ 2),
      TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule g.symm hVU w.property⟩
  have hback : TauCeti.W1p.compAffineIsometryEquivL g hUV
      (w' : TauCeti.W1p volume Ω 2) = (w : TauCeti.W1p volume Ω₀ 2) :=
    TauCeti.W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL g.symm hVU hUV _
  have hw_val : (TauCeti.W1p.value (w : TauCeti.W1p volume Ω₀ 2) : Euclid3 → ℝ) =ᵐ[
      volume.restrict (Ω₀ : Set Euclid3)]
      fun y ↦ TauCeti.W1p.value (w' : TauCeti.W1p volume Ω 2) (g y) := by
    rw [← hback]
    exact TauCeti.W1p.value_compAffineIsometryEquivL_ae g hUV _
  have hLHS_eq : TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
      (u₀ : TauCeti.W1p volume Ω₀ 2) (w : TauCeti.W1p volume Ω₀ 2) =
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
        (u : TauCeti.W1p volume Ω 2) (w' : TauCeti.W1p volume Ω 2) :=
    energyFormH1_one_compAffineIsometryEquivL x₀ hUV hVU
      (u : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω₀ 2)
  have hRHS_eq : ∫ y in (Ω₀ : Set Euclid3),
        f₀ y * TauCeti.W1p.value (w : TauCeti.W1p volume Ω₀ 2) y =
      ∫ x in (Ω : Set Euclid3), f x * TauCeti.W1p.value (w' : TauCeti.W1p volume Ω 2) x := by
    have h1 : ∫ y in (Ω₀ : Set Euclid3),
          f₀ y * TauCeti.W1p.value (w : TauCeti.W1p volume Ω₀ 2) y =
        ∫ y in (Ω₀ : Set Euclid3),
          f (g y) * TauCeti.W1p.value (w' : TauCeti.W1p volume Ω 2) (g y) := by
      refine integral_congr_ae ?_
      filter_upwards [hf₀_mem.coeFn_toLp, hw_val] with y h1 h2
      rw [h1, h2]
    rw [h1]
    exact hmp_res.integral_comp g.toHomeomorph.measurableEmbedding
      (fun x ↦ f x * TauCeti.W1p.value (w' : TauCeti.W1p volume Ω 2) x)
  rw [hLHS_eq, hRHS_eq]
  exact hsol w'

private lemma abs_integral_lineDeriv_gradient_le_of_convex
    {Ω : Set Euclid3} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω)
    (f : Lp ℝ 2 (volume.restrict Ω))
    (u : TauCeti.W1p0 volume ⟨Ω, hΩ⟩ 2)
    (hsol : ∀ v : TauCeti.W1p0 volume ⟨Ω, hΩ⟩ 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) (v : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) =
        ∫ x in Ω, f x * TauCeti.W1p.value (v : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x)
    (i j : Fin 3) (ψ : 𝓓((⟨Ω, hΩ⟩ : Opens Euclid3), ℝ)) :
    |∫ x, lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2) x,
          EuclideanSpace.single j 1⟫_ℝ| ≤
      ‖f‖ * (eLpNorm (ψ : Euclid3 → ℝ) 2 volume).toReal := by
  let Ωo : Opens Euclid3 := ⟨Ω, hΩ⟩
  by_cases hne : Ω.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let g : Euclid3 ≃ᵃⁱ[ℝ] Euclid3 := AffineIsometryEquiv.constVAdd ℝ Euclid3 x₀
    have hg_eq : (g : Euclid3 → Euclid3) = fun y ↦ x₀ + y := funext fun _ ↦ rfl
    let Ω₀ : Set Euclid3 := g ⁻¹' Ω
    have hΩ₀_open : IsOpen Ω₀ := hΩ.preimage g.continuous
    let Ω₀o : Opens Euclid3 := ⟨Ω₀, hΩ₀_open⟩
    have hΩ₀_bdd : Bornology.IsBounded Ω₀ := by
      obtain ⟨R, hR⟩ := hbdd.subset_ball x₀
      refine isBounded_iff_subset_ball (0 : Euclid3) |>.2 ⟨R, fun y hy ↦ ?_⟩
      have hmem : x₀ + y ∈ Metric.ball x₀ R := hR hy
      simpa [Metric.mem_ball, dist_eq_norm] using hmem
    have hΩ₀_conv : Convex ℝ Ω₀ := by
      have hpre : Ω₀ = (fun x : Euclid3 ↦ -x₀ + x) '' Ω := by
        ext y; constructor
        · intro hy
          exact ⟨x₀ + y, hy, by abel_nf⟩
        · rintro ⟨x, hx, rfl⟩
          change x₀ + (-x₀ + x) ∈ Ω
          simpa using hx
      rw [hpre]
      exact hconv.translate (-x₀)
    have h0_mem : (0 : Euclid3) ∈ Ω₀ := by
      change x₀ + 0 ∈ Ω
      simpa using hx₀
    have hUV : (Ω₀o : Set Euclid3) = g ⁻¹' (Ωo : Set Euclid3) := rfl
    have hmp_g : MeasurePreserving g volume volume := by
      rw [hg_eq]
      exact measurePreserving_add_left (volume : Measure Euclid3) x₀
    have hmp_res : MeasurePreserving g (volume.restrict Ω₀) (volume.restrict Ω) :=
      hmp_g.restrict_preimage hΩ.measurableSet
    obtain ⟨f₀, u₀, hf₀_norm, hu₀_grad, hsol₀⟩ :=
      translate_dirichlet_poisson_sol (Ω := Ωo) (Ω₀ := Ω₀o) x₀ hUV f u hsol
    have hψ₀_ts : tsupport (fun y ↦ (ψ : Euclid3 → ℝ) (g y)) ⊆ Ω₀ := by
      have heq : tsupport (fun y ↦ (ψ : Euclid3 → ℝ) (g y)) =
          g ⁻¹' tsupport (ψ : Euclid3 → ℝ) :=
        tsupport_comp_eq_preimage (ψ : Euclid3 → ℝ) g.toHomeomorph
      rw [heq]
      exact preimage_mono ψ.tsupport_subset
    have hg_cd : ContDiff ℝ ∞ (g : Euclid3 → Euclid3) := by
      rw [hg_eq]
      exact contDiff_const.add contDiff_id
    let ψ₀ : 𝓓(Ω₀o, ℝ) :=
      ⟨fun y ↦ ψ (g y), ψ.contDiff.comp hg_cd,
        ψ.hasCompactSupport.comp_homeomorph g.toHomeomorph, hψ₀_ts⟩
    have hld_ψ₀ :
        ∀ y, lineDeriv ℝ (ψ₀ : Euclid3 → ℝ) y (EuclideanSpace.single i 1) =
          lineDeriv ℝ (ψ : Euclid3 → ℝ) (g y) (EuclideanSpace.single i 1) := fun y ↦ by
      have hdg : HasFDerivAt (fun z ↦ g z) (ContinuousLinearMap.id ℝ Euclid3) y := by
        rw [hg_eq]
        exact (hasFDerivAt_id y).const_add x₀
      have hdψ := (ψ.contDiff.differentiable (by simp) (g y)).hasFDerivAt
      have hcomp := (hdψ.comp y hdg).hasLineDerivAt (EuclideanSpace.single i 1)
      change lineDeriv ℝ ((ψ : Euclid3 → ℝ) ∘ g) y (EuclideanSpace.single i 1) = _
      rw [hcomp.lineDeriv, ContinuousLinearMap.comp_id,
        (ψ.contDiff.differentiable (by simp) (g y)).lineDeriv_eq_fderiv]
    have hnorm_ψ₀ :
        eLpNorm (ψ₀ : Euclid3 → ℝ) 2 volume = eLpNorm (ψ : Euclid3 → ℝ) 2 volume :=
      eLpNorm_comp_measurePreserving ψ.continuous.aestronglyMeasurable hmp_g
    have hint_tr : ∫ x, lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ωo 2) x,
            EuclideanSpace.single j 1⟫_ℝ =
        ∫ y, lineDeriv ℝ (ψ₀ : Euclid3 → ℝ) y (EuclideanSpace.single i 1) *
          ⟪TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume Ω₀o 2) y,
            EuclideanSpace.single j 1⟫_ℝ := by
      have hsupp1 : ∀ x ∉ Ω,
          lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
            ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ωo 2) x,
              EuclideanSpace.single j 1⟫_ℝ = 0 := fun x hx ↦ by
        have hnot : x ∉ tsupport (ψ : Euclid3 → ℝ) := fun hm ↦ hx (ψ.tsupport_subset hm)
        have hev : (ψ : Euclid3 → ℝ) =ᶠ[𝓝 x] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 hnot
        rw [(ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, hev.fderiv_eq]
        simp
      have hsupp0 : ∀ y ∉ Ω₀,
          lineDeriv ℝ (ψ₀ : Euclid3 → ℝ) y (EuclideanSpace.single i 1) *
            ⟪TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume Ω₀o 2) y,
              EuclideanSpace.single j 1⟫_ℝ = 0 := fun y hy ↦ by
        have hnot : y ∉ tsupport (ψ₀ : Euclid3 → ℝ) :=
          fun hm ↦ hy (ψ₀.tsupport_subset hm)
        have hev : (ψ₀ : Euclid3 → ℝ) =ᶠ[𝓝 y] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 hnot
        rw [(ψ₀.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv, hev.fderiv_eq]
        simp
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp1,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp0,
        ← hmp_res.integral_comp g.toHomeomorph.measurableEmbedding
          (fun x ↦ lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
            ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ωo 2) x,
              EuclideanSpace.single j 1⟫_ℝ)]
      refine integral_congr_ae ?_
      filter_upwards [hu₀_grad] with y hy
      rw [hld_ψ₀ y, hy, hg_eq]
    rw [hint_tr, ← hf₀_norm, ← hnorm_ψ₀]
    exact abs_integral_lineDeriv_gradient_le_of_convex_zero_mem hΩ₀_open hΩ₀_bdd hΩ₀_conv
      h0_mem f₀ u₀ hsol₀ i j ψ₀
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hψ0 : (ψ : Euclid3 → ℝ) = 0 := funext fun x ↦ by
      have hnot : x ∉ tsupport (ψ : Euclid3 → ℝ) := fun hm ↦ by
        have := ψ.tsupport_subset hm
        rw [show (Ωo : Set Euclid3) = ∅ from hne] at this
        exact this
      exact image_eq_zero_of_notMem_tsupport hnot
    have hld0 : ∀ x,
        lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) = 0 := fun x ↦ by
      rw [hψ0]
      change lineDeriv ℝ (fun _ : Euclid3 ↦ (0 : ℝ)) x (EuclideanSpace.single i 1) = 0
      rw [(contDiff_const.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
      simp
    simp_rw [hld0, zero_mul, integral_zero, abs_zero]
    exact mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg

/-- **Grisvard global $H^2$ Dirichlet Poisson shift on bounded open convex domains in
$\mathbb{R}^3$** (Grisvard 2011, Thm. 3.2.1.2): for every bounded open convex domain
$\Omega \subset \mathbb{R}^3$ and constant conductivity $\kappa > 0$, there exists $C \ge 0$
such that every weak Dirichlet solution $u \in H^1_0(\Omega)$ of $-\mathrm{div}(\kappa \nabla u)
= f$ with $f \in L^2(\Omega)$ admits a $W^{2,2}(\Omega)$ lift $W$ satisfying
`Wkp.lowerOrder 1 W = u` and $\|W\|_{W^{2,2}(\Omega)} \le C (\|f\|_{L^2(\Omega)} +
\|u\|_{H^1(\Omega)})$. -/
theorem exists_convex_dirichlet_poisson_wkp_two_shift {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω))
        (u : TauCeti.W1p0 (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2),
        (∀ v : TauCeti.W1p0 (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2,
          TauCeti.PDE.energyFormH1 (fun _ ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
              (u : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2)
              (v : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2) =
            ∫ x in Ω, f x *
              TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2) x) →
        ∃ W : TauCeti.Wkp (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2 2,
          TauCeti.Wkp.lowerOrder 1 W =
            (u : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2) ∧
          ‖W‖ ≤ C *
            (‖f‖ + ‖(u : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ⟩ 2)‖) := by
  let Ωo : Opens Euclid3 := ⟨Ω, hΩ⟩
  refine ⟨max 1 (9 * κ⁻¹), le_trans zero_le_one (le_max_left _ _), fun f u hsol ↦ ?_⟩
  -- Reduce `-div(κ ∇u) = f` to `-Δu = κ⁻¹ • f`.
  let f1 : Lp ℝ 2 (volume.restrict Ω) := κ⁻¹ • f
  have hsol1 : ∀ v : TauCeti.W1p0 volume Ωo 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (u : TauCeti.W1p volume Ωo 2) (v : TauCeti.W1p volume Ωo 2) =
        ∫ x in Ω, f1 x * TauCeti.W1p.value (v : TauCeti.W1p volume Ωo 2) x := fun v ↦ by
    let u1 : TauCeti.W1p volume Ωo 2 := u
    let v1 : TauCeti.W1p volume Ωo 2 := v
    let E : ℝ := TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 u1 v1
    have hκeq : TauCeti.PDE.energyFormH1
        (fun _ ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 u1 v1 = κ * E := by
      dsimp only [E]
      rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral,
        TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [TauCeti.PDE.matrixBilinearForm_smul_one_apply, matrixBilinearForm_one_eq_inner,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [dotProduct]
    have h1 : κ * E = ∫ x in Ω, f x * TauCeti.W1p.value v1 x := hκeq.symm.trans (hsol v)
    have h2 : E = κ⁻¹ * ∫ x in Ω, f x * TauCeti.W1p.value v1 x := by
      rw [← h1, inv_mul_cancel_left₀ hκ.ne']
    change E = ∫ x in Ω, f1 x * TauCeti.W1p.value v1 x
    rw [h2, ← integral_const_mul]
    dsimp only [f1]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul κ⁻¹ f] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hf1_norm : ‖f1‖ = κ⁻¹ * ‖f‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hκ.le)]
  have hdist_bd : ∀ (i j : Fin 3) (ψ : 𝓓(Ωo, ℝ)),
      |∫ x, lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single i 1) *
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ωo 2) x,
            EuclideanSpace.single j 1⟫_ℝ| ≤
        ‖f1‖ * (eLpNorm (ψ : Euclid3 → ℝ) 2 volume).toReal := fun i j ψ ↦
    abs_integral_lineDeriv_gradient_le_of_convex hΩ hbdd hconv f1 u hsol1 i j ψ
  -- Lift the 9 entry bounds to `W ∈ W^{2,2}(Ω)` via Hahn--Banach / Riesz.
  have hexists_G : ∀ i j : Fin 3, ∃ g : Lp ℝ 2 (volume.restrict Ω),
      ‖g‖ ≤ ‖f1‖ ∧ TauCeti.HasWeakLineDerivOn volume Ωo
        (fun x ↦ ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ωo 2) x,
          EuclideanSpace.single j 1⟫_ℝ) g (EuclideanSpace.single i 1) := fun i j ↦ by
    have hloc : LocallyIntegrableOn
        (fun x ↦ ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ωo 2) x,
          EuclideanSpace.single j 1⟫_ℝ) Ωo volume := by
      simpa only [innerSL_apply_apply] using
        ((TauCeti.W1p.hasWeakFDerivOn (u : TauCeti.W1p volume Ωo 2)).hasWeakLineDerivOn
          (EuclideanSpace.single j 1)).locallyIntegrableOn_deriv
    exact TauCeti.exists_norm_le_hasWeakLineDerivOn_of_abs_integral_lineDeriv_mul_le
      hloc (EuclideanSpace.single i 1) (norm_nonneg f1) (hdist_bd i j)
  choose G hG_norm hG_wd using hexists_G
  obtain ⟨W, hW_low, -, hW_norm⟩ :=
    exists_wkp_two_of_entry_weakLineDeriv (u : TauCeti.W1p volume Ωo 2) G hG_wd
  refine ⟨W, hW_low, ?_⟩
  have hsum_le : ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j‖ ≤ 9 * (κ⁻¹ * ‖f‖) := by
    calc ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j‖
        ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖f1‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hG_norm i j
      _ = 9 * ‖f1‖ := by norm_num; ring
      _ = 9 * (κ⁻¹ * ‖f‖) := by rw [hf1_norm]
  have hC1 : 1 ≤ max 1 (9 * κ⁻¹) := le_max_left _ _
  have hC2 : 9 * κ⁻¹ ≤ max 1 (9 * κ⁻¹) := le_max_right _ _
  calc ‖W‖
      ≤ ‖(u : TauCeti.W1p volume Ωo 2)‖ +
          ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j‖ := hW_norm
    _ ≤ ‖(u : TauCeti.W1p volume Ωo 2)‖ + 9 * (κ⁻¹ * ‖f‖) := by linarith
    _ = 9 * κ⁻¹ * ‖f‖ + 1 * ‖(u : TauCeti.W1p volume Ωo 2)‖ := by ring
    _ ≤ max 1 (9 * κ⁻¹) * ‖f‖ +
          max 1 (9 * κ⁻¹) * ‖(u : TauCeti.W1p volume Ωo 2)‖ := by
        gcongr
    _ = max 1 (9 * κ⁻¹) * (‖f‖ + ‖(u : TauCeti.W1p volume Ωo 2)‖) := by ring

end MainTheorem

end MeasureTheory
