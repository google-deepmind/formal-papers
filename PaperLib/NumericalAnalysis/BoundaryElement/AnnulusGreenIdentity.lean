module

public import PaperLib.NumericalAnalysis.BoundaryElement.GreenThirdIdentity
public import PaperLib.NumericalAnalysis.BoundaryElement.ModifiedHelmholtzKernel
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Analysis.PDE.Green.FluxDivergence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Trace

/-!
# Annular Green Flux Theorem and Modified Helmholtz Green's Third Identities

This module establishes the annular flux-divergence form of Green's theorem for two nested simple
closed absolutely continuous Jordan curves, Laplace Green's third identity on annular domains,
modified Helmholtz Green's third identities on both Jordan and annular domains (under standard Lean
axioms), and concrete non-vacuity witnesses on the unit disk and concentric annulus.

A key feature of the annular theorems is that the test function $\varphi$ is required to be $C^2$
only on an open neighborhood $U$ of the closed annular region
$\widehat{\Gamma}_{\mathrm{out}} \setminus D_{\mathrm{in}}$; no smoothness or definition inside
the inner hole $D_{\mathrm{in}}$ is needed, allowing direct application to functions with
singularities inside the hole such as $\log |z|$ or $K_0(|z|)$.

## Main declarations

* **Annular Green flux and Laplace annular Green's third identity**:
  `BoundaryElement.green_ac_flux_annulus`,
  `BoundaryElement.integrableOn_planarNewtonianKernel_mul_laplacian_annulus`,
  `BoundaryElement.intervalIntegrable_greenBoundaryFlux_annulus`,
  `BoundaryElement.green_third_identity_annulus`.
* **Modified Helmholtz Green's third identities on Jordan and annular domains**:
  `BoundaryElement.integrableOn_planarModifiedHelmholtzKernel_mul_laplacian_sub`,
  `BoundaryElement.intervalIntegrable_modifiedHelmholtzGreenBoundaryFlux`,
  `BoundaryElement.green_third_identity_modifiedHelmholtz_jordan`,
  `BoundaryElement.green_third_identity_modifiedHelmholtz_annulus`.
* **Concrete non-vacuity witnesses**:
  `BoundaryElement.green_third_identity_modifiedHelmholtz_unitCircle_zero`,
  `BoundaryElement.green_third_identity_annulus_log_concentric`,
  `BoundaryElement.green_third_identity_modifiedHelmholtz_annulus_kernel_concentric`.

## References

* Min-Jhe Lu, Wenrui Hao, Chun Liu, John Lowengrub, Shuwang Li, *Nonlinear simulation of
  vascular tumor growth with chemotaxis and the control of necrosis*, arXiv:2107.11701 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace BoundaryElement

/-! ### Section 1: Flux Vector Fields and Shared Bump-Function Cutoff -/

section CutoffHelpers

private noncomputable abbrev annGreenFluxX (φ ψ : ℂ → ℝ) (z : ℂ) : ℝ :=
  ψ z * fderiv ℝ φ z 1 - φ z * fderiv ℝ ψ z 1

private noncomputable abbrev annGreenFluxY (φ ψ : ℂ → ℝ) (z : ℂ) : ℝ :=
  ψ z * fderiv ℝ φ z Complex.I - φ z * fderiv ℝ ψ z Complex.I

private lemma annGreenFlux_eq_greenBoundaryFlux (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    annGreenFluxX φ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t) * (deriv γ t).im -
      annGreenFluxY φ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t) * (deriv γ t).re =
      greenBoundaryFlux φ γ x t := by
  rw [greenBoundaryFlux_def]

private lemma annGreenFlux_eq_modifiedHelmholtzGreenBoundaryFlux
    (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    annGreenFluxX φ (fun w ↦ planarModifiedHelmholtzKernel (x - w)) (γ t) * (deriv γ t).im -
      annGreenFluxY φ (fun w ↦ planarModifiedHelmholtzKernel (x - w)) (γ t) * (deriv γ t).re =
      modifiedHelmholtzGreenBoundaryFlux φ γ x t := by
  rw [modifiedHelmholtzGreenBoundaryFlux_def]

private lemma contDiffAt_annGreenFlux_coord {φ ψ : ℂ → ℝ} {z : ℂ} (v : ℂ)
    (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    ContDiffAt ℝ 1 (fun w ↦ ψ w * fderiv ℝ φ w v - φ w * fderiv ℝ ψ w v) z := by
  have hφ' : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ φ w v) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z
      (hφ.fderiv_right (m := 1) (by norm_num))
  have hψ' : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ ψ w v) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z
      (hψ.fderiv_right (m := 1) (by norm_num))
  exact ((hψ.of_le (by norm_num)).mul hφ').sub ((hφ.of_le (by norm_num)).mul hψ')

private lemma fderiv_annGreenFlux_coord {φ ψ : ℂ → ℝ} {z : ℂ} (v : ℂ)
    (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    fderiv ℝ (fun w ↦ ψ w * fderiv ℝ φ w v - φ w * fderiv ℝ ψ w v) z v =
      ψ z * fderiv ℝ (fun w ↦ fderiv ℝ φ w v) z v -
        φ z * fderiv ℝ (fun w ↦ fderiv ℝ ψ w v) z v := by
  have hdφ : DifferentiableAt ℝ φ z := hφ.differentiableAt (by norm_num)
  have hdψ : DifferentiableAt ℝ ψ z := hψ.differentiableAt (by norm_num)
  have hdφ' : DifferentiableAt ℝ (fun w ↦ fderiv ℝ φ w v) z :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have hdψ' : DifferentiableAt ℝ (fun w ↦ fderiv ℝ ψ w v) z :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have h1 := ((hdψ.hasFDerivAt.mul hdφ'.hasFDerivAt).sub
    (hdφ.hasFDerivAt.mul hdψ'.hasFDerivAt)).fderiv
  change fderiv ℝ ((ψ * fun w ↦ fderiv ℝ φ w v) - φ * fun w ↦ fderiv ℝ ψ w v) z v = _
  rw [h1]
  simp only [FunLike.coe_sub, Pi.sub_apply, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma div_annGreenFlux_eq {φ ψ : ℂ → ℝ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    fderiv ℝ (annGreenFluxX φ ψ) z 1 + fderiv ℝ (annGreenFluxY φ ψ) z Complex.I =
      ψ z * Δ φ z - φ z * Δ ψ z := by
  have hdφ1 : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdψ1 : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_annGreenFlux_coord 1 hφ hψ,
    fderiv_annGreenFlux_coord Complex.I hφ hψ,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdφ1,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdψ1]
  ring

/-- Shared bump-function cutoff decomposition `φ = φ₁ + φ₂` around an interior pole `x ∈ Ω` for
any fundamental solution `ψ` solving `Δ ψ = lam * ψ` away from `x` (`lam = 0` for Laplace,
`lam = 1` for modified Helmholtz). -/
private lemma cutoff_decomposition_props
    {U Ω : Set ℂ} {φ ψ : ℂ → ℝ} {x : ℂ} {R lam : ℝ}
    (hU : IsOpen U) (hΩU : Ω ⊆ U) (hφ : ContDiffOn ℝ 2 φ U)
    (hxΩ : x ∈ Ω) (hR : 0 < R) (hcb : Metric.closedBall x R ⊆ Ω)
    (hψ_cd : ∀ {z : ℂ}, z ≠ x → ContDiffAt ℝ 2 ψ z)
    (hψ_pde : ∀ {z : ℂ}, z ≠ x → Δ ψ z = lam * ψ z) :
    let c : ContDiffBump x := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
    let φ₁ : ℂ → ℝ := U.indicator fun z ↦ c z * φ z
    let φ₂ : ℂ → ℝ := fun z ↦ (1 - c z) * φ z
    ContDiff ℝ 2 φ₁ ∧
    HasCompactSupport φ₁ ∧
    tsupport φ₁ ⊆ Ω ∧
    φ₁ x = φ x ∧
    ContDiffOn ℝ 1 (annGreenFluxX φ₂ ψ) U ∧
    ContDiffOn ℝ 1 (annGreenFluxY φ₂ ψ) U ∧
    (∀ z ∈ Ω, fderiv ℝ (annGreenFluxX φ₂ ψ) z 1 + fderiv ℝ (annGreenFluxY φ₂ ψ) z Complex.I =
      ψ z * (Δ φ₂ z - lam * φ₂ z)) ∧
    (∀ z ∈ Ω, ψ z * (Δ φ₁ z - lam * φ₁ z) + ψ z * (Δ φ₂ z - lam * φ₂ z) =
      ψ z * (Δ φ z - lam * φ z)) ∧
    (∀ z, z ∉ Metric.closedBall x R → φ₂ =ᶠ[𝓝 z] φ) := by
  intro c φ₁ φ₂
  have hcbU : Metric.closedBall x R ⊆ U := hcb.trans hΩU
  have hφ₁_cd : ContDiff ℝ 2 φ₁ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzU : z ∈ U
    · refine (c.contDiffAt.mul (hφ.contDiffAt (hU.mem_nhds hzU))).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hzU] with w hw
      exact Set.indicator_of_mem hw _
    · have hz_ncb : z ∉ Metric.closedBall x R := fun h ↦ hzU (hcbU h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz_ncb] with w hw
      have hcw : c w = 0 := c.zero_of_le_dist (le_of_lt (by
        simpa [Metric.mem_closedBall, not_le] using hw))
      simp [φ₁, hcw]
  have hsupp : Function.support φ₁ ⊆ Metric.closedBall x R := by
    intro z hz
    by_contra hnot
    have hcz : c z = 0 := c.zero_of_le_dist (le_of_lt (by
      simpa [Metric.mem_closedBall, not_le] using hnot))
    exact hz (by simp [φ₁, hcz])
  have hcompact : HasCompactSupport φ₁ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R) hsupp
  have htsupp : tsupport φ₁ ⊆ Ω :=
    (Metric.isClosed_closedBall.closure_subset_iff.mpr hsupp).trans hcb
  have hφ₁_x : φ₁ x = φ x := by
    have hcx : c x = 1 := c.one_of_mem_closedBall (Metric.mem_closedBall_self c.rIn_pos.le)
    simp [φ₁, Set.indicator_of_mem (hΩU hxΩ), hcx]
  have hφ₂_zero : ∀ w ∈ Metric.ball x (R / 2), φ₂ w = 0 := fun w hw ↦ by
    simp [φ₂, c.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)]
  have hXY₂_zero : ∀ z ∈ Metric.ball x (R / 2),
      annGreenFluxX φ₂ ψ z = 0 ∧ annGreenFluxY φ₂ ψ z = 0 := fun z hz ↦ by
    have hev0 : φ₂ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hφ₂_zero
    have hfd0 : fderiv ℝ φ₂ z = 0 := by rw [hev0.fderiv_eq]; simp
    simp [annGreenFluxX, annGreenFluxY, hfd0, hφ₂_zero z hz]
  have hφ₂_cd : ∀ {z : ℂ}, z ∈ U → ContDiffAt ℝ 2 φ₂ z := fun {z} hzU ↦
    (contDiffAt_const.sub c.contDiffAt).mul (hφ.contDiffAt (hU.mem_nhds hzU))
  have hX₂_cd : ContDiffOn ℝ 1 (annGreenFluxX φ₂ ψ) U := fun z hzU ↦ by
    by_cases hzx : z = x
    · subst hzx
      exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self c.rIn_pos))
          fun w hw ↦ (hXY₂_zero w hw).1)).contDiffWithinAt
    · exact (contDiffAt_annGreenFlux_coord 1 (hφ₂_cd hzU) (hψ_cd hzx)).contDiffWithinAt
  have hY₂_cd : ContDiffOn ℝ 1 (annGreenFluxY φ₂ ψ) U := fun z hzU ↦ by
    by_cases hzx : z = x
    · subst hzx
      exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self c.rIn_pos))
          fun w hw ↦ (hXY₂_zero w hw).2)).contDiffWithinAt
    · exact (contDiffAt_annGreenFlux_coord Complex.I (hφ₂_cd hzU) (hψ_cd hzx)).contDiffWithinAt
  have hdiv₂ : ∀ z ∈ Ω,
      fderiv ℝ (annGreenFluxX φ₂ ψ) z 1 + fderiv ℝ (annGreenFluxY φ₂ ψ) z Complex.I =
        ψ z * (Δ φ₂ z - lam * φ₂ z) := fun z hzΩ ↦ by
    by_cases hzx : z = x
    · subst hzx
      have hnhds : Metric.ball z (R / 2) ∈ 𝓝 z :=
        Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self c.rIn_pos)
      have hevX : annGreenFluxX φ₂ ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset hnhds fun w hw ↦ (hXY₂_zero w hw).1
      have hevY : annGreenFluxY φ₂ ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset hnhds fun w hw ↦ (hXY₂_zero w hw).2
      have hlap0 : Δ φ₂ z = 0 := by
        simpa using (InnerProductSpace.laplacian_congr_nhds
          (Filter.mem_of_superset hnhds hφ₂_zero)).self_of_nhds
      rw [hevX.fderiv_eq, hevY.fderiv_eq, hlap0, hφ₂_zero z (Metric.mem_ball_self c.rIn_pos)]
      simp
    · rw [div_annGreenFlux_eq (hφ₂_cd (hΩU hzΩ)) (hψ_cd hzx), hψ_pde hzx]
      ring
  have hsum : ∀ z ∈ Ω,
      ψ z * (Δ φ₁ z - lam * φ₁ z) + ψ z * (Δ φ₂ z - lam * φ₂ z) =
        ψ z * (Δ φ z - lam * φ z) := fun z hzΩ ↦ by
    have hev_add : φ₁ + φ₂ =ᶠ[𝓝 z] φ := by
      filter_upwards [hU.mem_nhds (hΩU hzΩ)] with w hw
      simp only [Pi.add_apply, φ₁, φ₂, Set.indicator_of_mem hw]; ring
    have hval : φ z = φ₁ z + φ₂ z := hev_add.self_of_nhds.symm
    have hlap : Δ φ z = Δ φ₁ z + Δ φ₂ z := by
      rw [← (InnerProductSpace.laplacian_congr_nhds hev_add).self_of_nhds,
        hφ₁_cd.contDiffAt.laplacian_add (hφ₂_cd (hΩU hzΩ))]
    rw [hval, hlap]; ring
  have hfar : ∀ z, z ∉ Metric.closedBall x R → φ₂ =ᶠ[𝓝 z] φ := fun z hz ↦ by
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
    have hcw : c w = 0 := c.zero_of_le_dist (le_of_lt (by
      simpa [Metric.mem_closedBall, not_le] using hw))
    simp [φ₂, hcw]
  exact ⟨hφ₁_cd, hcompact, htsupp, hφ₁_x, hX₂_cd, hY₂_cd, hdiv₂, hsum, hfar⟩

end CutoffHelpers

/-! ### Section 2: Annular Green Flux Theorem and Laplace Annular Green's Third Identity -/

section AnnularGreen

/-- **Flux-divergence form of Green's theorem on an annular domain**
$\Omega = D_{\mathrm{out}} \setminus \widehat{\Gamma}_{\mathrm{in}}$ bounded by two nested simple
closed absolutely continuous curves $\gamma_{\mathrm{out}}$ and $\gamma_{\mathrm{in}}$ with
$\widehat{\Gamma}_{\mathrm{in}} \subseteq D_{\mathrm{out}}$. Crucially, the vector field
$(X, Y)$ is required to be $C^1$ only on an open neighborhood $U$ of the closed annulus
$\widehat{\Gamma}_{\mathrm{out}} \setminus D_{\mathrm{in}}$, with no regularity or extension
needed inside the inner hole $D_{\mathrm{in}}$. -/
theorem green_ac_flux_annulus
    {γ_out γ_in : ℝ → ℂ} {a_out b_out a_in b_in : ℝ} {U : Set ℂ} {X Y : ℂ → ℝ}
    (hab_out : a_out < b_out) (hγ_out : AbsolutelyContinuousOnInterval γ_out a_out b_out)
    (hclosed_out : γ_out a_out = γ_out b_out) (hinj_out : InjOn γ_out (Ico a_out b_out))
    (hab_in : a_in < b_in) (hγ_in : AbsolutelyContinuousOnInterval γ_in a_in b_in)
    (hclosed_in : γ_in a_in = γ_in b_in) (hinj_in : InjOn γ_in (Ico a_in b_in))
    (hnest : TauCeti.filledHull (γ_in '' uIcc a_in b_in) ⊆
      TauCeti.filledHull (γ_out '' uIcc a_out b_out) \ (γ_out '' uIcc a_out b_out))
    (hU : IsOpen U)
    (hregion : TauCeti.filledHull (γ_out '' uIcc a_out b_out) \
      (TauCeti.filledHull (γ_in '' uIcc a_in b_in) \ (γ_in '' uIcc a_in b_in)) ⊆ U)
    (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U) :
    let C_out := γ_out '' uIcc a_out b_out
    let C_in := γ_in '' uIcc a_in b_in
    let Ω := (TauCeti.filledHull C_out \ C_out) \ TauCeti.filledHull C_in
    IntervalIntegrable
      (fun t ↦ X (γ_out t) * (deriv γ_out t).im - Y (γ_out t) * (deriv γ_out t).re)
      volume a_out b_out ∧
    IntervalIntegrable
      (fun t ↦ X (γ_in t) * (deriv γ_in t).im - Y (γ_in t) * (deriv γ_in t).re)
      volume a_in b_in ∧
    IntegrableOn (fun z ↦ fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I) Ω ∧
    (TauCeti.Contour.jordanSign γ_out a_out b_out : ℝ) *
      (∫ t in a_out..b_out,
        X (γ_out t) * (deriv γ_out t).im - Y (γ_out t) * (deriv γ_out t).re) -
    (TauCeti.Contour.jordanSign γ_in a_in b_in : ℝ) *
      (∫ t in a_in..b_in,
        X (γ_in t) * (deriv γ_in t).im - Y (γ_in t) * (deriv γ_in t).re) =
      ∫ z in Ω, fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I := by
  intro C_out C_in Ω
  set D_out := TauCeti.filledHull C_out \ C_out
  set D_in := TauCeti.filledHull C_in \ C_in
  set σ_out : ℤ := TauCeti.Contour.jordanSign γ_out a_out b_out
  set σ_in : ℤ := TauCeti.Contour.jordanSign γ_in a_in b_in
  have hσ_out_sq : (σ_out : ℝ) * (σ_out : ℝ) = 1 := by
    rcases hγ_out.jordanSign_eq_one_or_neg_one hab_out hclosed_out hinj_out with h | h <;>
      simp [σ_out, h]
  have hσ_in_sq : (σ_in : ℝ) * (σ_in : ℝ) = 1 := by
    rcases hγ_in.jordanSign_eq_one_or_neg_one hab_in hclosed_in hinj_in with h | h <;>
      simp [σ_in, h]
  have hσ_out_sqC : (σ_out : ℂ) * (σ_out : ℂ) = 1 := by exact_mod_cast hσ_out_sq
  have hσ_in_sqC : (σ_in : ℂ) * (σ_in : ℂ) = 1 := by exact_mod_cast hσ_in_sq
  have hC_out_closed : IsClosed C_out :=
    (isCompact_uIcc.image_of_continuousOn hγ_out.continuousOn).isClosed
  have hC_in_closed : IsClosed C_in :=
    (isCompact_uIcc.image_of_continuousOn hγ_in.continuousOn).isClosed
  have hΩ_open : IsOpen Ω :=
    hC_out_closed.isOpen_filledHull_sdiff.sdiff hC_in_closed.isClosed_filledHull
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩU : Ω ⊆ U := fun z hz ↦ hregion ⟨hz.1.1, fun hDin ↦ hz.2 hDin.1⟩
  let γ : Bool → ℝ → ℂ := fun i ↦ if i then γ_out else γ_in
  let a : Bool → ℝ := fun i ↦ if i then a_out else a_in
  let b : Bool → ℝ := fun i ↦ if i then b_out else b_in
  let w : Bool → ℤ := fun i ↦ if i then σ_out else -σ_in
  have htrace : ∀ i ∈ (Finset.univ : Finset Bool), γ i '' uIcc (a i) (b i) ⊆ U := by
    intro i _
    cases i
    · intro z hz
      exact hregion ⟨(hnest (TauCeti.subset_filledHull hz)).1, fun hDin ↦ hDin.2 hz⟩
    · intro z hz
      exact hregion ⟨TauCeti.subset_filledHull hz, fun hDin ↦ (hnest hDin.1).2 hz⟩
  have hindex : ∀ z ∉ U,
      ∑ i ∈ (Finset.univ : Finset Bool),
        (w i : ℂ) * TauCeti.Contour.windingNumber (γ i) (a i) (b i) z = 0 := by
    intro z hzU
    rw [Fintype.sum_bool]
    simp only [γ, a, b, w, ↓reduceIte, Bool.false_eq_true, Int.cast_neg]
    by_cases hzF : z ∈ TauCeti.filledHull C_out
    · have hzDin : z ∈ D_in := by
        by_contra hnot
        exact hzU (hregion ⟨hzF, hnot⟩)
      have hzDout : z ∈ D_out := hnest hzDin.1
      rw [hγ_out.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff
          hab_out hclosed_out hinj_out hzDout,
        hγ_in.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff
          hab_in hclosed_in hinj_in hzDin]
      change (σ_out : ℂ) * (σ_out : ℂ) + -(σ_in : ℂ) * (σ_in : ℂ) = 0
      rw [hσ_out_sqC, neg_mul, hσ_in_sqC, add_neg_cancel]
    · have hzFin : z ∉ TauCeti.filledHull C_in := fun h ↦ hzF (hnest h).1
      rw [hγ_out.windingNumber_eq_zero_of_notMem_filledHull hclosed_out hzF,
        hγ_in.windingNumber_eq_zero_of_notMem_filledHull hclosed_in hzFin]
      simp
  have hgreen := PaperLib.Green.green_ac_flux_winding_sum
    (s := (Finset.univ : Finset Bool)) (γ := γ) (a := a) (b := b) (w := w)
    (U := U) (X := X) (Y := Y)
    (fun i _ ↦ by cases i <;> assumption)
    (fun i _ ↦ by cases i <;> assumption)
    (fun i _ ↦ by cases i <;> assumption)
    hU htrace hX hY hindex
  have hflux_out : PaperLib.Green.fluxFun X Y γ_out =
      fun t ↦ X (γ_out t) * (deriv γ_out t).im - Y (γ_out t) * (deriv γ_out t).re :=
    funext fun t ↦ PaperLib.Green.fluxFun_apply X Y γ_out t
  have hflux_in : PaperLib.Green.fluxFun X Y γ_in =
      fun t ↦ X (γ_in t) * (deriv γ_in t).im - Y (γ_in t) * (deriv γ_in t).re :=
    funext fun t ↦ PaperLib.Green.fluxFun_apply X Y γ_in t
  have hdiv : PaperLib.Green.planarDiv X Y =
      fun z ↦ fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I :=
    funext fun z ↦ PaperLib.Green.planarDiv_apply X Y z
  have hW_eq : ∀ z : ℂ,
      (∑ i ∈ (Finset.univ : Finset Bool),
          (w i : ℝ) * TauCeti.Green.windingWeight (γ i) (a i) (b i) z) =
        D_out.indicator (fun _ ↦ (1 : ℝ)) z - D_in.indicator (fun _ ↦ (1 : ℝ)) z := by
    intro z
    rw [Fintype.sum_bool]
    simp only [γ, a, b, w, ↓reduceIte, Bool.false_eq_true, Int.cast_neg]
    rw [hγ_out.windingWeight_eq_indicator_jordanSign hab_out hclosed_out hinj_out,
      hγ_in.windingWeight_eq_indicator_jordanSign hab_in hclosed_in hinj_in]
    have hσ_out_sq' : (σ_out : ℝ) * (TauCeti.Contour.jordanSign γ_out a_out b_out : ℝ) = 1 :=
      hσ_out_sq
    have hσ_in_sq' : (σ_in : ℝ) * (TauCeti.Contour.jordanSign γ_in a_in b_in : ℝ) = 1 :=
      hσ_in_sq
    by_cases h1 : z ∈ D_out <;> by_cases h2 : z ∈ D_in <;>
      simp [D_out, D_in, C_out, C_in, h1, h2, hσ_out_sq', hσ_in_sq']
  have hW_on_Ω : ∀ z ∈ Ω,
      (∑ i ∈ (Finset.univ : Finset Bool),
          (w i : ℝ) * TauCeti.Green.windingWeight (γ i) (a i) (b i) z) *
        PaperLib.Green.planarDiv X Y z =
      fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I := by
    intro z hz
    have hnotDin : z ∉ D_in := fun hDin ↦ hz.2 hDin.1
    rw [hW_eq z, Set.indicator_of_mem hz.1, Set.indicator_of_notMem hnotDin, sub_zero, one_mul,
      hdiv]
  have hCin_null : volume C_in = 0 :=
    hγ_in.addHaar_image_uIcc_eq_zero volume (by rw [Complex.finrank_real_complex]; norm_num)
  have hW_ae :
      (fun z ↦ (∑ i ∈ (Finset.univ : Finset Bool),
          (w i : ℝ) * TauCeti.Green.windingWeight (γ i) (a i) (b i) z) *
        PaperLib.Green.planarDiv X Y z) =ᵐ[volume]
      Ω.indicator (fun z ↦ fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I) := by
    have hae : ∀ᵐ z : ℂ ∂volume, z ∉ C_in := by
      rw [ae_iff]; simp [hCin_null]
    filter_upwards [hae] with z hzCin
    rw [hW_eq z, hdiv]
    by_cases hzΩ : z ∈ Ω
    · have hnotDin : z ∉ D_in := fun hDin ↦ hzΩ.2 hDin.1
      rw [Set.indicator_of_mem hzΩ, Set.indicator_of_mem hzΩ.1,
        Set.indicator_of_notMem hnotDin, sub_zero, one_mul]
    · rw [Set.indicator_of_notMem hzΩ]
      by_cases hzDout : z ∈ D_out
      · have hzFin : z ∈ TauCeti.filledHull C_in := by
          by_contra hnot
          exact hzΩ ⟨hzDout, hnot⟩
        have hzDin : z ∈ D_in := ⟨hzFin, hzCin⟩
        rw [Set.indicator_of_mem hzDout, Set.indicator_of_mem hzDin, sub_self, zero_mul]
      · have hzDin : z ∉ D_in := fun h ↦ hzDout (hnest h.1)
        rw [Set.indicator_of_notMem hzDout, Set.indicator_of_notMem hzDin, sub_self, zero_mul]
  have hint_out := hgreen.1 true (Finset.mem_univ true)
  have hint_in := hgreen.1 false (Finset.mem_univ false)
  simp only [γ, a, b, ↓reduceIte, Bool.false_eq_true, hflux_out, hflux_in] at hint_out hint_in
  have hint_Ω : IntegrableOn (fun z ↦ fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I) Ω :=
    (hgreen.2.1.mono_set hΩU).congr_fun hW_on_Ω hΩ_meas
  refine ⟨hint_out, hint_in, hint_Ω, ?_⟩
  have heq := hgreen.2.2
  rw [Fintype.sum_bool] at heq
  simp only [γ, a, b, w, ↓reduceIte, Bool.false_eq_true, Int.cast_neg, hflux_out, hflux_in,
    neg_mul, ← sub_eq_add_neg] at heq
  rw [heq, setIntegral_congr_ae hU.measurableSet (hW_ae.mono fun z hz _ ↦ hz),
    setIntegral_indicator hΩ_meas, Set.inter_eq_right.mpr hΩU]

private lemma contDiffAt_planarNewtonianKernel_x_sub_ann {x z : ℂ} (hz : z ≠ x) :
    ContDiffAt ℝ 2 (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) z := by
  have hfun : (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) =
      fun w ↦ TauCeti.planarNewtonianKernel (w - x) :=
    funext fun w ↦ TauCeti.planarNewtonianKernel_sub_comm x w
  rw [hfun]
  exact TauCeti.contDiffAt_planarNewtonianKernel_sub hz

private lemma laplacian_planarNewtonianKernel_x_sub_ann {x z : ℂ} (_hz : z ≠ x) :
    Δ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) z = 0 := by
  have hfun : (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) =
      fun w ↦ TauCeti.planarNewtonianKernel (w - x) :=
    funext fun w ↦ TauCeti.planarNewtonianKernel_sub_comm x w
  rw [hfun]
  exact TauCeti.laplacian_planarNewtonianKernel_sub

private theorem green_third_identity_annulus_combined
    {γ_out γ_in : ℝ → ℂ} {a_out b_out a_in b_in : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab_out : a_out < b_out) (hγ_out : AbsolutelyContinuousOnInterval γ_out a_out b_out)
    (hclosed_out : γ_out a_out = γ_out b_out) (hinj_out : InjOn γ_out (Ico a_out b_out))
    (hab_in : a_in < b_in) (hγ_in : AbsolutelyContinuousOnInterval γ_in a_in b_in)
    (hclosed_in : γ_in a_in = γ_in b_in) (hinj_in : InjOn γ_in (Ico a_in b_in))
    (hnest : TauCeti.filledHull (γ_in '' uIcc a_in b_in) ⊆
      TauCeti.filledHull (γ_out '' uIcc a_out b_out) \ (γ_out '' uIcc a_out b_out))
    (hU : IsOpen U)
    (hregion : TauCeti.filledHull (γ_out '' uIcc a_out b_out) \
      (TauCeti.filledHull (γ_in '' uIcc a_in b_in) \ (γ_in '' uIcc a_in b_in)) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U)
    (hx_out : x ∉ γ_out '' uIcc a_out b_out) (hx_in : x ∉ γ_in '' uIcc a_in b_in) :
    let C_out := γ_out '' uIcc a_out b_out
    let C_in := γ_in '' uIcc a_in b_in
    let Ω := (TauCeti.filledHull C_out \ C_out) \ TauCeti.filledHull C_in
    IntervalIntegrable (greenBoundaryFlux φ γ_out x) volume a_out b_out ∧
    IntervalIntegrable (greenBoundaryFlux φ γ_in x) volume a_in b_in ∧
    IntegrableOn (fun z ↦ TauCeti.planarNewtonianKernel (x - z) * Δ φ z) Ω ∧
    (∫ z in Ω, TauCeti.planarNewtonianKernel (x - z) * Δ φ z) =
      -Ω.indicator φ x +
        (TauCeti.Contour.jordanSign γ_out a_out b_out : ℝ) *
          (∫ t in a_out..b_out, greenBoundaryFlux φ γ_out x t) -
        (TauCeti.Contour.jordanSign γ_in a_in b_in : ℝ) *
          (∫ t in a_in..b_in, greenBoundaryFlux φ γ_in x t) := by
  intro C_out C_in Ω
  set D_out := TauCeti.filledHull C_out \ C_out
  set D_in := TauCeti.filledHull C_in \ C_in
  set ψ : ℂ → ℝ := fun w ↦ TauCeti.planarNewtonianKernel (x - w)
  have hΩ_open : IsOpen Ω :=
    ((isCompact_uIcc.image_of_continuousOn hγ_out.continuousOn).isClosed.isOpen_filledHull_sdiff)
      |>.sdiff
      (isCompact_uIcc.image_of_continuousOn hγ_in.continuousOn).isClosed.isClosed_filledHull
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩU : Ω ⊆ U := fun z hz ↦ hregion ⟨hz.1.1, fun hDin ↦ hz.2 hDin.1⟩
  by_cases hxΩ : x ∈ Ω
  · obtain ⟨ε, hε, hballΩ⟩ := Metric.isOpen_iff.mp hΩ_open x hxΩ
    set R := ε / 2
    have hR : 0 < R := half_pos hε
    have hcbΩ : Metric.closedBall x R ⊆ Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hballΩ
    let c : ContDiffBump x := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
    let φ₁ : ℂ → ℝ := U.indicator fun z ↦ c z * φ z
    let φ₂ : ℂ → ℝ := fun z ↦ (1 - c z) * φ z
    obtain ⟨hφ₁_cd, hcompact, htsupp_φ₁, hφ₁_x, hX₂_cd, hY₂_cd, hdiv₂', hsum', hfar⟩ :=
      cutoff_decomposition_props (lam := 0) hU hΩU hφ hxΩ hR hcbΩ
        (fun hzx ↦ contDiffAt_planarNewtonianKernel_x_sub_ann hzx)
        (fun hzx ↦ by rw [laplacian_planarNewtonianKernel_x_sub_ann hzx, zero_mul])
    have hdiv₂ : ∀ z ∈ Ω,
        fderiv ℝ (annGreenFluxX φ₂ ψ) z 1 + fderiv ℝ (annGreenFluxY φ₂ ψ) z Complex.I =
          ψ z * Δ φ₂ z := fun z hz ↦ by simpa only [zero_mul, sub_zero] using hdiv₂' z hz
    have hsum : ∀ z ∈ Ω, ψ z * Δ φ₁ z + ψ z * Δ φ₂ z = ψ z * Δ φ z := fun z hz ↦ by
      simpa only [zero_mul, sub_zero] using hsum' z hz
    have hφ₁_int : IntegrableOn (fun z ↦ ψ z * Δ φ₁ z) Ω :=
      ((TauCeti.integrable_laplacian_mul_planarNewtonianKernel_sub hφ₁_cd hcompact x).congr
        (Eventually.of_forall fun z ↦ by
          dsimp only [ψ]; rw [mul_comm, TauCeti.planarNewtonianKernel_sub_comm])).integrableOn
    have hφ₁_val : (∫ z in Ω, ψ z * Δ φ₁ z) = -φ x := by
      have htsupp_lap : tsupport (Δ φ₁) ⊆ Ω :=
        (TauCeti.tsupport_laplacian_subset φ₁).trans htsupp_φ₁
      have hset : (∫ z in Ω, ψ z * Δ φ₁ z) =
          ∫ z, Δ φ₁ z * TauCeti.planarNewtonianKernel (z - x) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hzΩ ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hzΩ (htsupp_lap hm), mul_zero]]
        exact integral_congr_ae (Eventually.of_forall fun z ↦ by
          dsimp only [ψ]; rw [mul_comm, TauCeti.planarNewtonianKernel_sub_comm])
      rw [hset, TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hφ₁_cd hcompact x, hφ₁_x]
    have hgreen₂ := green_ac_flux_annulus hab_out hγ_out hclosed_out hinj_out
      hab_in hγ_in hclosed_in hinj_in hnest hU hregion hX₂_cd hY₂_cd
    have hflux_out : (fun t ↦ annGreenFluxX φ₂ ψ (γ_out t) * (deriv γ_out t).im -
        annGreenFluxY φ₂ ψ (γ_out t) * (deriv γ_out t).re) = greenBoundaryFlux φ₂ γ_out x :=
      funext fun t ↦ annGreenFlux_eq_greenBoundaryFlux φ₂ γ_out x t
    have hflux_in : (fun t ↦ annGreenFluxX φ₂ ψ (γ_in t) * (deriv γ_in t).im -
        annGreenFluxY φ₂ ψ (γ_in t) * (deriv γ_in t).re) = greenBoundaryFlux φ₂ γ_in x :=
      funext fun t ↦ annGreenFlux_eq_greenBoundaryFlux φ₂ γ_in x t
    have hbdy_out : EqOn (greenBoundaryFlux φ₂ γ_out x) (greenBoundaryFlux φ γ_out x)
        (uIcc a_out b_out) := fun t ht ↦ by
      have hev : φ₂ =ᶠ[𝓝 (γ_out t)] φ := hfar (γ_out t) fun hcb ↦ (hcbΩ hcb).1.2 ⟨t, ht, rfl⟩
      simp only [greenBoundaryFlux_def, hev.self_of_nhds, hev.fderiv_eq]
    have hbdy_in : EqOn (greenBoundaryFlux φ₂ γ_in x) (greenBoundaryFlux φ γ_in x)
        (uIcc a_in b_in) := fun t ht ↦ by
      have hev : φ₂ =ᶠ[𝓝 (γ_in t)] φ :=
        hfar (γ_in t) fun hcb ↦ (hcbΩ hcb).2 (TauCeti.subset_filledHull ⟨t, ht, rfl⟩)
      simp only [greenBoundaryFlux_def, hev.self_of_nhds, hev.fderiv_eq]
    have hφ₂_int : IntegrableOn (fun z ↦ ψ z * Δ φ₂ z) Ω :=
      hgreen₂.2.2.1.congr_fun hdiv₂ hΩ_meas
    refine ⟨(hflux_out ▸ hgreen₂.1).congr (hbdy_out.mono uIoc_subset_uIcc),
      (hflux_in ▸ hgreen₂.2.1).congr (hbdy_in.mono uIoc_subset_uIcc),
      (hφ₁_int.add hφ₂_int).congr_fun hsum hΩ_meas, ?_⟩
    have h2eq : (∫ z in Ω, ψ z * Δ φ₂ z) =
        (TauCeti.Contour.jordanSign γ_out a_out b_out : ℝ) *
          (∫ t in a_out..b_out, greenBoundaryFlux φ γ_out x t) -
        (TauCeti.Contour.jordanSign γ_in a_in b_in : ℝ) *
          (∫ t in a_in..b_in, greenBoundaryFlux φ γ_in x t) := by
      have h := hgreen₂.2.2.2
      simp_rw [annGreenFlux_eq_greenBoundaryFlux] at h
      rw [setIntegral_congr_fun hΩ_meas hdiv₂] at h
      rw [← h, intervalIntegral.integral_congr hbdy_out, intervalIntegral.integral_congr hbdy_in]
    rw [Set.indicator_of_mem hxΩ, ← setIntegral_congr_fun hΩ_meas hsum,
      integral_add hφ₁_int hφ₂_int, hφ₁_val, h2eq]
    ring
  · have hx_not_reg : x ∉ TauCeti.filledHull C_out \ D_in := by
      rintro ⟨hxF, hxDin⟩
      have hxDout : x ∈ D_out := ⟨hxF, hx_out⟩
      have hxFin : x ∈ TauCeti.filledHull C_in := by
        by_contra hnot
        exact hxΩ ⟨hxDout, hnot⟩
      exact hxDin ⟨hxFin, hx_in⟩
    have hU' : IsOpen (U \ {x}) := hU.sdiff isClosed_singleton
    have hregion' : TauCeti.filledHull C_out \ D_in ⊆ U \ {x} :=
      fun z hz ↦ ⟨hregion hz, fun hzx ↦ hx_not_reg (hzx ▸ hz)⟩
    have hX_cd : ContDiffOn ℝ 1 (annGreenFluxX φ ψ) (U \ {x}) := fun z hz ↦
      (contDiffAt_annGreenFlux_coord 1 (hφ.contDiffAt (hU.mem_nhds hz.1))
        (contDiffAt_planarNewtonianKernel_x_sub_ann hz.2)).contDiffWithinAt
    have hY_cd : ContDiffOn ℝ 1 (annGreenFluxY φ ψ) (U \ {x}) := fun z hz ↦
      (contDiffAt_annGreenFlux_coord Complex.I (hφ.contDiffAt (hU.mem_nhds hz.1))
        (contDiffAt_planarNewtonianKernel_x_sub_ann hz.2)).contDiffWithinAt
    have hgreen := green_ac_flux_annulus hab_out hγ_out hclosed_out hinj_out
      hab_in hγ_in hclosed_in hinj_in hnest hU' hregion' hX_cd hY_cd
    have hflux_out : (fun t ↦ annGreenFluxX φ ψ (γ_out t) * (deriv γ_out t).im -
        annGreenFluxY φ ψ (γ_out t) * (deriv γ_out t).re) = greenBoundaryFlux φ γ_out x :=
      funext fun t ↦ annGreenFlux_eq_greenBoundaryFlux φ γ_out x t
    have hflux_in : (fun t ↦ annGreenFluxX φ ψ (γ_in t) * (deriv γ_in t).im -
        annGreenFluxY φ ψ (γ_in t) * (deriv γ_in t).re) = greenBoundaryFlux φ γ_in x :=
      funext fun t ↦ annGreenFlux_eq_greenBoundaryFlux φ γ_in x t
    have hdiv : ∀ z ∈ Ω,
        fderiv ℝ (annGreenFluxX φ ψ) z 1 + fderiv ℝ (annGreenFluxY φ ψ) z Complex.I =
          ψ z * Δ φ z := fun z hzΩ ↦ by
      have hzU' : z ∈ U \ {x} := hregion' ⟨hzΩ.1.1, fun hDin ↦ hzΩ.2 hDin.1⟩
      rw [div_annGreenFlux_eq (hφ.contDiffAt (hU.mem_nhds hzU'.1))
        (contDiffAt_planarNewtonianKernel_x_sub_ann hzU'.2),
        laplacian_planarNewtonianKernel_x_sub_ann hzU'.2, mul_zero, sub_zero]
    refine ⟨hflux_out ▸ hgreen.1, hflux_in ▸ hgreen.2.1,
      hgreen.2.2.1.congr_fun hdiv hΩ_meas, ?_⟩
    have h := hgreen.2.2.2
    rw [setIntegral_congr_fun hΩ_meas hdiv] at h
    dsimp only [ψ] at h
    simp_rw [annGreenFlux_eq_greenBoundaryFlux] at h
    rw [Set.indicator_of_notMem hxΩ, neg_zero, zero_add, ← h]

/-- Domain integrability of `z ↦ G(x - z) * Δ φ z` over an annular domain $\Omega$. -/
theorem integrableOn_planarNewtonianKernel_mul_laplacian_annulus
    {γ_out γ_in : ℝ → ℂ} {a_out b_out a_in b_in : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab_out : a_out < b_out) (hγ_out : AbsolutelyContinuousOnInterval γ_out a_out b_out)
    (hclosed_out : γ_out a_out = γ_out b_out) (hinj_out : InjOn γ_out (Ico a_out b_out))
    (hab_in : a_in < b_in) (hγ_in : AbsolutelyContinuousOnInterval γ_in a_in b_in)
    (hclosed_in : γ_in a_in = γ_in b_in) (hinj_in : InjOn γ_in (Ico a_in b_in))
    (hnest : TauCeti.filledHull (γ_in '' uIcc a_in b_in) ⊆
      TauCeti.filledHull (γ_out '' uIcc a_out b_out) \ (γ_out '' uIcc a_out b_out))
    (hU : IsOpen U)
    (hregion : TauCeti.filledHull (γ_out '' uIcc a_out b_out) \
      (TauCeti.filledHull (γ_in '' uIcc a_in b_in) \ (γ_in '' uIcc a_in b_in)) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U)
    (hx_out : x ∉ γ_out '' uIcc a_out b_out) (hx_in : x ∉ γ_in '' uIcc a_in b_in) :
    IntegrableOn (fun z ↦ TauCeti.planarNewtonianKernel (x - z) * Δ φ z)
      ((TauCeti.filledHull (γ_out '' uIcc a_out b_out) \ (γ_out '' uIcc a_out b_out)) \
        TauCeti.filledHull (γ_in '' uIcc a_in b_in)) :=
  (green_third_identity_annulus_combined hab_out hγ_out hclosed_out hinj_out
    hab_in hγ_in hclosed_in hinj_in hnest hU hregion hφ hx_out hx_in).2.2.1

/-- Interval integrability of `greenBoundaryFlux` on both boundaries of an annular domain. -/
theorem intervalIntegrable_greenBoundaryFlux_annulus
    {γ_out γ_in : ℝ → ℂ} {a_out b_out a_in b_in : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab_out : a_out < b_out) (hγ_out : AbsolutelyContinuousOnInterval γ_out a_out b_out)
    (hclosed_out : γ_out a_out = γ_out b_out) (hinj_out : InjOn γ_out (Ico a_out b_out))
    (hab_in : a_in < b_in) (hγ_in : AbsolutelyContinuousOnInterval γ_in a_in b_in)
    (hclosed_in : γ_in a_in = γ_in b_in) (hinj_in : InjOn γ_in (Ico a_in b_in))
    (hnest : TauCeti.filledHull (γ_in '' uIcc a_in b_in) ⊆
      TauCeti.filledHull (γ_out '' uIcc a_out b_out) \ (γ_out '' uIcc a_out b_out))
    (hU : IsOpen U)
    (hregion : TauCeti.filledHull (γ_out '' uIcc a_out b_out) \
      (TauCeti.filledHull (γ_in '' uIcc a_in b_in) \ (γ_in '' uIcc a_in b_in)) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U)
    (hx_out : x ∉ γ_out '' uIcc a_out b_out) (hx_in : x ∉ γ_in '' uIcc a_in b_in) :
    IntervalIntegrable (greenBoundaryFlux φ γ_out x) volume a_out b_out ∧
    IntervalIntegrable (greenBoundaryFlux φ γ_in x) volume a_in b_in :=
  let h := green_third_identity_annulus_combined hab_out hγ_out hclosed_out hinj_out
    hab_in hγ_in hclosed_in hinj_in hnest hU hregion hφ hx_out hx_in
  ⟨h.1, h.2.1⟩

/-- **Planar Laplace Green's Third Identity on an Annular Domain**: for two nested simple closed
absolutely continuous curves $\gamma_{\mathrm{out}}$, $\gamma_{\mathrm{in}}$ with
$\widehat{\Gamma}_{\mathrm{in}} \subseteq D_{\mathrm{out}}$, any $\varphi \in C^2(U; \mathbb{R})$
on an open neighborhood $U$ of $\widehat{\Gamma}_{\mathrm{out}} \setminus D_{\mathrm{in}}$, and
any $x \notin \Gamma_{\mathrm{out}} \cup \Gamma_{\mathrm{in}}$,
$$\int_\Omega G(x - z)\,\Delta\varphi(z)\,\mathrm{d}z
  = -\mathbf{1}_\Omega(x)\,\varphi(x)
    + \sigma_{\mathrm{out}} \int_{a_{\mathrm{out}}}^{b_{\mathrm{out}}}
        F_\varphi(\gamma_{\mathrm{out}}, x; t)\,\mathrm{d}t
    - \sigma_{\mathrm{in}} \int_{a_{\mathrm{in}}}^{b_{\mathrm{in}}}
        F_\varphi(\gamma_{\mathrm{in}}, x; t)\,\mathrm{d}t.$$ -/
theorem green_third_identity_annulus
    {γ_out γ_in : ℝ → ℂ} {a_out b_out a_in b_in : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab_out : a_out < b_out) (hγ_out : AbsolutelyContinuousOnInterval γ_out a_out b_out)
    (hclosed_out : γ_out a_out = γ_out b_out) (hinj_out : InjOn γ_out (Ico a_out b_out))
    (hab_in : a_in < b_in) (hγ_in : AbsolutelyContinuousOnInterval γ_in a_in b_in)
    (hclosed_in : γ_in a_in = γ_in b_in) (hinj_in : InjOn γ_in (Ico a_in b_in))
    (hnest : TauCeti.filledHull (γ_in '' uIcc a_in b_in) ⊆
      TauCeti.filledHull (γ_out '' uIcc a_out b_out) \ (γ_out '' uIcc a_out b_out))
    (hU : IsOpen U)
    (hregion : TauCeti.filledHull (γ_out '' uIcc a_out b_out) \
      (TauCeti.filledHull (γ_in '' uIcc a_in b_in) \ (γ_in '' uIcc a_in b_in)) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U)
    (hx_out : x ∉ γ_out '' uIcc a_out b_out) (hx_in : x ∉ γ_in '' uIcc a_in b_in) :
    let C_out := γ_out '' uIcc a_out b_out
    let C_in := γ_in '' uIcc a_in b_in
    let Ω := (TauCeti.filledHull C_out \ C_out) \ TauCeti.filledHull C_in
    (∫ z in Ω, TauCeti.planarNewtonianKernel (x - z) * Δ φ z) =
      -Ω.indicator φ x +
        (TauCeti.Contour.jordanSign γ_out a_out b_out : ℝ) *
          (∫ t in a_out..b_out, greenBoundaryFlux φ γ_out x t) -
        (TauCeti.Contour.jordanSign γ_in a_in b_in : ℝ) *
          (∫ t in a_in..b_in, greenBoundaryFlux φ γ_in x t) :=
  (green_third_identity_annulus_combined hab_out hγ_out hclosed_out hinj_out
    hab_in hγ_in hclosed_in hinj_in hnest hU hregion hφ hx_out hx_in).2.2.2

end AnnularGreen

/-! ### Section 3: Modified Helmholtz Green's Third Identities on Jordan and Annular Domains -/

section ModifiedHelmholtzGreenThird

private lemma contDiffAt_planarModifiedHelmholtzKernel_x_sub {x z : ℂ} (hz : z ≠ x) :
    ContDiffAt ℝ 2 (fun w ↦ planarModifiedHelmholtzKernel (x - w)) z := by
  have hfun : (fun w ↦ planarModifiedHelmholtzKernel (x - w)) =
      fun w ↦ planarModifiedHelmholtzKernel (w - x) :=
    funext fun w ↦ planarModifiedHelmholtzKernel_sub_comm x w
  rw [hfun]
  exact contDiffAt_planarModifiedHelmholtzKernel_sub hz

private lemma laplacian_planarModifiedHelmholtzKernel_x_sub {x z : ℂ} (hz : z ≠ x) :
    Δ (fun w ↦ planarModifiedHelmholtzKernel (x - w)) z =
      planarModifiedHelmholtzKernel (x - z) := by
  have hfun : (fun w ↦ planarModifiedHelmholtzKernel (x - w)) =
      fun w ↦ planarModifiedHelmholtzKernel (w - x) :=
    funext fun w ↦ planarModifiedHelmholtzKernel_sub_comm x w
  rw [hfun, laplacian_planarModifiedHelmholtzKernel_sub hz,
    planarModifiedHelmholtzKernel_sub_comm]

private lemma mh_cutoff_integral_eval {Ω : Set ℂ} {φ₁ : ℂ → ℝ} {x : ℂ}
    (hφ₁_cd : ContDiff ℝ 2 φ₁) (hcompact : HasCompactSupport φ₁) (htsupp : tsupport φ₁ ⊆ Ω) :
    IntegrableOn (fun z ↦ planarModifiedHelmholtzKernel (x - z) * (Δ φ₁ z - φ₁ z)) Ω ∧
    (∫ z in Ω, planarModifiedHelmholtzKernel (x - z) * (Δ φ₁ z - φ₁ z)) = -φ₁ x := by
  have hint_all : Integrable fun z ↦
      planarModifiedHelmholtzKernel (x - z) * (Δ φ₁ z - φ₁ z) := by
    refine (integrable_laplacian_sub_mul_planarModifiedHelmholtzKernel_sub
      hφ₁_cd hcompact x).congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [mul_comm, planarModifiedHelmholtzKernel_sub_comm]
  refine ⟨hint_all.integrableOn, ?_⟩
  have htsupp_diff : tsupport (fun z ↦ Δ φ₁ z - φ₁ z) ⊆ Ω :=
    (tsupport_sub (f := Δ φ₁) (g := φ₁)).trans
      (Set.union_subset ((TauCeti.tsupport_laplacian_subset φ₁).trans htsupp) htsupp)
  have hset : (∫ z in Ω, planarModifiedHelmholtzKernel (x - z) * (Δ φ₁ z - φ₁ z)) =
      ∫ z, (Δ φ₁ z - φ₁ z) * planarModifiedHelmholtzKernel (z - x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hzΩ ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hzΩ (htsupp_diff hm), mul_zero]]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [mul_comm, planarModifiedHelmholtzKernel_sub_comm])
  rw [hset, integral_laplacian_sub_mul_planarModifiedHelmholtzKernel_sub hφ₁_cd hcompact x]

private theorem green_third_identity_modifiedHelmholtz_jordan_combined
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    let C := γ '' uIcc a b
    let D := TauCeti.filledHull C \ C
    IntervalIntegrable (modifiedHelmholtzGreenBoundaryFlux φ γ x) volume a b ∧
    IntegrableOn (fun z ↦ planarModifiedHelmholtzKernel (x - z) * (Δ φ z - φ z)) D ∧
    (∫ z in D, planarModifiedHelmholtzKernel (x - z) * (Δ φ z - φ z)) =
      -D.indicator φ x + (TauCeti.Contour.jordanSign γ a b : ℝ) *
        ∫ t in a..b, modifiedHelmholtzGreenBoundaryFlux φ γ x t := by
  intro C D
  set σ : ℝ := (TauCeti.Contour.jordanSign γ a b : ℝ)
  set ψ : ℂ → ℝ := fun w ↦ planarModifiedHelmholtzKernel (x - w)
  have hD_open : IsOpen D :=
    (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed.isOpen_filledHull_sdiff
  have hD_meas : MeasurableSet D := hD_open.measurableSet
  have hDU : D ⊆ U := sdiff_subset.trans hregion
  have hσsq : σ * σ = 1 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hσ | hσ <;> simp [σ, hσ]
  by_cases hxF : x ∈ TauCeti.filledHull C
  · have hxD : x ∈ D := ⟨hxF, hx⟩
    obtain ⟨ε, hε, hballD⟩ := Metric.isOpen_iff.mp hD_open x hxD
    set R := ε / 2
    have hR : 0 < R := half_pos hε
    have hcbD : Metric.closedBall x R ⊆ D :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hballD
    let c : ContDiffBump x := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
    let φ₁ : ℂ → ℝ := U.indicator fun z ↦ c z * φ z
    let φ₂ : ℂ → ℝ := fun z ↦ (1 - c z) * φ z
    obtain ⟨hφ₁_cd, hcompact, htsupp_φ₁, hφ₁_x, hX₂_cd, hY₂_cd, hdiv₂', hsum', hfar⟩ :=
      cutoff_decomposition_props (lam := 1) hU hDU hφ hxD hR hcbD
        (fun hzx ↦ contDiffAt_planarModifiedHelmholtzKernel_x_sub hzx)
        (fun hzx ↦ by rw [laplacian_planarModifiedHelmholtzKernel_x_sub hzx, one_mul])
    have hdiv₂ : ∀ z ∈ D,
        fderiv ℝ (annGreenFluxX φ₂ ψ) z 1 + fderiv ℝ (annGreenFluxY φ₂ ψ) z Complex.I =
          ψ z * (Δ φ₂ z - φ₂ z) := fun z hz ↦ by simpa only [one_mul] using hdiv₂' z hz
    have hsum : ∀ z ∈ D,
        ψ z * (Δ φ₁ z - φ₁ z) + ψ z * (Δ φ₂ z - φ₂ z) = ψ z * (Δ φ z - φ z) := fun z hz ↦ by
      simpa only [one_mul] using hsum' z hz
    obtain ⟨hφ₁_int, hφ₁_val⟩ := mh_cutoff_integral_eval hφ₁_cd hcompact htsupp_φ₁
    rw [hφ₁_x] at hφ₁_val
    have hgreen₂ := TauCeti.Green.green_ac_flux_jordan
      hab hγ hclosed hinj hU hregion hX₂_cd hY₂_cd
    have hflux_eq : (fun t ↦ annGreenFluxX φ₂ ψ (γ t) * (deriv γ t).im -
        annGreenFluxY φ₂ ψ (γ t) * (deriv γ t).re) = modifiedHelmholtzGreenBoundaryFlux φ₂ γ x :=
      funext fun t ↦ annGreenFlux_eq_modifiedHelmholtzGreenBoundaryFlux φ₂ γ x t
    have hbdy : EqOn (modifiedHelmholtzGreenBoundaryFlux φ₂ γ x)
        (modifiedHelmholtzGreenBoundaryFlux φ γ x) (uIcc a b) := fun t ht ↦ by
      have hev : φ₂ =ᶠ[𝓝 (γ t)] φ := hfar (γ t) fun hcb ↦ (hcbD hcb).2 ⟨t, ht, rfl⟩
      simp only [modifiedHelmholtzGreenBoundaryFlux_def, hev.self_of_nhds, hev.fderiv_eq]
    have hφ₂_int : IntegrableOn (fun z ↦ ψ z * (Δ φ₂ z - φ₂ z)) D :=
      hgreen₂.2.1.congr_fun hdiv₂ hD_meas
    have hφ₂_val : (∫ z in D, ψ z * (Δ φ₂ z - φ₂ z)) =
        σ * ∫ t in a..b, modifiedHelmholtzGreenBoundaryFlux φ γ x t := by
      have hflux : (∫ t in a..b, modifiedHelmholtzGreenBoundaryFlux φ₂ γ x t) =
          σ * ∫ z in D, ψ z * (Δ φ₂ z - φ₂ z) := by
        have h := hgreen₂.2.2
        simp_rw [annGreenFlux_eq_modifiedHelmholtzGreenBoundaryFlux] at h
        rw [setIntegral_congr_fun hD_meas hdiv₂] at h
        exact h
      calc (∫ z in D, ψ z * (Δ φ₂ z - φ₂ z))
          = (σ * σ) * ∫ z in D, ψ z * (Δ φ₂ z - φ₂ z) := by rw [hσsq, one_mul]
        _ = σ * (σ * ∫ z in D, ψ z * (Δ φ₂ z - φ₂ z)) := mul_assoc _ _ _
        _ = σ * ∫ t in a..b, modifiedHelmholtzGreenBoundaryFlux φ₂ γ x t := by rw [← hflux]
        _ = σ * ∫ t in a..b, modifiedHelmholtzGreenBoundaryFlux φ γ x t := by
            rw [intervalIntegral.integral_congr hbdy]
    refine ⟨(hflux_eq ▸ hgreen₂.1).congr (hbdy.mono uIoc_subset_uIcc),
      (hφ₁_int.add hφ₂_int).congr_fun hsum hD_meas, ?_⟩
    rw [Set.indicator_of_mem hxD, ← setIntegral_congr_fun hD_meas hsum,
      integral_add hφ₁_int hφ₂_int, hφ₁_val, hφ₂_val]
  · have hxD : x ∉ D := fun h ↦ hxF h.1
    have hU' : IsOpen (U \ {x}) := hU.sdiff isClosed_singleton
    have hregion' : TauCeti.filledHull C ⊆ U \ {x} :=
      fun z hz ↦ ⟨hregion hz, fun hzx ↦ hxF (hzx ▸ hz)⟩
    have hX_cd : ContDiffOn ℝ 1 (annGreenFluxX φ ψ) (U \ {x}) := fun z hz ↦
      (contDiffAt_annGreenFlux_coord 1 (hφ.contDiffAt (hU.mem_nhds hz.1))
        (contDiffAt_planarModifiedHelmholtzKernel_x_sub hz.2)).contDiffWithinAt
    have hY_cd : ContDiffOn ℝ 1 (annGreenFluxY φ ψ) (U \ {x}) := fun z hz ↦
      (contDiffAt_annGreenFlux_coord Complex.I (hφ.contDiffAt (hU.mem_nhds hz.1))
        (contDiffAt_planarModifiedHelmholtzKernel_x_sub hz.2)).contDiffWithinAt
    have hgreen := TauCeti.Green.green_ac_flux_jordan
      hab hγ hclosed hinj hU' hregion' hX_cd hY_cd
    have hflux_eq : (fun t ↦ annGreenFluxX φ ψ (γ t) * (deriv γ t).im -
        annGreenFluxY φ ψ (γ t) * (deriv γ t).re) = modifiedHelmholtzGreenBoundaryFlux φ γ x :=
      funext fun t ↦ annGreenFlux_eq_modifiedHelmholtzGreenBoundaryFlux φ γ x t
    have hdiv : ∀ z ∈ D,
        fderiv ℝ (annGreenFluxX φ ψ) z 1 + fderiv ℝ (annGreenFluxY φ ψ) z Complex.I =
          ψ z * (Δ φ z - φ z) := fun z hzD ↦ by
      have hzU' : z ∈ U \ {x} := hregion' hzD.1
      rw [div_annGreenFlux_eq (hφ.contDiffAt (hU.mem_nhds hzU'.1))
        (contDiffAt_planarModifiedHelmholtzKernel_x_sub hzU'.2),
        laplacian_planarModifiedHelmholtzKernel_x_sub hzU'.2]
      ring
    refine ⟨hflux_eq ▸ hgreen.1, hgreen.2.1.congr_fun hdiv hD_meas, ?_⟩
    have hflux : (∫ t in a..b, modifiedHelmholtzGreenBoundaryFlux φ γ x t) =
        σ * ∫ z in D, ψ z * (Δ φ z - φ z) := by
      have h := hgreen.2.2
      rw [setIntegral_congr_fun hD_meas hdiv] at h
      dsimp only [ψ] at h
      simp_rw [annGreenFlux_eq_modifiedHelmholtzGreenBoundaryFlux] at h
      exact h
    rw [Set.indicator_of_notMem hxD, neg_zero, zero_add]
    calc (∫ z in D, ψ z * (Δ φ z - φ z))
        = (σ * σ) * ∫ z in D, ψ z * (Δ φ z - φ z) := by rw [hσsq, one_mul]
      _ = σ * (σ * ∫ z in D, ψ z * (Δ φ z - φ z)) := mul_assoc _ _ _
      _ = σ * ∫ t in a..b, modifiedHelmholtzGreenBoundaryFlux φ γ x t := by rw [← hflux]

/-- Domain integrability of `z ↦ G(x - z) * (Δ φ z - φ z)` over a Jordan domain `D`. -/
theorem integrableOn_planarModifiedHelmholtzKernel_mul_laplacian_sub
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    IntegrableOn (fun z ↦ planarModifiedHelmholtzKernel (x - z) * (Δ φ z - φ z))
      (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :=
  (green_third_identity_modifiedHelmholtz_jordan_combined
    hab hγ hclosed hinj hU hregion hφ hx).2.1

/-- Interval integrability of `modifiedHelmholtzGreenBoundaryFlux φ γ x` on `[a, b]`. -/
theorem intervalIntegrable_modifiedHelmholtzGreenBoundaryFlux
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    IntervalIntegrable (modifiedHelmholtzGreenBoundaryFlux φ γ x) volume a b :=
  (green_third_identity_modifiedHelmholtz_jordan_combined
    hab hγ hclosed hinj hU hregion hφ hx).1

/-- **Planar Modified Helmholtz Green's Third Identity on a Jordan Domain**: for a simple closed
absolutely continuous curve $\gamma$ on $[a, b]$, $\varphi \in C^2(U; \mathbb{R})$ on an open
neighborhood $U \supseteq \widehat{\Gamma}$, and $x \notin \Gamma$,
$$\int_D G(x - z)\,(\Delta\varphi(z) - \varphi(z))\,\mathrm{d}z
  = -\mathbf{1}_D(x)\,\varphi(x)
    + \sigma \int_a^b F_\varphi^{\mathrm{MH}}(\gamma, x; t)\,\mathrm{d}t.$$ -/
theorem green_third_identity_modifiedHelmholtz_jordan
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    let C := γ '' uIcc a b
    let D := TauCeti.filledHull C \ C
    (∫ z in D, planarModifiedHelmholtzKernel (x - z) * (Δ φ z - φ z)) =
      -D.indicator φ x + (TauCeti.Contour.jordanSign γ a b : ℝ) *
        ∫ t in a..b, modifiedHelmholtzGreenBoundaryFlux φ γ x t :=
  (green_third_identity_modifiedHelmholtz_jordan_combined
    hab hγ hclosed hinj hU hregion hφ hx).2.2

/-- **Planar Modified Helmholtz Green's Third Identity on an Annular Domain**: for two nested
simple closed absolutely continuous curves $\gamma_{\mathrm{out}}$, $\gamma_{\mathrm{in}}$ with
$\widehat{\Gamma}_{\mathrm{in}} \subseteq D_{\mathrm{out}}$, any $\varphi \in C^2(U; \mathbb{R})$
on an open neighborhood $U$ of $\widehat{\Gamma}_{\mathrm{out}} \setminus D_{\mathrm{in}}$ (no
regularity inside $D_{\mathrm{in}}$ required), and any
$x \notin \Gamma_{\mathrm{out}} \cup \Gamma_{\mathrm{in}}$,
$$\int_\Omega G(x - z)\,(\Delta\varphi(z) - \varphi(z))\,\mathrm{d}z
  = -\mathbf{1}_\Omega(x)\,\varphi(x)
    + \sigma_{\mathrm{out}} \int_{a_{\mathrm{out}}}^{b_{\mathrm{out}}}
        F_\varphi^{\mathrm{MH}}(\gamma_{\mathrm{out}}, x; t)\,\mathrm{d}t
    - \sigma_{\mathrm{in}} \int_{a_{\mathrm{in}}}^{b_{\mathrm{in}}}
        F_\varphi^{\mathrm{MH}}(\gamma_{\mathrm{in}}, x; t)\,\mathrm{d}t.$$ -/
theorem green_third_identity_modifiedHelmholtz_annulus
    {γ_out γ_in : ℝ → ℂ} {a_out b_out a_in b_in : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab_out : a_out < b_out) (hγ_out : AbsolutelyContinuousOnInterval γ_out a_out b_out)
    (hclosed_out : γ_out a_out = γ_out b_out) (hinj_out : InjOn γ_out (Ico a_out b_out))
    (hab_in : a_in < b_in) (hγ_in : AbsolutelyContinuousOnInterval γ_in a_in b_in)
    (hclosed_in : γ_in a_in = γ_in b_in) (hinj_in : InjOn γ_in (Ico a_in b_in))
    (hnest : TauCeti.filledHull (γ_in '' uIcc a_in b_in) ⊆
      TauCeti.filledHull (γ_out '' uIcc a_out b_out) \ (γ_out '' uIcc a_out b_out))
    (hU : IsOpen U)
    (hregion : TauCeti.filledHull (γ_out '' uIcc a_out b_out) \
      (TauCeti.filledHull (γ_in '' uIcc a_in b_in) \ (γ_in '' uIcc a_in b_in)) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U)
    (hx_out : x ∉ γ_out '' uIcc a_out b_out) (hx_in : x ∉ γ_in '' uIcc a_in b_in) :
    let C_out := γ_out '' uIcc a_out b_out
    let C_in := γ_in '' uIcc a_in b_in
    let Ω := (TauCeti.filledHull C_out \ C_out) \ TauCeti.filledHull C_in
    IntervalIntegrable (modifiedHelmholtzGreenBoundaryFlux φ γ_out x) volume a_out b_out ∧
    IntervalIntegrable (modifiedHelmholtzGreenBoundaryFlux φ γ_in x) volume a_in b_in ∧
    IntegrableOn (fun z ↦ planarModifiedHelmholtzKernel (x - z) * (Δ φ z - φ z)) Ω ∧
    (∫ z in Ω, planarModifiedHelmholtzKernel (x - z) * (Δ φ z - φ z)) =
      -Ω.indicator φ x +
        (TauCeti.Contour.jordanSign γ_out a_out b_out : ℝ) *
          (∫ t in a_out..b_out, modifiedHelmholtzGreenBoundaryFlux φ γ_out x t) -
        (TauCeti.Contour.jordanSign γ_in a_in b_in : ℝ) *
          (∫ t in a_in..b_in, modifiedHelmholtzGreenBoundaryFlux φ γ_in x t) := by
  intro C_out C_in Ω
  set D_out := TauCeti.filledHull C_out \ C_out
  set D_in := TauCeti.filledHull C_in \ C_in
  set ψ : ℂ → ℝ := fun w ↦ planarModifiedHelmholtzKernel (x - w)
  have hΩ_open : IsOpen Ω :=
    ((isCompact_uIcc.image_of_continuousOn hγ_out.continuousOn).isClosed.isOpen_filledHull_sdiff)
      |>.sdiff
      (isCompact_uIcc.image_of_continuousOn hγ_in.continuousOn).isClosed.isClosed_filledHull
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩU : Ω ⊆ U := fun z hz ↦ hregion ⟨hz.1.1, fun hDin ↦ hz.2 hDin.1⟩
  by_cases hxΩ : x ∈ Ω
  · obtain ⟨ε, hε, hballΩ⟩ := Metric.isOpen_iff.mp hΩ_open x hxΩ
    set R := ε / 2
    have hR : 0 < R := half_pos hε
    have hcbΩ : Metric.closedBall x R ⊆ Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hballΩ
    let c : ContDiffBump x := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
    let φ₁ : ℂ → ℝ := U.indicator fun z ↦ c z * φ z
    let φ₂ : ℂ → ℝ := fun z ↦ (1 - c z) * φ z
    obtain ⟨hφ₁_cd, hcompact, htsupp_φ₁, hφ₁_x, hX₂_cd, hY₂_cd, hdiv₂', hsum', hfar⟩ :=
      cutoff_decomposition_props (lam := 1) hU hΩU hφ hxΩ hR hcbΩ
        (fun hzx ↦ contDiffAt_planarModifiedHelmholtzKernel_x_sub hzx)
        (fun hzx ↦ by rw [laplacian_planarModifiedHelmholtzKernel_x_sub hzx, one_mul])
    have hdiv₂ : ∀ z ∈ Ω,
        fderiv ℝ (annGreenFluxX φ₂ ψ) z 1 + fderiv ℝ (annGreenFluxY φ₂ ψ) z Complex.I =
          ψ z * (Δ φ₂ z - φ₂ z) := fun z hz ↦ by simpa only [one_mul] using hdiv₂' z hz
    have hsum : ∀ z ∈ Ω,
        ψ z * (Δ φ₁ z - φ₁ z) + ψ z * (Δ φ₂ z - φ₂ z) = ψ z * (Δ φ z - φ z) := fun z hz ↦ by
      simpa only [one_mul] using hsum' z hz
    obtain ⟨hφ₁_int, hφ₁_val⟩ := mh_cutoff_integral_eval hφ₁_cd hcompact htsupp_φ₁
    rw [hφ₁_x] at hφ₁_val
    have hgreen₂ := green_ac_flux_annulus hab_out hγ_out hclosed_out hinj_out
      hab_in hγ_in hclosed_in hinj_in hnest hU hregion hX₂_cd hY₂_cd
    have hflux_out : (fun t ↦ annGreenFluxX φ₂ ψ (γ_out t) * (deriv γ_out t).im -
        annGreenFluxY φ₂ ψ (γ_out t) * (deriv γ_out t).re) =
        modifiedHelmholtzGreenBoundaryFlux φ₂ γ_out x :=
      funext fun t ↦ annGreenFlux_eq_modifiedHelmholtzGreenBoundaryFlux φ₂ γ_out x t
    have hflux_in : (fun t ↦ annGreenFluxX φ₂ ψ (γ_in t) * (deriv γ_in t).im -
        annGreenFluxY φ₂ ψ (γ_in t) * (deriv γ_in t).re) =
        modifiedHelmholtzGreenBoundaryFlux φ₂ γ_in x :=
      funext fun t ↦ annGreenFlux_eq_modifiedHelmholtzGreenBoundaryFlux φ₂ γ_in x t
    have hbdy_out : EqOn (modifiedHelmholtzGreenBoundaryFlux φ₂ γ_out x)
        (modifiedHelmholtzGreenBoundaryFlux φ γ_out x) (uIcc a_out b_out) := fun t ht ↦ by
      have hev : φ₂ =ᶠ[𝓝 (γ_out t)] φ := hfar (γ_out t) fun hcb ↦ (hcbΩ hcb).1.2 ⟨t, ht, rfl⟩
      simp only [modifiedHelmholtzGreenBoundaryFlux_def, hev.self_of_nhds, hev.fderiv_eq]
    have hbdy_in : EqOn (modifiedHelmholtzGreenBoundaryFlux φ₂ γ_in x)
        (modifiedHelmholtzGreenBoundaryFlux φ γ_in x) (uIcc a_in b_in) := fun t ht ↦ by
      have hev : φ₂ =ᶠ[𝓝 (γ_in t)] φ :=
        hfar (γ_in t) fun hcb ↦ (hcbΩ hcb).2 (TauCeti.subset_filledHull ⟨t, ht, rfl⟩)
      simp only [modifiedHelmholtzGreenBoundaryFlux_def, hev.self_of_nhds, hev.fderiv_eq]
    have hφ₂_int : IntegrableOn (fun z ↦ ψ z * (Δ φ₂ z - φ₂ z)) Ω :=
      hgreen₂.2.2.1.congr_fun hdiv₂ hΩ_meas
    refine ⟨(hflux_out ▸ hgreen₂.1).congr (hbdy_out.mono uIoc_subset_uIcc),
      (hflux_in ▸ hgreen₂.2.1).congr (hbdy_in.mono uIoc_subset_uIcc),
      (hφ₁_int.add hφ₂_int).congr_fun hsum hΩ_meas, ?_⟩
    have h2eq : (∫ z in Ω, ψ z * (Δ φ₂ z - φ₂ z)) =
        (TauCeti.Contour.jordanSign γ_out a_out b_out : ℝ) *
          (∫ t in a_out..b_out, modifiedHelmholtzGreenBoundaryFlux φ γ_out x t) -
        (TauCeti.Contour.jordanSign γ_in a_in b_in : ℝ) *
          (∫ t in a_in..b_in, modifiedHelmholtzGreenBoundaryFlux φ γ_in x t) := by
      have h := hgreen₂.2.2.2
      simp_rw [annGreenFlux_eq_modifiedHelmholtzGreenBoundaryFlux] at h
      rw [setIntegral_congr_fun hΩ_meas hdiv₂] at h
      rw [← h, intervalIntegral.integral_congr hbdy_out, intervalIntegral.integral_congr hbdy_in]
    rw [Set.indicator_of_mem hxΩ, ← setIntegral_congr_fun hΩ_meas hsum,
      integral_add hφ₁_int hφ₂_int, hφ₁_val, h2eq]
    ring
  · have hx_not_reg : x ∉ TauCeti.filledHull C_out \ D_in := by
      rintro ⟨hxF, hxDin⟩
      have hxDout : x ∈ D_out := ⟨hxF, hx_out⟩
      have hxFin : x ∈ TauCeti.filledHull C_in := by
        by_contra hnot
        exact hxΩ ⟨hxDout, hnot⟩
      exact hxDin ⟨hxFin, hx_in⟩
    have hU' : IsOpen (U \ {x}) := hU.sdiff isClosed_singleton
    have hregion' : TauCeti.filledHull C_out \ D_in ⊆ U \ {x} :=
      fun z hz ↦ ⟨hregion hz, fun hzx ↦ hx_not_reg (hzx ▸ hz)⟩
    have hX_cd : ContDiffOn ℝ 1 (annGreenFluxX φ ψ) (U \ {x}) := fun z hz ↦
      (contDiffAt_annGreenFlux_coord 1 (hφ.contDiffAt (hU.mem_nhds hz.1))
        (contDiffAt_planarModifiedHelmholtzKernel_x_sub hz.2)).contDiffWithinAt
    have hY_cd : ContDiffOn ℝ 1 (annGreenFluxY φ ψ) (U \ {x}) := fun z hz ↦
      (contDiffAt_annGreenFlux_coord Complex.I (hφ.contDiffAt (hU.mem_nhds hz.1))
        (contDiffAt_planarModifiedHelmholtzKernel_x_sub hz.2)).contDiffWithinAt
    have hgreen := green_ac_flux_annulus hab_out hγ_out hclosed_out hinj_out
      hab_in hγ_in hclosed_in hinj_in hnest hU' hregion' hX_cd hY_cd
    have hflux_out : (fun t ↦ annGreenFluxX φ ψ (γ_out t) * (deriv γ_out t).im -
        annGreenFluxY φ ψ (γ_out t) * (deriv γ_out t).re) =
        modifiedHelmholtzGreenBoundaryFlux φ γ_out x :=
      funext fun t ↦ annGreenFlux_eq_modifiedHelmholtzGreenBoundaryFlux φ γ_out x t
    have hflux_in : (fun t ↦ annGreenFluxX φ ψ (γ_in t) * (deriv γ_in t).im -
        annGreenFluxY φ ψ (γ_in t) * (deriv γ_in t).re) =
        modifiedHelmholtzGreenBoundaryFlux φ γ_in x :=
      funext fun t ↦ annGreenFlux_eq_modifiedHelmholtzGreenBoundaryFlux φ γ_in x t
    have hdiv : ∀ z ∈ Ω,
        fderiv ℝ (annGreenFluxX φ ψ) z 1 + fderiv ℝ (annGreenFluxY φ ψ) z Complex.I =
          ψ z * (Δ φ z - φ z) := fun z hzΩ ↦ by
      have hzU' : z ∈ U \ {x} := hregion' ⟨hzΩ.1.1, fun hDin ↦ hzΩ.2 hDin.1⟩
      rw [div_annGreenFlux_eq (hφ.contDiffAt (hU.mem_nhds hzU'.1))
        (contDiffAt_planarModifiedHelmholtzKernel_x_sub hzU'.2),
        laplacian_planarModifiedHelmholtzKernel_x_sub hzU'.2]
      ring
    refine ⟨hflux_out ▸ hgreen.1, hflux_in ▸ hgreen.2.1,
      hgreen.2.2.1.congr_fun hdiv hΩ_meas, ?_⟩
    have h := hgreen.2.2.2
    rw [setIntegral_congr_fun hΩ_meas hdiv] at h
    dsimp only [ψ] at h
    simp_rw [annGreenFlux_eq_modifiedHelmholtzGreenBoundaryFlux] at h
    rw [Set.indicator_of_notMem hxΩ, neg_zero, zero_add, ← h]

end ModifiedHelmholtzGreenThird

/-! ### Section 4: Concrete Non-Vacuity Witnesses on the Unit Disk and Concentric Annulus -/

section Witnesses

private lemma image_circleMap_uIcc_eq_sphere_ann (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    circleMap c R '' uIcc 0 (2 * Real.pi) = Metric.sphere c R := by
  rw [uIcc_of_le Real.two_pi_pos.le]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨θ, _, rfl⟩
    exact circleMap_mem_sphere c hR θ
  · intro z hz
    have hnorm : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    set θ := toIcoMod Real.two_pi_pos 0 (Complex.arg (z - c))
    have hθ_mem : θ ∈ Ico 0 (2 * Real.pi) := by
      simpa [θ, zero_add] using toIcoMod_mem_Ico Real.two_pi_pos (0 : ℝ) (Complex.arg (z - c))
    refine ⟨θ, ⟨hθ_mem.1, hθ_mem.2.le⟩, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, θ = Complex.arg (z - c) + k * (2 * Real.pi) :=
      ⟨-(toIcoDiv Real.two_pi_pos 0 (Complex.arg (z - c))), by
        simp [θ, toIcoMod, zsmul_eq_mul, sub_eq_add_neg, neg_mul]⟩
    have hper : circleMap c R θ = circleMap c R (Complex.arg (z - c)) := by
      rw [hk]
      simpa [mul_comm (k : ℝ)] using (periodic_circleMap c R).int_mul k (Complex.arg (z - c))
    rw [hper, circleMap, ← hnorm, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]

private lemma injOn_circleMap_Ico_ann (c : ℂ) {R : ℝ} (hR : R ≠ 0) :
    InjOn (circleMap c R) (Ico 0 (2 * Real.pi)) := by
  intro s hs t ht hst
  rw [circleMap, circleMap, add_right_inj, mul_eq_mul_left_iff] at hst
  rcases hst with hexp | hR0
  · rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨n, hn⟩ := hexp
    have hreal : s = t + n * (2 * Real.pi) := by
      have h' := congrArg Complex.im hn
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at h'
      linarith
    have hn0 : n = 0 := by
      have h1 : -1 < (n : ℝ) := by nlinarith [hs.1, ht.2, Real.two_pi_pos]
      have h2 : (n : ℝ) < 1 := by nlinarith [hs.2, ht.1, Real.two_pi_pos]
      have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < (1 : ℤ) := by exact_mod_cast h2
      omega
    subst hn0; simpa only [Int.cast_zero, zero_mul, add_zero] using hreal
  · exact absurd (Complex.ofReal_eq_zero.mp hR0) hR

private lemma concentric_annulus_one_two_setup :
    let γ_out := circleMap (0 : ℂ) 2
    let γ_in := circleMap (0 : ℂ) 1
    let x : ℂ := (3 / 2 : ℝ)
    (TauCeti.filledHull (γ_in '' uIcc 0 (2 * Real.pi)) ⊆
      TauCeti.filledHull (γ_out '' uIcc 0 (2 * Real.pi)) \ (γ_out '' uIcc 0 (2 * Real.pi))) ∧
    (TauCeti.filledHull (γ_out '' uIcc 0 (2 * Real.pi)) \
      (TauCeti.filledHull (γ_in '' uIcc 0 (2 * Real.pi)) \ (γ_in '' uIcc 0 (2 * Real.pi))) ⊆
      ({0}ᶜ : Set ℂ)) ∧
    x ∉ γ_out '' uIcc 0 (2 * Real.pi) ∧
    x ∉ γ_in '' uIcc 0 (2 * Real.pi) ∧
    (TauCeti.filledHull (γ_out '' uIcc 0 (2 * Real.pi)) \ (γ_out '' uIcc 0 (2 * Real.pi))) \
      TauCeti.filledHull (γ_in '' uIcc 0 (2 * Real.pi)) =
      Metric.ball (0 : ℂ) 2 \ Metric.closedBall (0 : ℂ) 1 ∧
    x ∈ Metric.ball (0 : ℂ) 2 \ Metric.closedBall (0 : ℂ) 1 := by
  intro γ_out γ_in x
  have hC_out : γ_out '' uIcc 0 (2 * Real.pi) = Metric.sphere 0 2 :=
    image_circleMap_uIcc_eq_sphere_ann 0 zero_le_two
  have hC_in : γ_in '' uIcc 0 (2 * Real.pi) = Metric.sphere 0 1 :=
    image_circleMap_uIcc_eq_sphere_ann 0 zero_le_one
  have hD_out : TauCeti.filledHull (γ_out '' uIcc 0 (2 * Real.pi)) \
      (γ_out '' uIcc 0 (2 * Real.pi)) = Metric.ball 0 2 := by
    rw [hC_out, TauCeti.filledHull_sphere 0 zero_le_two, Metric.closedBall_sdiff_sphere]
  have hF_in : TauCeti.filledHull (γ_in '' uIcc 0 (2 * Real.pi)) = Metric.closedBall 0 1 := by
    rw [hC_in, TauCeti.filledHull_sphere 0 zero_le_one]
  have hD_in : TauCeti.filledHull (γ_in '' uIcc 0 (2 * Real.pi)) \
      (γ_in '' uIcc 0 (2 * Real.pi)) = Metric.ball 0 1 := by
    rw [hF_in, hC_in, Metric.closedBall_sdiff_sphere]
  have hx_norm : ‖x‖ = 3 / 2 := by
    simp only [x, Complex.norm_real, Real.norm_eq_abs]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF_in, hD_out]; exact Metric.closedBall_subset_ball one_lt_two
  · rw [hD_in]; intro z hz h0; subst h0; exact hz.2 (Metric.mem_ball_self zero_lt_one)
  · rw [hC_out, Metric.mem_sphere, dist_zero_right, hx_norm]; norm_num
  · rw [hC_in, Metric.mem_sphere, dist_zero_right, hx_norm]; norm_num
  · rw [hD_out, hF_in]
  · refine ⟨?_, ?_⟩ <;>
      simp [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, hx_norm] <;> norm_num

/-- Concrete interior witness at `x = 0` for Modified Helmholtz Green's third identity on the unit
disk `ball 0 1` with `φ ≡ 1`:
`-∫_{ball 0 1} G(-z) dz = -1 + ∫_0^{2π} F_1^{MH}(circleMap 0 1, 0; θ) dθ`. -/
theorem green_third_identity_modifiedHelmholtz_unitCircle_zero :
    (∫ z in Metric.ball (0 : ℂ) 1, -planarModifiedHelmholtzKernel (-z)) =
      -1 + ∫ θ in (0 : ℝ)..(2 * Real.pi),
        modifiedHelmholtzGreenBoundaryFlux (fun _ ↦ (1 : ℝ)) (circleMap 0 1) 0 θ := by
  have hC : circleMap 0 1 '' uIcc 0 (2 * Real.pi) = Metric.sphere 0 1 :=
    image_circleMap_uIcc_eq_sphere_ann 0 zero_le_one
  have hD : TauCeti.filledHull (circleMap 0 1 '' uIcc 0 (2 * Real.pi)) \
      (circleMap 0 1 '' uIcc 0 (2 * Real.pi)) = Metric.ball 0 1 := by
    rw [hC, TauCeti.filledHull_sphere 0 zero_le_one, Metric.closedBall_sdiff_sphere]
  have hx : (0 : ℂ) ∉ circleMap 0 1 '' uIcc 0 (2 * Real.pi) := by
    rw [hC]; simp
  have h := green_third_identity_modifiedHelmholtz_jordan Real.two_pi_pos
    (TauCeti.absolutelyContinuousOnInterval_circleMap 0 1 0 (2 * Real.pi))
    (by simp [circleMap, Complex.exp_two_pi_mul_I]) (injOn_circleMap_Ico_ann 0 one_ne_zero)
    isOpen_univ (subset_univ _) (contDiff_const (c := (1 : ℝ))).contDiffOn hx
  dsimp only at h
  rw [hD, TauCeti.Contour.jordanSign_circleMap 0 one_ne_zero, Int.cast_one, one_mul,
    Set.indicator_of_mem (Metric.mem_ball_self zero_lt_one)] at h
  simpa only [zero_sub, InnerProductSpace.laplacian_const, Pi.zero_apply, mul_neg, mul_one] using h

/-- Concrete concentric-annulus witness (`1 < |z| < 2`) for Laplace annular Green's third identity
applied to the singular harmonic function `φ(z) = TauCeti.planarNewtonianKernel z` (which is NOT
differentiable at `0` inside the inner hole), evaluated at `x = 3 / 2 ∈ Ω`. -/
theorem green_third_identity_annulus_log_concentric :
    let γ_out := circleMap (0 : ℂ) 2
    let γ_in := circleMap (0 : ℂ) 1
    let φ := TauCeti.planarNewtonianKernel
    let x : ℂ := (3 / 2 : ℝ)
    0 = -φ x +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), greenBoundaryFlux φ γ_out x θ) -
      (∫ θ in (0 : ℝ)..(2 * Real.pi), greenBoundaryFlux φ γ_in x θ) := by
  intro γ_out γ_in φ x
  obtain ⟨hnest, hreg, hx_out, hx_in, hΩ, hxΩ⟩ := concentric_annulus_one_two_setup
  have hφ : ContDiffOn ℝ 2 φ ({0}ᶜ : Set ℂ) := fun z hz ↦
    (TauCeti.contDiffAt_planarNewtonianKernel (Set.mem_compl_singleton_iff.mp hz)).contDiffWithinAt
  have h := green_third_identity_annulus
    Real.two_pi_pos (TauCeti.absolutelyContinuousOnInterval_circleMap 0 2 0 (2 * Real.pi))
    (by simp [circleMap, Complex.exp_two_pi_mul_I]) (injOn_circleMap_Ico_ann 0 two_ne_zero)
    Real.two_pi_pos (TauCeti.absolutelyContinuousOnInterval_circleMap 0 1 0 (2 * Real.pi))
    (by simp [circleMap, Complex.exp_two_pi_mul_I]) (injOn_circleMap_Ico_ann 0 one_ne_zero)
    hnest isOpen_compl_singleton hreg hφ hx_out hx_in
  dsimp only at h
  have hzero : ∫ z in Metric.ball (0 : ℂ) 2 \ Metric.closedBall (0 : ℂ) 1,
      TauCeti.planarNewtonianKernel (x - z) * Δ φ z = 0 := by
    have hmeas : MeasurableSet (Metric.ball (0 : ℂ) 2 \ Metric.closedBall (0 : ℂ) 1) :=
      Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet
    rw [setIntegral_congr_fun hmeas (g := fun _ ↦ (0 : ℝ)) fun z _ ↦ by
      rw [TauCeti.laplacian_planarNewtonianKernel, mul_zero]]
    simp
  rw [hΩ, hzero, Set.indicator_of_mem hxΩ,
    TauCeti.Contour.jordanSign_circleMap 0 two_ne_zero,
    TauCeti.Contour.jordanSign_circleMap 0 one_ne_zero, Int.cast_one, one_mul, one_mul] at h
  exact h

/-- Concrete concentric-annulus witness (`1 < |z| < 2`) for Modified Helmholtz annular Green's
third identity applied to the singular solution `φ(z) = planarModifiedHelmholtzKernel z` (which is
NOT differentiable at `0` inside the inner hole), evaluated at `x = 3 / 2 ∈ Ω`. -/
theorem green_third_identity_modifiedHelmholtz_annulus_kernel_concentric :
    let γ_out := circleMap (0 : ℂ) 2
    let γ_in := circleMap (0 : ℂ) 1
    let φ := planarModifiedHelmholtzKernel
    let x : ℂ := (3 / 2 : ℝ)
    0 = -φ x +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), modifiedHelmholtzGreenBoundaryFlux φ γ_out x θ) -
      (∫ θ in (0 : ℝ)..(2 * Real.pi), modifiedHelmholtzGreenBoundaryFlux φ γ_in x θ) := by
  intro γ_out γ_in φ x
  obtain ⟨hnest, hreg, hx_out, hx_in, hΩ, hxΩ⟩ := concentric_annulus_one_two_setup
  have hφ : ContDiffOn ℝ 2 φ ({0}ᶜ : Set ℂ) := fun z hz ↦
    (contDiffAt_planarModifiedHelmholtzKernel (Set.mem_compl_singleton_iff.mp hz)).contDiffWithinAt
  have h := (green_third_identity_modifiedHelmholtz_annulus
    Real.two_pi_pos (TauCeti.absolutelyContinuousOnInterval_circleMap 0 2 0 (2 * Real.pi))
    (by simp [circleMap, Complex.exp_two_pi_mul_I]) (injOn_circleMap_Ico_ann 0 two_ne_zero)
    Real.two_pi_pos (TauCeti.absolutelyContinuousOnInterval_circleMap 0 1 0 (2 * Real.pi))
    (by simp [circleMap, Complex.exp_two_pi_mul_I]) (injOn_circleMap_Ico_ann 0 one_ne_zero)
    hnest isOpen_compl_singleton hreg hφ hx_out hx_in).2.2.2
  have hzero : ∫ z in Metric.ball (0 : ℂ) 2 \ Metric.closedBall (0 : ℂ) 1,
      planarModifiedHelmholtzKernel (x - z) * (Δ φ z - φ z) = 0 := by
    have hmeas : MeasurableSet (Metric.ball (0 : ℂ) 2 \ Metric.closedBall (0 : ℂ) 1) :=
      Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet
    rw [setIntegral_congr_fun hmeas (g := fun _ ↦ (0 : ℝ)) fun z hz ↦ by
      have hz0 : z ≠ 0 := fun h0 ↦ by
        subst h0; exact hz.2 (Metric.mem_closedBall_self zero_le_one)
      rw [laplacian_planarModifiedHelmholtzKernel hz0, sub_self, mul_zero]]
    simp
  rw [hΩ, hzero, Set.indicator_of_mem hxΩ,
    TauCeti.Contour.jordanSign_circleMap 0 two_ne_zero,
    TauCeti.Contour.jordanSign_circleMap 0 one_ne_zero, Int.cast_one, one_mul, one_mul] at h
  exact h

end Witnesses

end BoundaryElement
