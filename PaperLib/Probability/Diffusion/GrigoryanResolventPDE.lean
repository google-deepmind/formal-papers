/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.DomainResolventChart
public import TauCeti.Geometry.Manifold.RegularValue

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# Iterated Dirichlet Resolvent Chains on Regular Riemannian Domains

Constructs precompact regular-level-set domains containing arbitrary geodesic balls on complete
smooth boundaryless Lindelöf Riemannian manifolds, proves weak comparison on `DomainH10 I Ω` via
smooth convex truncations and regular-level-set exponential barriers, and constructs the iterated
classical Dirichlet resolvent chain `(1 - (h / 2) Δ_M) w_j = w_{j - 1}` (`w_0 = 1`) with vanishing
boundary limits.

## Main declarations

* `PaperLib.ProbabilityTheory.exists_grigoryanResolventDomain`: precompact regular-level-set open
  domain `Ω = {c < ψ}` between `closedBall y R` and `ball y (2 * R)`.
* `PaperLib.ProbabilityTheory.exists_grigoryanResolventChain`: iterated smooth Dirichlet resolvent
  chain `w_j` on `Ω` satisfying `0 ≤ w_{j + 1} ≤ w_j ≤ 1` and vanishing continuously at `∂Ω`.

## References

* Karen Habermann, Emmanuel Hartman, *Brownian motion on spaces of discrete regular curves*,
  arXiv:2510.24593 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Regular-Level-Set Precompact Domains -/

/-- **Regular-level-set precompact domain**: for every `y : M` and `R > 0` on a complete, smooth
boundaryless Lindelöf Riemannian manifold, there exist a smooth compactly supported cutoff `ψ`, a
regular value `c ∈ (1/4, 3/4)` of `ψ`, and an open domain `Ω = {x | c < ψ x}` with
`closedBall y R ⊆ Ω`, compact `closure Ω ⊆ ball y (2 * R)`, and `frontier Ω ⊆ {x | ψ x = c}`. -/
theorem exists_grigoryanResolventDomain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (y : M) {R : ℝ} (hR : 0 < R) :
    ∃ (Ω : Opens M) (ψ : C^∞⟮I, M; ℝ⟯) (c : ℝ),
      HasCompactSupport (ψ : M → ℝ) ∧
      c ∈ Ioo (1 / 4 : ℝ) (3 / 4 : ℝ) ∧
      IsRegularValue I 𝓘(ℝ) (ψ : M → ℝ) c ∧
      (Ω : Set M) = {x : M | c < ψ x} ∧
      closedBall y R ⊆ (Ω : Set M) ∧
      closure (Ω : Set M) ⊆ ball y (2 * R) ∧
      IsCompact (closure (Ω : Set M)) ∧
      frontier (Ω : Set M) ⊆ {x : M | ψ x = c} := by
  obtain ⟨ψ₀, hψ_cd, hψ_comp, _, hψ_one, hψ_supp, _⟩ :=
    exists_smooth_radial_bump_ball (I := I) y (r₁ := R) (r₂ := 2 * R) (by linarith)
  have hdense : Dense {c : ℝ | IsRegularValue I 𝓘(ℝ) ψ₀ c} :=
    hψ_cd.dense_isRegularValue (by simp)
  obtain ⟨c, hc_Ioo, hc_reg⟩ := mem_closure_iff.mp (hdense (1 / 2 : ℝ))
    (Ioo (1 / 4 : ℝ) (3 / 4 : ℝ)) isOpen_Ioo ⟨by norm_num, by norm_num⟩
  let ψ : C^∞⟮I, M; ℝ⟯ := ⟨ψ₀, hψ_cd⟩
  let Ω : Opens M := ⟨{x : M | c < ψ x}, isOpen_lt continuous_const hψ_cd.continuous⟩
  have hcl_le : closure (Ω : Set M) ⊆ {x : M | c ≤ ψ x} :=
    closure_minimal (fun _ (hx : c < ψ _) ↦ hx.le) (isClosed_le continuous_const hψ_cd.continuous)
  have hle_supp : {x : M | c ≤ ψ x} ⊆ tsupport (ψ : M → ℝ) := fun x (hx : c ≤ ψ x) ↦
    subset_tsupport _ (by linarith [hc_Ioo.1] : (ψ : M → ℝ) x ≠ 0)
  have hcl_supp : closure (Ω : Set M) ⊆ tsupport (ψ : M → ℝ) := hcl_le.trans hle_supp
  refine ⟨Ω, ψ, c, hψ_comp, hc_Ioo, hc_reg, rfl, fun x hx ↦ ?_, hcl_supp.trans hψ_supp,
    hψ_comp.isCompact.of_isClosed_subset isClosed_closure hcl_supp, fun x hx ↦ ?_⟩
  · change c < ψ₀ x; rw [hψ_one x hx]; linarith [hc_Ioo.2]
  · have hge : c ≤ ψ x := hcl_le hx.1
    have hx_not : x ∉ interior (Ω : Set M) := hx.2
    rw [Ω.isOpen.interior_eq] at hx_not
    exact le_antisymm (not_lt.mp hx_not) hge

/-! ### 2. Smooth Convex Truncation, Weak Comparison, and Level-Set Barrier -/

section WeakComparisonAndBarrier

private lemma exists_smooth_posTrunc {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ s, 0 ≤ ρ s) ∧ (∀ s ≤ ε, ρ s = 0) ∧
      (∀ s, s - 2 * ε ≤ ρ s) ∧ (∀ s, ρ s ^ 2 ≤ s * ρ s) ∧
      ∀ s, 0 ≤ deriv ρ s ∧ deriv ρ s ≤ 1 ∧ deriv ρ s ^ 2 ≤ deriv ρ s := by
  obtain ⟨θ, hθ_cd, hθ_rng, hθ_zero, hθ_one⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞)) (E := ℝ) isClosed_Iic isClosed_Ici
      (disjoint_left.mpr fun x (h0 : x ≤ 0) (h1 : 1 ≤ x) ↦ by linarith)
  let θ_ε : ℝ → ℝ := fun τ ↦ θ ((τ - ε) / ε)
  have hθ_ε_cd : ContDiff ℝ ∞ θ_ε :=
    hθ_cd.comp ((contDiff_id.sub contDiff_const).div_const ε)
  have hθ_ε_01 : ∀ τ, 0 ≤ θ_ε τ ∧ θ_ε τ ≤ 1 := fun τ ↦ hθ_rng (mem_range_self _)
  have hθ_ε_zero : ∀ τ ≤ ε, θ_ε τ = 0 := fun τ hτ ↦
    (hθ_zero _).mp (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  have hθ_ε_one : ∀ τ, 2 * ε ≤ τ → θ_ε τ = 1 := fun τ hτ ↦
    (hθ_one _).mp ((one_le_div hε).mpr (by linarith))
  let ρ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, θ_ε τ
  have hderiv : ∀ s, HasDerivAt ρ (θ_ε s) s := fun s ↦
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hθ_ε_cd.continuous.intervalIntegrable 0 s)
      (hθ_ε_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 s))
      hθ_ε_cd.continuous.continuousAt).hasDerivAt
  have hρ_diff : Differentiable ℝ ρ := fun s ↦ (hderiv s).differentiableAt
  have hderiv_eq : deriv ρ = θ_ε := funext fun s ↦ (hderiv s).deriv
  have hρ_cd_nat : ∀ n : ℕ, ContDiff ℝ n ρ := by
    intro n; induction n with
    | zero => exact contDiff_zero.mpr hρ_diff.continuous
    | succ k _ =>
      push_cast
      exact contDiff_succ_iff_deriv.mpr ⟨hρ_diff, by simp,
        hderiv_eq ▸ hθ_ε_cd.of_le (WithTop.coe_le_coe.mpr le_top)⟩
  have hρ_le_zero : ∀ s ≤ ε, ρ s = 0 := fun s hs ↦ by
    dsimp only [ρ]
    rcases le_or_gt 0 s with h0s | hs0
    · rw [intervalIntegral.integral_of_le h0s]
      exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ hθ_ε_zero τ (hτ.2.trans hs)
    · rw [intervalIntegral.integral_of_ge hs0.le, neg_eq_zero]
      exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ hθ_ε_zero τ (hτ.2.trans (by linarith))
  have hρ_gt_eq : ∀ s, ε ≤ s → ρ s = ∫ τ in ε..s, θ_ε τ := fun s hs ↦ by
    dsimp only [ρ]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hθ_ε_cd.continuous.intervalIntegrable 0 ε) (hθ_ε_cd.continuous.intervalIntegrable ε s),
      show ∫ τ in (0 : ℝ)..ε, θ_ε τ = ρ ε from rfl, hρ_le_zero ε le_rfl, zero_add]
  have hρ_nonneg : ∀ s, 0 ≤ ρ s := fun s ↦ by
    rcases le_or_gt s ε with hs | hs
    · rw [hρ_le_zero s hs]
    · rw [hρ_gt_eq s hs.le]
      exact intervalIntegral.integral_nonneg hs.le fun τ _ ↦ (hθ_ε_01 τ).1
  have hρ_le_sub : ∀ s, ε ≤ s → ρ s ≤ s - ε := fun s hs ↦ by
    rw [hρ_gt_eq s hs]
    calc ∫ τ in ε..s, θ_ε τ ≤ ∫ _ in ε..s, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hs (hθ_ε_cd.continuous.intervalIntegrable ε s)
            intervalIntegrable_const fun τ _ ↦ (hθ_ε_01 τ).2
      _ = s - ε := by simp
  have hρ_ge_sub : ∀ s, s - 2 * ε ≤ ρ s := fun s ↦ by
    rcases lt_or_ge s (2 * ε) with hs | hs
    · linarith [hρ_nonneg s]
    · rw [hρ_gt_eq s (by linarith), ← intervalIntegral.integral_add_adjacent_intervals
        (hθ_ε_cd.continuous.intervalIntegrable ε (2 * ε))
        (hθ_ε_cd.continuous.intervalIntegrable (2 * ε) s)]
      have h1 : 0 ≤ ∫ τ in ε..(2 * ε), θ_ε τ :=
        intervalIntegral.integral_nonneg (by linarith) fun τ _ ↦ (hθ_ε_01 τ).1
      have h2 : ∫ τ in (2 * ε)..s, θ_ε τ = s - 2 * ε := by
        have hcongr : ∫ τ in (2 * ε)..s, θ_ε τ = ∫ _ in (2 * ε)..s, (1 : ℝ) :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [uIcc_of_le hs] at hτ; exact hθ_ε_one τ hτ.1
        rw [hcongr]; simp
      linarith
  have hρ_sq : ∀ s, ρ s ^ 2 ≤ s * ρ s := fun s ↦ by
    rcases le_or_gt s ε with hs | hs
    · rw [hρ_le_zero s hs]; simp
    · have hle : ρ s ≤ s := (hρ_le_sub s hs.le).trans (by linarith)
      nlinarith [hρ_nonneg s]
  refine ⟨ρ, contDiff_infty.mpr hρ_cd_nat, hρ_nonneg, hρ_le_zero, hρ_ge_sub, hρ_sq, fun s ↦ ?_⟩
  rw [hderiv_eq]
  exact ⟨(hθ_ε_01 s).1, (hθ_ε_01 s).2, by nlinarith [(hθ_ε_01 s).1, (hθ_ε_01 s).2]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [CompleteSpace M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private lemma weak_comparison_test_est [ProperSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {Ω : Opens M} {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (W : DomainH10 I Ω) {w g : M → ℝ}
    (hw_cd : ContMDiffOn I 𝓘(ℝ) ∞ w Ω)
    (hw_ae : DomainH10.toLp W =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] w)
    (hg_cd : ContMDiffOn I 𝓘(ℝ) ∞ g Ω) (hg_nonneg : ∀ x ∈ (Ω : Set M), 0 ≤ g x)
    (hW : ∀ v : DomainTestFn I Ω, (∀ x, 0 ≤ v x) →
      DomainH10.resolventForm h W (DomainH10.ofTest v) ≤
        ∫ x, (g x - (h / 2) * laplaceBeltrami I g x) * v x ∂riemannianVolume I M)
    {ρ : ℝ → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ s, 0 ≤ ρ s)
    (hρ_zero : ∀ s ≤ ε, ρ s = 0) (hρ_ge : ∀ s, s - 2 * ε ≤ ρ s)
    (hρ_sq : ∀ s, ρ s ^ 2 ≤ s * ρ s)
    (hρ_deriv : ∀ s, 0 ≤ deriv ρ s ∧ deriv ρ s ≤ 1 ∧ deriv ρ s ^ 2 ≤ deriv ρ s)
    (u : DomainTestFn I Ω) :
    ∫ x in (Ω : Set M), max (w x - g x - 2 * ε) 0 ^ 2 ∂riemannianVolume I M ≤
      2 * (1 + (‖DomainH10.resolventForm (I := I) (Ω := Ω) h‖ / min 1 (h / 2)) ^ 2) *
        ‖W - DomainH10.ofTest u‖ ^ 2 := by
  let α := min 1 (h / 2)
  have hα : 0 < α := lt_min one_pos (half_pos hh)
  obtain ⟨V, χ, hV_open, hsupp_V, hclV_Ω, _, hχ_one, hχ_01⟩ :=
    exists_smooth_cutoff_on_domain (I := I) u.hasCompactSupport.isCompact u.tsupport_subset
  let g_cut := cutoffMulExtend (Ω : Set M) χ g
  have hg_cut_cd : ContMDiff I 𝓘(ℝ) ∞ g_cut :=
    contMDiff_cutoffMulExtend Ω.isOpen hg_cd χ.contMDiff χ.tsupport_subset
  let vfun : M → ℝ := fun x ↦ ρ (u x - g_cut x)
  have hv_supp_u : tsupport vfun ⊆ tsupport (u : M → ℝ) := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
    by_contra hnot
    have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hg_nn : 0 ≤ g_cut x := by
      dsimp only [g_cut]
      by_cases hxΩ : x ∈ (Ω : Set M)
      · rw [cutoffMulExtend_of_mem hxΩ]; exact mul_nonneg (hχ_01 x).1 (hg_nonneg x hxΩ)
      · rw [cutoffMulExtend_of_notMem hxΩ]
    exact hx (hρ_zero _ (by linarith))
  have hv_cd : ContMDiff I 𝓘(ℝ) ∞ vfun := hρ_cd.comp_contMDiff (u.contMDiff.sub hg_cut_cd)
  let v_sm : C^∞⟮I, M; ℝ⟯ := ⟨vfun, hv_cd⟩
  let v : DomainTestFn I Ω :=
    DomainTestFn.ofSmooth v_sm
      (u.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) hv_supp_u)
      (hv_supp_u.trans u.tsupport_subset)
  have hv_eq : (v : M → ℝ) = vfun := DomainTestFn.coe_ofSmooth v_sm _ _
  have hv_nn : ∀ x, 0 ≤ v x := fun x ↦ by rw [hv_eq]; exact hρ_nn _
  have hg_eq_on_V : ∀ x ∈ V, g_cut x = g x := fun x hxV ↦ by
    dsimp only [g_cut]
    rw [cutoffMulExtend_of_mem (hclV_Ω (subset_closure hxV)), hχ_one x hxV, one_mul]
  have hΔg_eq : ∀ x ∈ V, laplaceBeltrami I g_cut x = laplaceBeltrami I g x := fun x hxV ↦
    laplaceBeltrami_congr_nhds (hg_cut_cd.contMDiffAt.of_le (by simp))
      (Filter.eventually_of_mem (hV_open.mem_nhds hxV) hg_eq_on_V)
  have hmass_ineq : DomainH10.massForm (DomainH10.ofTest v) (DomainH10.ofTest v) ≤
      (∫ x, u x * v x ∂riemannianVolume I M) - ∫ x, g x * v x ∂riemannianVolume I M := by
    rw [DomainH10.massForm_ofTest]
    have hint_gv : Integrable (fun x ↦ g x * v x) (riemannianVolume I M) := by
      refine (hg_cut_cd.continuous.mul v.continuous).integrable_of_hasCompactSupport
        v.hasCompactSupport.mul_left |>.congr (.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply]
      by_cases hxs : x ∈ tsupport (v : M → ℝ)
      · rw [hg_eq_on_V x (hsupp_V (hv_supp_u (hv_eq ▸ hxs)))]
      · rw [image_eq_zero_of_notMem_tsupport hxs, mul_zero, mul_zero]
    rw [← integral_sub (integrable_mul_domainTest u v) hint_gv]
    refine integral_mono (integrable_mul_domainTest v v)
      ((integrable_mul_domainTest u v).sub hint_gv) fun x ↦ ?_
    by_cases hxs : x ∈ tsupport (v : M → ℝ)
    · have hg_x : g x = g_cut x := (hg_eq_on_V x (hsupp_V (hv_supp_u (hv_eq ▸ hxs)))).symm
      dsimp only; rw [hv_eq, hg_x]; dsimp only [vfun]
      nlinarith [hρ_sq (u x - g_cut x)]
    · have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport hxs
      simp [hv0]
  have hdir_ineq : DomainH10.dirichletForm (DomainH10.ofTest v) (DomainH10.ofTest v) ≤
      DomainH10.dirichletForm (DomainH10.ofTest u) (DomainH10.ofTest v) +
        ∫ x, laplaceBeltrami I g x * v x ∂riemannianVolume I M := by
    rw [DomainH10.dirichletForm_ofTest, DomainH10.dirichletForm_ofTest]
    have hgreen_g : ∫ x, laplaceBeltrami I g x * v x ∂riemannianVolume I M =
        -∫ x, ⟪mgradient I g_cut x, mgradient I (v : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
      have h1 := integral_mul_laplaceBeltrami (v.contMDiff.of_le (by simp))
        v.hasCompactSupport (hg_cut_cd.of_le (by simp))
      have h2 : ∫ x, v x * laplaceBeltrami I g_cut x ∂riemannianVolume I M =
          ∫ x, laplaceBeltrami I g x * v x ∂riemannianVolume I M := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hxs : x ∈ tsupport (v : M → ℝ)
        · dsimp only; rw [hΔg_eq x (hsupp_V (hv_supp_u (hv_eq ▸ hxs))), mul_comm]
        · dsimp only; rw [image_eq_zero_of_notMem_tsupport hxs, zero_mul, mul_zero]
      rw [← h2, h1, neg_inj]
      exact integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
    have hint_gv_grad : Integrable
        (fun x ↦ ⟪mgradient I g_cut x, mgradient I (v : M → ℝ) x⟫_ℝ)
        (riemannianVolume I M) :=
      (continuous_inner_mgradient (hg_cut_cd.of_le (by simp))
        (v.contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
        (v.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _)
          (closure_minimal (fun x hx ↦ by
            by_contra hnot
            exact hx (by simp [mgradient_eq_zero_of_notMem_tsupport_domain hnot]))
            (isClosed_tsupport _)))
    rw [hgreen_g, ← sub_eq_add_neg, ← integral_sub (integrable_inner_mgradient_domainTest u v)
      hint_gv_grad]
    refine integral_mono (integrable_inner_mgradient_domainTest v v)
      ((integrable_inner_mgradient_domainTest u v).sub hint_gv_grad) fun x ↦ ?_
    have hdiff : mgradient I ((u : M → ℝ) - g_cut) x =
        mgradient I (u : M → ℝ) x - mgradient I g_cut x := by
      have hu1 := (u.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero
      have hg1 := (hg_cut_cd.of_le (by simp)).mdifferentiable one_ne_zero
      have heq : (u : M → ℝ) - g_cut = (u : M → ℝ) + (-1 : ℝ) • g_cut := by
        ext y; simp [sub_eq_add_neg]
      rw [heq, mgradient_add hu1 (hg1.const_smul (-1)), mgradient_smul]
      simp [sub_eq_add_neg]
    have hv_grad : mgradient I (v : M → ℝ) x =
        deriv ρ (u x - g_cut x) • mgradient I ((u : M → ℝ) - g_cut) x := by
      rw [hv_eq]
      exact mgradient_comp_deriv ((hρ_cd.of_le (by simp)).differentiable one_ne_zero _)
        (((u.contMDiff.sub hg_cut_cd).of_le (by simp)).mdifferentiableAt one_ne_zero)
    dsimp only; rw [← inner_sub_left, ← hdiff, hv_grad, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hd := hρ_deriv (u x - g_cut x)
    nlinarith [sq_nonneg ‖mgradient I ((u : M → ℝ) - g_cut) x‖, hd.1, hd.2.2]
  have hα_v : α * ‖DomainH10.ofTest v‖ ^ 2 ≤
      DomainH10.resolventForm h (DomainH10.ofTest u - W) (DomainH10.ofTest v) := by
    have h1 : α * ‖DomainH10.ofTest v‖ ^ 2 ≤
        DomainH10.massForm (DomainH10.ofTest v) (DomainH10.ofTest v) +
          (h / 2) * DomainH10.dirichletForm (DomainH10.ofTest v) (DomainH10.ofTest v) := by
      rw [DomainH10.norm_ofTest_sq, ← DomainH10.massForm_ofTest,
        ← DomainH10.dirichletForm_ofTest]
      nlinarith [min_le_left 1 (h / 2), min_le_right 1 (h / 2),
        DomainH10.massForm_self_nonneg (DomainH10.ofTest v),
        DomainH10.dirichletForm_self_nonneg (DomainH10.ofTest v)]
    have hint_gv : Integrable (fun x ↦ g x * v x) (riemannianVolume I M) := by
      refine (hg_cut_cd.continuous.mul v.continuous).integrable_of_hasCompactSupport
        v.hasCompactSupport.mul_left |>.congr (.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply]
      by_cases hxs : x ∈ tsupport (v : M → ℝ)
      · rw [hg_eq_on_V x (hsupp_V (hv_supp_u (hv_eq ▸ hxs)))]
      · rw [image_eq_zero_of_notMem_tsupport hxs, mul_zero, mul_zero]
    have hint_Δgv : Integrable (fun x ↦ laplaceBeltrami I g x * v x)
        (riemannianVolume I M) := by
      refine ((continuous_laplaceBeltrami (hg_cut_cd.of_le (by simp))).mul
        v.continuous).integrable_of_hasCompactSupport v.hasCompactSupport.mul_left |>.congr
        (.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply]
      by_cases hxs : x ∈ tsupport (v : M → ℝ)
      · rw [hΔg_eq x (hsupp_V (hv_supp_u (hv_eq ▸ hxs)))]
      · rw [image_eq_zero_of_notMem_tsupport hxs, mul_zero, mul_zero]
    have hrhs_split : ∫ x, (g x - (h / 2) * laplaceBeltrami I g x) * v x
          ∂riemannianVolume I M =
        (∫ x, g x * v x ∂riemannianVolume I M) -
          (h / 2) * ∫ x, laplaceBeltrami I g x * v x ∂riemannianVolume I M := by
      have heq : (fun x ↦ (g x - (h / 2) * laplaceBeltrami I g x) * v x) =
          fun x ↦ g x * v x - (h / 2) * (laplaceBeltrami I g x * v x) := by ext x; ring
      rw [heq, integral_sub hint_gv (hint_Δgv.const_mul (h / 2)), integral_const_mul]
    have hW_v := hW v hv_nn
    rw [hrhs_split] at hW_v
    have hres_u : DomainH10.resolventForm h (DomainH10.ofTest u) (DomainH10.ofTest v) =
        (∫ x, u x * v x ∂riemannianVolume I M) +
          (h / 2) * DomainH10.dirichletForm (DomainH10.ofTest u) (DomainH10.ofTest v) := by
      rw [DomainH10.resolventForm_apply, DomainH10.massForm_ofTest]
    rw [map_sub, sub_apply]
    nlinarith [h1, hmass_ineq, hdir_ineq, hh, hW_v, hres_u]
  have hv_norm_bound : ‖DomainH10.ofTest v‖ ≤
      (‖DomainH10.resolventForm (I := I) (Ω := Ω) h‖ / α) * ‖W - DomainH10.ofTest u‖ := by
    by_cases hv0 : ‖DomainH10.ofTest v‖ = 0
    · rw [hv0]; positivity
    · have hv_pos : 0 < ‖DomainH10.ofTest v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
      have h2 : α * ‖DomainH10.ofTest v‖ ^ 2 ≤
          ‖DomainH10.resolventForm (I := I) (Ω := Ω) h‖ * ‖DomainH10.ofTest u - W‖ *
            ‖DomainH10.ofTest v‖ :=
        (hα_v.trans (le_abs_self _)).trans (by
          simpa only [Real.norm_eq_abs] using
            (DomainH10.resolventForm h).le_opNorm₂ (DomainH10.ofTest u - W) (DomainH10.ofTest v))
      rw [norm_sub_rev] at h2
      have h3 : α * ‖DomainH10.ofTest v‖ ≤
          ‖DomainH10.resolventForm (I := I) (Ω := Ω) h‖ * ‖W - DomainH10.ofTest u‖ := by
        nlinarith
      rwa [div_mul_eq_mul_div, le_div_iff₀' hα]
  have hv_sq_int : ∫ x in (Ω : Set M), v x ^ 2 ∂riemannianVolume I M ≤
      ‖DomainH10.ofTest v‖ ^ 2 := by
    calc ∫ x in (Ω : Set M), v x ^ 2 ∂riemannianVolume I M
        ≤ ∫ x, v x * v x ∂riemannianVolume I M := by
          simp_rw [← sq]
          exact setIntegral_le_integral (by simpa [sq] using integrable_mul_domainTest v v)
            (.of_forall fun _ ↦ sq_nonneg _)
      _ ≤ ‖DomainH10.ofTest v‖ ^ 2 := by
          rw [DomainH10.norm_ofTest_sq]
          exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ real_inner_self_nonneg)
  have hdiff_int : ∫ x in (Ω : Set M), (w x - u x) ^ 2 ∂riemannianVolume I M ≤
      ‖W - DomainH10.ofTest u‖ ^ 2 := by
    have hLp_eq : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M),
        (w x - u x) ^ 2 = (DomainH10.toLp (W - DomainH10.ofTest u) x) ^ 2 := by
      filter_upwards [hw_ae, ae_restrict_of_ae (Lp.coeFn_sub (DomainH10.toLp W)
        (DomainH10.toLp (DomainH10.ofTest u))),
        ae_restrict_of_ae (DomainH10.toLp_ofTest_ae_eq u)] with x hwx hsub hux
      rw [map_sub, hsub, Pi.sub_apply, hwx, hux]
    rw [integral_congr_ae hLp_eq]
    calc ∫ x in (Ω : Set M), (DomainH10.toLp (W - DomainH10.ofTest u) x) ^ 2
          ∂riemannianVolume I M
        ≤ ∫ x, (DomainH10.toLp (W - DomainH10.ofTest u) x) ^ 2 ∂riemannianVolume I M :=
          setIntegral_le_integral
            (Lp.memLp (DomainH10.toLp (W - DomainH10.ofTest u))).integrable_sq
            (.of_forall fun _ ↦ sq_nonneg _)
      _ = ‖DomainH10.toLp (W - DomainH10.ofTest u)‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only; rw [RCLike.inner_apply, conj_trivial, sq]
      _ ≤ ‖W - DomainH10.ofTest u‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (DomainH10.norm_toLp_le _) 2
  have hpt_le : ∀ x ∈ (Ω : Set M),
      max (w x - g x - 2 * ε) 0 ^ 2 ≤ 2 * (w x - u x) ^ 2 + 2 * v x ^ 2 := fun x hxΩ ↦ by
    have hm_le : max (w x - g x - 2 * ε) 0 ≤ |w x - u x| + v x := by
      refine max_le ?_ (add_nonneg (abs_nonneg _) (hv_nn x))
      by_cases hxu : x ∈ tsupport (u : M → ℝ)
      · have hg_x : g_cut x = g x := hg_eq_on_V x (hsupp_V hxu)
        have hv_ge : u x - g x - 2 * ε ≤ v x := by
          rw [hv_eq]; dsimp only [vfun]
          rw [hg_x]; exact hρ_ge (u x - g x)
        linarith [le_abs_self (w x - u x)]
      · have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport hxu
        rw [hu0, sub_zero]
        linarith [le_abs_self (w x), hg_nonneg x hxΩ, hv_nn x]
    have hsq1 : max (w x - g x - 2 * ε) 0 ^ 2 ≤ (|w x - u x| + v x) ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) hm_le 2
    have hsq2 : (|w x - u x| + v x) ^ 2 ≤ 2 * |w x - u x| ^ 2 + 2 * v x ^ 2 := by
      nlinarith [sq_nonneg (|w x - u x| - v x)]
    rw [sq_abs] at hsq2; exact hsq1.trans hsq2
  have hint_diff : IntegrableOn (fun x ↦ (w x - u x) ^ 2) (Ω : Set M)
      (riemannianVolume I M) := by
    have hLp_eq : (fun x ↦ (w x - u x) ^ 2) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
        fun x ↦ (DomainH10.toLp (W - DomainH10.ofTest u) x) ^ 2 := by
      filter_upwards [hw_ae, ae_restrict_of_ae (Lp.coeFn_sub (DomainH10.toLp W)
        (DomainH10.toLp (DomainH10.ofTest u))),
        ae_restrict_of_ae (DomainH10.toLp_ofTest_ae_eq u)] with x hwx hsub hux
      rw [map_sub, hsub, Pi.sub_apply, hwx, hux]
    exact ((Lp.memLp (DomainH10.toLp (W - DomainH10.ofTest u))).integrable_sq.restrict).congr
      hLp_eq.symm
  have hint_v : IntegrableOn (fun x ↦ v x ^ 2) (Ω : Set M) (riemannianVolume I M) :=
    (by simpa [sq] using integrable_mul_domainTest v v : Integrable (fun x ↦ v x ^ 2) _
      ).integrableOn
  have hmeas_max : AEStronglyMeasurable (fun x ↦ max (w x - g x - 2 * ε) 0 ^ 2)
      ((riemannianVolume I M).restrict (Ω : Set M)) :=
    ((((hw_cd.continuousOn.sub hg_cd.continuousOn).sub
      (continuousOn_const (c := 2 * ε))).sup
      (continuousOn_const (c := (0 : ℝ)))).pow 2).aestronglyMeasurable Ω.isOpen.measurableSet
  have hint_max : IntegrableOn (fun x ↦ max (w x - g x - 2 * ε) 0 ^ 2) (Ω : Set M)
      (riemannianVolume I M) := by
    refine Integrable.mono' (IntegrableOn.add (hint_diff.const_mul 2) (hint_v.const_mul 2))
      hmeas_max ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le x hxΩ
  calc ∫ x in (Ω : Set M), max (w x - g x - 2 * ε) 0 ^ 2 ∂riemannianVolume I M
      ≤ ∫ x in (Ω : Set M), (2 * (w x - u x) ^ 2 + 2 * v x ^ 2) ∂riemannianVolume I M :=
        setIntegral_mono_on hint_max (IntegrableOn.add (hint_diff.const_mul 2) (hint_v.const_mul 2))
          Ω.isOpen.measurableSet hpt_le
    _ = 2 * (∫ x in (Ω : Set M), (w x - u x) ^ 2 ∂riemannianVolume I M) +
          2 * ∫ x in (Ω : Set M), v x ^ 2 ∂riemannianVolume I M := by
        rw [integral_add (hint_diff.const_mul 2) (hint_v.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * ‖W - DomainH10.ofTest u‖ ^ 2 +
          2 * ((‖DomainH10.resolventForm (I := I) (Ω := Ω) h‖ / α) *
            ‖W - DomainH10.ofTest u‖) ^ 2 := by
        gcongr
        exact hv_sq_int.trans (pow_le_pow_left₀ (norm_nonneg _) hv_norm_bound 2)
    _ = 2 * (1 + (‖DomainH10.resolventForm (I := I) (Ω := Ω) h‖ / α) ^ 2) *
          ‖W - DomainH10.ofTest u‖ ^ 2 := by ring

private lemma weak_comparison_resolvent {Ω : Opens M} (hcl_comp : IsCompact (closure (Ω : Set M)))
    {h : ℝ} (hh : 0 < h) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    ∀ (W : DomainH10 I Ω) {w : M → ℝ}, ContMDiffOn I 𝓘(ℝ) ∞ w Ω →
      DomainH10.toLp W =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] w →
      ∀ {g : M → ℝ}, ContMDiffOn I 𝓘(ℝ) ∞ g Ω → (∀ x ∈ (Ω : Set M), 0 ≤ g x) →
        (∀ v : DomainTestFn I Ω, (∀ x, 0 ≤ v x) →
          DomainH10.resolventForm h W (DomainH10.ofTest v) ≤
            ∫ x, (g x - (h / 2) * laplaceBeltrami I g x) * v x ∂riemannianVolume I M) →
        ∀ x ∈ (Ω : Set M), w x ≤ g x := by
  dsimp only
  let _ : ProperSpace M := properSpace_of_completeSpace I
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro W w hw_cd hw_ae g hg_cd hg_nonneg hW
  have hΩ_fin : riemannianVolume I M (Ω : Set M) < ⊤ :=
    (measure_mono subset_closure).trans_lt hcl_comp.measure_lt_top
  have _ : IsFiniteMeasure ((riemannianVolume I M).restrict (Ω : Set M)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hae_eps : ∀ (ε : ℝ), 0 < ε →
      ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M), w x ≤ g x + 2 * ε := by
    intro ε hε
    obtain ⟨ρ, hρ_cd, hρ_nn, hρ_zero, hρ_ge, hρ_sq, hρ_deriv⟩ := exists_smooth_posTrunc hε
    let α := min 1 (h / 2)
    have hu_est (u : DomainTestFn I Ω) := weak_comparison_test_est hh hε W hw_cd hw_ae hg_cd
      hg_nonneg hW hρ_cd hρ_nn hρ_zero hρ_ge hρ_sq hρ_deriv u
    have hint_zero : ∫ x in (Ω : Set M), max (w x - g x - 2 * ε) 0 ^ 2
        ∂riemannianVolume I M = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
        (integral_nonneg fun _ ↦ sq_nonneg _)
      let C := 2 * (1 + (‖DomainH10.resolventForm (I := I) (Ω := Ω) h‖ / α) ^ 2)
      have hC_pos : 0 < C := by positivity
      obtain ⟨_, ⟨u, rfl⟩, hu_dist⟩ := Metric.mem_closure_iff.mp (DomainH10.denseRange_ofTest W)
        (√(δ / C)) (Real.sqrt_pos.mpr (div_pos hδ hC_pos))
      rw [dist_eq_norm] at hu_dist
      calc ∫ x in (Ω : Set M), max (w x - g x - 2 * ε) 0 ^ 2 ∂riemannianVolume I M
          ≤ C * ‖W - DomainH10.ofTest u‖ ^ 2 := hu_est u
        _ ≤ C * √(δ / C) ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hu_dist.le 2) hC_pos.le
        _ = 0 + δ := by rw [Real.sq_sqrt (div_pos hδ hC_pos).le]; field_simp [hC_pos.ne']; ring
    have hLp_w : Integrable (fun x ↦ w x ^ 2) ((riemannianVolume I M).restrict (Ω : Set M)) :=
      ((Lp.memLp (DomainH10.toLp W)).integrable_sq.restrict).congr
        (hw_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have hint_m : Integrable (fun x ↦ max (w x - g x - 2 * ε) 0 ^ 2)
        ((riemannianVolume I M).restrict (Ω : Set M)) := by
      refine hLp_w.mono' (((((hw_cd.continuousOn.sub hg_cd.continuousOn).sub
        (continuousOn_const (c := 2 * ε))).sup (continuousOn_const (c := (0 : ℝ)))).pow
        2).aestronglyMeasurable Ω.isOpen.measurableSet) ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (w x)]
      refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (abs_nonneg _)) 2
      linarith [le_abs_self (w x), hg_nonneg x hxΩ]
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_m).mp hint_zero]
      with x hx
    have hle0 : w x - g x - 2 * ε ≤ 0 := (le_max_left _ _).trans_eq (sq_eq_zero_iff.mp hx)
    linarith
  have hae_all : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M), w x ≤ g x := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ ↦
      hae_eps (1 / (k + 1 : ℝ)) (by positivity)] with x hx
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds
      (show Tendsto (fun k : ℕ ↦ g x + 2 * (1 / (k + 1 : ℝ))) atTop (𝓝 (g x)) by
        simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
          (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))) hx
  intro x hxΩ
  by_contra hlt; rw [not_le] at hlt
  let U_bad := (Ω : Set M) ∩ (fun y ↦ w y - g y) ⁻¹' Ioi 0
  have hU_bad_open : IsOpen U_bad :=
    (hw_cd.continuousOn.sub hg_cd.continuousOn).isOpen_inter_preimage Ω.isOpen isOpen_Ioi
  have hzero_bad : riemannianVolume I M U_bad = 0 := by
    have : ∀ᵐ y ∂(riemannianVolume I M).restrict U_bad, False := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_all,
        ae_restrict_mem hU_bad_open.measurableSet] with y hy hyU
      exact not_lt_of_ge hy (sub_pos.mp hyU.2)
    rw [MeasureTheory.ae_iff] at this
    rwa [show ({y : M | ¬False} : Set M) = univ from by ext y; simp,
      Measure.restrict_apply_univ] at this
  exact (hU_bad_open.measure_pos _ ⟨x, hxΩ, sub_pos.mpr hlt⟩).ne' hzero_bad

omit [I.Boundaryless] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsRiemannianManifold I M] in
private lemma exists_regular_level_barrier {Ω : Opens M} {ψ : C^∞⟮I, M; ℝ⟯} {c h : ℝ}
    (hψ_comp : HasCompactSupport (ψ : M → ℝ)) (hc_Ioo : c ∈ Ioo (1 / 4 : ℝ) (3 / 4 : ℝ))
    (hc_reg : IsRegularValue I 𝓘(ℝ) (ψ : M → ℝ) c) (hΩ_eq : (Ω : Set M) = {x : M | c < ψ x})
    (hfront : frontier (Ω : Set M) ⊆ {x : M | ψ x = c}) (hh : 0 < h) :
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    ∃ B : C^∞⟮I, M; ℝ⟯, (∀ x ∈ (Ω : Set M), 0 ≤ B x) ∧
      (∀ p ∈ frontier (Ω : Set M), B p = 0) ∧
      ∀ x ∈ (Ω : Set M), 1 ≤ B x - (h / 2) * laplaceBeltrami I (B : M → ℝ) x := by
  dsimp only
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let Γ : Set M := {x : M | ψ x = c}
  have hΓ_closed : IsClosed Γ := isClosed_eq (map_continuous ψ) continuous_const
  have hΓ_supp : Γ ⊆ tsupport (ψ : M → ℝ) := fun x (hx : ψ x = c) ↦
    subset_tsupport _ (by linarith [hc_Ioo.1] : (ψ : M → ℝ) x ≠ 0)
  have hΓ_comp : IsCompact Γ := hψ_comp.isCompact.of_isClosed_subset hΓ_closed hΓ_supp
  have hgrad_pos_Γ : ∀ p ∈ Γ, 0 < ‖mgradient I (ψ : M → ℝ) p‖ := fun p hp ↦ by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hd0 : mvfderiv I (ψ : M → ℝ) p = 0 := (mgradient_eq_zero_iff (I := I)).mp h0
    obtain ⟨v, hv⟩ := isRegularPoint_iff.mp (hc_reg.isRegularPoint hp) (1 : ℝ)
    have hv' : mvfderiv I (ψ : M → ℝ) p v = 1 := hv
    rw [hd0, zero_apply] at hv'
    exact zero_ne_one hv'
  have hgrad_cont : Continuous (fun x : M ↦ ‖mgradient I (ψ : M → ℝ) x‖) :=
    continuous_norm_mgradient (ψ.contMDiff.of_le (by simp))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_Γ⟩ : ∃ δ₀ > 0, ∀ p ∈ Γ, 2 * δ₀ ≤ ‖mgradient I (ψ : M → ℝ) p‖ := by
    rcases Γ.eq_empty_or_nonempty with hΓ_emp | hΓ_ne
    · exact ⟨1, one_pos, fun p hp ↦ (hΓ_emp ▸ hp).elim⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := hΓ_comp.exists_isMinOn hΓ_ne hgrad_cont.continuousOn
      refine ⟨‖mgradient I (ψ : M → ℝ) p₀‖ / 2, half_pos (hgrad_pos_Γ p₀ hp₀), fun p hp ↦ ?_⟩
      have hle : ‖mgradient I (ψ : M → ℝ) p₀‖ ≤ ‖mgradient I (ψ : M → ℝ) p‖ := hmin hp
      linarith
  let K' : Set M := {x : M | |ψ x - c| ≤ 1 / 8}
  have hK'_closed : IsClosed K' :=
    isClosed_le (continuous_abs.comp ((map_continuous ψ).sub continuous_const)) continuous_const
  have hK'_supp : K' ⊆ tsupport (ψ : M → ℝ) := fun x (hx : |ψ x - c| ≤ 1 / 8) ↦
    subset_tsupport _ (by linarith [hc_Ioo.1, (abs_le.mp hx).1] : (ψ : M → ℝ) x ≠ 0)
  have hK'_comp : IsCompact K' := hψ_comp.isCompact.of_isClosed_subset hK'_closed hK'_supp
  let K_bad : Set M := K' ∩ {x : M | ‖mgradient I (ψ : M → ℝ) x‖ ≤ δ₀}
  have hK_bad_comp : IsCompact K_bad :=
    hK'_comp.of_isClosed_subset (hK'_closed.inter (isClosed_le hgrad_cont continuous_const))
      inter_subset_left
  obtain ⟨δ₁, hδ₁_pos, htub⟩ : ∃ δ₁ > 0, ∀ x : M, |ψ x - c| ≤ δ₁ →
      δ₀ ≤ ‖mgradient I (ψ : M → ℝ) x‖ := by
    rcases K_bad.eq_empty_or_nonempty with hemp | hne
    · refine ⟨1 / 8, by norm_num, fun x hx ↦ ?_⟩
      by_contra hlt; rw [not_le] at hlt
      have hmem : x ∈ K_bad := ⟨hx, hlt.le⟩
      rw [hemp] at hmem; exact hmem
    · obtain ⟨x₁, hx₁, hmin⟩ := hK_bad_comp.exists_isMinOn (f := fun y ↦ |ψ y - c|) hne
        (continuous_abs.comp ((map_continuous ψ).sub continuous_const)).continuousOn
      have hx₁_ne : |ψ x₁ - c| ≠ 0 := fun h0 ↦ by
        have hx₁_Γ : x₁ ∈ Γ := sub_eq_zero.mp (abs_eq_zero.mp h0)
        have hx₁_le : ‖mgradient I (ψ : M → ℝ) x₁‖ ≤ δ₀ := hx₁.2
        linarith [hδ₀_Γ x₁ hx₁_Γ, hx₁_le, hδ₀_pos]
      have hpos1 : 0 < |ψ x₁ - c| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx₁_ne)
      refine ⟨min (1 / 8) (|ψ x₁ - c| / 2), lt_min (by norm_num) (half_pos hpos1), fun x hx ↦ ?_⟩
      by_contra hlt; rw [not_le] at hlt
      have hx_bad : x ∈ K_bad := ⟨hx.trans (min_le_left _ _), hlt.le⟩
      have hge : |ψ x₁ - c| ≤ |ψ x - c| := hmin hx_bad
      linarith [hx.trans (min_le_right _ _)]
  obtain ⟨M_Δ, hM_Δ_nn, hM_Δ⟩ : ∃ M_Δ ≥ 0, ∀ x : M, |laplaceBeltrami I (ψ : M → ℝ) x| ≤ M_Δ := by
    obtain ⟨M₀, hM₀⟩ := (hψ_comp.isCompact.image
      (continuous_abs.comp (continuous_laplaceBeltrami (ψ.contMDiff.of_le (by simp))))).bddAbove
    refine ⟨max M₀ 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hxs : x ∈ tsupport (ψ : M → ℝ)
    · exact (hM₀ ⟨x, hxs, rfl⟩).trans (le_max_left _ _)
    · have h0 : laplaceBeltrami I (ψ : M → ℝ) x = 0 :=
        (laplaceBeltrami_congr_nhds (ψ.contMDiff.contMDiffAt.of_le (by simp))
          (notMem_tsupport_iff_eventuallyEq.mp hxs)).trans (by simp)
      rw [h0, abs_zero]; exact le_max_right _ _
  let Λ : ℝ := max (max (1 / δ₁) ((M_Δ + 1) / δ₀ ^ 2)) (8 * h * M_Δ / δ₁ ^ 2)
  have hΛ_pos : 0 < Λ :=
    lt_of_lt_of_le (one_div_pos.mpr hδ₁_pos) ((le_max_left _ _).trans (le_max_left _ _))
  let A : ℝ := max 4 (4 / (h * Λ))
  have hA_ge4 : 4 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  let g_exp : ℝ → ℝ := fun s ↦ A * (1 - Real.exp (-Λ * (s - c)))
  have hg_cd : ContDiff ℝ ∞ g_exp :=
    contDiff_const.mul (contDiff_const.sub
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have hg_deriv1 : deriv g_exp = fun s ↦ A * Λ * Real.exp (-Λ * (s - c)) := by
    ext s
    have hd := ((((hasDerivAt_id' s).sub_const c).const_mul (-Λ)).exp.const_sub 1).const_mul A
    rw [hd.deriv]; ring
  have hg_deriv2 : deriv (deriv g_exp) = fun s ↦ -(A * Λ ^ 2 * Real.exp (-Λ * (s - c))) := by
    ext s; rw [hg_deriv1]
    have hd := (((hasDerivAt_id' s).sub_const c).const_mul (-Λ)).exp.const_mul (A * Λ)
    rw [hd.deriv]; ring
  let B : C^∞⟮I, M; ℝ⟯ := ⟨g_exp ∘ ψ, hg_cd.comp_contMDiff ψ.contMDiff⟩
  refine ⟨B, fun x hxΩ ↦ ?_, fun p hp ↦ ?_, fun x hxΩ ↦ ?_⟩
  · have hcx : c < ψ x := by rwa [hΩ_eq] at hxΩ
    change 0 ≤ A * (1 - Real.exp (-Λ * (ψ x - c)))
    exact mul_nonneg hA_pos.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
  · have hpc : ψ p = c := hfront hp
    change A * (1 - Real.exp (-Λ * (ψ p - c))) = 0
    simp [hpc]
  · have hcx : c < ψ x := by rwa [hΩ_eq] at hxΩ
    have hs_pos : 0 < ψ x - c := sub_pos.mpr hcx
    have hΔB : laplaceBeltrami I (B : M → ℝ) x =
        deriv g_exp (ψ x) * laplaceBeltrami I (ψ : M → ℝ) x +
          deriv (deriv g_exp) (ψ x) * ‖mgradient I (ψ : M → ℝ) x‖ ^ 2 :=
      laplaceBeltrami_comp I isOpen_univ (hg_cd.contDiffOn.of_le (by simp))
        (ψ.contMDiff.of_le (by simp)) (fun _ ↦ mem_univ _) x
    rw [hΔB, hg_deriv2, hg_deriv1]
    let E_x := Real.exp (-Λ * (ψ x - c))
    change 1 ≤ A * (1 - E_x) -
      (h / 2) * (A * Λ * E_x * laplaceBeltrami I (ψ : M → ℝ) x +
        -(A * Λ ^ 2 * E_x) * ‖mgradient I (ψ : M → ℝ) x‖ ^ 2)
    have hEx_pos : 0 < E_x := Real.exp_pos _
    have hEx_le1 : E_x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rcases le_or_gt (ψ x - c) δ₁ with hnear | hfar
    · have hgrad_ge : δ₀ ^ 2 ≤ ‖mgradient I (ψ : M → ℝ) x‖ ^ 2 :=
        pow_le_pow_left₀ hδ₀_pos.le (htub x (by rw [abs_of_pos hs_pos]; exact hnear)) 2
      have hΛ_ge : (M_Δ + 1) / δ₀ ^ 2 ≤ Λ := (le_max_right _ _).trans (le_max_left _ _)
      have hΛδ : M_Δ + 1 ≤ Λ * δ₀ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ₀_pos)).mp hΛ_ge
      have h1 : A * Λ * E_x * (1 + M_Δ) ≤ A * Λ ^ 2 * E_x * ‖mgradient I (ψ : M → ℝ) x‖ ^ 2 := by
        calc A * Λ * E_x * (1 + M_Δ)
            ≤ A * Λ * E_x * (Λ * δ₀ ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = A * Λ ^ 2 * E_x * δ₀ ^ 2 := by ring
          _ ≤ A * Λ ^ 2 * E_x * ‖mgradient I (ψ : M → ℝ) x‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hgrad_ge (by positivity)
      have h2 : A * Λ * E_x * laplaceBeltrami I (ψ : M → ℝ) x ≤ A * Λ * E_x * M_Δ :=
        mul_le_mul_of_nonneg_left (abs_le.mp (hM_Δ x)).2 (by positivity)
      have hmain_near : A * (1 - E_x) + (h / 2) * (A * Λ * E_x) ≤
          A * (1 - E_x) - (h / 2) * (A * Λ * E_x * laplaceBeltrami I (ψ : M → ℝ) x +
            -(A * Λ ^ 2 * E_x) * ‖mgradient I (ψ : M → ℝ) x‖ ^ 2) := by nlinarith
      rcases le_or_gt E_x (1 / 2) with hEx_half | hEx_half
      · have hpos_term : 0 ≤ (h / 2) * (A * Λ * E_x) := by positivity
        nlinarith
      · have hnn1 : 0 ≤ A * (1 - E_x) := mul_nonneg hA_pos.le (sub_nonneg.mpr hEx_le1)
        have hAhΛ : 4 ≤ A * (h * Λ) :=
          (div_le_iff₀ (mul_pos hh hΛ_pos)).mp (le_max_right 4 (4 / (h * Λ)))
        nlinarith
    · let t := Λ * (ψ x - c)
      have hΛ_ge1 : 1 / δ₁ ≤ Λ := (le_max_left _ _).trans (le_max_left _ _)
      have ht_ge1 : 1 ≤ t := by
        calc (1 : ℝ) = (1 / δ₁) * δ₁ := by field_simp [hδ₁_pos.ne']
          _ ≤ Λ * (ψ x - c) := mul_le_mul hΛ_ge1 hfar.le hδ₁_pos.le hΛ_pos.le
      have hexp_t_ge2 : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have hprod_exp : Real.exp t * E_x = 1 := by
        dsimp only [t, E_x]; rw [← Real.exp_add]; simp
      have hEx_half : E_x ≤ 1 / 2 := by nlinarith
      have hexp_quad : t ^ 2 / 4 ≤ Real.exp t := by
        have hhalf := Real.add_one_le_exp (t / 2)
        have hsq : (t / 2 + 1) ^ 2 ≤ Real.exp (t / 2) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hhalf 2
        have hexp2 : Real.exp (t / 2) ^ 2 = Real.exp t := by
          rw [sq, ← Real.exp_add]; ring_nf
        rw [hexp2] at hsq; nlinarith
      have hΛEx_le : Λ * E_x ≤ 4 / (Λ * δ₁ ^ 2) := by
        have ht2_Ex : t ^ 2 * E_x ≤ 4 := by nlinarith
        have hlhs : (Λ * δ₁ ^ 2) * (Λ * E_x) ≤ t ^ 2 * E_x := by
          have h1 : Λ ^ 2 * δ₁ ^ 2 ≤ t ^ 2 := by
            dsimp only [t]; rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₁_pos.le hfar.le 2) (sq_nonneg Λ)
          nlinarith
        exact (le_div_iff₀' (mul_pos hΛ_pos (sq_pos_of_pos hδ₁_pos))).mpr (hlhs.trans ht2_Ex)
      have hΛ_ge2 : 8 * h * M_Δ / δ₁ ^ 2 ≤ Λ := le_max_right _ _
      have hΛδ2 : 8 * h * M_Δ ≤ Λ * δ₁ ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hδ₁_pos)).mp hΛ_ge2
      have hdrift_le : (h / 2) * (Λ * E_x * laplaceBeltrami I (ψ : M → ℝ) x) ≤ 1 / 4 := by
        calc (h / 2) * (Λ * E_x * laplaceBeltrami I (ψ : M → ℝ) x)
            ≤ (h / 2) * (Λ * E_x * M_Δ) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (abs_le.mp (hM_Δ x)).2 (by positivity)) (by positivity)
          _ = (h * M_Δ / 2) * (Λ * E_x) := by ring
          _ ≤ (h * M_Δ / 2) * (4 / (Λ * δ₁ ^ 2)) :=
              mul_le_mul_of_nonneg_left hΛEx_le (by positivity)
          _ = (2 * h * M_Δ) / (Λ * δ₁ ^ 2) := by ring
          _ ≤ 1 / 4 := (div_le_iff₀ (mul_pos hΛ_pos (sq_pos_of_pos hδ₁_pos))).mpr (by linarith)
      have hgrad_nn : 0 ≤ (h / 2) * (A * Λ ^ 2 * E_x * ‖mgradient I (ψ : M → ℝ) x‖ ^ 2) := by
        positivity
      nlinarith [mul_le_mul_of_nonneg_left hdrift_le hA_pos.le]

end WeakComparisonAndBarrier

/-! ### 3. Iterated Dirichlet Resolvent Chain -/

section ResolventChain

private def resolventStepAux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (Ω : Opens M) (hcl_comp : IsCompact (closure (Ω : Set M))) {h : ℝ} (hh : 0 < h)
    (fk : M → ℝ) : DomainH10 I Ω × (M → ℝ) := by
  classical
  exact if hfk : ContMDiffOn I 𝓘(ℝ) ∞ fk Ω ∧ ∀ x ∈ (Ω : Set M), 0 ≤ fk x ∧ fk x ≤ 1 then
    let fk_Ω : M → ℝ := (Ω : Set M).indicator fk
    have hΩ_fin : riemannianVolume I M (Ω : Set M) ≠ ⊤ :=
      ((measure_mono subset_closure).trans_lt hcl_comp.measure_lt_top).ne
    have hfk_meas : AEStronglyMeasurable fk_Ω (riemannianVolume I M) :=
      (aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).mpr
        (hfk.1.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)
    have hfk_memLp : MemLp fk_Ω 2 (riemannianVolume I M) := by
      refine (memLp_indicator_const 2 Ω.isOpen.measurableSet.nullMeasurableSet (1 : ℝ)
        (Or.inr hΩ_fin)).mono' hfk_meas (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ (Ω : Set M)
      · simp only [fk_Ω, indicator_of_mem hx, Real.norm_of_nonneg (hfk.2 x hx).1]
        exact (hfk.2 x hx).2
      · simp [fk_Ω, indicator_of_notMem hx]
    let ℓ : StrongDual ℝ (DomainH10 I Ω) :=
      (innerSL ℝ (hfk_memLp.toLp fk_Ω)).comp DomainH10.toLp
    let W_next : DomainH10 I Ω := (DomainH10.isCoercive_resolventForm hh).solutionOfFunctional ℓ
    have hW_eq : ∀ v : DomainTestFn I Ω,
        DomainH10.resolventForm h W_next (DomainH10.ofTest v) =
          ∫ x, fk x * v x ∂riemannianVolume I M := by
      intro v
      rw [(DomainH10.isCoercive_resolventForm hh).apply_solutionOfFunctional_eq]
      change ⟪hfk_memLp.toLp fk_Ω, DomainH10.toLp (DomainH10.ofTest v)⟫_ℝ = _
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hfk_memLp.coeFn_toLp, DomainH10.toLp_ofTest_ae_eq v] with x h1 h2
      rw [RCLike.inner_apply, conj_trivial, h1, h2]
      by_cases hxΩ : x ∈ (Ω : Set M)
      · simp [fk_Ω, indicator_of_mem hxΩ, mul_comm]
      · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (v.tsupport_subset hm), zero_mul,
          mul_zero]
    (W_next, (exists_smooth_resolvent_step hh hfk.1 W_next hW_eq).choose)
  else (0, fun _ ↦ 0)

private lemma resolventStepAux_spec
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Opens M} (hcl_comp : IsCompact (closure (Ω : Set M))) {h : ℝ} (hh : 0 < h)
    {fk : M → ℝ} (hfk_cd : ContMDiffOn I 𝓘(ℝ) ∞ fk Ω)
    (hfk_01 : ∀ x ∈ (Ω : Set M), 0 ≤ fk x ∧ fk x ≤ 1) :
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let p := resolventStepAux Ω hcl_comp hh fk
    (∀ v : DomainTestFn I Ω,
      DomainH10.resolventForm h p.1 (DomainH10.ofTest v) =
        ∫ x, fk x * v x ∂riemannianVolume I M) ∧
    (∀ x, x ∉ (Ω : Set M) → p.2 x = 0) ∧
    ContMDiffOn I 𝓘(ℝ) ∞ p.2 Ω ∧
    DomainH10.toLp p.1 =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] p.2 ∧
    (∀ x ∈ (Ω : Set M), p.2 x - (h / 2) * laplaceBeltrami I p.2 x = fk x) ∧
    ∀ x ∈ (Ω : Set M), 0 ≤ p.2 x ∧ p.2 x ≤ 1 := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  dsimp only [resolventStepAux]
  have hcond : ContMDiffOn I 𝓘(ℝ) ∞ fk Ω ∧ ∀ x ∈ (Ω : Set M), 0 ≤ fk x ∧ fk x ≤ 1 :=
    ⟨hfk_cd, hfk_01⟩
  rw [dite_eq_left hcond]
  let fk_Ω : M → ℝ := (Ω : Set M).indicator fk
  have hΩ_fin : riemannianVolume I M (Ω : Set M) ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hcl_comp.measure_lt_top).ne
  have hfk_meas : AEStronglyMeasurable fk_Ω (riemannianVolume I M) :=
    (aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).mpr
      (hcond.1.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)
  have hfk_memLp : MemLp fk_Ω 2 (riemannianVolume I M) := by
    refine (memLp_indicator_const 2 Ω.isOpen.measurableSet.nullMeasurableSet (1 : ℝ)
      (Or.inr hΩ_fin)).mono' hfk_meas (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ (Ω : Set M)
    · simp only [fk_Ω, indicator_of_mem hx, Real.norm_of_nonneg (hcond.2 x hx).1]
      exact (hcond.2 x hx).2
    · simp [fk_Ω, indicator_of_notMem hx]
  let ℓ : StrongDual ℝ (DomainH10 I Ω) := (innerSL ℝ (hfk_memLp.toLp fk_Ω)).comp DomainH10.toLp
  let W_next : DomainH10 I Ω := (DomainH10.isCoercive_resolventForm hh).solutionOfFunctional ℓ
  have hW_eq : ∀ v : DomainTestFn I Ω,
      DomainH10.resolventForm h W_next (DomainH10.ofTest v) =
        ∫ x, fk x * v x ∂riemannianVolume I M := by
    intro v
    rw [(DomainH10.isCoercive_resolventForm hh).apply_solutionOfFunctional_eq]
    change ⟪hfk_memLp.toLp fk_Ω, DomainH10.toLp (DomainH10.ofTest v)⟫_ℝ = _
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hfk_memLp.coeFn_toLp, DomainH10.toLp_ofTest_ae_eq v] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]
    by_cases hxΩ : x ∈ (Ω : Set M)
    · simp [fk_Ω, indicator_of_mem hxΩ, mul_comm]
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (v.tsupport_subset hm), zero_mul, mul_zero]
  have hspec := (exists_smooth_resolvent_step hh hcond.1 W_next hW_eq).choose_spec
  let w_next := (exists_smooth_resolvent_step hh hcond.1 W_next hW_eq).choose
  have hneg_ae : DomainH10.toLp (-W_next) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      -w_next := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_neg (DomainH10.toLp W_next)), hspec.2.2.1]
      with x h1 h2
    rw [map_neg, h1, Pi.neg_apply, h2, Pi.neg_apply]
  have hw_nn : ∀ x ∈ (Ω : Set M), 0 ≤ w_next x := by
    have hcmp := weak_comparison_resolvent hcl_comp hh (-W_next) hspec.2.1.neg hneg_ae
      (g := fun _ ↦ 0) contMDiffOn_const (fun _ _ ↦ le_rfl) fun v hv ↦ by
        rw [map_neg, neg_apply, hW_eq v]
        simp only [laplaceBeltrami_const, mul_zero, sub_zero, zero_mul, integral_zero,
          neg_nonpos]
        refine integral_nonneg fun x ↦ ?_
        dsimp only [Pi.zero_apply]
        by_cases hxΩ : x ∈ (Ω : Set M)
        · exact mul_nonneg (hfk_01 x hxΩ).1 (hv x)
        · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (v.tsupport_subset hm), mul_zero]
    exact fun x hx ↦ neg_nonpos.mp (hcmp x hx)
  have hw_le1 : ∀ x ∈ (Ω : Set M), w_next x ≤ 1 :=
    weak_comparison_resolvent hcl_comp hh W_next hspec.2.1 hspec.2.2.1 (g := fun _ ↦ 1)
      contMDiffOn_const (fun _ _ ↦ zero_le_one) fun v hv ↦ by
        rw [hW_eq v]
        simp only [laplaceBeltrami_const, mul_zero, sub_zero, one_mul]
        have hint_fk : Integrable (fun x ↦ fk x * v x) (riemannianVolume I M) := by
          refine (hfk_memLp.integrable_mul (DomainH10.memLp_domainTest v)).congr
            (.of_forall fun x ↦ ?_)
          simp only [Pi.mul_apply]
          by_cases hxΩ : x ∈ (Ω : Set M)
          · simp [fk_Ω, indicator_of_mem hxΩ]
          · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (v.tsupport_subset hm), mul_zero,
              mul_zero]
        have hint_v : Integrable (fun x ↦ v x) (riemannianVolume I M) :=
          v.continuous.integrable_of_hasCompactSupport v.hasCompactSupport
        refine integral_mono hint_fk hint_v fun x ↦ ?_
        by_cases hxΩ : x ∈ (Ω : Set M)
        · exact mul_le_of_le_one_left (hv x) (hfk_01 x hxΩ).2
        · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (v.tsupport_subset hm), mul_zero]
  exact ⟨hW_eq, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, fun x hx ↦ ⟨hw_nn x hx, hw_le1 x hx⟩⟩

/-- **Iterated Dirichlet resolvent chain**: on a complete, smooth boundaryless Lindelöf Riemannian
manifold `(M, g)`, for every `y : M`, radius `R > 0`, and step size `h > 0`, there exist an open
domain `Ω ⊆ M` containing `closedBall y R` with compact closure inside `ball y (2 * R)` and a
sequence `w : ℕ → M → ℝ` with `w 0 ≡ 1`, `w j = 0` outside `Ω` for `j ≥ 1`, `w j` smooth on `Ω`
solving `w j - (h / 2) Δ_M (w j) = w (j - 1)` on `Ω`, `0 ≤ w (j + 1) ≤ w j ≤ 1` on `Ω`, and
`Tendsto (w j) (𝓝[Ω] p) (𝓝 0)` for every `j ≥ 1` and `p ∈ frontier Ω`. -/
theorem exists_grigoryanResolventChain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (y : M) {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    ∃ (Ω : Opens M) (w : ℕ → M → ℝ),
      (closedBall y R ⊆ (Ω : Set M) ∧ closure (Ω : Set M) ⊆ ball y (2 * R) ∧
        IsCompact (closure (Ω : Set M))) ∧
      ((∀ x : M, w 0 x = 1) ∧ ∀ j : ℕ, 1 ≤ j → ∀ x : M, x ∉ (Ω : Set M) → w j x = 0) ∧
      (∀ j : ℕ, 1 ≤ j → ContMDiffOn I 𝓘(ℝ) ∞ (w j) Ω ∧
        ∀ x ∈ (Ω : Set M), w j x - (h / 2) * laplaceBeltrami I (w j) x = w (j - 1) x) ∧
      (∀ j : ℕ, ∀ x ∈ (Ω : Set M), 0 ≤ w j x ∧ w j x ≤ 1 ∧ w (j + 1) x ≤ w j x) ∧
      ∀ j : ℕ, 1 ≤ j → ∀ p ∈ frontier (Ω : Set M), Tendsto (w j) (𝓝[(Ω : Set M)] p) (𝓝 0) := by
  dsimp only
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨Ω, ψ, c, hψ_comp, hc_Ioo, hc_reg, hΩ_eq, hball_sub, hcl_ball, hcl_comp, hfront⟩ :=
    exists_grigoryanResolventDomain (I := I) y hR
  let chain : ℕ → DomainH10 I Ω × (M → ℝ) := fun j ↦
    Nat.rec (0, fun _ ↦ (1 : ℝ)) (fun _ prev ↦ resolventStepAux Ω hcl_comp hh prev.2) j
  let W : ℕ → DomainH10 I Ω := fun j ↦ (chain j).1
  let w : ℕ → M → ℝ := fun j ↦ (chain j).2
  have hbase_cd_01 : ∀ j : ℕ, ContMDiffOn I 𝓘(ℝ) ∞ (w j) Ω ∧
      ∀ x ∈ (Ω : Set M), 0 ≤ w j x ∧ w j x ≤ 1 := by
    intro j; induction j with
    | zero => exact ⟨contMDiffOn_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩
    | succ k ih =>
      have hsp := resolventStepAux_spec hcl_comp hh ih.1 ih.2
      exact ⟨hsp.2.2.1, hsp.2.2.2.2.2⟩
  have hstep : ∀ k : ℕ,
      (∀ v : DomainTestFn I Ω,
        DomainH10.resolventForm h (W (k + 1)) (DomainH10.ofTest v) =
          ∫ x, w k x * v x ∂riemannianVolume I M) ∧
      (∀ x, x ∉ (Ω : Set M) → w (k + 1) x = 0) ∧
      ContMDiffOn I 𝓘(ℝ) ∞ (w (k + 1)) Ω ∧
      DomainH10.toLp (W (k + 1)) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] w (k + 1) ∧
      (∀ x ∈ (Ω : Set M),
        w (k + 1) x - (h / 2) * laplaceBeltrami I (w (k + 1)) x = w k x) ∧
      ∀ x ∈ (Ω : Set M), 0 ≤ w (k + 1) x ∧ w (k + 1) x ≤ 1 :=
    fun k ↦ resolventStepAux_spec hcl_comp hh (hbase_cd_01 k).1 (hbase_cd_01 k).2
  have hΩ_fin : riemannianVolume I M (Ω : Set M) ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hcl_comp.measure_lt_top).ne
  have hint_wj_mul : ∀ (j : ℕ) (v : DomainTestFn I Ω),
      Integrable (fun x ↦ w j x * v x) (riemannianVolume I M) := fun j v ↦ by
    have hmLp : MemLp ((Ω : Set M).indicator (w j)) 2 (riemannianVolume I M) := by
      refine (memLp_indicator_const 2 Ω.isOpen.measurableSet.nullMeasurableSet (1 : ℝ)
        (Or.inr hΩ_fin)).mono' ((aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).mpr
          ((hbase_cd_01 j).1.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet))
        (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ (Ω : Set M)
      · simp [indicator_of_mem hx, Real.norm_of_nonneg ((hbase_cd_01 j).2 x hx).1,
          ((hbase_cd_01 j).2 x hx).2]
      · simp [indicator_of_notMem hx]
    refine (hmLp.integrable_mul (DomainH10.memLp_domainTest v)).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply]
    by_cases hx : x ∈ (Ω : Set M)
    · simp [indicator_of_mem hx]
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (v.tsupport_subset hm), mul_zero, mul_zero]
  have hmono : ∀ j : ℕ, ∀ x ∈ (Ω : Set M), w (j + 1) x ≤ w j x := by
    intro j; induction j with
    | zero => exact fun x hx ↦ ((hbase_cd_01 1).2 x hx).2
    | succ m ih =>
      have hdiff_ae : DomainH10.toLp (W (m + 2) - W (m + 1)) =ᵐ[
          (riemannianVolume I M).restrict (Ω : Set M)] fun x ↦ w (m + 2) x - w (m + 1) x := by
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (DomainH10.toLp (W (m + 2)))
            (DomainH10.toLp (W (m + 1)))),
          (hstep (m + 1)).2.2.2.1, (hstep m).2.2.2.1] with x hsub h2 h1
        rw [map_sub, hsub, Pi.sub_apply, h2, h1]
      have hcmp := weak_comparison_resolvent hcl_comp hh (W (m + 2) - W (m + 1))
        ((hbase_cd_01 (m + 2)).1.sub (hbase_cd_01 (m + 1)).1) hdiff_ae
        (g := fun _ ↦ 0) contMDiffOn_const (fun _ _ ↦ le_rfl) fun v hv ↦ by
          rw [map_sub, sub_apply, (hstep (m + 1)).1 v, (hstep m).1 v]
          simp only [laplaceBeltrami_const, mul_zero, sub_zero, zero_mul, integral_zero]
          rw [← integral_sub (hint_wj_mul (m + 1) v) (hint_wj_mul m v)]
          refine integral_nonpos fun x ↦ ?_
          dsimp only [Pi.zero_apply, Pi.sub_apply]
          by_cases hx : x ∈ (Ω : Set M)
          · nlinarith [ih x hx, hv x]
          · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (v.tsupport_subset hm),
              mul_zero, mul_zero, sub_self]
      exact fun x hx ↦ sub_nonpos.mp (hcmp x hx)
  have hmono_one : ∀ j : ℕ, 1 ≤ j → ∀ x ∈ (Ω : Set M), w j x ≤ w 1 x := by
    intro j hj x hx
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (hmono k x hx).trans ih
  obtain ⟨B, hB_nn, hB_front, hB_super⟩ :=
    exists_regular_level_barrier hψ_comp hc_Ioo hc_reg hΩ_eq hfront hh
  have hw1_le_B : ∀ x ∈ (Ω : Set M), w 1 x ≤ B x := by
    refine weak_comparison_resolvent hcl_comp hh (W 1) (hbase_cd_01 1).1 (hstep 0).2.2.2.1
      B.contMDiff.contMDiffOn hB_nn fun v hv ↦ ?_
    have hW1 : DomainH10.resolventForm h (W 1) (DomainH10.ofTest v) =
        ∫ x, w 0 x * v x ∂riemannianVolume I M := (hstep 0).1 v
    rw [hW1]
    have hint_B : Integrable (fun x ↦ (B x - (h / 2) * laplaceBeltrami I (B : M → ℝ) x) * v x)
        (riemannianVolume I M) :=
      (((map_continuous B).sub (continuous_const.mul
        (continuous_laplaceBeltrami (B.contMDiff.of_le (by simp))))).mul
        v.continuous).integrable_of_hasCompactSupport v.hasCompactSupport.mul_left
    refine integral_mono (hint_wj_mul 0 v) hint_B fun x ↦ ?_
    by_cases hx : x ∈ (Ω : Set M)
    · change 1 * v x ≤ (B x - (h / 2) * laplaceBeltrami I (B : M → ℝ) x) * v x
      exact mul_le_mul_of_nonneg_right (hB_super x hx) (hv x)
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (v.tsupport_subset hm), mul_zero, mul_zero]
  refine ⟨Ω, w, ⟨hball_sub, hcl_ball, hcl_comp⟩, ⟨fun _ ↦ rfl, fun j hj x hx ↦ ?_⟩,
    fun j hj ↦ ?_, fun j x hx ↦ ⟨((hbase_cd_01 j).2 x hx).1, ((hbase_cd_01 j).2 x hx).2,
      hmono j x hx⟩, fun j hj p hp ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact (hstep k).2.1 x hx
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact ⟨(hstep k).2.2.1, by simpa using (hstep k).2.2.2.2.1⟩
  · have hB_tend : Tendsto (B : M → ℝ) (𝓝[(Ω : Set M)] p) (𝓝 0) := by
      rw [← hB_front p hp]
      exact (map_continuous B).continuousAt.continuousWithinAt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tend ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ((hbase_cd_01 j).2 x hx).1
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hmono_one j hj x hx).trans (hw1_le_B x hx)

end ResolventChain

end PaperLib.ProbabilityTheory

end
end
