/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import PaperLib.Geometry.Riemannian.BarrierLaplacian
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.LinearAlgebra.Matrix.Trace.Square
import TauCeti.Topology.Connected.Basic

/-!
# Domain Poisson Hierarchy, Maximum Principles, and Riccati ODE Comparison

1. **Poisson Hierarchy & Domain Maximum / Comparison Principles**:
   `isOpen_connectedComponentIn_of_isOpen`, `IsPoissonHierarchyOn`, `IsMeanExitFunctionOn`,
   `ne_univ_of_isMeanExitFunctionOn`, `ne_univ_of_isPoissonHierarchyOn`, local invariance and
   linearity (`mgradient_eq_of_eventuallyEq`, `laplaceBeltrami_sub_at`), strong minimum/maximum
   principles on preconnected open sets
   (`eq_zero_of_isPreconnected_of_nonneg_of_laplaceBeltrami_le`,
   `eq_const_of_isPreconnected_of_le_of_laplaceBeltrami_nonneg`), weak maximum principles on
   compact subsets and closures, inductive subsolution comparison (`le_of_isPoissonHierarchyOn`),
   nonnegativity, strict interior positivity, and uniqueness (`eqOn_of_isPoissonHierarchyOn`,
   `eqOn_of_isMeanExitFunctionOn`).
2. **Scalar & Operator Riccati ODE Comparison and Area-Volume ODE**:
   Scalar and self-adjoint operator Riccati inequalities `S' = S^2 + R` with `tr(R) ≥ d` and
   `tr(S(0)) = 0` yielding `tr(S(s)) ≥ d tan s` on `[0, δ)` (`tan_le_of_riccati_le`,
   `trace_riccati_ge_tan`), sharp rigidity (`eq_tan_of_riccati_eq`,
   `eq_tan_smul_id_of_trace_riccati_eq`), and the tubular area-volume ODE solutions and
   inequalities (`tubeArea_le_mul_cos_pow`, `tubeArea_eq_mul_cos_pow`,
   `tubeVolume_eq_mul_integral_cos_pow`, `tubeVolume_le_mul_integral_cos_pow`).
3. **Non-vacuity & Sharpness Witnesses**:
   `exists_not_isMeanExitFunctionOn`, `exists_not_isPoissonHierarchyOn`,
   `not_nonpos_of_laplaceBeltrami_nonneg_univ_sphere`, and `trace_riccati_ge_tan_sharp_witness`.

## References

* Ari Aiolfi, Leonardo Bonorino, Jaime Ripoll, Marc Soret, Marina Ville, *A Moser/Bernstein type
  theorem in a Lie group with a left invariant metric under a gradient decay condition*,
  arXiv:2108.02844 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Manifold Metric Module Set Topology
open TauCeti TauCeti.PDE
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Poisson hierarchy and domain maximum / comparison principles -/

section PoissonHierarchy

section ConnectedComponentOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- Every connected component of an open subset of a boundaryless manifold is open. -/
theorem isOpen_connectedComponentIn_of_isOpen {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {U : Set M} (hU : IsOpen U) (x : M) :
    IsOpen (connectedComponentIn U x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  set φ := extChartAt I y
  have hy_src : y ∈ φ.source := mem_extChartAt_source y
  have hopen_tgt : IsOpen φ.target := by
    rw [extChartAt_target, I.range_eq_univ, Set.inter_univ]
    exact (chartAt H y).open_target.preimage I.continuous_symm
  have hcont_symm : ContinuousOn φ.symm φ.target := continuousOn_extChartAt_symm y
  have hpre : φ.symm ⁻¹' U ∩ φ.target ∈ 𝓝 (φ y) := Filter.inter_mem
    ((hcont_symm.continuousAt (hopen_tgt.mem_nhds (mem_extChartAt_target y))).preimage_mem_nhds
      (by rw [φ.left_inv hy_src]; exact hU.mem_nhds (connectedComponentIn_subset U x hy)))
    (hopen_tgt.mem_nhds (mem_extChartAt_target y))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hB_sub : φ.symm '' ball (φ y) r ⊆ connectedComponentIn U y :=
    ((convex_ball (φ y) r).isPreconnected.image φ.symm
      (hcont_symm.mono fun _ hz ↦ (hball hz).2)).subset_connectedComponentIn
      ⟨φ y, mem_ball_self hr, φ.left_inv hy_src⟩ fun _ ⟨_, hz, h⟩ ↦ h ▸ (hball hz).1
  rw [connectedComponentIn_eq hy]
  refine Filter.mem_of_superset
    (Filter.inter_mem (extChartAt_source_mem_nhds (I := I) y)
      (((continuousOn_extChartAt y).continuousAt
        (extChartAt_source_mem_nhds y)).preimage_mem_nhds (ball_mem_nhds _ hr)))
    fun z ⟨hz_src, hz_b⟩ ↦ hB_sub ⟨φ z, hz_b, φ.left_inv hz_src⟩

end ConnectedComponentOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A **Poisson hierarchy** on `Ω : Set M` is a sequence `u : ℕ → M → ℝ` satisfying `u 0 = 1`
on `Ω` and, for every `k ≥ 1`, `u k` continuous on `closure Ω`, `C^2` on `interior Ω`,
`Δ(u k) + k * u (k - 1) = 0` on `interior Ω`, and `u k = 0` on `frontier Ω`. -/
def IsPoissonHierarchyOn (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (Ω : Set M) (u : ℕ → M → ℝ) : Prop :=
  (∀ x ∈ Ω, u 0 x = 1) ∧
    ∀ k ≥ 1, ContinuousOn (u k) (closure Ω) ∧ ContMDiffOn I 𝓘(ℝ) 2 (u k) (interior Ω) ∧
      (∀ x ∈ interior Ω, laplaceBeltrami I (u k) x + (k : ℝ) * u (k - 1) x = 0) ∧
      (∀ x ∈ frontier Ω, u k x = 0)

/-- The **mean exit function** (torsion function) on `Ω : Set M` is a function `u : M → ℝ`
continuous on `closure Ω`, `C^2` on `interior Ω`, solving `Δ u + 1 = 0` on `interior Ω`, and
vanishing on `frontier Ω`. -/
def IsMeanExitFunctionOn (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (Ω : Set M) (u : M → ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧ ContMDiffOn I 𝓘(ℝ) 2 u (interior Ω) ∧
    (∀ x ∈ interior Ω, laplaceBeltrami I u x + 1 = 0) ∧
    (∀ x ∈ frontier Ω, u x = 0)

section API

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Definitional characterization of `IsPoissonHierarchyOn`. -/
theorem isPoissonHierarchyOn_def {Ω : Set M} {u : ℕ → M → ℝ} :
    IsPoissonHierarchyOn I M Ω u ↔
      (∀ x ∈ Ω, u 0 x = 1) ∧
        ∀ k ≥ 1, ContinuousOn (u k) (closure Ω) ∧ ContMDiffOn I 𝓘(ℝ) 2 (u k) (interior Ω) ∧
          (∀ x ∈ interior Ω, laplaceBeltrami I (u k) x + (k : ℝ) * u (k - 1) x = 0) ∧
          (∀ x ∈ frontier Ω, u k x = 0) :=
  Iff.rfl

@[simp] theorem isPoissonHierarchyOn_iff {Ω : Set M} {u : ℕ → M → ℝ} :
    IsPoissonHierarchyOn I M Ω u ↔
      (∀ x ∈ Ω, u 0 x = 1) ∧
        ∀ k ≥ 1, ContinuousOn (u k) (closure Ω) ∧ ContMDiffOn I 𝓘(ℝ) 2 (u k) (interior Ω) ∧
          (∀ x ∈ interior Ω, laplaceBeltrami I (u k) x + (k : ℝ) * u (k - 1) x = 0) ∧
          (∀ x ∈ frontier Ω, u k x = 0) :=
  Iff.rfl

/-- Definitional characterization of `IsMeanExitFunctionOn`. -/
theorem isMeanExitFunctionOn_def {Ω : Set M} {u : M → ℝ} :
    IsMeanExitFunctionOn I M Ω u ↔
      ContinuousOn u (closure Ω) ∧ ContMDiffOn I 𝓘(ℝ) 2 u (interior Ω) ∧
        (∀ x ∈ interior Ω, laplaceBeltrami I u x + 1 = 0) ∧
        (∀ x ∈ frontier Ω, u x = 0) :=
  Iff.rfl

@[simp] theorem isMeanExitFunctionOn_iff {Ω : Set M} {u : M → ℝ} :
    IsMeanExitFunctionOn I M Ω u ↔
      ContinuousOn u (closure Ω) ∧ ContMDiffOn I 𝓘(ℝ) 2 u (interior Ω) ∧
        (∀ x ∈ interior Ω, laplaceBeltrami I u x + 1 = 0) ∧
        (∀ x ∈ frontier Ω, u x = 0) :=
  Iff.rfl

/-- The `k = 1` member of a Poisson hierarchy on `Ω` is a mean exit function on `Ω`. -/
theorem IsPoissonHierarchyOn.isMeanExitFunctionOn {Ω : Set M} {u : ℕ → M → ℝ}
    (hu : IsPoissonHierarchyOn I M Ω u) : IsMeanExitFunctionOn I M Ω (u 1) := by
  obtain ⟨h0, hk⟩ := hu
  obtain ⟨hcont, hcmd, hlap, hbdy⟩ := hk 1 le_rfl
  exact ⟨hcont, hcmd, fun x hx ↦ by simpa [h0 x (interior_subset hx)] using hlap x hx, hbdy⟩

/-- A domain on a nonempty compact boundaryless Riemannian manifold admitting a mean exit
function cannot be all of `M`. -/
theorem ne_univ_of_isMeanExitFunctionOn [I.Boundaryless] [CompactSpace M] [Nonempty M]
    {Ω : Set M} {w : M → ℝ} (hw : IsMeanExitFunctionOn I M Ω w) : Ω ≠ Set.univ := by
  rintro rfl
  obtain ⟨hcont, hcmd, hlap, _⟩ := hw
  rw [closure_univ] at hcont
  rw [interior_univ] at hcmd hlap
  obtain ⟨x₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont
  have hΔ : 0 ≤ laplaceBeltrami I w x₀ :=
    laplaceBeltrami_nonneg_of_isLocalMin (hcmd.contMDiffAt Filter.univ_mem)
      BoundarylessManifold.isInteriorPoint (hmin.isLocalMin Filter.univ_mem)
  linarith [hlap x₀ (mem_univ x₀)]

/-- A domain on a nonempty compact boundaryless Riemannian manifold admitting a Poisson
hierarchy cannot be all of `M`. -/
theorem ne_univ_of_isPoissonHierarchyOn [I.Boundaryless] [CompactSpace M] [Nonempty M]
    {Ω : Set M} {u : ℕ → M → ℝ} (hu : IsPoissonHierarchyOn I M Ω u) : Ω ≠ Set.univ :=
  ne_univ_of_isMeanExitFunctionOn hu.isMeanExitFunctionOn

end API

/-- Two functions that agree on a neighborhood of `x` have the same Riemannian gradient at `x`. -/
theorem mgradient_eq_of_eventuallyEq {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f g : M → ℝ} {x : M} (hfg : f =ᶠ[𝓝 x] g) :
    mgradient I f x = mgradient I g x :=
  ext_inner_right ℝ fun v ↦ by rw [inner_mgradient, inner_mgradient, hfg.mvfderiv_eq]

section MaximumPrinciples

variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] in
/-- Pointwise linearity of the Laplace–Beltrami operator under subtraction of `C²` functions at
`x`. -/
theorem laplaceBeltrami_sub_at (_hdim : 1 ≤ Module.finrank ℝ E)
    {f g : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    laplaceBeltrami I (fun y ↦ f y - g y) x =
      laplaceBeltrami I f x - laplaceBeltrami I g x := by
  have heq : (fun y ↦ f y - g y) = f + (-1 : ℝ) • g := by ext z; simp [sub_eq_add_neg]
  rw [heq, laplaceBeltrami_add_of_contMDiffAt I hf (hg.const_smul (-1 : ℝ)),
    laplaceBeltrami_smul_of_contMDiffAt I (-1) hg]
  ring

/-- **Strong minimum principle on preconnected open subsets.**
If `U` is open and preconnected, `f` is `C^2` and nonnegative on `U` with `Δ f ≤ 0` on `U`, and
`f` vanishes at some point of `U`, then `f = 0` throughout `U`. -/
theorem eq_zero_of_isPreconnected_of_nonneg_of_laplaceBeltrami_le
    (_hdim : 1 ≤ Module.finrank ℝ E) {U : Set M} (hU : IsOpen U) (hconn : IsPreconnected U)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 2 f U)
    (hnn : ∀ x ∈ U, 0 ≤ f x) (hlap : ∀ x ∈ U, laplaceBeltrami I f x ≤ 0)
    (hzero : ∃ x₀ ∈ U, f x₀ = 0) :
    ∀ x ∈ U, f x = 0 := by
  obtain ⟨x₀, hx₀, hf₀⟩ := hzero
  refine fun x hx ↦ (IsPreconnected.eqOn_const_of_eventually_eq hconn hx₀
    (fun y hy ↦ (hf.contMDiffAt (hU.mem_nhds hy)).continuousAt) (fun y hy hfy ↦ ?_) hx).trans hf₀
  have hfy0 : f y = 0 := hfy.trans hf₀
  set e := (Module.finBasis ℝ E).euclideanEquivL
  set φ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun w ↦ e (extChartAt I y w)
  set φ_inv : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M := chartInvMap (I := I) y
  set T : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := e.symm ⁻¹' (extChartAt I y).target
  set z₀ := φ y
  have hy_src : y ∈ (extChartAt I y).source := mem_extChartAt_source y
  have hT_open : IsOpen T := by
    have hopen_tgt : IsOpen (extChartAt I y).target := by
      rw [extChartAt_target, I.range_eq_univ, Set.inter_univ]
      exact (chartAt H y).open_target.preimage I.continuous_symm
    exact hopen_tgt.preimage e.symm.continuous
  have hz₀_mem : z₀ ∈ T := by
    simp only [T, z₀, φ, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target y
  have hinv_z₀ : φ_inv z₀ = y := chartInvMap_euclideanEquivL_extChartAt hy_src
  have hU_pre : φ_inv ⁻¹' U ∩ T ∈ 𝓝 z₀ := Filter.inter_mem
    (((continuousOn_chartInvMap (I := I) y (mapsTo_preimage _ _)).continuousAt
      (hT_open.mem_nhds hz₀_mem)).preimage_mem_nhds
      (by rw [show chartInvMap (I := I) y z₀ = y from hinv_z₀]; exact hU.mem_nhds hy))
    (hT_open.mem_nhds hz₀_mem)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_pre
  set K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := closedBall z₀ (r / 2)
  have hK_sub_ball : K ⊆ ball z₀ r := closedBall_subset_ball (half_lt_self hr)
  have hK_sub_t : MapsTo e.symm K (extChartAt I y).target := fun _ hz ↦ (hball (hK_sub_ball hz)).2
  obtain ⟨lam, Λ, β, hlam, hA, htr, hb⟩ :=
    exists_nondivergence_bounds_on_compact (I := I) y (isCompact_closedBall z₀ (r / 2)) hK_sub_t
  set v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun z ↦ -(f (φ_inv z))
  have hK_nhds : K ∈ 𝓝 z₀ := closedBall_mem_nhds z₀ (half_pos hr)
  have hf_at : ContMDiffAt I 𝓘(ℝ) 2 f (φ_inv z₀) :=
    by rw [hinv_z₀]; exact hf.contMDiffAt (hU.mem_nhds hy)
  have hφ_inv_at : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I 2 φ_inv z₀ :=
    ((contMDiffOn_chartInvMap (I := I) y (mapsTo_preimage _ _)).contMDiffAt
      (hT_open.mem_nhds hz₀_mem)).of_le (by simp)
  have hv_cd : ContDiffAt ℝ 2 v z₀ :=
    (contMDiffAt_iff_contDiffAt.mp (hf_at.comp z₀ hφ_inv_at)).neg
  have hv_eq_ev : ∀ᶠ z in 𝓝 z₀, v z = v z₀ := by
    refine eventually_eq_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isLocalMax
      (a := fun z ↦ Riemannian.Tensor.chartInvGramMatrix (I := I) y (φ_inv z))
      (b := chartDrift I y) (c := fun _ ↦ (0 : ℝ))
      (lam := lam) (Λ := Λ) (β := β) (γ := 1)
      hv_cd hlam
      (Filter.eventually_of_mem hK_nhds fun z hz ξ ↦ hA z hz ξ)
      (Filter.eventually_of_mem hK_nhds fun z hz ↦ htr z hz)
      (Filter.eventually_of_mem hK_nhds fun z hz ↦ hb z hz)
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
      (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
      (Filter.eventually_of_mem hK_nhds fun z hz ↦ ?_) (by simp [v, hinv_z₀, hfy0])
      (Filter.eventually_of_mem hK_nhds fun z hz ↦ by
        have hnn_z : 0 ≤ f (φ_inv z) := hnn _ (hball (hK_sub_ball hz)).1
        simp only [v, hinv_z₀, hfy0, neg_zero]; linarith)
    have hz_U : φ_inv z ∈ U := (hball (hK_sub_ball hz)).1
    have hz_src : φ_inv z ∈ (chartAt H y).source := by
      rw [← extChartAt_source I y, show φ_inv z = chartInvMap (I := I) y z from rfl,
        chartInvMap_apply]
      exact (extChartAt I y).map_target (hK_sub_t hz)
    have hineq := hlap (φ_inv z) hz_U
    rw [laplaceBeltrami_eq_nondivergence (I := I) y hz_src (hf.contMDiffAt (hU.mem_nhds hz_U)),
      euclideanEquivL_extChartAt_chartInvMap (hK_sub_t hz)] at hineq
    rw [show v = -(f ∘ φ_inv) from rfl, sum_mul_fderiv_fderiv_add_fderiv_neg]
    dsimp only [Pi.neg_apply, Function.comp_apply]; linarith
  have hφ_cont : ContinuousAt φ y :=
    e.continuous.continuousAt.comp
      ((continuousOn_extChartAt y).continuousAt (extChartAt_source_mem_nhds y))
  filter_upwards [extChartAt_source_mem_nhds (I := I) y,
    hφ_cont.tendsto.eventually hv_eq_ev] with w hw_src hw_eq
  simp only [v, hinv_z₀, show φ_inv (φ w) = w from chartInvMap_euclideanEquivL_extChartAt hw_src,
    neg_inj] at hw_eq
  exact hw_eq.trans hfy

/-- **Strong maximum principle on preconnected open subsets.**
If `U` is open and preconnected, `f` is `C^2` on `U` with `f ≤ c` and `0 ≤ Δ f` on `U`, and
`f x₀ = c` for some `x₀ ∈ U`, then `f = c` throughout `U`. -/
theorem eq_const_of_isPreconnected_of_le_of_laplaceBeltrami_nonneg
    (hdim : 1 ≤ Module.finrank ℝ E) {U : Set M} (hU : IsOpen U) (hconn : IsPreconnected U)
    {f : M → ℝ} {c : ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 2 f U)
    (hle : ∀ x ∈ U, f x ≤ c) (hlap : ∀ x ∈ U, 0 ≤ laplaceBeltrami I f x)
    (hatt : ∃ x₀ ∈ U, f x₀ = c) :
    ∀ x ∈ U, f x = c := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hatt
  refine fun x hx ↦ (eq_of_sub_eq_zero (eq_zero_of_isPreconnected_of_nonneg_of_laplaceBeltrami_le
    hdim hU hconn (contMDiffOn_const.sub hf) (fun y hy ↦ sub_nonneg.mpr (hle y hy))
    (fun y hy ↦ ?_) ⟨x₀, hx₀, sub_eq_zero.mpr hfx₀.symm⟩ x hx)).symm
  rw [laplaceBeltrami_sub_at hdim contMDiffAt_const (hf.contMDiffAt (hU.mem_nhds hy)),
    laplaceBeltrami_const]
  linarith [hlap y hy]

/-- **Weak maximum principle on closures of relatively compact sets.** -/
theorem nonpos_of_laplaceBeltrami_nonneg_of_frontier_nonpos_closure
    (hdim : 1 ≤ Module.finrank ℝ E) {Ω : Set M} (hΩ : IsCompact (closure Ω))
    (hcomp : ∀ x ∈ interior Ω, ¬ connectedComponent x ⊆ interior Ω)
    {f : M → ℝ} (hcont : ContinuousOn f (closure Ω))
    (hcmd : ContMDiffOn I 𝓘(ℝ) 2 f (interior Ω))
    (hlap : ∀ x ∈ interior Ω, 0 ≤ laplaceBeltrami I f x)
    (hbdy : ∀ x ∈ frontier Ω, f x ≤ 0) :
    ∀ x ∈ closure Ω, f x ≤ 0 := by
  by_contra hnot; push Not at hnot
  obtain ⟨x_pos, hx_pos_clos, hfx_pos⟩ := hnot
  obtain ⟨x_max, hx_max_clos, hmax⟩ := hΩ.exists_isMaxOn ⟨x_pos, hx_pos_clos⟩ hcont
  have hx_max_int : x_max ∈ interior Ω := by
    by_contra hnot_int
    exact absurd (hbdy x_max ⟨hx_max_clos, hnot_int⟩)
      (not_le_of_gt (hfx_pos.trans_le (hmax hx_pos_clos)))
  set C : Set M := connectedComponentIn (interior Ω) x_max
  have hC_open : IsOpen C := isOpen_connectedComponentIn_of_isOpen (I := I) isOpen_interior x_max
  have hC_sub_int : C ⊆ interior Ω := connectedComponentIn_subset (interior Ω) x_max
  have hx_max_C : x_max ∈ C := mem_connectedComponentIn hx_max_int
  have hC_const : ∀ y ∈ C, f y = f x_max :=
    eq_const_of_isPreconnected_of_le_of_laplaceBeltrami_nonneg hdim hC_open
      isPreconnected_connectedComponentIn (hcmd.mono hC_sub_int)
      (fun y hy ↦ hmax (subset_closure (interior_subset (hC_sub_int hy))))
      (fun y hy ↦ hlap y (hC_sub_int hy)) ⟨x_max, hx_max_C, rfl⟩
  have hfr_ne : (frontier C).Nonempty := by
    by_contra hfr_empty; rw [Set.not_nonempty_iff_eq_empty] at hfr_empty
    exact hcomp x_max hx_max_int ((IsClopen.connectedComponent_subset
      ⟨isClosed_of_closure_subset fun z hz ↦ by
        by_contra hzC
        have hz_fr : z ∈ frontier C := ⟨hz, by rwa [hC_open.interior_eq]⟩
        rw [hfr_empty] at hz_fr; exact hz_fr, hC_open⟩ hx_max_C).trans hC_sub_int)
  obtain ⟨z, hz_clos, hz_not_int⟩ := hfr_ne
  rw [hC_open.interior_eq] at hz_not_int
  have hz_not_intΩ : z ∉ interior Ω := fun hz_intΩ ↦ by
    have hz_C' : z ∈ connectedComponentIn (interior Ω) z := mem_connectedComponentIn hz_intΩ
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hz_clos _
      (isOpen_connectedComponentIn_of_isOpen (I := I) isOpen_interior z) hz_C'
    have hzw : connectedComponentIn (interior Ω) z = C :=
      (connectedComponentIn_eq hw1).trans (connectedComponentIn_eq hw2).symm
    exact hz_not_int (hzw ▸ hz_C')
  have hfz_eq : f z = f x_max := by
    have hnb : (𝓝[C] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_clos
    exact tendsto_nhds_unique
      ((hcont.mono (closure_mono (hC_sub_int.trans interior_subset)) z hz_clos).mono_left
        (nhdsWithin_mono z subset_closure))
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hC_const y hy).symm))
  linarith [hbdy z ⟨closure_mono (hC_sub_int.trans interior_subset) hz_clos, hz_not_intΩ⟩,
    hfx_pos.trans_le (hmax hx_pos_clos)]

/-- **Weak maximum principle on compact subsets.** -/
theorem nonpos_of_laplaceBeltrami_nonneg_of_frontier_nonpos [T2Space M]
    (hdim : 1 ≤ Module.finrank ℝ E) {K : Set M} (hK : IsCompact K)
    (hcomp : ∀ x ∈ interior K, ¬ connectedComponent x ⊆ interior K)
    {f : M → ℝ} (hcont : ContinuousOn f K) (hcmd : ContMDiffOn I 𝓘(ℝ) 2 f (interior K))
    (hlap : ∀ x ∈ interior K, 0 ≤ laplaceBeltrami I f x) (hbdy : ∀ x ∈ frontier K, f x ≤ 0) :
    ∀ x ∈ K, f x ≤ 0 := fun x hx ↦
  nonpos_of_laplaceBeltrami_nonneg_of_frontier_nonpos_closure hdim
    (hK.isClosed.closure_eq.symm ▸ hK) hcomp (hK.isClosed.closure_eq.symm ▸ hcont)
    hcmd hlap hbdy x (subset_closure hx)

/-- **Weak maximum principle on a compact proper subset of a preconnected manifold.** -/
theorem nonpos_of_laplaceBeltrami_nonneg_of_frontier_nonpos_of_ne_univ [T2Space M]
    [PreconnectedSpace M] (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set M} (hK : IsCompact K) (hKne : K ≠ Set.univ)
    {f : M → ℝ} (hcont : ContinuousOn f K) (hcmd : ContMDiffOn I 𝓘(ℝ) 2 f (interior K))
    (hlap : ∀ x ∈ interior K, 0 ≤ laplaceBeltrami I f x) (hbdy : ∀ x ∈ frontier K, f x ≤ 0) :
    ∀ x ∈ K, f x ≤ 0 :=
  nonpos_of_laplaceBeltrami_nonneg_of_frontier_nonpos hdim hK (fun x _ hsub ↦
    hKne (Set.eq_univ_of_univ_subset
      (((isPreconnected_univ.subset_connectedComponent (mem_univ x)).trans hsub).trans
        interior_subset)))
    hcont hcmd hlap hbdy

/-- **Weak maximum principle on compact subsets of a noncompact preconnected manifold.** -/
theorem nonpos_of_laplaceBeltrami_nonneg_of_frontier_nonpos_of_noncompact [T2Space M]
    [PreconnectedSpace M] [NoncompactSpace M] (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set M} (hK : IsCompact K) {f : M → ℝ} (hcont : ContinuousOn f K)
    (hcmd : ContMDiffOn I 𝓘(ℝ) 2 f (interior K))
    (hlap : ∀ x ∈ interior K, 0 ≤ laplaceBeltrami I f x) (hbdy : ∀ x ∈ frontier K, f x ≤ 0) :
    ∀ x ∈ K, f x ≤ 0 :=
  nonpos_of_laplaceBeltrami_nonneg_of_frontier_nonpos_of_ne_univ hdim hK
    (fun h ↦ NoncompactSpace.noncompact_univ (h ▸ hK)) hcont hcmd hlap hbdy

/-- **Inductive subsolution comparison for a Poisson hierarchy.** -/
theorem le_of_isPoissonHierarchyOn
    (hdim : 1 ≤ Module.finrank ℝ E) {Ω : Set M} (hΩ : IsCompact (closure Ω))
    (hcomp : ∀ x ∈ interior Ω, ¬ connectedComponent x ⊆ interior Ω)
    {w v : ℕ → M → ℝ} (hw : IsPoissonHierarchyOn I M Ω w)
    (hv0 : ∀ x ∈ Ω, v 0 x ≤ w 0 x)
    (hv_cont : ∀ k ≥ 1, ContinuousOn (v k) (closure Ω))
    (hv_cmd : ∀ k ≥ 1, ContMDiffOn I 𝓘(ℝ) 2 (v k) (interior Ω))
    (hv_lap : ∀ k ≥ 1, ∀ x ∈ interior Ω,
      0 ≤ laplaceBeltrami I (v k) x + (k : ℝ) * v (k - 1) x)
    (hv_bdy : ∀ k ≥ 1, ∀ x ∈ frontier Ω, v k x ≤ 0) :
    ∀ k ≥ 1, ∀ x ∈ closure Ω, v k x ≤ w k x := by
  intro k hk
  induction k with
  | zero => exact absurd hk (by omega)
  | succ m ihm =>
    have hstep : ∀ x ∈ interior Ω, v m x ≤ w m x := fun x hx ↦ match m with
      | 0 => hv0 x (interior_subset hx)
      | m' + 1 => ihm (Nat.succ_pos _) x (subset_closure (interior_subset hx))
    obtain ⟨hw_cont, hw_cmd, hw_lap, hw_bdy⟩ := hw.2 (m + 1) hk
    refine fun x hx ↦ sub_nonpos.mp
      (nonpos_of_laplaceBeltrami_nonneg_of_frontier_nonpos_closure hdim hΩ hcomp
        ((hv_cont (m + 1) hk).sub hw_cont) ((hv_cmd (m + 1) hk).sub hw_cmd)
        (fun y hy ↦ ?_) (fun y hy ↦ by simp [hw_bdy y hy, hv_bdy (m + 1) hk y hy]) x hx)
    change 0 ≤ laplaceBeltrami I (fun z ↦ v (m + 1) z - w (m + 1) z) y
    rw [laplaceBeltrami_sub_at hdim
      ((hv_cmd (m + 1) hk).contMDiffAt (isOpen_interior.mem_nhds hy))
      (hw_cmd.contMDiffAt (isOpen_interior.mem_nhds hy))]
    have hv_l := hv_lap (m + 1) hk y hy; have hw_l := hw_lap y hy
    rw [Nat.add_sub_cancel] at hv_l hw_l
    have hkm : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _
    nlinarith [hstep y hy]

/-- **Nonnegativity of a Poisson hierarchy** (`0 ≤ w k` on `closure Ω` for `k ≥ 1`). -/
theorem IsPoissonHierarchyOn.nonneg
    (hdim : 1 ≤ Module.finrank ℝ E) {Ω : Set M} (hΩ : IsCompact (closure Ω))
    (hcomp : ∀ x ∈ interior Ω, ¬ connectedComponent x ⊆ interior Ω)
    {w : ℕ → M → ℝ} (hw : IsPoissonHierarchyOn I M Ω w) :
    ∀ k ≥ 1, ∀ x ∈ closure Ω, 0 ≤ w k x :=
  le_of_isPoissonHierarchyOn hdim hΩ hcomp hw
    (fun x hx ↦ by rw [hw.1 x hx]; exact zero_le_one)
    (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ contMDiffOn_const)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ le_rfl)

/-- **Strict interior positivity of a Poisson hierarchy.** -/
theorem IsPoissonHierarchyOn.pos_of_mem_interior
    (hdim : 1 ≤ Module.finrank ℝ E) {Ω : Set M} (hΩ : IsCompact (closure Ω))
    (hcomp : ∀ x ∈ interior Ω, ¬ connectedComponent x ⊆ interior Ω)
    {w : ℕ → M → ℝ} (hw : IsPoissonHierarchyOn I M Ω w) :
    ∀ k ≥ 1, ∀ x ∈ interior Ω, 0 < w k x := by
  intro k hk
  induction k with
  | zero => exact absurd hk (by omega)
  | succ m ihm =>
    intro x hx
    have hnn : ∀ y ∈ interior Ω, 0 ≤ w (m + 1) y :=
      fun y hy ↦ hw.nonneg hdim hΩ hcomp (m + 1) hk y (subset_closure (interior_subset hy))
    have hprev_pos : ∀ y ∈ interior Ω, 0 < w m y := fun y hy ↦ match m with
      | 0 => by rw [hw.1 y (interior_subset hy)]; exact zero_lt_one
      | m' + 1 => ihm (Nat.succ_pos _) y hy
    have hlap_le : ∀ y ∈ interior Ω, laplaceBeltrami I (w (m + 1)) y ≤ 0 := fun y hy ↦ by
      have hl := (hw.2 (m + 1) hk).2.2.1 y hy; rw [Nat.add_sub_cancel] at hl
      nlinarith [(hprev_pos y hy).le, show (0 : ℝ) ≤ (m + 1 : ℕ) from Nat.cast_nonneg _]
    by_contra hnot
    have hC_zero := eq_zero_of_isPreconnected_of_nonneg_of_laplaceBeltrami_le hdim
      (isOpen_connectedComponentIn_of_isOpen (I := I) isOpen_interior x)
      isPreconnected_connectedComponentIn
      ((hw.2 (m + 1) hk).2.1.mono (connectedComponentIn_subset _ _))
      (fun y hy ↦ hnn y (connectedComponentIn_subset _ _ hy))
      (fun y hy ↦ hlap_le y (connectedComponentIn_subset _ _ hy))
      ⟨x, mem_connectedComponentIn hx, le_antisymm (not_lt.mp hnot) (hnn x hx)⟩
    have hev : w (m + 1) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
      ((isOpen_connectedComponentIn_of_isOpen (I := I) isOpen_interior x).mem_nhds
        (mem_connectedComponentIn hx)) hC_zero
    have hΔ0 : laplaceBeltrami I (w (m + 1)) x = 0 := by
      rw [laplaceBeltrami_congr_of_eventuallyEq I
        ((hw.2 (m + 1) hk).2.1.contMDiffAt (isOpen_interior.mem_nhds hx)) hev,
        laplaceBeltrami_const]
    have hl := (hw.2 (m + 1) hk).2.2.1 x hx; rw [hΔ0, zero_add, Nat.add_sub_cancel] at hl
    nlinarith [mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) (hprev_pos x hx)]

/-- **Uniqueness of the Poisson hierarchy** on `Ω`. -/
theorem IsPoissonHierarchyOn.eqOn_of_isPoissonHierarchyOn
    (hdim : 1 ≤ Module.finrank ℝ E) {Ω : Set M} (hΩ : IsCompact (closure Ω))
    (hcomp : ∀ x ∈ interior Ω, ¬ connectedComponent x ⊆ interior Ω)
    {w₁ w₂ : ℕ → M → ℝ} (hw₁ : IsPoissonHierarchyOn I M Ω w₁)
    (hw₂ : IsPoissonHierarchyOn I M Ω w₂) :
    ∀ k ≥ 1, Set.EqOn (w₁ k) (w₂ k) (closure Ω) := by
  have hle (a b : ℕ → M → ℝ) (ha : IsPoissonHierarchyOn I M Ω a)
      (hb : IsPoissonHierarchyOn I M Ω b) : ∀ k ≥ 1, ∀ x ∈ closure Ω, a k x ≤ b k x :=
    le_of_isPoissonHierarchyOn hdim hΩ hcomp hb
      (fun y hy ↦ by rw [ha.1 y hy, hb.1 y hy])
      (fun j hj ↦ (ha.2 j hj).1) (fun j hj ↦ (ha.2 j hj).2.1)
      (fun j hj y hy ↦ ((ha.2 j hj).2.2.1 y hy).ge)
      (fun j hj y hy ↦ ((ha.2 j hj).2.2.2 y hy).le)
  exact fun k hk x hx ↦ le_antisymm (hle w₁ w₂ hw₁ hw₂ k hk x hx) (hle w₂ w₁ hw₂ hw₁ k hk x hx)

/-- **Uniqueness of the mean exit function** on `Ω`. -/
theorem IsMeanExitFunctionOn.eqOn_of_isMeanExitFunctionOn
    (hdim : 1 ≤ Module.finrank ℝ E) {Ω : Set M} (hΩ : IsCompact (closure Ω))
    (hcomp : ∀ x ∈ interior Ω, ¬ connectedComponent x ⊆ interior Ω)
    {u₁ u₂ : M → ℝ} (hu₁ : IsMeanExitFunctionOn I M Ω u₁)
    (hu₂ : IsMeanExitFunctionOn I M Ω u₂) :
    Set.EqOn u₁ u₂ (closure Ω) := by
  have hle (a b : M → ℝ) (ha : IsMeanExitFunctionOn I M Ω a)
      (hb : IsMeanExitFunctionOn I M Ω b) : ∀ x ∈ closure Ω, a x ≤ b x := fun x hx ↦
    sub_nonpos.mp (nonpos_of_laplaceBeltrami_nonneg_of_frontier_nonpos_closure
      hdim hΩ hcomp (ha.1.sub hb.1) (ha.2.1.sub hb.2.1) (fun y hy ↦ by
        change 0 ≤ laplaceBeltrami I (fun z ↦ a z - b z) y
        rw [laplaceBeltrami_sub_at hdim (ha.2.1.contMDiffAt (isOpen_interior.mem_nhds hy))
          (hb.2.1.contMDiffAt (isOpen_interior.mem_nhds hy))]
        linarith [ha.2.2.1 y hy, hb.2.2.1 y hy])
      (fun y hy ↦ by simp [ha.2.2.2 y hy, hb.2.2.2 y hy]) x hx)
  exact fun x hx ↦ le_antisymm (hle u₁ u₂ hu₁ hu₂ x hx) (hle u₂ u₁ hu₂ hu₁ x hx)

end MaximumPrinciples

end PoissonHierarchy

/-! ### 2. Scalar and operator Riccati ODE comparison and area-volume ODE -/

section RiccatiComparison

private theorem riccati_arctan_monotoneOn {δ d : ℝ} (hd : 0 < d) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Ico 0 δ))
    (hderiv : ∀ s ∈ Ioo 0 δ, ∃ h', HasDerivAt h h' s ∧ h s ^ 2 / d + d ≤ h') :
    MonotoneOn (fun s ↦ Real.arctan (h s / d) - s) (Ico 0 δ) := by
  let f : ℝ → ℝ := fun s ↦ Real.arctan (h s / d) - s
  have hf_deriv : ∀ s ∈ Ioo 0 δ, ∃ f', HasDerivAt f f' s ∧ 0 ≤ f' := fun s hs ↦ by
    obtain ⟨h', hh', hineq⟩ := hderiv s hs
    have ha : HasDerivAt (Real.arctan ∘ fun t ↦ h t / d)
        ((1 / (1 + (h s / d) ^ 2)) * (h' / d)) s :=
      (Real.hasDerivAt_arctan (h s / d)).comp s (hh'.div_const d)
    refine ⟨_, ha.sub (hasDerivAt_id s), ?_⟩
    have hden : 0 < 1 + (h s / d) ^ 2 := by positivity
    have hnum : 1 + (h s / d) ^ 2 ≤ h' / d := by
      have hdiv := div_le_div_of_nonneg_right hineq hd.le
      field_simp [hd.ne'] at hdiv ⊢; linarith
    rw [sub_nonneg, one_div, inv_mul_eq_div, one_le_div hden]; exact hnum
  exact monotoneOn_of_deriv_nonneg (convex_Ico 0 δ)
    ((Real.continuous_arctan.comp_continuousOn (hcont.div_const d)).sub continuousOn_id)
    (by rw [interior_Ico]; exact fun s hs ↦
      (hf_deriv s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Ico]
      exact fun s hs ↦ by
        rw [(hf_deriv s hs).choose_spec.1.deriv]; exact (hf_deriv s hs).choose_spec.2)

/-- **Scalar Riccati differential inequality comparison.** -/
theorem tan_le_of_riccati_le {δ d : ℝ} (hδ₀ : 0 < δ) (hδπ : δ ≤ Real.pi / 2) (hd : 0 < d)
    {h : ℝ → ℝ} (hcont : ContinuousOn h (Ico 0 δ)) (h0 : h 0 = 0)
    (hderiv : ∀ s ∈ Ioo 0 δ, ∃ h', HasDerivAt h h' s ∧ h s ^ 2 / d + d ≤ h') :
    ∀ s ∈ Ico 0 δ, d * Real.tan s ≤ h s := by
  have hf_mono := riccati_arctan_monotoneOn hd hcont hderiv
  intro s hs
  have hs_le : s ≤ Real.arctan (h s / d) := by
    have hle := hf_mono ⟨le_rfl, hδ₀⟩ hs hs.1
    simp only [h0, zero_div, Real.arctan_zero, sub_zero] at hle; linarith
  have htan := Real.strictMonoOn_tan.monotoneOn
    ⟨by linarith [Real.pi_pos, hs.1], hs.2.trans_le hδπ⟩
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hs_le
  rw [Real.tan_arctan] at htan
  linarith [(le_div_iff₀ hd).mp htan]

/-- **Scalar Riccati equality rigidity.** -/
theorem eq_tan_of_riccati_eq {δ d s₀ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ ≤ Real.pi / 2) (hd : 0 < d)
    {h : ℝ → ℝ} (hcont : ContinuousOn h (Ico 0 δ)) (h0 : h 0 = 0)
    (hderiv : ∀ s ∈ Ioo 0 δ, ∃ h', HasDerivAt h h' s ∧ h s ^ 2 / d + d ≤ h')
    (hs₀ : s₀ ∈ Ico 0 δ) (heq : h s₀ = d * Real.tan s₀) :
    ∀ s ∈ Icc 0 s₀, h s = d * Real.tan s := by
  have hf_mono := riccati_arctan_monotoneOn hd hcont hderiv
  have hf0 : Real.arctan (h 0 / d) - 0 = 0 := by simp [h0]
  have hfs₀ : Real.arctan (h s₀ / d) - s₀ = 0 := by
    rw [heq, mul_div_cancel_left₀ _ hd.ne',
      Real.arctan_tan (by linarith [Real.pi_pos, hs₀.1]) (hs₀.2.trans_le hδπ), sub_self]
  intro s hs
  have hsI : s ∈ Ico 0 δ := ⟨hs.1, hs.2.trans_lt hs₀.2⟩
  have hle1 := hf_mono ⟨le_rfl, hδ₀⟩ hsI hs.1
  have hle2 := hf_mono hsI hs₀ hs.2
  dsimp only at hle1 hle2; rw [hf0] at hle1; rw [hfs₀] at hle2
  have htan := congrArg Real.tan (show Real.arctan (h s / d) = s by linarith)
  rw [Real.tan_arctan] at htan
  exact ((div_eq_iff hd.ne').mp htan).trans (mul_comm _ _)

section OperatorRiccati

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem isSymm_toMatrix_of_isSelfAdjoint {L : V →L[ℝ] V} (hL : IsSelfAdjoint L) :
    (LinearMap.toMatrix (stdOrthonormalBasis ℝ V).toBasis
      (stdOrthonormalBasis ℝ V).toBasis L.toLinearMap).IsSymm := by
  let b := stdOrthonormalBasis ℝ V
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  exact (real_inner_comm _ _).trans (by
    simpa [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] using
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hL) (b i) (b j))

private theorem sq_trace_le_finrank_mul_trace_mul_self {L : V →L[ℝ] V} (hL : IsSelfAdjoint L) :
    (LinearMap.trace ℝ V L.toLinearMap) ^ 2 ≤
      (Module.finrank ℝ V : ℝ) * LinearMap.trace ℝ V (L * L).toLinearMap := by
  let b := stdOrthonormalBasis ℝ V
  let A := LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap
  have hcs := Matrix.sq_trace_le_card_mul_trace_mul_self (isSymm_toMatrix_of_isSelfAdjoint hL)
  rw [← LinearMap.trace_eq_matrix_trace ℝ b.toBasis L.toLinearMap,
    show (A * A).trace = LinearMap.trace ℝ V (L * L).toLinearMap from by
      rw [show A * A = LinearMap.toMatrix b.toBasis b.toBasis (L * L).toLinearMap from by
        change A * A = LinearMap.toMatrix b.toBasis b.toBasis (L.toLinearMap * L.toLinearMap)
        rw [LinearMap.toMatrix_mul],
        LinearMap.trace_eq_matrix_trace ℝ b.toBasis (L * L).toLinearMap],
    Fintype.card_fin] at hcs
  exact hcs

private theorem trace_riccati_setup (hdim : 1 ≤ Module.finrank ℝ V) {δ : ℝ}
    {S R : ℝ → (V →L[ℝ] V)} (hS_cont : ContinuousOn S (Ico 0 δ))
    (hS_symm : ∀ s ∈ Ico 0 δ, IsSelfAdjoint (S s))
    (hS_deriv : ∀ s ∈ Ioo 0 δ, HasDerivAt S (S s * S s + R s) s)
    (hS0 : LinearMap.trace ℝ V (S 0).toLinearMap = 0)
    (hR_tr : ∀ s ∈ Ico 0 δ, (Module.finrank ℝ V : ℝ) ≤ LinearMap.trace ℝ V (R s).toLinearMap) :
    let h := fun s ↦ TauCeti.traceCLM ℝ V (S s)
    ContinuousOn h (Ico 0 δ) ∧ h 0 = 0 ∧
      (∀ s ∈ Ioo 0 δ, HasDerivAt h (TauCeti.traceCLM ℝ V (S s * S s + R s)) s) ∧
      (∀ s ∈ Ioo 0 δ, ∃ h', HasDerivAt h h' s ∧
        h s ^ 2 / (Module.finrank ℝ V : ℝ) + (Module.finrank ℝ V : ℝ) ≤ h') := by
  have hd : (0 : ℝ) < Module.finrank ℝ V := Nat.cast_pos.mpr hdim
  have h_deriv : ∀ s ∈ Ioo 0 δ,
      HasDerivAt (fun t ↦ TauCeti.traceCLM ℝ V (S t))
        (TauCeti.traceCLM ℝ V (S s * S s + R s)) s :=
    fun s hs ↦ (TauCeti.traceCLM ℝ V).hasFDerivAt.comp_hasDerivAt s (hS_deriv s hs)
  refine ⟨(TauCeti.traceCLM ℝ V).continuous.comp_continuousOn hS_cont,
    by dsimp only; rw [TauCeti.traceCLM_apply, hS0], h_deriv, fun s hs ↦ ⟨_, h_deriv s hs, ?_⟩⟩
  have hsI := Ioo_subset_Ico_self hs
  dsimp only
  rw [TauCeti.traceCLM_apply, TauCeti.traceCLM_apply, ContinuousLinearMap.toLinearMap_add,
    map_add]
  have hdiv : (LinearMap.trace ℝ V (S s).toLinearMap) ^ 2 / (Module.finrank ℝ V : ℝ) ≤
      LinearMap.trace ℝ V (S s * S s).toLinearMap :=
    (div_le_iff₀' hd).mpr (sq_trace_le_finrank_mul_trace_mul_self (hS_symm s hsI))
  linarith [hR_tr s hsI]

/-- **Operator Riccati trace comparison.** -/
theorem trace_riccati_ge_tan (hdim : 1 ≤ Module.finrank ℝ V)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ ≤ Real.pi / 2)
    {S R : ℝ → (V →L[ℝ] V)} (hS_cont : ContinuousOn S (Ico 0 δ))
    (hS_symm : ∀ s ∈ Ico 0 δ, IsSelfAdjoint (S s))
    (hS_deriv : ∀ s ∈ Ioo 0 δ, HasDerivAt S (S s * S s + R s) s)
    (hS0 : LinearMap.trace ℝ V (S 0).toLinearMap = 0)
    (hR_tr : ∀ s ∈ Ico 0 δ, (Module.finrank ℝ V : ℝ) ≤ LinearMap.trace ℝ V (R s).toLinearMap) :
    ∀ s ∈ Ico 0 δ,
      (Module.finrank ℝ V : ℝ) * Real.tan s ≤ LinearMap.trace ℝ V (S s).toLinearMap := by
  obtain ⟨h_cont, h_0, _, h_ric⟩ :=
    trace_riccati_setup hdim hS_cont hS_symm hS_deriv hS0 hR_tr
  intro s hs
  simpa only [TauCeti.traceCLM_apply] using
    tan_le_of_riccati_le hδ₀ hδπ (Nat.cast_pos.mpr hdim) h_cont h_0 h_ric s hs

/-- **Operator Riccati equality rigidity.** -/
theorem eq_tan_smul_id_of_trace_riccati_eq (hdim : 1 ≤ Module.finrank ℝ V)
    {δ s₀ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ ≤ Real.pi / 2)
    {S R : ℝ → (V →L[ℝ] V)} (hS_cont : ContinuousOn S (Ico 0 δ))
    (hS_symm : ∀ s ∈ Ico 0 δ, IsSelfAdjoint (S s))
    (hS_deriv : ∀ s ∈ Ioo 0 δ, HasDerivAt S (S s * S s + R s) s)
    (hS0 : LinearMap.trace ℝ V (S 0).toLinearMap = 0)
    (hR_tr : ∀ s ∈ Ico 0 δ, (Module.finrank ℝ V : ℝ) ≤ LinearMap.trace ℝ V (R s).toLinearMap)
    (hs₀ : s₀ ∈ Ioo 0 δ)
    (heq : LinearMap.trace ℝ V (S s₀).toLinearMap =
      (Module.finrank ℝ V : ℝ) * Real.tan s₀) :
    ∀ s ∈ Icc 0 s₀, S s = Real.tan s • ContinuousLinearMap.id ℝ V := by
  let d : ℝ := Module.finrank ℝ V
  obtain ⟨h_cont, h_0, h_deriv, h_ric⟩ :=
    trace_riccati_setup hdim hS_cont hS_symm hS_deriv hS0 hR_tr
  have hh_eq := eq_tan_of_riccati_eq hδ₀ hδπ (Nat.cast_pos.mpr hdim) h_cont h_0 h_ric
    (Ioo_subset_Ico_self hs₀) (by rwa [TauCeti.traceCLM_apply])
  have hS_open : ∀ s ∈ Ioo 0 s₀, S s = Real.tan s • ContinuousLinearMap.id ℝ V := fun s hs ↦ by
    have hs_d : s ∈ Ioo 0 δ := ⟨hs.1, hs.2.trans hs₀.2⟩
    have hsI := Ioo_subset_Ico_self hs_d
    have hcos_ne := (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hs.1], hs_d.2.trans_le hδπ⟩).ne'
    have htan_d : HasDerivAt (fun t ↦ d * Real.tan t) (d * (1 + Real.tan s ^ 2)) s :=
      ((Real.hasDerivAt_tan hcos_ne).const_mul d).congr_deriv (by
        rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_ne),
          Real.cos_sq_add_sin_sq])
    have hderiv_eq : TauCeti.traceCLM ℝ V (S s * S s + R s) = d * (1 + Real.tan s ^ 2) :=
      ((h_deriv s hs_d).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs)
        fun t ht ↦ (hh_eq t (Ioo_subset_Icc_self ht)).symm)).unique htan_d
    rw [TauCeti.traceCLM_apply, ContinuousLinearMap.toLinearMap_add, map_add] at hderiv_eq
    have htr_eq : LinearMap.trace ℝ V (S s).toLinearMap = d * Real.tan s :=
      (TauCeti.traceCLM_apply _).symm.trans (hh_eq s (Ioo_subset_Icc_self hs))
    have htr_sq : LinearMap.trace ℝ V (S s * S s).toLinearMap ≤ d * Real.tan s ^ 2 := by
      linarith [hR_tr s hsI]
    let b := stdOrthonormalBasis ℝ V
    let A := LinearMap.toMatrix b.toBasis b.toBasis (S s).toLinearMap
    have hA_symm : A.IsSymm := isSymm_toMatrix_of_isSelfAdjoint (hS_symm s hsI)
    have hA_tr : A.trace = Fintype.card (Fin (Module.finrank ℝ V)) * Real.tan s := by
      change (LinearMap.toMatrix b.toBasis b.toBasis (S s).toLinearMap).trace = _
      rw [← LinearMap.trace_eq_matrix_trace ℝ b.toBasis (S s).toLinearMap, htr_eq,
        Fintype.card_fin]
    have hA_sq_sum : ∑ i, ∑ j, A i j ^ 2 ≤
        Fintype.card (Fin (Module.finrank ℝ V)) * Real.tan s ^ 2 := by
      have hsum_eq : ∑ i, ∑ j, A i j ^ 2 = (A * A).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hA_symm.apply i j, sq]
      rw [hsum_eq, show (A * A).trace = LinearMap.trace ℝ V (S s * S s).toLinearMap from by
        rw [← LinearMap.toMatrix_mul]; exact (LinearMap.trace_eq_matrix_trace ℝ b.toBasis _).symm]
      simpa only [Fintype.card_fin] using htr_sq
    have hL_eq : (S s).toLinearMap = Real.tan s • LinearMap.id := by
      apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
      rw [map_smul, LinearMap.toMatrix_id]; change A = Real.tan s • 1
      rw [Matrix.eq_scalar_of_trace_eq_of_sum_sq_le A (Real.tan s) hA_tr hA_sq_sum]
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    ext v; exact DFunLike.congr_fun hL_eq v
  have hcont_rhs :
      ContinuousOn (fun s ↦ Real.tan s • ContinuousLinearMap.id ℝ V) (Icc 0 s₀) :=
    (Real.continuousOn_tan.mono fun s hs ↦ (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hs.1], (hs.2.trans_lt hs₀.2).trans_le hδπ⟩).ne').smul
      continuousOn_const
  intro s hs
  by_cases hs_int : s ∈ Ioo 0 s₀
  · exact hS_open s hs_int
  · have hnb : (𝓝[Ioo 0 s₀] s).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hs₀.1.ne]; exact hs)
    exact tendsto_nhds_unique
      ((hS_cont.mono (fun t (ht : t ∈ Icc 0 s₀) ↦ ⟨ht.1, ht.2.trans_lt hs₀.2⟩) s hs).mono_left
        (nhdsWithin_mono s Ioo_subset_Icc_self))
      (((hcont_rhs s hs).mono_left (nhdsWithin_mono s Ioo_subset_Icc_self)).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hS_open t ht).symm))

end OperatorRiccati

section AreaVolumeODE

/-- **Tubular area inequality under Ricci lower bound.** -/
theorem tubeArea_le_mul_cos_pow {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ ≤ Real.pi / 2) (d : ℕ)
    {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Icc 0 δ))
    (hA_deriv : ∀ r ∈ Ioo 0 δ,
      ∃ A', HasDerivAt A A' r ∧ A' ≤ -((d : ℝ) * Real.tan r) * A r) :
    ∀ r ∈ Icc 0 δ, A r ≤ A 0 * (Real.cos r) ^ d := by
  let g : ℝ → ℝ := fun r ↦ A r / (Real.cos r) ^ d
  have hcos_pos : ∀ r ∈ Ico 0 δ, 0 < Real.cos r := fun r hr ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hr.1], hr.2.trans_le hδπ⟩
  have hg_cont : ContinuousOn g (Ico 0 δ) :=
    (hA_cont.mono Ico_subset_Icc_self).div ((Real.continuous_cos.pow d).continuousOn)
      fun r hr ↦ pow_ne_zero d (hcos_pos r hr).ne'
  have hg_deriv : ∀ r ∈ Ioo 0 δ, ∃ g', HasDerivAt g g' r ∧ g' ≤ 0 := fun r hr ↦ by
    obtain ⟨A', hA', hineq⟩ := hA_deriv r hr
    have hcos_p := hcos_pos r (Ioo_subset_Ico_self hr)
    refine ⟨_, hA'.div ((Real.hasDerivAt_cos r).pow d) (pow_ne_zero d hcos_p.ne'),
      div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)⟩
    rcases d with _ | k
    · simpa using hineq
    · rw [Real.tan_eq_sin_div_cos] at hineq
      have hnum : A' * (Real.cos r) ^ (k + 1) -
          A r * ((↑(k + 1) : ℝ) * (Real.cos r) ^ k * -Real.sin r) =
          (Real.cos r) ^ (k + 1) *
            (A' + (↑(k + 1) : ℝ) * (Real.sin r / Real.cos r) * A r) := by
        rw [pow_succ]; field_simp [hcos_p.ne']; ring
      simp only [Nat.add_sub_cancel]
      rw [hnum]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hcos_p.le _) (by linarith)
  have hg_anti : AntitoneOn g (Ico 0 δ) := antitoneOn_of_deriv_nonpos (convex_Ico 0 δ) hg_cont
    (by rw [interior_Ico]; exact fun r hr ↦
      (hg_deriv r hr).choose_spec.1.differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Ico]
      exact fun r hr ↦ by
        rw [(hg_deriv r hr).choose_spec.1.deriv]; exact (hg_deriv r hr).choose_spec.2)
  have hle_Ico : ∀ r ∈ Ico 0 δ, A r ≤ A 0 * (Real.cos r) ^ d := fun r hr ↦ by
    have h := hg_anti ⟨le_rfl, hδ₀⟩ hr hr.1
    dsimp only [g] at h; rw [Real.cos_zero, one_pow, div_one] at h
    exact (div_le_iff₀ (pow_pos (hcos_pos r hr) d)).mp h
  intro r hr
  rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
  · have hnb : (𝓝[Ico 0 r] r).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ico hδ₀.ne]; exact ⟨hδ₀.le, le_rfl⟩)
    have htend : Filter.Tendsto (fun t ↦ A 0 * (Real.cos t) ^ d - A t) (𝓝[Ico 0 r] r)
        (𝓝 (A 0 * (Real.cos r) ^ d - A r)) :=
      (((continuous_const.mul (Real.continuous_cos.pow d)).continuousOn.sub hA_cont) r
        ⟨hδ₀.le, le_rfl⟩).mono_left (nhdsWithin_mono r Ico_subset_Icc_self)
    linarith [ge_of_tendsto htend
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ sub_nonneg.mpr (hle_Ico t ht))]
  · exact hle_Ico r ⟨hr.1, hr_lt⟩

/-- **Tubular area ODE solution.** -/
theorem tubeArea_eq_mul_cos_pow {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ ≤ Real.pi / 2) (d : ℕ)
    {A : ℝ → ℝ} (hA_cont : ContinuousOn A (Icc 0 δ))
    (hA_deriv : ∀ r ∈ Ioo 0 δ, HasDerivAt A (-((d : ℝ) * Real.tan r) * A r) r) :
    ∀ r ∈ Icc 0 δ, A r = A 0 * (Real.cos r) ^ d := by
  have hupper :=
    tubeArea_le_mul_cos_pow hδ₀ hδπ d hA_cont fun r hr ↦ ⟨_, hA_deriv r hr, le_rfl⟩
  have hlower := tubeArea_le_mul_cos_pow hδ₀ hδπ d hA_cont.neg
    fun r hr ↦ ⟨_, (hA_deriv r hr).neg, by simp only [Pi.neg_apply]; ring_nf; exact le_rfl⟩
  exact fun r hr ↦ by
    have h1 := hupper r hr; have h2 := hlower r hr; simp only [Pi.neg_apply] at h2; linarith

/-- **Tubular volume ODE solution.** -/
theorem tubeVolume_eq_mul_integral_cos_pow {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ ≤ Real.pi / 2) (d : ℕ)
    {A V : ℝ → ℝ} (hA_cont : ContinuousOn A (Icc 0 δ)) (hV_cont : ContinuousOn V (Icc 0 δ))
    (hV0 : V 0 = 0) (hV_deriv : ∀ r ∈ Ioo 0 δ, HasDerivAt V (A r) r)
    (hA_deriv : ∀ r ∈ Ioo 0 δ, HasDerivAt A (-((d : ℝ) * Real.tan r) * A r) r) :
    V δ = A 0 * ∫ r in (0 : ℝ)..δ, (Real.cos r) ^ d := by
  have hA_eq := tubeArea_eq_mul_cos_pow hδ₀ hδπ d hA_cont hA_deriv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ₀.le hV_cont
    (fun r hr ↦ (hV_deriv r hr).congr_deriv (hA_eq r (Ioo_subset_Icc_self hr)))
    ((continuous_const.mul (Real.continuous_cos.pow d)).intervalIntegrable 0 δ)
  rw [hV0, sub_zero, intervalIntegral.integral_const_mul] at hftc
  exact hftc.symm

/-- **Tubular volume comparison inequality.** -/
theorem tubeVolume_le_mul_integral_cos_pow {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ ≤ Real.pi / 2) (d : ℕ)
    {A V : ℝ → ℝ} (hA_cont : ContinuousOn A (Icc 0 δ)) (hV_cont : ContinuousOn V (Icc 0 δ))
    (hV0 : V 0 = 0) (hV_deriv : ∀ r ∈ Ioo 0 δ, HasDerivAt V (A r) r)
    (hA_deriv : ∀ r ∈ Ioo 0 δ,
      ∃ A', HasDerivAt A A' r ∧ A' ≤ -((d : ℝ) * Real.tan r) * A r) :
    V δ ≤ A 0 * ∫ r in (0 : ℝ)..δ, (Real.cos r) ^ d := by
  have hA_le := tubeArea_le_mul_cos_pow hδ₀ hδπ d hA_cont hA_deriv
  have hV_mono : ∀ r ∈ Ioo 0 δ,
      HasDerivAt (fun t ↦ A 0 * (∫ s in (0 : ℝ)..t, (Real.cos s) ^ d) - V t)
        (A 0 * (Real.cos r) ^ d - A r) r := fun r hr ↦
    ((intervalIntegral.integral_hasDerivAt_right
      ((Real.continuous_cos.pow d).intervalIntegrable 0 r)
      ((Real.continuous_cos.pow d).stronglyMeasurableAtFilter _ _)
      (Real.continuous_cos.pow d).continuousAt).const_mul (A 0)).sub (hV_deriv r hr)
  have hdiff_cont :
      ContinuousOn (fun t ↦ A 0 * (∫ s in (0 : ℝ)..t, (Real.cos s) ^ d) - V t) (Icc 0 δ) :=
    (continuousOn_const.mul ((intervalIntegral.continuous_primitive (fun a b ↦
      (Real.continuous_cos.pow d).intervalIntegrable a b) 0).continuousOn)).sub hV_cont
  have hmono :
      MonotoneOn (fun t ↦ A 0 * (∫ s in (0 : ℝ)..t, (Real.cos s) ^ d) - V t) (Icc 0 δ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) hdiff_cont
      (by
        rw [interior_Icc]
        exact fun r hr ↦ (hV_mono r hr).differentiableAt.differentiableWithinAt)
      (by
        rw [interior_Icc]
        exact fun r hr ↦ by
          rw [(hV_mono r hr).deriv]; exact sub_nonneg.mpr (hA_le r (Ioo_subset_Icc_self hr)))
  have h0_le := hmono ⟨le_rfl, hδ₀.le⟩ ⟨hδ₀.le, le_rfl⟩ hδ₀.le
  simp only [intervalIntegral.integral_same, mul_zero, hV0, sub_zero] at h0_le
  linarith

end AreaVolumeODE

end RiccatiComparison

/-! ### 3. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Weak maximum principle sharpness witness (`S¹`, `K = univ`).** -/
theorem not_nonpos_of_laplaceBeltrami_nonneg_univ_sphere :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M)
      (_ : IsManifold (𝓡 1) 2 M) (_ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 1) x))
      (_ : IsContMDiffRiemannianBundle (𝓡 1) 1 (EuclideanSpace ℝ (Fin 1))
        (fun x : M ↦ TangentSpace (𝓡 1) x))
      (K : Set M) (f : M → ℝ),
      IsCompact K ∧ ContinuousOn f K ∧ ContMDiffOn (𝓡 1) 𝓘(ℝ) 2 f (interior K) ∧
        (∀ x ∈ interior K, 0 ≤ laplaceBeltrami (𝓡 1) f x) ∧
        (∀ x ∈ frontier K, f x ≤ 0) ∧ ∃ x ∈ K, 0 < f x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]⟩
  refine ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Set.univ, fun _ ↦ 1,
    isCompact_univ, continuousOn_const, contMDiffOn_const,
    fun x _ ↦ by simp [laplaceBeltrami_const], fun x hx ↦ by simp at hx, ?_⟩
  exact ⟨⟨WithLp.toLp 2 ![1, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩,
    mem_univ _, zero_lt_one⟩

/-- **Operator Riccati equality witness.** -/
theorem trace_riccati_ge_tan_sharp_witness :
    let S : ℝ → (ℝ →L[ℝ] ℝ) := fun s ↦ Real.tan s • ContinuousLinearMap.id ℝ ℝ
    let R : ℝ → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    (∀ s ∈ Ioo 0 (Real.pi / 4), HasDerivAt S (S s * S s + R s) s) ∧
      (∀ s ∈ Ico 0 (Real.pi / 4),
        (Module.finrank ℝ ℝ : ℝ) * Real.tan s = LinearMap.trace ℝ ℝ (S s).toLinearMap) := by
  intro S R
  refine ⟨fun s hs ↦ ?_, fun s _ ↦ by simp [S, LinearMap.trace_id]⟩
  have hcos_ne := (Real.cos_pos_of_mem_Ioo (x := s)
    ⟨by linarith [Real.pi_pos, hs.1], by linarith [Real.pi_pos, hs.2]⟩).ne'
  have ht : HasDerivAt Real.tan (1 + Real.tan s ^ 2) s :=
    (Real.hasDerivAt_tan hcos_ne).congr_deriv (by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_ne),
        Real.cos_sq_add_sin_sq])
  refine (ht.smul_const (ContinuousLinearMap.id ℝ ℝ)).congr_deriv ?_
  ext1
  simp only [S, R, add_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

/-- Negative witness: the constant zero function on `(0, 1) ⊆ ℝ` is not a mean exit
function. -/
theorem exists_not_isMeanExitFunctionOn :
    ∃ (Ω : Set ℝ) (u : ℝ → ℝ), Ω.Nonempty ∧ ¬ IsMeanExitFunctionOn 𝓘(ℝ) ℝ Ω u :=
  ⟨Ioo 0 1, fun _ ↦ 0, ⟨1 / 2, by norm_num⟩, fun h ↦ by
    have hlap := h.2.2.1 (1 / 2) (by rw [interior_Ioo]; norm_num)
    simp only [laplaceBeltrami_const, zero_add] at hlap
    norm_num at hlap⟩

/-- Negative witness: the constant zero sequence on `(0, 1) ⊆ ℝ` is not a Poisson
hierarchy. -/
theorem exists_not_isPoissonHierarchyOn :
    ∃ (Ω : Set ℝ) (u : ℕ → ℝ → ℝ), Ω.Nonempty ∧ ¬ IsPoissonHierarchyOn 𝓘(ℝ) ℝ Ω u :=
  ⟨Ioo 0 1, fun _ _ ↦ 0, ⟨1 / 2, by norm_num⟩, fun h ↦ by
    have h0 := h.1 (1 / 2) (by norm_num)
    norm_num at h0⟩

end Witnesses

end TauCeti.Manifold
