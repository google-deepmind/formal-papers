/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HeatKernel.DomainHeatKernel
public import PaperLib.Geometry.Riemannian.HeatKernel.DomainMinimality
public import PaperLib.Geometry.Riemannian.HeatKernel.GlobalResolvent

import PaperLib.Geometry.Riemannian.HeatKernel.LocalEllipticEstimate
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Pointwise, Integral, Spectral, and Minimality Properties of the Dirichlet Heat Kernel

This module establishes the fundamental analytic properties of `domainHeatKernel` on a nonempty
precompact open domain `Ω : Opens M` of a smooth boundaryless Riemannian manifold `(M, g)` of
positive dimension `1 ≤ finrank ℝ E`:

- Smooth compactly supported bump functions in `DomainSmoothCompact I Ω`
  (`exists_domainSmoothCompact_bump_at`).
- Pointwise nonnegativity (`domainHeatKernel_nonneg`) and strict positivity on the diagonal
  (`domainHeatKernel_diag_pos`).
- Domain monotonicity for `Ω₁ ≤ Ω₂` (`domainHeatKernel_mono_opens`).
- Integrability (`integrableOn_domainHeatKernel`, `integrable_domainHeatKernel`), sub-Markovian
  mass bound `∫ p_Ω(x, y, t) dV(y) ≤ 1` (`integral_domainHeatKernel_le_one`), and time antitonicity
  of total mass (`integral_domainHeatKernel_antitone`).
- The Dirac initial condition `∫_Ω p_Ω(x, y, t) φ(y) dV(y) → φ(x)` as `t → 0⁺`
  (`tendsto_integral_domainHeatKernel_mul`).
- Pointwise Laplace-transform identification with `smoothDirichletResolventOne`
  (`integral_exp_mul_integral_domainHeatKernel`).
- Dodziuk domain minimality against any smooth positive symmetric fundamental solution of the heat
  equation (`domainHeatKernel_le_of_fundamental_solution`).

All results are proved under standard Lean axioms.

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle FiberBundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace PaperLib.RiemannianGeometry

/-! ### Section 1: Smooth Compactly Supported Bump Functions in `DomainSmoothCompact` -/

section BumpFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- For any open subset `Ω : Opens M` and any point `x₀ ∈ Ω`, there exists a smooth compactly
supported function `χ : DomainSmoothCompact I Ω` taking values in `[0, 1]` with `χ x₀ = 1`. -/
theorem exists_domainSmoothCompact_bump_at (Ω : Opens M) {x₀ : M} (hx₀ : x₀ ∈ (Ω : Set M)) :
    ∃ χ : DomainSmoothCompact I Ω, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ χ x₀ = 1 := by
  let φ := extChartAt I x₀
  have hmem_tgt : φ x₀ ∈ φ.target := mem_extChartAt_target x₀
  have hopen : IsOpen (φ.target ∩ φ.symm ⁻¹' (Ω : Set M)) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) Ω.isOpen
  have hmem : φ x₀ ∈ φ.target ∩ φ.symm ⁻¹' (Ω : Set M) :=
    ⟨hmem_tgt, by simpa only [mem_preimage, φ.left_inv (mem_extChartAt_source x₀)] using hx₀⟩
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hopen (φ x₀) hmem
  let b : ContDiffBump (φ x₀) := ⟨R / 4, R / 2, by linarith, by linarith⟩
  have hK_sub : Metric.closedBall (φ x₀) (R / 2) ⊆ Metric.ball (φ x₀) R :=
    Metric.closedBall_subset_ball (by linarith)
  have htsupp_b : tsupport (b : E → ℝ) ⊆ Metric.closedBall (φ x₀) (R / 2) := by
    rw [b.tsupport_eq]
  obtain ⟨u, hu_sm, hu_cs, hu_tsupp, hu_nn, hu_sup, hu_eq⟩ :=
    exists_contMDiff_transplant (I := I) (n := ∞) x₀
      (hball.trans inter_subset_left) (fun y hy ↦ (hball hy).2)
      (isCompact_closedBall (φ x₀) (R / 2)) hK_sub b.contDiff (fun _ ↦ b.nonneg) htsupp_b
  let χ : DomainSmoothCompact I Ω := DomainSmoothCompact.mk ⟨u, hu_sm⟩ hu_cs hu_tsupp
  have hχ : ∀ x, χ x = u x := fun x ↦ congrFun (DomainSmoothCompact.coe_mk ⟨u, hu_sm⟩ _ _) x
  refine ⟨χ, fun x ↦ ⟨by rw [hχ x]; exact hu_nn x, ?_⟩, ?_⟩
  · rw [hχ x]
    by_cases hxt : x ∈ tsupport u
    · obtain ⟨hxs, hxb⟩ := hu_sup x hxt
      rw [← φ.left_inv hxs, hu_eq (φ x) hxb]
      exact b.le_one
    · rw [image_eq_zero_of_notMem_tsupport hxt]
      exact zero_le_one
  · rw [hχ x₀, ← φ.left_inv (mem_extChartAt_source x₀), hu_eq (φ x₀) (Metric.mem_ball_self hR)]
    exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)

end BumpFunction

/-! ### Section 2: Private Analytic Helpers -/

section PrivateHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Existence of a small chart closed ball around `p ∈ U` mapping into `U`. -/
private lemma exists_chart_closedBall_in_open {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) :
    ∃ r > 0, Metric.closedBall (hkCoordToEuc I hdim p p) r ⊆ hkCoordTarget I hdim p ∧
      hkCoordFromEuc I hdim p '' Metric.closedBall (hkCoordToEuc I hdim p p) r ⊆ U := by
  have hp_src := mem_chart_source H p
  have hopen := (contMDiffOn_hkCoordFromEuc (I := I) hdim p).continuousOn.isOpen_inter_preimage
    (isOpen_hkCoordTarget hdim p) hU
  have hmem : hkCoordToEuc I hdim p p ∈ hkCoordTarget I hdim p ∩ hkCoordFromEuc I hdim p ⁻¹' U :=
    ⟨hkCoordToEuc_mem_hkCoordTarget hdim hp_src,
      by simpa only [mem_preimage, hkCoordFromEuc_hkCoordToEuc hdim hp_src] using hp⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hmem)
  exact ⟨r, hr, hsub.trans inter_subset_left, image_subset_iff.mpr (hsub.trans inter_subset_right)⟩

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Linearity of iterated `-laplaceBeltrami` on differences of `C^∞` functions on an open set. -/
private lemma iterated_neg_laplaceBeltrami_sub {U : Set M} (hU : IsOpen U) {f g : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) (hg : ContMDiffOn I 𝓘(ℝ) ∞ g U) (i : ℕ) :
    ∀ x ∈ U, ((fun u ↦ -laplaceBeltrami I u)^[i] (f - g)) x =
      ((fun u ↦ -laplaceBeltrami I u)^[i] f) x - ((fun u ↦ -laplaceBeltrami I u)^[i] g) x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  induction i with
  | zero => intro x _; rfl
  | succ i ih =>
    intro x hx
    have hsm_sub : ContMDiffOn I 𝓘(ℝ) ∞ ((fun u ↦ -laplaceBeltrami I u)^[i] (f - g)) U :=
      contMDiffOn_iterated_neg_laplaceBeltrami hU (hf.sub hg) i
    have hsm_f : ContMDiffOn I 𝓘(ℝ) ∞ ((fun u ↦ -laplaceBeltrami I u)^[i] f) U :=
      contMDiffOn_iterated_neg_laplaceBeltrami hU hf i
    have hsm_g : ContMDiffOn I 𝓘(ℝ) ∞ ((fun u ↦ -laplaceBeltrami I u)^[i] g) U :=
      contMDiffOn_iterated_neg_laplaceBeltrami hU hg i
    have h2_sub : ContMDiffAt I 𝓘(ℝ) 2 ((fun u ↦ -laplaceBeltrami I u)^[i] (f - g)) x :=
      (hsm_sub.contMDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
    have h2_f : ContMDiffAt I 𝓘(ℝ) 2 ((fun u ↦ -laplaceBeltrami I u)^[i] f) x :=
      (hsm_f.contMDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
    have h2_g : ContMDiffAt I 𝓘(ℝ) 2 ((fun u ↦ -laplaceBeltrami I u)^[i] g) x :=
      (hsm_g.contMDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
    have h2_ng : ContMDiffAt I 𝓘(ℝ) 2 ((-1 : ℝ) • ((fun u ↦ -laplaceBeltrami I u)^[i] g)) x :=
      contMDiffAt_const.mul h2_g
    have hev : (fun u ↦ -laplaceBeltrami I u)^[i] (f - g) =ᶠ[𝓝 x]
        ((fun u ↦ -laplaceBeltrami I u)^[i] f +
          (-1 : ℝ) • ((fun u ↦ -laplaceBeltrami I u)^[i] g)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [ih y hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      Pi.neg_apply, Pi.neg_apply, Pi.neg_apply,
      laplaceBeltrami_congr_of_eventuallyEq I h2_sub hev,
      laplaceBeltrami_add_of_contMDiffAt I h2_f h2_ng,
      laplaceBeltrami_smul_of_contMDiffAt I (-1 : ℝ) h2_g]
    ring

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Applying `-laplaceBeltrami` preserves `DomainSmoothCompact I Ω`. -/
private def negLaplaceSmoothCompact {Ω : Opens M} (ψ : DomainSmoothCompact I Ω) :
    DomainSmoothCompact I Ω := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hsm : ContMDiff I 𝓘(ℝ) ∞ (-laplaceBeltrami I (ψ : M → ℝ)) :=
    (contMDiffOn_univ.mp (contMDiffOn_laplaceBeltrami isOpen_univ ψ.contMDiff.contMDiffOn)).neg
  have htsupp : tsupport (-laplaceBeltrami I (ψ : M → ℝ)) ⊆ tsupport (ψ : M → ℝ) := by
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport _)
    by_contra hnot
    have hev : (ψ : M → ℝ) =ᶠ[𝓝 z] (0 : M → ℝ) :=
      Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun y hy ↦
        image_eq_zero_of_notMem_tsupport hy
    have h2 : ContMDiffAt I 𝓘(ℝ) 2 (ψ : M → ℝ) z :=
      (ψ.contMDiff.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt
    have h0 : laplaceBeltrami I (ψ : M → ℝ) z = 0 := by
      rw [laplaceBeltrami_congr_of_eventuallyEq I h2 hev]
      exact laplaceBeltrami_const I (0 : ℝ) z
    exact hz (by simp [h0])
  exact DomainSmoothCompact.mk ⟨-laplaceBeltrami I (ψ : M → ℝ), hsm⟩
    (ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) htsupp)
    (htsupp.trans ψ.tsupport_subset)

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma coe_negLaplaceSmoothCompact {Ω : Opens M} (ψ : DomainSmoothCompact I Ω) :
    (negLaplaceSmoothCompact I ψ : M → ℝ) = -laplaceBeltrami I (ψ : M → ℝ) :=
  DomainSmoothCompact.coe_mk _ _ _

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma coe_iter_negLaplaceSmoothCompact {Ω : Opens M} (ψ : DomainSmoothCompact I Ω)
    (i : ℕ) :
    (((negLaplaceSmoothCompact I)^[i] ψ : DomainSmoothCompact I Ω) : M → ℝ) =
      (fun g ↦ -laplaceBeltrami I g)^[i] (ψ : M → ℝ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_negLaplaceSmoothCompact, ih]

/-- Green's identity pairing `DomainH10.dirichletForm` with `negLaplaceSmoothCompact`. -/
private lemma dirichletForm_ofSmoothCompact_eq_inner_negLaplace {Ω : Opens M}
    (w : DomainH10 I Ω) (ψ : DomainSmoothCompact I Ω) :
    DomainH10.dirichletForm w (DomainH10.ofSmoothCompact ψ) =
      ⟪DomainH10.toLpRestrict I Ω w, DomainH10.toLpRestrict I Ω
        (DomainH10.ofSmoothCompact (negLaplaceSmoothCompact I ψ))⟫_ℝ := by
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine DomainH10.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  rw [DomainH10.dirichletForm_ofSmoothCompact, DomainH10.inner_toLpRestrict,
    DomainH10.inner_toLp_ofSmoothCompact]
  have hgreen := integral_mul_laplaceBeltrami (v.contMDiff.of_le (by simp)) v.hasCompactSupport
    (ψ.contMDiff.of_le (by simp))
  have hneg : ∫ x, v x * (negLaplaceSmoothCompact I ψ : M → ℝ) x ∂riemannianVolume I M =
      -∫ x, v x * laplaceBeltrami I (ψ : M → ℝ) x ∂riemannianVolume I M := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [congrFun (coe_negLaplaceSmoothCompact I ψ) x, Pi.neg_apply]
    ring
  rw [hneg, hgreen, neg_neg]

/-- Auxiliary slice continuity of `domainHeatKernel` in the second spatial variable on `Ω`. -/
private lemma continuousOn_domainHeatKernel_right (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {x : M} (hx : x ∈ (Ω : Set M)) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun y ↦ domainHeatKernel I hdim Ω hne hΩ x y t) (Ω : Set M) := by
  have hcm : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ domainHeatKernel I hdim Ω hne hΩ x y t) (Ω : Set M) :=
    (contMDiffOn_domainHeatKernel I hdim Ω hne hΩ).comp
      ((contMDiffOn_const.prodMk contMDiffOn_id).prodMk contMDiffOn_const)
      fun y hy ↦ ⟨⟨hx, hy⟩, Set.mem_Ioi.mpr ht⟩
  exact hcm.continuousOn

/-- Global integral of `domainHeatKernel` equals the set integral over `Ω`. -/
private lemma integral_domainHeatKernel_eq_setIntegral (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) (x : M) (t : ℝ) :
    ∫ y, domainHeatKernel I hdim Ω hne hΩ x y t ∂riemannianVolume I M =
      ∫ y in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ x y t ∂riemannianVolume I M := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
  exact domainHeatKernel_eq_zero_of_not_mem I hdim Ω hne hΩ fun h ↦ hy h.2.1

end PrivateHelpers

/-! ### Section 3: Nonnegativity, Monotonicity, Integrability, and Mass Properties -/

section BasicProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise nonnegativity `0 ≤ p_Ω(x, y, t)` of the Dirichlet heat kernel. -/
theorem domainHeatKernel_nonneg (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    (x y : M) (t : ℝ) :
    0 ≤ domainHeatKernel I hdim Ω hne hΩ x y t := by
  by_cases hmem : x ∈ (Ω : Set M) ∧ y ∈ (Ω : Set M) ∧ 0 < t
  · obtain ⟨hx, hy, ht⟩ := hmem
    by_contra hlt
    push Not at hlt
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    let μ := riemannianVolume I M
    let μΩ := μ.restrict (Ω : Set M)
    let U : Set M := (Ω : Set M) ∩ {z | domainHeatKernel I hdim Ω hne hΩ x z t < 0}
    have hU_open : IsOpen U := by
      convert (continuousOn_domainHeatKernel_right I hdim Ω hne hΩ hx ht).isOpen_inter_preimage
        Ω.isOpen (isOpen_Iio (a := (0 : ℝ))) using 1
      ext z; simp [U]
    have hU_sub : U ⊆ (Ω : Set M) := inter_subset_left
    have hμΩU_lt : μΩ U < ⊤ := by
      rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.mpr hU_sub]
      exact (measure_mono (hU_sub.trans subset_closure)).trans_lt hΩ.measure_lt_top
    let f : Lp ℝ 2 μΩ := indicatorConstLp 2 hU_open.measurableSet hμΩU_lt.ne (1 : ℝ)
    have hf_ae : (f : M → ℝ) =ᵐ[μΩ] U.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
    have hf_nn : 0 ≤ᵐ[μΩ] (f : M → ℝ) := by
      filter_upwards [hf_ae] with z hz
      rw [hz]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) z
    have hP_nn : 0 ≤ᵐ[μΩ] (fun w ↦ ∫ z in (Ω : Set M),
        domainHeatKernel I hdim Ω hne hΩ w z t * f z ∂μ) := by
      filter_upwards [dirichletHeatSemigroup_nonneg I hdim Ω hne hΩ ht.le hf_nn,
        dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel I hdim Ω hne hΩ ht f] with w h1 h2
      rwa [← h2]
    have hx_nn : 0 ≤ ∫ z in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ x z t * f z ∂μ :=
      continuousOn_const.le_of_ae_le Ω.isOpen
        (continuousOn_integral_domainHeatKernel_mul I hdim Ω hne hΩ ht f) hP_nn x hx
    have hint_eq : ∫ z in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ x z t * f z ∂μ =
        ∫ z in U, domainHeatKernel I hdim Ω hne hΩ x z t ∂μ := by
      have hcongr : ∫ z in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ x z t * f z ∂μ =
          ∫ z in (Ω : Set M),
            U.indicator (fun z ↦ domainHeatKernel I hdim Ω hne hΩ x z t) z ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hf_ae] with z hz
        rw [hz]
        by_cases hzU : z ∈ U <;> simp [hzU]
      rw [hcongr, setIntegral_indicator hU_open.measurableSet, inter_eq_right.mpr hU_sub]
    have hneg_int : IntegrableOn (fun z ↦ -domainHeatKernel I hdim Ω hne hΩ x z t) U μ := by
      have _ : IsFiniteMeasure μΩ :=
        ⟨by simpa only [μΩ, Measure.restrict_apply_univ] using
          (measure_mono subset_closure).trans_lt hΩ.measure_lt_top⟩
      have hΩ_int : IntegrableOn (fun z ↦ domainHeatKernel I hdim Ω hne hΩ x z t) (Ω : Set M) μ :=
        (memLp_domainHeatKernel_right I hdim Ω hne hΩ hx ht).integrable one_le_two
      exact (hΩ_int.mono_set hU_sub).neg
    have hneg_le : ∫ z in U, -domainHeatKernel I hdim Ω hne hΩ x z t ∂μ ≤ 0 := by
      rw [integral_neg, ← hint_eq]; linarith
    exact (setIntegral_pos_of_ae_pos (hU_open.measure_pos μ ⟨y, hy, hlt⟩).ne' hneg_int
      (ae_restrict_of_forall_mem hU_open.measurableSet
        fun z hz ↦ neg_pos.mpr hz.2)).not_ge hneg_le
  · rw [domainHeatKernel_eq_zero_of_not_mem I hdim Ω hne hΩ hmem]

/-- Domain monotonicity of the Dirichlet heat kernel: for precompact open domains `Ω₁ ≤ Ω₂`,
`p_{Ω₁}(x, y, t) ≤ p_{Ω₂}(x, y, t)` for all `x, y ∈ M` and `t ∈ ℝ`. -/
theorem domainHeatKernel_mono_opens (hdim : 1 ≤ Module.finrank ℝ E)
    {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) (hne₁ : (Ω₁ : Set M).Nonempty)
    (hne₂ : (Ω₂ : Set M).Nonempty) (hΩ₁ : IsCompact (closure (Ω₁ : Set M)))
    (hΩ₂ : IsCompact (closure (Ω₂ : Set M))) (x y : M) (t : ℝ) :
    domainHeatKernel I hdim Ω₁ hne₁ hΩ₁ x y t ≤
      domainHeatKernel I hdim Ω₂ hne₂ hΩ₂ x y t := by
  by_cases hmem : x ∈ (Ω₁ : Set M) ∧ y ∈ (Ω₁ : Set M) ∧ 0 < t
  · obtain ⟨hx, hy, ht⟩ := hmem
    by_contra hlt
    push Not at hlt
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    let μ := riemannianVolume I M
    let μ₁ := μ.restrict (Ω₁ : Set M)
    let μ₂ := μ.restrict (Ω₂ : Set M)
    let p₁ := domainHeatKernel I hdim Ω₁ hne₁ hΩ₁
    let p₂ := domainHeatKernel I hdim Ω₂ hne₂ hΩ₂
    let U : Set M := (Ω₁ : Set M) ∩ {z | p₂ x z t < p₁ x z t}
    have hp₁_cont : ContinuousOn (fun z ↦ p₁ x z t) (Ω₁ : Set M) :=
      continuousOn_domainHeatKernel_right I hdim Ω₁ hne₁ hΩ₁ hx ht
    have hp₂_cont : ContinuousOn (fun z ↦ p₂ x z t) (Ω₁ : Set M) :=
      (continuousOn_domainHeatKernel_right I hdim Ω₂ hne₂ hΩ₂ (h hx) ht).mono h
    have hU_open : IsOpen U := by
      convert (hp₁_cont.sub hp₂_cont).isOpen_inter_preimage Ω₁.isOpen
        (isOpen_Ioi (a := (0 : ℝ))) using 1
      ext z
      simp only [U, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, Pi.sub_apply, sub_pos]
    have hU_sub₁ : U ⊆ (Ω₁ : Set M) := inter_subset_left
    have hU_sub₂ : U ⊆ (Ω₂ : Set M) := hU_sub₁.trans h
    have hμ₁U_lt : μ₁ U < ⊤ := by
      rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.mpr hU_sub₁]
      exact (measure_mono (hU_sub₁.trans subset_closure)).trans_lt hΩ₁.measure_lt_top
    let f : Lp ℝ 2 μ₁ := indicatorConstLp 2 hU_open.measurableSet hμ₁U_lt.ne (1 : ℝ)
    have hf_ae : (f : M → ℝ) =ᵐ[μ₁] U.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
    have hf_nn : 0 ≤ᵐ[μ₁] (f : M → ℝ) := by
      filter_upwards [hf_ae] with z hz
      rw [hz]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) z
    have hP_le : (fun w ↦ ∫ z in (Ω₁ : Set M), p₁ w z t * f z ∂μ) ≤ᵐ[μ₁]
        (fun w ↦ ∫ z in (Ω₂ : Set M), p₂ w z t * (extendZeroLpOpens I h f) z ∂μ) := by
      have hmono := ae_restrict_of_ae_restrict_of_subset h
        (dirichletHeatSemigroup_mono_opens I hdim h hne₁ hne₂ hΩ₁ hΩ₂ ht.le hf_nn)
      have hker₂ := ae_restrict_of_ae_restrict_of_subset h
        (dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel I hdim Ω₂ hne₂ hΩ₂ ht
          (extendZeroLpOpens I h f))
      filter_upwards [dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel
          I hdim Ω₁ hne₁ hΩ₁ ht f,
        extendZeroLpOpens_ae_eq_restrict I h (dirichletHeatSemigroup I hdim Ω₁ hne₁ hΩ₁ t f),
        hmono, hker₂] with w h1 h2 h3 h4
      rw [← h1, ← h2, ← h4]; exact h3
    have hx_le : ∫ z in (Ω₁ : Set M), p₁ x z t * f z ∂μ ≤
        ∫ z in (Ω₂ : Set M), p₂ x z t * (extendZeroLpOpens I h f) z ∂μ :=
      (continuousOn_integral_domainHeatKernel_mul I hdim Ω₁ hne₁ hΩ₁ ht f).le_of_ae_le Ω₁.isOpen
        ((continuousOn_integral_domainHeatKernel_mul I hdim Ω₂ hne₂ hΩ₂ ht
          (extendZeroLpOpens I h f)).mono h)
        hP_le x hx
    have hI₁ : ∫ z in (Ω₁ : Set M), p₁ x z t * f z ∂μ = ∫ z in U, p₁ x z t ∂μ := by
      have hcongr : ∫ z in (Ω₁ : Set M), p₁ x z t * f z ∂μ =
          ∫ z in (Ω₁ : Set M), U.indicator (fun z ↦ p₁ x z t) z ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hf_ae] with z hz
        rw [hz]; by_cases hzU : z ∈ U <;> simp [hzU]
      rw [hcongr, setIntegral_indicator hU_open.measurableSet, inter_eq_right.mpr hU_sub₁]
    have hI₂ : ∫ z in (Ω₂ : Set M), p₂ x z t * (extendZeroLpOpens I h f) z ∂μ =
        ∫ z in U, p₂ x z t ∂μ := by
      have hf_ind : (extendZeroLpOpens I h f : M → ℝ) =ᵐ[μ₂] U.indicator (fun _ ↦ (1 : ℝ)) := by
        have h1 := extendZeroLpOpens_ae_eq I h f
        have h2 : ∀ᵐ z ∂μ₂, z ∈ (Ω₁ : Set M) → f z = U.indicator (fun _ ↦ (1 : ℝ)) z := by
          have hsub := ae_restrict_iff' Ω₁.isOpen.measurableSet |>.mp hf_ae
          exact ae_restrict_of_ae hsub
        filter_upwards [h1, h2] with z hz1 hz2
        rw [hz1]
        by_cases hz₁ : z ∈ (Ω₁ : Set M)
        · rw [indicator_of_mem hz₁, hz2 hz₁]
        · rw [indicator_of_notMem hz₁, indicator_of_notMem (fun hzU ↦ hz₁ (hU_sub₁ hzU))]
      have hcongr : ∫ z in (Ω₂ : Set M), p₂ x z t * (extendZeroLpOpens I h f) z ∂μ =
          ∫ z in (Ω₂ : Set M), U.indicator (fun z ↦ p₂ x z t) z ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hf_ind] with z hz
        rw [hz]; by_cases hzU : z ∈ U <;> simp [hzU]
      rw [hcongr, setIntegral_indicator hU_open.measurableSet, inter_eq_right.mpr hU_sub₂]
    have _ : IsFiniteMeasure μ₁ :=
      ⟨by simpa only [μ₁, Measure.restrict_apply_univ] using
        (measure_mono subset_closure).trans_lt hΩ₁.measure_lt_top⟩
    have _ : IsFiniteMeasure μ₂ :=
      ⟨by simpa only [μ₂, Measure.restrict_apply_univ] using
        (measure_mono subset_closure).trans_lt hΩ₂.measure_lt_top⟩
    have hΩ₁_int : IntegrableOn (fun z ↦ p₁ x z t) (Ω₁ : Set M) μ :=
      (memLp_domainHeatKernel_right I hdim Ω₁ hne₁ hΩ₁ hx ht).integrable one_le_two
    have hΩ₂_int : IntegrableOn (fun z ↦ p₂ x z t) (Ω₂ : Set M) μ :=
      (memLp_domainHeatKernel_right I hdim Ω₂ hne₂ hΩ₂ (h hx) ht).integrable one_le_two
    have hint₁ : IntegrableOn (fun z ↦ p₁ x z t) U μ := hΩ₁_int.mono_set hU_sub₁
    have hint₂ : IntegrableOn (fun z ↦ p₂ x z t) U μ := hΩ₂_int.mono_set hU_sub₂
    have hdiff_le : ∫ z in U, (p₁ x z t - p₂ x z t) ∂μ ≤ 0 := by
      rw [integral_sub hint₁ hint₂, ← hI₁, ← hI₂]; linarith
    exact (setIntegral_pos_of_ae_pos (hU_open.measure_pos μ ⟨y, hy, hlt⟩).ne' (hint₁.sub hint₂)
      (ae_restrict_of_forall_mem hU_open.measurableSet
        fun z hz ↦ sub_pos.mpr hz.2)).not_ge hdiff_le
  · rw [domainHeatKernel_eq_zero_of_not_mem I hdim Ω₁ hne₁ hΩ₁ hmem]
    exact domainHeatKernel_nonneg I hdim Ω₂ hne₂ hΩ₂ x y t

/-- For every `x ∈ M` and `t ∈ ℝ`, `y ↦ p_Ω(x, y, t)` is integrable on `Ω`. -/
theorem integrableOn_domainHeatKernel (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    (x : M) (t : ℝ) :
    IntegrableOn (fun y ↦ domainHeatKernel I hdim Ω hne hΩ x y t) (Ω : Set M)
      (riemannianVolume I M) := by
  by_cases h : x ∈ (Ω : Set M) ∧ 0 < t
  · have _ : IsFiniteMeasure ((riemannianVolume I M).restrict (Ω : Set M)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using
        (measure_mono subset_closure).trans_lt hΩ.measure_lt_top⟩
    exact (memLp_domainHeatKernel_right I hdim Ω hne hΩ h.1 h.2).integrable one_le_two
  · have hzero : (fun y ↦ domainHeatKernel I hdim Ω hne hΩ x y t) = 0 := funext fun y ↦
      domainHeatKernel_eq_zero_of_not_mem I hdim Ω hne hΩ fun h' ↦ h ⟨h'.1, h'.2.2⟩
    rw [hzero]
    exact integrableOn_zero

/-- For every `x ∈ M` and `t ∈ ℝ`, `y ↦ p_Ω(x, y, t)` is globally integrable on `M`. -/
theorem integrable_domainHeatKernel (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    (x : M) (t : ℝ) :
    Integrable (fun y ↦ domainHeatKernel I hdim Ω hne hΩ x y t) (riemannianVolume I M) := by
  have heq : (fun y ↦ domainHeatKernel I hdim Ω hne hΩ x y t) =
      (Ω : Set M).indicator (fun y ↦ domainHeatKernel I hdim Ω hne hΩ x y t) := by
    ext y
    by_cases hy : y ∈ (Ω : Set M)
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy,
        domainHeatKernel_eq_zero_of_not_mem I hdim Ω hne hΩ fun h ↦ hy h.2.1]
  rw [heq]
  exact (integrableOn_domainHeatKernel I hdim Ω hne hΩ x t).integrable_indicator
    Ω.isOpen.measurableSet

/-- Sub-Markovian mass bound: `∫_M p_Ω(x, y, t) dV(y) ≤ 1` for all `x ∈ M` and `t ∈ ℝ`. -/
theorem integral_domainHeatKernel_le_one (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    (x : M) (t : ℝ) :
    ∫ y, domainHeatKernel I hdim Ω hne hΩ x y t ∂riemannianVolume I M ≤ 1 := by
  by_cases h : x ∈ (Ω : Set M) ∧ 0 < t
  · obtain ⟨hx, ht⟩ := h
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    let μ := riemannianVolume I M
    let μΩ := μ.restrict (Ω : Set M)
    let f₁ := oneLpOpens I Ω hΩ
    have hf₁_le : ∀ᵐ y ∂μΩ, f₁ y ≤ 1 := by
      filter_upwards [oneLpOpens_ae_eq I Ω hΩ] with y hy; rw [hy]
    have hP_le : (fun z ↦ ∫ y in (Ω : Set M),
        domainHeatKernel I hdim Ω hne hΩ z y t * f₁ y ∂μ) ≤ᵐ[μΩ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [dirichletHeatSemigroup_le_const I hdim Ω hne hΩ ht.le zero_le_one hf₁_le,
        dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel I hdim Ω hne hΩ ht f₁] with z h1 h2
      rwa [← h2]
    have hx_le := (continuousOn_integral_domainHeatKernel_mul I hdim Ω hne hΩ ht f₁).le_of_ae_le
      Ω.isOpen continuousOn_const hP_le x hx
    rw [integral_domainHeatKernel_eq_setIntegral]
    refine (le_of_eq (integral_congr_ae ?_)).trans hx_le
    filter_upwards [oneLpOpens_ae_eq I Ω hΩ] with y hy
    rw [hy, mul_one]
  · have hzero : (fun y ↦ domainHeatKernel I hdim Ω hne hΩ x y t) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ domainHeatKernel_eq_zero_of_not_mem I hdim Ω hne hΩ fun h' ↦ h ⟨h'.1, h'.2.2⟩
    rw [hzero, integral_zero]
    exact zero_le_one

/-- Time antitonicity of the total heat-kernel mass: for `0 < s ≤ t`,
`∫_M p_Ω(x, y, t) dV(y) ≤ ∫_M p_Ω(x, y, s) dV(y)`. -/
theorem integral_domainHeatKernel_antitone (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    (x : M) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ∫ y, domainHeatKernel I hdim Ω hne hΩ x y t ∂riemannianVolume I M ≤
      ∫ y, domainHeatKernel I hdim Ω hne hΩ x y s ∂riemannianVolume I M := by
  by_cases hx : x ∈ (Ω : Set M)
  · let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    have ht : 0 < t := hs.trans_le hst
    have hsub : 0 ≤ t - s := sub_nonneg.mpr hst
    let μ := riemannianVolume I M
    let μΩ := μ.restrict (Ω : Set M)
    let f₁ := oneLpOpens I Ω hΩ
    have hf₁_le : ∀ᵐ y ∂μΩ, f₁ y ≤ 1 := by
      filter_upwards [oneLpOpens_ae_eq I Ω hΩ] with y hy; rw [hy]
    have hPsub_le : (dirichletHeatSemigroup I hdim Ω hne hΩ (t - s) f₁ : M → ℝ) ≤ᵐ[μΩ]
        (f₁ : M → ℝ) := by
      filter_upwards [dirichletHeatSemigroup_le_const I hdim Ω hne hΩ hsub zero_le_one hf₁_le,
        oneLpOpens_ae_eq I Ω hΩ] with y h1 h2
      rwa [h2]
    have hP_mono := dirichletHeatSemigroup_mono I hdim Ω hne hΩ hs.le hPsub_le
    rw [← dirichletHeatSemigroup_add I hdim Ω hne hΩ hs.le hsub f₁, add_sub_cancel] at hP_mono
    have hint_le : (fun z ↦ ∫ y in (Ω : Set M),
          domainHeatKernel I hdim Ω hne hΩ z y t * f₁ y ∂μ) ≤ᵐ[μΩ]
        (fun z ↦ ∫ y in (Ω : Set M),
          domainHeatKernel I hdim Ω hne hΩ z y s * f₁ y ∂μ) := by
      filter_upwards [dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel I hdim Ω hne hΩ ht f₁,
        dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel I hdim Ω hne hΩ hs f₁,
        hP_mono] with z h1 h2 h3
      rwa [← h1, ← h2]
    have hx_le := (continuousOn_integral_domainHeatKernel_mul I hdim Ω hne hΩ ht f₁).le_of_ae_le
      Ω.isOpen (continuousOn_integral_domainHeatKernel_mul I hdim Ω hne hΩ hs f₁) hint_le x hx
    rw [integral_domainHeatKernel_eq_setIntegral, integral_domainHeatKernel_eq_setIntegral]
    have heq_t : ∫ y in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ x y t ∂μ =
        ∫ y in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ x y t * f₁ y ∂μ :=
      integral_congr_ae <| (oneLpOpens_ae_eq I Ω hΩ).mono fun y hy ↦ by dsimp only; rw [hy, mul_one]
    have heq_s : ∫ y in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ x y s ∂μ =
        ∫ y in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ x y s * f₁ y ∂μ :=
      integral_congr_ae <| (oneLpOpens_ae_eq I Ω hΩ).mono fun y hy ↦ by dsimp only; rw [hy, mul_one]
    rw [heq_t, heq_s]
    exact hx_le
  · have hz₁ : (fun y ↦ domainHeatKernel I hdim Ω hne hΩ x y t) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ domainHeatKernel_eq_zero_of_not_mem I hdim Ω hne hΩ fun h' ↦ hx h'.1
    have hz₂ : (fun y ↦ domainHeatKernel I hdim Ω hne hΩ x y s) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ domainHeatKernel_eq_zero_of_not_mem I hdim Ω hne hΩ fun h' ↦ hx h'.1
    rw [hz₁, hz₂, integral_zero]

end BasicProperties

/-! ### Section 4: Dirac Initial Condition and Diagonal Strict Positivity -/

section DiracAndPositivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Dirac initial condition on `Ω`**: for any `x ∈ Ω` and `φ ∈ DomainSmoothCompact I Ω`,
`∫_Ω p_Ω(x, y, t) φ(y) dV(y) → φ(x)` as `t → 0⁺`. -/
theorem tendsto_integral_domainHeatKernel_mul (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {x : M} (hx : x ∈ (Ω : Set M)) (φ : DomainSmoothCompact I Ω) :
    Tendsto (fun t : ℝ ↦
        ∫ y in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ x y t * φ y ∂riemannianVolume I M)
      (𝓝[>] 0) (𝓝 (φ x)) := by
  obtain ⟨n, hdim'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hdim)
  let μ := riemannianVolume I M
  let μΩ := μ.restrict (Ω : Set M)
  obtain ⟨b, eig, u, φ_eig, _, _, _, hJu, hdir, _, _, _, _, _, hint_ser, hiter_ser⟩ :=
    exists_eigenbasis_domainHeatKernel I hdim Ω hne hΩ
  let ψ : ℕ → DomainSmoothCompact I Ω := fun i ↦ (negLaplaceSmoothCompact I)^[i] φ
  let f : ℕ → Lp ℝ 2 μΩ := fun i ↦ DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (ψ i))
  have hinner_f : ∀ i k, ⟪b k, f i⟫_ℝ = (eig k) ^ i * ⟪b k, f 0⟫_ℝ := by
    intro i; induction i with
    | zero => intro k; simp
    | succ i ih =>
      intro k
      have hstep : f (i + 1) =
          DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (negLaplaceSmoothCompact I (ψ i)))
            :=
        congrArg (fun g ↦ DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact g))
          (Function.iterate_succ_apply' (negLaplaceSmoothCompact I) i φ)
      calc ⟪b k, f (i + 1)⟫_ℝ
          = ⟪DomainH10.toLpRestrict I Ω (u k),
              DomainH10.toLpRestrict I Ω
                (DomainH10.ofSmoothCompact (negLaplaceSmoothCompact I (ψ i)))⟫_ℝ := by
              rw [hJu k, hstep]
        _ = DomainH10.dirichletForm (u k) (DomainH10.ofSmoothCompact (ψ i)) :=
              (dirichletForm_ofSmoothCompact_eq_inner_negLaplace I (u k) (ψ i)).symm
        _ = eig k * ⟪b k, f i⟫_ℝ := hdir k (DomainH10.ofSmoothCompact (ψ i))
        _ = (eig k) ^ (i + 1) * ⟪b k, f 0⟫_ℝ := by rw [ih k, pow_succ']; ring
  obtain ⟨r, hr, hbx, hclx⟩ := exists_chart_closedBall_in_open I hdim' Ω.isOpen hx
  obtain ⟨m, C, hC_nn, hC⟩ := exists_chart_iteratedFDeriv_bound_of_iteratedLaplace (I := I) hdim' x
    (half_pos hr) (half_lt_self hr) hbx 0
  let S : Set M := hkCoordFromEuc I hdim' x '' Metric.ball (hkCoordToEuc I hdim' x x) r
  have hS_sub : S ⊆ (Ω : Set M) := (Set.image_mono Metric.ball_subset_closedBall).trans hclx
  have hbound_tend : Tendsto (fun t : ℝ ↦ C * ∑ i ∈ Finset.range (m + 1),
      ‖dirichletHeatSemigroup I hdim Ω hne hΩ t (f i) - f i‖) (𝓝[>] 0) (𝓝 0) := by
    have hsum : Tendsto (fun t : ℝ ↦ ∑ i ∈ Finset.range (m + 1),
        ‖dirichletHeatSemigroup I hdim Ω hne hΩ t (f i) - f i‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.range (m + 1)) fun i _ ↦
          tendsto_iff_norm_sub_tendsto_zero.mp
            ((tendsto_dirichletHeatSemigroup_zero I hdim Ω hne hΩ (f i)).mono_left
              (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    simpa only [mul_zero] using hsum.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_tend
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  let u_t : M → ℝ := fun z ↦ ∫ y in (Ω : Set M),
    domainHeatKernel I hdim Ω hne hΩ z y t * f 0 y ∂μ
  have hut_x : ∫ y in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ x y t * φ y ∂μ = u_t x := by
    refine integral_congr_ae ?_
    filter_upwards [DomainH10.toLpRestrict_ofSmoothCompact_ae_eq φ] with y hy
    dsimp only [f, ψ]
    rw [Function.iterate_zero, id_eq, hy]
  have hut_sm : ContMDiffOn I 𝓘(ℝ) ∞ u_t (Ω : Set M) :=
    contMDiffOn_integral_domainHeatKernel_mul I hdim Ω hne hΩ ht (f 0)
  have hv_sm : ContMDiffOn I 𝓘(ℝ) ∞ (u_t - (φ : M → ℝ)) (Ω : Set M) :=
    hut_sm.sub φ.contMDiff.contMDiffOn
  have hest := hC Ω.isOpen hclx hv_sm (hkCoordToEuc I hdim' x x)
    (Metric.mem_closedBall_self (half_pos hr).le)
  rw [norm_iteratedFDeriv_zero, Function.comp_apply,
    hkCoordFromEuc_hkCoordToEuc hdim' (mem_chart_source H x), Pi.sub_apply] at hest
  rw [hut_x]
  refine hest.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hC_nn)
  have hiter_eq : ∀ z ∈ (Ω : Set M),
      ((fun g ↦ -laplaceBeltrami I g)^[i] u_t) z =
        ∫ y in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ z y t * f i y ∂μ := fun z hz ↦ by
    rw [(hiter_ser (f 0) ht i z hz).2, (hint_ser (f i) ht z hz).2]
    congr 1; ext k; rw [hinner_f i k]; ring
  have hae_diff : (fun z ↦ ((fun g ↦ -laplaceBeltrami I g)^[i] (u_t - (φ : M → ℝ))) z)
      =ᵐ[μΩ] (dirichletHeatSemigroup I hdim Ω hne hΩ t (f i) - f i : Lp ℝ 2 μΩ) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel I hdim Ω hne hΩ ht (f i),
      DomainH10.toLpRestrict_ofSmoothCompact_ae_eq (ψ i),
      Lp.coeFn_sub (dirichletHeatSemigroup I hdim Ω hne hΩ t (f i)) (f i)] with z hz hP hψ hsub
    rw [iterated_neg_laplaceBeltrami_sub I Ω.isOpen hut_sm φ.contMDiff.contMDiffOn i z hz,
      hiter_eq z hz, ← hP, ← coe_iter_negLaplaceSmoothCompact I φ i, ← hψ, hsub, Pi.sub_apply]
  let d : Lp ℝ 2 μΩ := dirichletHeatSemigroup I hdim Ω hne hΩ t (f i) - f i
  have hint_Ω : IntegrableOn
      (fun z ↦ (((fun g ↦ -laplaceBeltrami I g)^[i] (u_t - (φ : M → ℝ))) z) ^ 2) (Ω : Set M) μ :=
    ((Lp.memLp d).integrable_sq).congr (hae_diff.symm.mono fun z hz ↦ by dsimp only; rw [hz])
  have hsq_le : ∫ z in S, (((fun g ↦ -laplaceBeltrami I g)^[i] (u_t - (φ : M → ℝ))) z) ^ 2 ∂μ ≤
      ‖d‖ ^ 2 := by
    calc ∫ z in S, (((fun g ↦ -laplaceBeltrami I g)^[i] (u_t - (φ : M → ℝ))) z) ^ 2 ∂μ
        ≤ ∫ z in (Ω : Set M),
            (((fun g ↦ -laplaceBeltrami I g)^[i] (u_t - (φ : M → ℝ))) z) ^ 2 ∂μ :=
          setIntegral_mono_set hint_Ω (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall hS_sub)
      _ = ∫ z in (Ω : Set M), inner ℝ (d z) (d z) ∂μ :=
          integral_congr_ae (hae_diff.mono fun z hz ↦ by
            dsimp only at hz ⊢; rw [hz, RCLike.inner_apply, conj_trivial, sq])
      _ = ‖d‖ ^ 2 := by rw [← L2.inner_def, real_inner_self_eq_norm_sq]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (norm_nonneg d))

/-- Strict positivity on the spatial diagonal: `0 < p_Ω(x, x, t)` for all `x ∈ Ω` and `t > 0`. -/
theorem domainHeatKernel_diag_pos (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {x : M} (hx : x ∈ (Ω : Set M)) {t : ℝ} (ht : 0 < t) :
    0 < domainHeatKernel I hdim Ω hne hΩ x x t := by
  refine lt_of_le_of_ne (domainHeatKernel_diag_nonneg I hdim Ω hne hΩ x t) ?_
  intro h0
  obtain ⟨b, eig, _, φ, _, _, _, _, _, _, _, _, _, hkern, hint_ser, _⟩ :=
    exists_eigenbasis_domainHeatKernel I hdim Ω hne hΩ
  obtain ⟨hsumm, heq⟩ := hkern x hx x hx ht
  have htsum0 : ∑' k : ℕ, Real.exp (-eig k * t) * φ k x * φ k x = 0 := heq.symm.trans h0.symm
  have hterm_nn : ∀ k : ℕ, 0 ≤ Real.exp (-eig k * t) * φ k x * φ k x := fun k ↦ by
    rw [mul_assoc]; exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)
  have hterm0 : ∀ k : ℕ, Real.exp (-eig k * t) * φ k x * φ k x = 0 := fun k ↦
    le_antisymm ((hsumm.le_tsum k fun j _ ↦ hterm_nn j).trans_eq htsum0) (hterm_nn k)
  have hφ0 : ∀ k : ℕ, φ k x = 0 := fun k ↦ by
    have hk := hterm0 k
    rw [mul_assoc] at hk
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left (Real.exp_pos _).ne')
  obtain ⟨χ, _, hχx⟩ := exists_domainSmoothCompact_bump_at I Ω hx
  let f := DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact χ)
  have hall0 : ∀ s : ℝ, 0 < s →
      ∫ y in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ x y s * χ y ∂riemannianVolume I M =
        0 := fun s hs ↦ by
    have hcongr : ∫ y in (Ω : Set M),
          domainHeatKernel I hdim Ω hne hΩ x y s * χ y ∂riemannianVolume I M =
        ∫ y in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ x y s * f y ∂riemannianVolume I M :=
      integral_congr_ae <| (DomainH10.toLpRestrict_ofSmoothCompact_ae_eq χ).mono fun y hy ↦ by
        dsimp only; rw [hy]
    rw [hcongr, (hint_ser f hs x hx).2]
    simp [hφ0]
  have htend0 : Tendsto (fun s : ℝ ↦
      ∫ y in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ x y s * χ y ∂riemannianVolume I M)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' <|
      Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hall0 s hs).symm
  have h10 : (0 : ℝ) = 1 :=
    (tendsto_nhds_unique htend0 (tendsto_integral_domainHeatKernel_mul I hdim Ω hne hΩ hx χ)).trans
      hχx
  exact zero_ne_one h10

end DiracAndPositivity

/-! ### Section 5: Pointwise Laplace Transform and Dodziuk Domain Minimality -/

section LaplaceAndMinimality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Pointwise Laplace transform of the Dirichlet heat kernel**: for every `λ > 0` and `x ∈ M`,
`∫_{0}^{∞} e^{-λ t} (∫_M p_Ω(x, y, t) dV(y)) dt = smoothDirichletResolventOne ... x`. -/
theorem integral_exp_mul_integral_domainHeatKernel (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {lam : ℝ} (hlam : 0 < lam) (x : M) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
        (∫ y, domainHeatKernel I hdim Ω hne hΩ x y t ∂riemannianVolume I M) =
      smoothDirichletResolventOne I hdim Ω hΩ hlam x := by
  by_cases hx : x ∈ (Ω : Set M)
  · let μ := riemannianVolume I M
    let μΩ := μ.restrict (Ω : Set M)
    have _ : IsFiniteMeasure μΩ :=
      ⟨by simpa only [μΩ, Measure.restrict_apply_univ] using
        (measure_mono subset_closure).trans_lt hΩ.measure_lt_top⟩
    let f₁ := oneLpOpens I Ω hΩ
    let u : M → ℝ → ℝ := fun z t ↦ ∫ y, domainHeatKernel I hdim Ω hne hΩ z y t ∂μ
    have hu_nn : ∀ z t, 0 ≤ u z t := fun z t ↦
      integral_nonneg fun y ↦ domainHeatKernel_nonneg I hdim Ω hne hΩ z y t
    have hu_le : ∀ z t, u z t ≤ 1 := fun z t ↦
      integral_domainHeatKernel_le_one I hdim Ω hne hΩ z t
    have hu_eq_f₁ : ∀ z t, u z t =
        ∫ y in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ z y t * f₁ y ∂μ := fun z t ↦ by
      dsimp only [u]
      rw [integral_domainHeatKernel_eq_setIntegral]
      exact integral_congr_ae <| (oneLpOpens_ae_eq I Ω hΩ).mono fun y hy ↦ by
        dsimp only; rw [hy, mul_one]
    obtain ⟨b, eig, _, φ, _, _, _, _, _, _, hφ_sm, _, _, _, hint_ser, _⟩ :=
      exists_eigenbasis_domainHeatKernel I hdim Ω hne hΩ
    let S : ℕ → ℝ × M → ℝ := fun N p ↦
      ∑ k ∈ Finset.range N, Real.exp (-eig k * p.1) * ⟪b k, f₁⟫_ℝ * φ k p.2
    have hS_cont : ∀ N, ContinuousOn (S N) (Ioi (0 : ℝ) ×ˢ (Ω : Set M)) := fun N ↦
      continuousOn_finsetSum (Finset.range N) fun k _ ↦
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
          continuousOn_const).mul ((hφ_sm k).continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2)
    have hS_lim : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (Ω : Set M),
        Tendsto (fun N ↦ S N p) atTop (𝓝 (u p.2 p.1)) := by
      rintro ⟨t, z⟩ ⟨ht, hz⟩
      rw [hu_eq_f₁ z t, (hint_ser f₁ ht z hz).2]
      exact (hint_ser f₁ ht z hz).1.hasSum.tendsto_sum_nat
    have hu_meas_prod : AEStronglyMeasurable (fun p : ℝ × M ↦ u p.2 p.1)
        ((volume.restrict (Ioi (0 : ℝ))).prod μΩ) := by
      have hmeas_S : ∀ N, AEStronglyMeasurable (S N)
          ((volume.restrict (Ioi (0 : ℝ))).prod μΩ) := fun N ↦ by
        rw [Measure.prod_restrict]
        exact (hS_cont N).aestronglyMeasurable (measurableSet_Ioi.prod Ω.isOpen.measurableSet)
      refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_S ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod Ω.isOpen.measurableSet)] with p hp
      exact hS_lim p hp
    have hu_meas_t : ∀ z ∈ (Ω : Set M),
        AEStronglyMeasurable (fun t ↦ u z t) (volume.restrict (Ioi (0 : ℝ))) := fun z hz ↦ by
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N (t : ℝ) ↦ S N (t, z))
        (fun N ↦ ?_) ?_
      · exact ((hS_cont N).comp (continuousOn_id.prodMk continuousOn_const)
          fun t ht ↦ ⟨ht, hz⟩).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hS_lim (t, z) ⟨ht, hz⟩
    let L : M → ℝ := fun z ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * u z t
    have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t)) (Ioi (0 : ℝ)) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0
    have hL_cont : ContinuousOn L (Ω : Set M) := by
      refine MeasureTheory.continuousOn_of_dominated
        (F := fun z t ↦ Real.exp (-lam * t) * u z t) (bound := fun t ↦ Real.exp (-lam * t))
        (fun z hz ↦ ?_) (fun z _ ↦ Filter.Eventually.of_forall fun t ↦ ?_) hexp_int ?_
      · exact (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).aestronglyMeasurable.mul (hu_meas_t z hz)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hu_nn z t)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (hu_le z t)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hcont_u : ContinuousOn (fun z ↦ u z t) (Ω : Set M) :=
          (continuousOn_integral_domainHeatKernel_mul I hdim Ω hne hΩ ht f₁).congr fun z _ ↦
            hu_eq_f₁ z t
        exact continuousOn_const.mul hcont_u
    have hL_bd : ∀ z, ‖L z‖ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) := fun z ↦ by
      have hnn : 0 ≤ L z := integral_nonneg fun t ↦ mul_nonneg (Real.exp_pos _).le (hu_nn z t)
      rw [Real.norm_of_nonneg hnn]
      by_cases hz : z ∈ (Ω : Set M)
      · have hint_z : IntegrableOn (fun t ↦ Real.exp (-lam * t) * u z t) (Ioi (0 : ℝ)) volume := by
          refine hexp_int.mono'
            ((Real.continuous_exp.comp
              (continuous_const.mul continuous_id)).aestronglyMeasurable.mul (hu_meas_t z hz))
            (Filter.Eventually.of_forall fun t ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hu_nn z t)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (hu_le z t)
        exact integral_mono hint_z hexp_int fun t ↦
          mul_le_of_le_one_right (Real.exp_pos _).le (hu_le z t)
      · have hu0 : ∀ t, u z t = 0 := fun t ↦ by
          dsimp only [u]
          have h0 : (fun y ↦ domainHeatKernel I hdim Ω hne hΩ z y t) = fun _ ↦ (0 : ℝ) :=
            funext fun y ↦ domainHeatKernel_eq_zero_of_not_mem I hdim Ω hne hΩ fun h' ↦ hz h'.1
          rw [h0, integral_zero]
        have hL0 : L z = 0 := by simp [L, hu0]
        rw [hL0]
        exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hL_memLp : MemLp L 2 μΩ :=
      MemLp.of_bound (hL_cont.aestronglyMeasurable Ω.isOpen.measurableSet)
        (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t)) (Filter.Eventually.of_forall hL_bd)
    let LLp : Lp ℝ 2 μΩ := hL_memLp.toLp L
    have hL_eq_res : LLp = dirichletResolventL2 I Ω hlam f₁ := by
      refine ext_inner_right ℝ fun g ↦ ?_
      have hF_meas : AEStronglyMeasurable
          (fun p : ℝ × M ↦ Real.exp (-lam * p.1) * u p.2 p.1 * g p.2)
          ((volume.restrict (Ioi (0 : ℝ))).prod μΩ) :=
        (((Real.continuous_exp.comp
          (continuous_const.mul continuous_fst)).aestronglyMeasurable.mul hu_meas_prod).mul
          ((Lp.aestronglyMeasurable g).comp_snd))
      have hF_dom : Integrable (fun p : ℝ × M ↦ Real.exp (-lam * p.1) * |g p.2|)
          ((volume.restrict (Ioi (0 : ℝ))).prod μΩ) :=
        hexp_int.mul_prod ((Lp.memLp g).integrable one_le_two).abs
      have hF_int : Integrable (fun p : ℝ × M ↦ Real.exp (-lam * p.1) * u p.2 p.1 * g p.2)
          ((volume.restrict (Ioi (0 : ℝ))).prod μΩ) := by
        refine hF_dom.mono' hF_meas (Filter.Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (hu_nn p.2 p.1)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (Real.exp_pos _).le (hu_le p.2 p.1)) (abs_nonneg _)
      have hswap := MeasureTheory.integral_integral_swap
        (f := fun (t : ℝ) (z : M) ↦ Real.exp (-lam * t) * u z t * g z) hF_int
      have hlhs : ⟪LLp, g⟫_ℝ = ∫ z in (Ω : Set M), L z * g z ∂μ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hL_memLp.coeFn_toLp] with z hz
        rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]
      have hlhs2 : ∫ z in (Ω : Set M), L z * g z ∂μ =
          ∫ z in (Ω : Set M), ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * u z t * g z ∂volume ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ (integral_mul_const _ _).symm)
      have hrhs : ∫ t in Ioi (0 : ℝ), ∫ z in (Ω : Set M),
            Real.exp (-lam * t) * u z t * g z ∂μ =
          ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
            ⟪dirichletHeatSemigroup I hdim Ω hne hΩ t f₁, g⟫_ℝ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have hmul : (fun z ↦ Real.exp (-lam * t) * u z t * g z) =
            fun z ↦ Real.exp (-lam * t) * (u z t * g z) := funext fun z ↦ mul_assoc _ _ _
        rw [hmul, integral_const_mul, L2.inner_def]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel I hdim Ω hne hΩ ht
          f₁] with z hz
        rw [hu_eq_f₁ z t, ← hz, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hlhs, hlhs2, ← hswap, hrhs,
        integral_exp_mul_inner_dirichletHeatSemigroup I hdim Ω hne hΩ hlam f₁ g]
    have hae : (dirichletResolventL2 I Ω hlam f₁ : M → ℝ) =ᵐ[μΩ] L := by
      rw [← hL_eq_res]; exact hL_memLp.coeFn_toLp
    exact smoothDirichletResolventOne_eq_of_ae_eq I hdim Ω hΩ hlam hL_cont hae x hx
  · rw [smoothDirichletResolventOne_eq_zero_of_notMem I hdim Ω hΩ hlam hx]
    have hzero : ∀ t, ∫ y, domainHeatKernel I hdim Ω hne hΩ x y t ∂riemannianVolume I M = 0 :=
      fun t ↦ by
        have hz : (fun y ↦ domainHeatKernel I hdim Ω hne hΩ x y t) = fun _ ↦ (0 : ℝ) :=
          funext fun y ↦ domainHeatKernel_eq_zero_of_not_mem I hdim Ω hne hΩ fun h' ↦ hx h'.1
        rw [hz, integral_zero]
    simp [hzero]

/-- **Dodziuk domain minimality**: the Dirichlet heat kernel `p_Ω` is bounded above by any smooth,
strictly positive, symmetric fundamental solution `q` of the heat equation on `(M, g)`. -/
theorem domainHeatKernel_le_of_fundamental_solution (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens M) (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {q : M → M → ℝ → ℝ}
    (hq_smooth : ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : (M × M) × ℝ ↦ q p.1.1 p.1.2 p.2)
      ((Set.univ ×ˢ Set.univ) ×ˢ Set.Ioi (0 : ℝ)))
    (hq_pos : ∀ x y t, 0 < t → 0 < q x y t)
    (hq_symm : ∀ x y t, 0 < t → q x y t = q y x t)
    (hq_heat : ∀ x y t, 0 < t →
      deriv (fun s ↦ q x y s) t = laplaceBeltrami I (fun z ↦ q z y t) x)
    (hq_dirac : ∀ x : M, ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ ↦ ∫ y, q x y t * φ y ∂riemannianVolume I M) (𝓝[>] 0) (𝓝 (φ x)))
    (x y : M) {t : ℝ} (ht : 0 < t) :
    domainHeatKernel I hdim Ω hne hΩ x y t ≤ q x y t := by
  by_cases hmem : x ∈ (Ω : Set M) ∧ y ∈ (Ω : Set M)
  · obtain ⟨hx, hy⟩ := hmem
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    let μ := riemannianVolume I M
    let μΩ := μ.restrict (Ω : Set M)
    obtain ⟨χ, hχ01, hχy⟩ := exists_domainSmoothCompact_bump_at I Ω hy
    have hqy_smooth : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ ↦ q p.1 y p.2)
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
      hq_smooth.comp ((contMDiffOn_fst.prodMk contMDiffOn_const).prodMk contMDiffOn_snd)
        fun p hp ↦ ⟨⟨mem_univ p.1, mem_univ y⟩, hp.2⟩
    let ψ : M → ℝ := fun z ↦ domainHeatKernel I hdim Ω hne hΩ x z t * χ z
    have hψ_sm : ContMDiff I 𝓘(ℝ) ∞ ψ := by
      intro z
      by_cases hz : z ∈ (Ω : Set M)
      · have hp_at : ContMDiffAt I 𝓘(ℝ) ∞
            (fun w ↦ domainHeatKernel I hdim Ω hne hΩ x w t) z :=
          ((contMDiffOn_domainHeatKernel I hdim Ω hne hΩ).contMDiffAt
            (((Ω.isOpen.prod Ω.isOpen).prod isOpen_Ioi).mem_nhds
              ⟨⟨hx, hz⟩, Set.mem_Ioi.mpr ht⟩)).comp z
            ((contMDiffAt_const.prodMk contMDiffAt_id).prodMk contMDiffAt_const)
        exact hp_at.mul χ.contMDiff.contMDiffAt
      · have hnot : z ∉ tsupport (χ : M → ℝ) := fun h ↦ hz (χ.tsupport_subset h)
        refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport (χ : M → ℝ)).isOpen_compl.mem_nhds hnot] with w hw
        dsimp only [ψ]
        rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
    have hψ_cs : HasCompactSupport ψ := χ.hasCompactSupport.mul_left
    have hstep : ∀ ε : ℝ, 0 < ε →
        ∫ z, q y z ε * ψ z ∂μ ≤ q x y (t + ε) := fun ε hε ↦ by
      have hqε_sm : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ q z y ε) :=
        hqy_smooth.comp_contMDiff (contMDiff_id.prodMk contMDiff_const)
          fun z ↦ ⟨mem_univ z, hε⟩
      let fε : DomainSmoothCompact I Ω :=
        DomainSmoothCompact.mk ⟨fun z ↦ χ z * q z y ε, χ.contMDiff.mul hqε_sm⟩
          χ.hasCompactSupport.mul_right (tsupport_mul_subset_left.trans χ.tsupport_subset)
      have hfε_apply : ∀ z, fε z = χ z * q z y ε := fun z ↦
        congrFun (DomainSmoothCompact.coe_mk ⟨fun z ↦ χ z * q z y ε, χ.contMDiff.mul hqε_sm⟩ _ _) z
      have hfε_le : ∀ z, fε z ≤ q z y ε := fun z ↦ by
        rw [hfε_apply z]
        exact mul_le_of_le_one_left (hq_pos z y ε hε).le (hχ01 z).2
      have hcmp := dirichletHeatSemigroup_le_of_heat_eq I hdim Ω hne hΩ hqy_smooth
        (fun z s hs ↦ hq_pos z y s hs) (fun z s hs ↦ hq_heat z y s hs) hε fε hfε_le ht
      have hae : (fun w ↦ ∫ z in (Ω : Set M),
            domainHeatKernel I hdim Ω hne hΩ w z t *
              (DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact fε)) z ∂μ) ≤ᵐ[μΩ]
          fun w ↦ q w y (t + ε) := by
        filter_upwards [dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel I hdim Ω hne hΩ ht
          (DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact fε)), hcmp] with w h1 h2
        rwa [← h1]
      have hqtε_cont : ContinuousOn (fun w ↦ q w y (t + ε)) (Ω : Set M) :=
        (hqy_smooth.comp_contMDiff (contMDiff_id.prodMk contMDiff_const)
          fun w ↦ ⟨mem_univ w, Set.mem_Ioi.mpr (by linarith)⟩).continuous.continuousOn
      have hx_le := (continuousOn_integral_domainHeatKernel_mul I hdim Ω hne hΩ ht
          (DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact fε))).le_of_ae_le
        Ω.isOpen hqtε_cont hae x hx
      have heq_int : ∫ z, q y z ε * ψ z ∂μ =
          ∫ z in (Ω : Set M), domainHeatKernel I hdim Ω hne hΩ x z t *
            (DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact fε)) z ∂μ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set M)) fun z hz ↦ by
          simp [ψ, χ.eq_zero_of_notMem hz]]
        refine integral_congr_ae ?_
        filter_upwards [DomainH10.toLpRestrict_ofSmoothCompact_ae_eq fε] with z hz
        rw [hz, hfε_apply z]
        dsimp only [ψ]
        rw [hq_symm z y ε hε]; ring
      rw [heq_int]
      exact hx_le
    have hlhs_tend : Tendsto (fun ε : ℝ ↦ ∫ z, q y z ε * ψ z ∂μ) (𝓝[>] 0)
        (𝓝 (domainHeatKernel I hdim Ω hne hΩ x y t)) := by
      simpa only [ψ, hχy, mul_one] using hq_dirac y ψ hψ_sm hψ_cs
    have hrhs_tend : Tendsto (fun ε : ℝ ↦ q x y (t + ε)) (𝓝[>] 0) (𝓝 (q x y t)) := by
      have hqt_cont : ContinuousAt (fun s ↦ q x y s) t :=
        ((hqy_smooth.comp (s := Set.Ioi (0 : ℝ)) (contMDiffOn_const.prodMk contMDiffOn_id)
          fun s hs ↦ ⟨mem_univ x, hs⟩).continuousOn).continuousAt (isOpen_Ioi.mem_nhds ht)
      have hadd : Tendsto (fun ε : ℝ ↦ t + ε) (𝓝[>] 0) (𝓝 t) := by
        simpa only [add_zero] using
          ((continuous_const_add t).continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
      exact hqt_cont.tendsto.comp hadd
    exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hstep ε hε)
  · rw [domainHeatKernel_eq_zero_of_not_mem I hdim Ω hne hΩ fun h ↦ hmem ⟨h.1, h.2.1⟩]
    exact (hq_pos x y t ht).le

end LaplaceAndMinimality

end PaperLib.RiemannianGeometry
