/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.BruhatFunction
import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin.OneDim
import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin.LieChart
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Lie.Exponential.Basic
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.MeasureTheory.Group.Convolution.OpenSubgroup

/-!
# Dixmier–Malliavin Factorization on Lie Groups and Elementary Bruhat Functions

This module establishes the smooth convolution factorization theorem for smooth compactly supported
functions on Hausdorff real Lie groups and lifts it across compact normal kernels to elementary
Bruhat test functions on arbitrary locally compact Hausdorff topological groups.

## Main results

- `TopologicalGroup.exists_smoothCompactlySupported_conv_factorization`: on every $d$-dimensional
  Hausdorff smooth real Lie group $L$ with Borel left Haar measure $\mu$, every
  $F \in C_c^\infty(L, \mathbb{C})$ is a finite sum of Haar convolutions of elements of
  $C_c^\infty(L, \mathbb{C})$.
- `TopologicalGroup.exists_elementaryBruhatSmooth_conv_factorization`: on every locally compact
  Hausdorff Borel topological group $G$ with left Haar measure $\mu$, every elementary Bruhat
  smooth function $f$ is a finite sum of Haar convolutions of elementary Bruhat smooth functions.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Manifold Pointwise

namespace TopologicalGroup

section FactorizationProof

universe u

/-! ### Part A: Directional Lie derivatives along one-parameter subgroups -/

private lemma isTopologicalGroup_of_lieGroup (d : ℕ) {L : Type u} [Group L] [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) L] [LieGroup (𝓡 d) ∞ L] : IsTopologicalGroup L :=
  { continuous_mul := (contMDiff_mul (𝓡 d) ∞).continuous
    continuous_inv := (contMDiff_inv (𝓡 d) ∞).continuous }

section LieDeriv

variable {d : ℕ} {L : Type u} [Group L] [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) L] [LieGroup (𝓡 d) ∞ L] [T2Space L]

private lemma continuous_lieExp_neg_smul (X : LeftInvariantDerivation (𝓡 d) L) :
    Continuous (fun t : ℝ ↦ lieExp (-t • X)) := by
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) L) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  exact (contMDiff_lieExp (I := 𝓡 d) (G := L)).continuous.comp
    (continuous_id.neg.smul continuous_const)

private def derivExp (X : LeftInvariantDerivation (𝓡 d) L) (F : L → ℂ) (x : L) : ℂ :=
  deriv (fun t : ℝ ↦ F (lieExp (-t • X) * x)) 0

private def negSqDerivExp (X : LeftInvariantDerivation (𝓡 d) L) (F : L → ℂ) (x : L) : ℂ :=
  -(derivExp X (derivExp X F) x)

private lemma contDiff_curve_lieExp (X : LeftInvariantDerivation (𝓡 d) L) {F : L → ℂ}
    (hF : ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ F) (x : L) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ F (lieExp (-t • X) * x)) := by
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) L) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, LeftInvariantDerivation (𝓡 d) L) ∞ (fun t : ℝ ↦ -t • X) :=
    (contDiff_id.neg.smul contDiff_const).contMDiff
  have h2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ (fun t : ℝ ↦ lieExp (-t • X) * x) :=
    ((contMDiff_lieExp (I := 𝓡 d) (G := L)).comp h1).mul contMDiff_const
  exact contMDiff_iff_contDiff.mp (hF.comp h2)

private lemma contMDiff_derivExp (X : LeftInvariantDerivation (𝓡 d) L) {F : L → ℂ}
    (hF : ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ F) :
    ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ (derivExp X F) := by
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) L) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let E := EuclideanSpace ℝ (Fin d)
  intro x₀
  let e := chartAt E x₀
  let g : ℝ × E → ℂ := fun p ↦ F (lieExp (-p.1 • X) * e.symm p.2)
  have hg_md : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℂ) ∞ g (Set.univ ×ˢ e.target) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, LeftInvariantDerivation (𝓡 d) L) ∞
        (fun p : ℝ × E ↦ -p.1 • X) :=
      (contDiff_fst.neg.smul contDiff_const).contMDiff
    have h2 : ContMDiff 𝓘(ℝ, ℝ × E) (𝓡 d) ∞ (fun p : ℝ × E ↦ lieExp (-p.1 • X)) :=
      (contMDiff_lieExp (I := 𝓡 d) (G := L)).comp h1
    have h3 : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓡 d) ∞ (fun p : ℝ × E ↦ e.symm p.2)
        (Set.univ ×ˢ e.target) :=
      (contMDiffOn_chart_symm (I := 𝓡 d) (x := x₀)).comp
        (contDiff_snd.contMDiff.contMDiffOn) (fun p hp ↦ hp.2)
    exact (hF.contMDiffOn (s := Set.univ)).comp (h2.contMDiffOn.mul h3) (fun _ _ ↦ Set.mem_univ _)
  have hg_cd : ContDiffOn ℝ ∞ g (Set.univ ×ˢ e.target) := contMDiffOn_iff_contDiffOn.mp hg_md
  have hopen : IsOpen (Set.univ ×ˢ e.target : Set (ℝ × E)) := isOpen_univ.prod e.open_target
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ g) (Set.univ ×ˢ e.target) :=
    hg_cd.fderiv_of_isOpen hopen (by simp)
  let w : E → ℂ := fun u ↦ fderiv ℝ g (0, u) ((1 : ℝ), (0 : E))
  have hw_cd : ContDiffOn ℝ ∞ w e.target := by
    have hpair : ContDiffOn ℝ ∞ (fun u : E ↦ ((0 : ℝ), u)) e.target :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have hcomp : ContDiffOn ℝ ∞ (fun u : E ↦ fderiv ℝ g (0, u)) e.target :=
      hfd_cd.comp hpair fun u hu ↦ ⟨Set.mem_univ 0, hu⟩
    exact ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : E))).contDiff.contDiffOn).comp
      hcomp fun _ _ ↦ Set.mem_univ _
  have hw_eq : ∀ u ∈ e.target, derivExp X F (e.symm u) = w u := by
    intro u hu
    have hdiff : DifferentiableAt ℝ g (0, u) :=
      (hg_cd.contDiffAt (hopen.mem_nhds ⟨Set.mem_univ 0, hu⟩)).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ ↦ (t, u)) ((1 : ℝ), (0 : E)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) u)
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt 0 hline
    exact hcomp.deriv
  have hmd_on : ContMDiffOn (𝓡 d) 𝓘(ℝ, ℂ) ∞ (w ∘ e) e.source :=
    (contMDiffOn_iff_contDiffOn.mpr hw_cd).comp
      (contMDiffOn_chart (I := 𝓡 d) (x := x₀)) (fun x hx ↦ e.map_source hx)
  have hev : derivExp X F =ᶠ[𝓝 x₀] w ∘ e :=
    Filter.eventually_of_mem (e.open_source.mem_nhds (mem_chart_source E x₀)) fun x hx ↦ by
      change derivExp X F x = w (e x)
      rw [← hw_eq (e x) (e.map_source hx), e.left_inv hx]
  exact (hmd_on.contMDiffAt (e.open_source.mem_nhds (mem_chart_source E x₀))).congr_of_eventuallyEq
    hev

private lemma tsupport_derivExp_subset (X : LeftInvariantDerivation (𝓡 d) L) (F : L → ℂ) :
    tsupport (derivExp X F) ⊆ tsupport F := by
  have _ : IsTopologicalGroup L := isTopologicalGroup_of_lieGroup d
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  by_contra hnot
  have hF0 : F =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hcurve_cont : Continuous (fun t : ℝ ↦ lieExp (-t • X) * x) :=
    (continuous_lieExp_neg_smul X).mul continuous_const
  have hcurve0 : (fun t : ℝ ↦ F (lieExp (-t • X) * x)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    have h0 : lieExp (-(0 : ℝ) • X) * x = x := by simp
    exact hcurve_cont.continuousAt.eventually (h0.symm ▸ hF0)
  have hd0 : derivExp X F x = 0 := by
    change deriv (fun t : ℝ ↦ F (lieExp (-t • X) * x)) 0 = 0
    rw [hcurve0.deriv_eq]
    change deriv (fun _ : ℝ ↦ (0 : ℂ)) 0 = 0
    exact deriv_const 0 (0 : ℂ)
  exact hx hd0

private lemma contMDiff_iterate_negSqDerivExp (X : LeftInvariantDerivation (𝓡 d) L) {F : L → ℂ}
    (hF : ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ F) :
    ∀ k : ℕ, ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ ((negSqDerivExp X)^[k] F)
  | 0 => hF
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (contMDiff_derivExp X (contMDiff_derivExp X
      (contMDiff_iterate_negSqDerivExp X hF k))).neg

private lemma tsupport_iterate_negSqDerivExp_subset (X : LeftInvariantDerivation (𝓡 d) L)
    (F : L → ℂ) :
    ∀ k : ℕ, tsupport ((negSqDerivExp X)^[k] F) ⊆ tsupport F
  | 0 => Subset.rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have hneg : tsupport (negSqDerivExp X ((negSqDerivExp X)^[k] F)) ⊆
        tsupport (derivExp X (derivExp X ((negSqDerivExp X)^[k] F))) := by
      refine closure_minimal ?_ isClosed_closure
      intro x hx
      refine subset_tsupport _ fun h0 ↦ hx ?_
      change -(derivExp X (derivExp X ((negSqDerivExp X)^[k] F)) x) = 0
      simp [h0]
    exact hneg.trans ((tsupport_derivExp_subset X _).trans
      ((tsupport_derivExp_subset X _).trans (tsupport_iterate_negSqDerivExp_subset X F k)))

private lemma hasCompactSupport_iterate_negSqDerivExp (X : LeftInvariantDerivation (𝓡 d) L)
    {F : L → ℂ} (hF_supp : HasCompactSupport F) (k : ℕ) :
    HasCompactSupport ((negSqDerivExp X)^[k] F) :=
  HasCompactSupport.of_support_subset_isCompact hF_supp
    ((subset_tsupport _).trans (tsupport_iterate_negSqDerivExp_subset X F k))

private lemma deriv_curve_lieExp (X : LeftInvariantDerivation (𝓡 d) L) (F : L → ℂ) (x : L)
    (t : ℝ) :
    deriv (fun s : ℝ ↦ F (lieExp (-s • X) * x)) t = derivExp X F (lieExp (-t • X) * x) := by
  have hshift := deriv_comp_add_const (fun s : ℝ ↦ F (lieExp (-s • X) * x)) t (0 : ℝ)
  rw [zero_add] at hshift
  rw [← hshift]
  change deriv (fun s : ℝ ↦ F (lieExp (-(s + t) • X) * x)) 0 =
    deriv (fun s : ℝ ↦ F (lieExp (-s • X) * (lieExp (-t • X) * x))) 0
  congr 1 with s
  have hsmul : -(s + t) • X = (-s + -t) • X := by rw [neg_add]
  rw [hsmul, lieExp_add_smul, mul_assoc]

private lemma iteratedDeriv_curve_lieExp (X : LeftInvariantDerivation (𝓡 d) L) (F : L → ℂ)
    (x : L) :
    ∀ m : ℕ, ∀ t : ℝ,
      iteratedDeriv m (fun s : ℝ ↦ F (lieExp (-s • X) * x)) t =
        (derivExp X)^[m] F (lieExp (-t • X) * x)
  | 0, t => by simp
  | m + 1, t => by
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hfun : iteratedDeriv m (fun s : ℝ ↦ F (lieExp (-s • X) * x)) =
        fun s : ℝ ↦ (derivExp X)^[m] F (lieExp (-s • X) * x) :=
      funext (iteratedDeriv_curve_lieExp X F x m)
    rw [hfun]
    exact deriv_curve_lieExp X ((derivExp X)^[m] F) x t

private lemma iterate_derivExp_two_mul (X : LeftInvariantDerivation (𝓡 d) L) (F : L → ℂ) :
    ∀ k : ℕ, ∀ x : L,
      (derivExp X)^[2 * k] F x = (-1 : ℂ) ^ k * (negSqDerivExp X)^[k] F x
  | 0, x => by simp
  | k + 1, x => by
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h2, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    have hih : (derivExp X)^[2 * k] F = fun y ↦ (-1 : ℂ) ^ k * (negSqDerivExp X)^[k] F y :=
      funext (iterate_derivExp_two_mul X F k)
    rw [hih]
    have hconst : ∀ (c : ℂ) (G : L → ℂ),
        derivExp X (fun y ↦ c * G y) = fun y ↦ c * derivExp X G y := by
      intro c G
      ext y
      change deriv (fun t : ℝ ↦ c * G (lieExp (-t • X) * y)) 0 = c * derivExp X G y
      rw [deriv_const_mul_field]
      rfl
    rw [hconst, hconst]
    change (-1 : ℂ) ^ k * derivExp X (derivExp X ((negSqDerivExp X)^[k] F)) x =
      (-1 : ℂ) ^ (k + 1) * -(derivExp X (derivExp X ((negSqDerivExp X)^[k] F)) x)
    rw [pow_succ]
    ring

private lemma iteratedDeriv_even_curve_lieExp (X : LeftInvariantDerivation (𝓡 d) L) (F : L → ℂ)
    (x : L) (k : ℕ) (t : ℝ) :
    iteratedDeriv (2 * k) (fun s : ℝ ↦ F (lieExp (-s • X) * x)) t =
      (-1 : ℂ) ^ k * (negSqDerivExp X)^[k] F (lieExp (-t • X) * x) := by
  rw [iteratedDeriv_curve_lieExp, iterate_derivExp_two_mul]

end LieDeriv

/-! ### Part B: Single-direction Dixmier–Malliavin factorization on a real Lie group -/

section OneDimLieStep

variable {d : ℕ} {L : Type u} [Group L] [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) L] [LieGroup (𝓡 d) ∞ L] [T2Space L]

private theorem exists_dixmierMalliavin_lie_oneStep {r : ℝ} (hr : 0 < r)
    (X : LeftInvariantDerivation (𝓡 d) L) {F : L → ℂ}
    (hF_md : ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ F) (hF_supp : HasCompactSupport F) :
    ∃ (ψ₀ ψ₁ : ℝ → ℂ) (h₀ h₁ : L → ℂ),
      ContDiff ℝ ∞ ψ₀ ∧ ContDiff ℝ ∞ ψ₁ ∧
      tsupport ψ₀ ⊆ Set.Icc (-r) r ∧ tsupport ψ₁ ⊆ Set.Icc (-r) r ∧
      ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ h₀ ∧ HasCompactSupport h₀ ∧
      ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ h₁ ∧ HasCompactSupport h₁ ∧
      ∀ x : L, F x = convExp X ψ₀ h₀ x + convExp X ψ₁ h₁ x := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  -- For every point `i : L`, choose a small chart ball and smooth cutoff `η i`.
  have hpatch : ∀ i : L, ∃ (ρ : ℝ) (η : E → ℝ),
      0 < ρ ∧
      Metric.ball (chartAt E i i) (2 * ρ) ⊆ (chartAt E i).target ∧
      ContDiff ℝ ∞ η ∧
      Metric.closedBall (chartAt E i i) ρ ⊆ interior (η ⁻¹' {1}) ∧
      HasCompactSupport η ∧
      tsupport η ⊆ Metric.ball (chartAt E i i) (2 * ρ) := by
    intro i
    let e := chartAt E i
    obtain ⟨ρ', hρ', hball'⟩ :=
      Metric.isOpen_iff.mp e.open_target (e i) (e.map_source (mem_chart_source E i))
    let ρ : ℝ := ρ' / 3
    have hρ : 0 < ρ := by positivity
    have hball2 : Metric.ball (e i) (2 * ρ) ⊆ e.target := fun u hu ↦
      hball' (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hu) (by dsimp only [ρ]; linarith)))
    have hsub : Metric.closedBall (e i) ρ ⊆ Metric.ball (e i) (2 * ρ) := fun u hu ↦
      Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (by linarith))
    obtain ⟨η, hη_cd, _, hη_one, hη_supp, hη_tsupp⟩ :=
      (isCompact_closedBall (e i) ρ).exists_contDiff_cutoff Metric.isOpen_ball hsub
    exact ⟨ρ, η, hρ, hball2, hη_cd, hη_one, hη_supp, hη_tsupp⟩
  let ρ : L → ℝ := fun i ↦ (hpatch i).choose
  let η : L → E → ℝ := fun i ↦ (hpatch i).choose_spec.choose
  have hρ_pos : ∀ i, 0 < ρ i := fun i ↦ (hpatch i).choose_spec.choose_spec.1
  have hball2 : ∀ i, Metric.ball (chartAt E i i) (2 * ρ i) ⊆ (chartAt E i).target :=
    fun i ↦ (hpatch i).choose_spec.choose_spec.2.1
  have hη_cd : ∀ i, ContDiff ℝ ∞ (η i) :=
    fun i ↦ (hpatch i).choose_spec.choose_spec.2.2.1
  have hη_one : ∀ i, Metric.closedBall (chartAt E i i) (ρ i) ⊆ interior (η i ⁻¹' {1}) :=
    fun i ↦ (hpatch i).choose_spec.choose_spec.2.2.2.1
  have hη_supp : ∀ i, HasCompactSupport (η i) :=
    fun i ↦ (hpatch i).choose_spec.choose_spec.2.2.2.2.1
  have hη_tsupp : ∀ i, tsupport (η i) ⊆ Metric.ball (chartAt E i i) (2 * ρ i) :=
    fun i ↦ (hpatch i).choose_spec.choose_spec.2.2.2.2.2
  -- Cover compact `tsupport F` by finitely many chart neighborhoods `U i`.
  let U : L → Set L := fun i ↦
    (chartAt E i).source ∩ chartAt E i ⁻¹' Metric.ball (chartAt E i i) (ρ i)
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦
    (chartAt E i).continuousOn.isOpen_inter_preimage (chartAt E i).open_source Metric.isOpen_ball
  have hcov : tsupport F ⊆ ⋃ i : L, U i := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, mem_chart_source E x, Metric.mem_ball_self (hρ_pos x)⟩
  obtain ⟨s, hs_cov⟩ := hF_supp.elim_finite_subcover U hU_open hcov
  -- Localized coordinate functions `g i k u = η i u • Dk k ((chartAt E i).symm u)`.
  let Dk : ℕ → L → ℂ := fun k ↦ (negSqDerivExp X)^[k] F
  have hDk_md : ∀ k, ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ (Dk k) :=
    fun k ↦ contMDiff_iterate_negSqDerivExp X hF_md k
  have hDk_supp : ∀ k, HasCompactSupport (Dk k) :=
    fun k ↦ hasCompactSupport_iterate_negSqDerivExp X hF_supp k
  let g : L → ℕ → E → ℂ := fun i k u ↦ η i u • Dk k ((chartAt E i).symm u)
  have hg_cd : ∀ i k, ContDiff ℝ ∞ (g i k) := by
    intro i k
    have hcomp_md : ContMDiffOn (𝓡 d) 𝓘(ℝ, ℂ) ∞ (Dk k ∘ (chartAt E i).symm) (chartAt E i).target :=
      ((hDk_md k).contMDiffOn (s := Set.univ)).comp (contMDiffOn_chart_symm (I := 𝓡 d) (x := i))
        (fun _ _ ↦ Set.mem_univ _)
    have hcomp_cd : ContDiffOn ℝ ∞ (Dk k ∘ (chartAt E i).symm)
        (Metric.ball (chartAt E i i) (2 * ρ i)) :=
      (contMDiffOn_iff_contDiffOn.mp hcomp_md).mono (hball2 i)
    exact hcomp_cd.contDiff_smul_of_tsupport_subset Metric.isOpen_ball
      (hη_cd i).contDiffOn (hη_tsupp i)
  have hg_supp : ∀ i k, HasCompactSupport (g i k) := fun i k ↦ (hη_supp i).smul_right
  -- Pick uniform finite bounds on `Dk k` and on `iteratedFDeriv ℝ n (g i k)`.
  have hB0 : ∀ k, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : L, ‖Dk k x‖ ≤ B := by
    intro k
    obtain ⟨B, hB⟩ := (hDk_md k).continuous.bounded_above_of_compact_support (hDk_supp k)
    exact ⟨max B 0, le_max_right _ _, fun x ↦ (hB x).trans (le_max_left _ _)⟩
  have hBg : ∀ i k n, ∃ B : ℝ, 0 ≤ B ∧ ∀ u : E, ‖iteratedFDeriv ℝ n (g i k) u‖ ≤ B := by
    intro i k n
    have hcont : Continuous (iteratedFDeriv ℝ n (g i k)) :=
      (hg_cd i k).continuous_iteratedFDeriv (m := n) (by simp)
    have hsupp : HasCompactSupport (iteratedFDeriv ℝ n (g i k)) := (hg_supp i k).iteratedFDeriv n
    obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hsupp
    exact ⟨max B 0, le_max_right _ _, fun u ↦ (hB u).trans (le_max_left _ _)⟩
  let B0 : ℕ → ℝ := fun k ↦ (hB0 k).choose
  have hB0_nn : ∀ k, 0 ≤ B0 k := fun k ↦ (hB0 k).choose_spec.1
  have hB0_le : ∀ k x, ‖Dk k x‖ ≤ B0 k := fun k x ↦ (hB0 k).choose_spec.2 x
  let Bg : L → ℕ → ℕ → ℝ := fun i k n ↦ (hBg i k n).choose
  have hBg_nn : ∀ i k n, 0 ≤ Bg i k n := fun i k n ↦ (hBg i k n).choose_spec.1
  have hBg_le : ∀ i k n u, ‖iteratedFDeriv ℝ n (g i k) u‖ ≤ Bg i k n :=
    fun i k n u ↦ (hBg i k n).choose_spec.2 u
  -- Diagonal growth envelope `M k`.
  let M : ℕ → ℝ := fun k ↦
    1 + B0 k + ∑ i ∈ s, ∑ n ∈ Finset.range (k + 1), Bg i k n
  have hM_ge_one : ∀ k, 1 ≤ M k := fun k ↦ by
    have hsum_nn : 0 ≤ ∑ i ∈ s, ∑ n ∈ Finset.range (k + 1), Bg i k n :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun n _ ↦ hBg_nn i k n
    dsimp only [M]
    linarith [hB0_nn k]
  have hB0_le_M : ∀ k, B0 k ≤ M k := fun k ↦ by
    have hsum_nn : 0 ≤ ∑ i ∈ s, ∑ n ∈ Finset.range (k + 1), Bg i k n :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun n _ ↦ hBg_nn i k n
    dsimp only [M]
    linarith
  have hBg_le_M : ∀ i ∈ s, ∀ k n, n ≤ k → Bg i k n ≤ M k := by
    intro i hi k n hnk
    have h1 : Bg i k n ≤ ∑ m ∈ Finset.range (k + 1), Bg i k m :=
      Finset.single_le_sum (fun m _ ↦ hBg_nn i k m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk))
    have h2 : ∑ m ∈ Finset.range (k + 1), Bg i k m ≤
        ∑ j ∈ s, ∑ m ∈ Finset.range (k + 1), Bg j k m :=
      Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun m _ ↦ hBg_nn j k m) hi
    dsimp only [M]
    linarith [hB0_nn k]
  -- Apply the 1D Dixmier–Malliavin lemma.
  obtain ⟨c, ψ₀, ψ₁, hc_nn, hc0, hc_decay, hψ₀_cd, hψ₁_cd, hψ₀_supp, hψ₁_supp, h1d⟩ :=
    exists_dixmierMalliavin_oneDim hr M hM_ge_one
  let h₀ : L → ℂ := fun x ↦ ∑' k : ℕ, (c k : ℂ) * Dk k x
  -- Compact support of `h₀`.
  have hh₀_tsupp : tsupport h₀ ⊆ tsupport F := by
    refine closure_minimal ?_ isClosed_closure
    intro x hx
    by_contra hnot
    have h0 : h₀ x = 0 := by
      have hterm : ∀ k : ℕ, (c k : ℂ) * Dk k x = 0 := fun k ↦ by
        have hDk0 : Dk k x = 0 := by
          by_contra hne
          exact hnot (tsupport_iterate_negSqDerivExp_subset X F k (subset_tsupport _ hne))
        simp [hDk0]
      simp [h₀, hterm]
    exact hx h0
  have hh₀_supp : HasCompactSupport h₀ :=
    HasCompactSupport.of_support_subset_isCompact hF_supp ((subset_tsupport _).trans hh₀_tsupp)
  -- Smoothness of `h₀` on `L` via `contDiff_tsum_of_eventually` on each chart patch `i ∈ s`.
  have hh₀_md : ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ h₀ := by
    intro x₀
    by_cases hxK : x₀ ∈ tsupport F
    · obtain ⟨i, hi_s, hx_Ui⟩ := Set.mem_iUnion₂.mp (hs_cov hxK)
      let e := chartAt E i
      let S_i : E → ℂ := fun u ↦ ∑' k : ℕ, (c k : ℝ) • g i k u
      have hSi_cd : ContDiff ℝ ∞ S_i := by
        refine contDiff_tsum_of_eventually (v := fun _ k ↦ (1 / 2 : ℝ) ^ k)
          (fun k ↦ (hg_cd i k).const_smul (c k))
          (fun _ _ ↦ summable_geometric_two)
          (fun n _ ↦ ?_)
        refine Filter.eventually_cofinite.mpr
          ((Set.finite_Iio (max n 1)).subset fun k hk ↦ ?_)
        simp only [Set.mem_Iio]
        by_contra hge
        push Not at hge
        have hnk : n ≤ k := (le_max_left n 1).trans hge
        have h1k : 1 ≤ k := (le_max_right n 1).trans hge
        refine hk fun u ↦ ?_
        rw [iteratedFDeriv_const_smul_apply' ((hg_cd i k).contDiffAt.of_le (by simp)),
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc_nn k)]
        calc c k * ‖iteratedFDeriv ℝ n (g i k) u‖
            ≤ c k * Bg i k n := mul_le_mul_of_nonneg_left (hBg_le i k n u) (hc_nn k)
          _ ≤ c k * M k := mul_le_mul_of_nonneg_left (hBg_le_M i hi_s k n hnk) (hc_nn k)
          _ ≤ (1 / 2 : ℝ) ^ k := hc_decay k h1k
      have hmd_on : ContMDiffOn (𝓡 d) 𝓘(ℝ, ℂ) ∞ (S_i ∘ e) (U i) :=
        (hSi_cd.contMDiff.contMDiffOn (s := Set.univ)).comp
          ((contMDiffOn_chart (I := 𝓡 d) (x := i)).mono Set.inter_subset_left)
          (fun _ _ ↦ Set.mem_univ _)
      have hev : h₀ =ᶠ[𝓝 x₀] S_i ∘ e :=
        Filter.eventually_of_mem ((hU_open i).mem_nhds hx_Ui) fun x hx ↦ by
          have hη1 : η i (e x) = 1 :=
            interior_subset (hη_one i (Metric.ball_subset_closedBall hx.2))
          change ∑' k : ℕ, (c k : ℂ) * Dk k x = ∑' k : ℕ, (c k : ℝ) • g i k (e x)
          refine tsum_congr fun k ↦ ?_
          dsimp only [g]
          rw [hη1, one_smul, e.left_inv hx.1, Complex.real_smul]
      exact (hmd_on.contMDiffAt ((hU_open i).mem_nhds hx_Ui)).congr_of_eventuallyEq hev
    · have hev : h₀ =ᶠ[𝓝 x₀] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hxK (hh₀_tsupp h)
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  -- Pointwise Dixmier–Malliavin identity at every `x : L`.
  refine ⟨ψ₀, ψ₁, h₀, F, hψ₀_cd, hψ₁_cd, hψ₀_supp, hψ₁_supp, hh₀_md, hh₀_supp, hF_md, hF_supp,
    fun x ↦ ?_⟩
  let u : ℝ → ℂ := fun t ↦ F (lieExp (-t • X) * x)
  have hu_cd : ContDiff ℝ ∞ u := contDiff_curve_lieExp X hF_md x
  have hu_bound : ∀ k t, ‖iteratedDeriv (2 * k) u t‖ ≤ M k := fun k t ↦ by
    rw [iteratedDeriv_even_curve_lieExp X F x k t, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    exact (hB0_le k _).trans (hB0_le_M k)
  have hid := h1d u hu_cd hu_bound
  have hu0 : u 0 = F x := by simp [u]
  rw [hu0] at hid
  rw [hid]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [iteratedDeriv_even_curve_lieExp X F x k t]
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  calc (c k : ℂ) * (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * Dk k (lieExp (-t • X) * x))
      = (c k : ℂ) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * Dk k (lieExp (-t • X) * x) := by ring
    _ = (c k : ℂ) * Dk k (lieExp (-t • X) * x) := by rw [hsign, mul_one]

end OneDimLieStep

/-! ### Part C: Iterated multi-direction factorization -/

section IteratedLieStep

variable {d : ℕ} {L : Type u} [Group L] [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) L] [LieGroup (𝓡 d) ∞ L] [T2Space L]

private lemma continuous_and_bounded_convExp (X : LeftInvariantDerivation (𝓡 d) L)
    {ψ : ℝ → ℂ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    {h : L → ℂ} (hh_cont : Continuous h) {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ x : L, ‖h x‖ ≤ B) :
    Continuous (convExp X ψ h) ∧ ∃ B' : ℝ, 0 ≤ B' ∧ ∀ x : L, ‖convExp X ψ h x‖ ≤ B' := by
  have _ : IsTopologicalGroup L := isTopologicalGroup_of_lieGroup d
  have hexp_cont : Continuous (fun t : ℝ ↦ lieExp (-t • X)) := continuous_lieExp_neg_smul X
  have _ : FirstCountableTopology L := ⟨fun x ↦ by
    rw [← (chartAt (EuclideanSpace ℝ (Fin d)) x).symm_map_nhds_eq (mem_chart_source _ x)]
    infer_instance⟩
  have hbound_int : Integrable (fun t : ℝ ↦ ‖ψ t‖ * B) volume :=
    (hψ_cont.norm.mul continuous_const).integrable_of_hasCompactSupport
      (hψ_supp.norm.mul_right)
  have hcont : Continuous (convExp X ψ h) := by
    refine continuous_of_dominated (bound := fun t : ℝ ↦ ‖ψ t‖ * B) ?_ ?_ hbound_int ?_
    · intro x
      exact (hψ_cont.mul (hh_cont.comp (hexp_cont.mul continuous_const))).aestronglyMeasurable
    · intro x
      exact Filter.Eventually.of_forall fun t ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun t ↦
        continuous_const.mul (hh_cont.comp (continuous_const.mul continuous_id))
  refine ⟨hcont, (∫ t : ℝ, ‖ψ t‖ * B), integral_nonneg fun t ↦ mul_nonneg (norm_nonneg _) hB_nn,
    fun x ↦ ?_⟩
  calc ‖convExp X ψ h x‖
      ≤ ∫ t : ℝ, ‖ψ t * h (lieExp (-t • X) * x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, ‖ψ t‖ * B := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hbound_int (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

private lemma continuous_and_bounded_convExpFin :
    ∀ {n : ℕ} (X : Fin n → LeftInvariantDerivation (𝓡 d) L) (ψ : Fin n → ℝ → ℂ)
      (_ : ∀ j, Continuous (ψ j)) (_ : ∀ j, HasCompactSupport (ψ j))
      {h : L → ℂ} (_ : Continuous h) {B : ℝ} (_ : 0 ≤ B) (_ : ∀ x : L, ‖h x‖ ≤ B),
      Continuous (convExpFin X ψ h) ∧ ∃ B' : ℝ, 0 ≤ B' ∧ ∀ x : L, ‖convExpFin X ψ h x‖ ≤ B'
  | 0, _, _, _, _, _, hh_cont, B, hB_nn, hB => ⟨hh_cont, B, hB_nn, hB⟩
  | _ + 1, X, ψ, hψ_cont, hψ_supp, _, hh_cont, _, hB_nn, hB => by
    obtain ⟨hc, B', hB'_nn, hB'⟩ := continuous_and_bounded_convExpFin (X ∘ Fin.succ) (ψ ∘ Fin.succ)
      (fun j ↦ hψ_cont j.succ) (fun j ↦ hψ_supp j.succ) hh_cont hB_nn hB
    exact continuous_and_bounded_convExp (X 0) (hψ_cont 0) (hψ_supp 0) hc hB'_nn hB'

private lemma convExp_finset_sum {ι : Type*} (s : Finset ι)
    (X : LeftInvariantDerivation (𝓡 d) L) {ψ : ℝ → ℂ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (f : ι → L → ℂ) (hf_cont : ∀ i ∈ s, Continuous (f i)) (x : L) :
    convExp X ψ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, convExp X ψ (f i) x := by
  have _ : IsTopologicalGroup L := isTopologicalGroup_of_lieGroup d
  have hexp_cont : Continuous (fun t : ℝ ↦ lieExp (-t • X) * x) :=
    (continuous_lieExp_neg_smul X).mul continuous_const
  change ∫ t : ℝ, ψ t * (∑ i ∈ s, f i (lieExp (-t • X) * x)) =
    ∑ i ∈ s, ∫ t : ℝ, ψ t * f i (lieExp (-t • X) * x)
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s fun i hi ↦
    (hψ_cont.mul ((hf_cont i hi).comp hexp_cont)).integrable_of_hasCompactSupport hψ_supp.mul_right

private theorem exists_convExpFin_factorization {r : ℝ} (hr : 0 < r) :
    ∀ {n : ℕ} (X : Fin n → LeftInvariantDerivation (𝓡 d) L) {F : L → ℂ}
      (_ : ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ F) (_ : HasCompactSupport F),
      ∃ (m : ℕ) (ψ : Fin m → Fin n → ℝ → ℂ) (h : Fin m → L → ℂ),
        (∀ i j, ContDiff ℝ ∞ (ψ i j)) ∧
        (∀ i j, tsupport (ψ i j) ⊆ Set.Icc (-r) r) ∧
        (∀ i, ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ (h i)) ∧
        (∀ i, HasCompactSupport (h i)) ∧
        ∀ x : L, F x = ∑ i : Fin m, convExpFin X (ψ i) (h i) x
  | 0, X, F, hF_md, hF_supp =>
    ⟨1, fun _ ↦ Fin.elim0, fun _ ↦ F,
      fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j,
      fun _ ↦ hF_md, fun _ ↦ hF_supp, fun x ↦ by simp⟩
  | n + 1, X, F, hF_md, hF_supp => by
    obtain ⟨ψ₀, ψ₁, h₀, h₁, hψ₀_cd, hψ₁_cd, hψ₀_supp, hψ₁_supp,
      hh₀_md, hh₀_supp, hh₁_md, hh₁_supp, h1step⟩ :=
      exists_dixmierMalliavin_lie_oneStep hr (X 0) hF_md hF_supp
    obtain ⟨m₀, ψA, hA, hψA_cd, hψA_supp, hhA_md, hhA_supp, hA_eq⟩ :=
      exists_convExpFin_factorization hr (X ∘ Fin.succ) hh₀_md hh₀_supp
    obtain ⟨m₁, ψB, hB, hψB_cd, hψB_supp, hhB_md, hhB_supp, hB_eq⟩ :=
      exists_convExpFin_factorization hr (X ∘ Fin.succ) hh₁_md hh₁_supp
    have hψ₀_cs : HasCompactSupport ψ₀ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport _).trans hψ₀_supp)
    have hψ₁_cs : HasCompactSupport ψ₁ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport _).trans hψ₁_supp)
    have hcontA : ∀ i : Fin m₀, Continuous (convExpFin (X ∘ Fin.succ) (ψA i) (hA i)) := fun i ↦ by
      obtain ⟨B, hB⟩ := (hhA_md i).continuous.bounded_above_of_compact_support (hhA_supp i)
      exact (continuous_and_bounded_convExpFin (X ∘ Fin.succ) (ψA i)
        (fun j ↦ (hψA_cd i j).continuous)
        (fun j ↦ HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          ((subset_tsupport _).trans (hψA_supp i j)))
        (hhA_md i).continuous (le_max_right B 0)
        (fun y ↦ (hB y).trans (le_max_left B 0))).1
    have hcontB : ∀ i : Fin m₁, Continuous (convExpFin (X ∘ Fin.succ) (ψB i) (hB i)) := fun i ↦ by
      obtain ⟨B, hB⟩ := (hhB_md i).continuous.bounded_above_of_compact_support (hhB_supp i)
      exact (continuous_and_bounded_convExpFin (X ∘ Fin.succ) (ψB i)
        (fun j ↦ (hψB_cd i j).continuous)
        (fun j ↦ HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          ((subset_tsupport _).trans (hψB_supp i j)))
        (hhB_md i).continuous (le_max_right B 0)
        (fun y ↦ (hB y).trans (le_max_left B 0))).1
    let ψ' : Fin (m₀ + m₁) → Fin (n + 1) → ℝ → ℂ :=
      Fin.addCases (fun i ↦ Fin.cons ψ₀ (ψA i)) (fun i ↦ Fin.cons ψ₁ (ψB i))
    let h' : Fin (m₀ + m₁) → L → ℂ := Fin.addCases hA hB
    refine ⟨m₀ + m₁, ψ', h', ?_, ?_, ?_, ?_, fun x ↦ ?_⟩
    · intro k j
      refine Fin.addCases (motive := fun k ↦ ContDiff ℝ ∞ (ψ' k j))
        (fun i ↦ ?_) (fun i ↦ ?_) k
      · simp only [ψ', Fin.addCases_left]
        exact Fin.cases hψ₀_cd (fun j' ↦ hψA_cd i j') j
      · simp only [ψ', Fin.addCases_right]
        exact Fin.cases hψ₁_cd (fun j' ↦ hψB_cd i j') j
    · intro k j
      refine Fin.addCases (motive := fun k ↦ tsupport (ψ' k j) ⊆ Set.Icc (-r) r)
        (fun i ↦ ?_) (fun i ↦ ?_) k
      · simp only [ψ', Fin.addCases_left]
        exact Fin.cases hψ₀_supp (fun j' ↦ hψA_supp i j') j
      · simp only [ψ', Fin.addCases_right]
        exact Fin.cases hψ₁_supp (fun j' ↦ hψB_supp i j') j
    · intro k
      exact Fin.addCases (motive := fun k ↦ ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ (h' k))
        (fun i ↦ by simpa [h'] using hhA_md i) (fun i ↦ by simpa [h'] using hhB_md i) k
    · intro k
      exact Fin.addCases (motive := fun k ↦ HasCompactSupport (h' k))
        (fun i ↦ by simpa [h'] using hhA_supp i) (fun i ↦ by simpa [h'] using hhB_supp i) k
    · rw [h1step x, Fin.sum_univ_add]
      have hh₀_fun : h₀ = fun y ↦ ∑ i : Fin m₀, convExpFin (X ∘ Fin.succ) (ψA i) (hA i) y :=
        funext hA_eq
      have hh₁_fun : h₁ = fun y ↦ ∑ i : Fin m₁, convExpFin (X ∘ Fin.succ) (ψB i) (hB i) y :=
        funext hB_eq
      rw [hh₀_fun, hh₁_fun,
        convExp_finset_sum Finset.univ (X 0) hψ₀_cd.continuous hψ₀_cs _ (fun i _ ↦ hcontA i) x,
        convExp_finset_sum Finset.univ (X 0) hψ₁_cd.continuous hψ₁_cs _ (fun i _ ↦ hcontB i) x]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcomp : (ψ' (Fin.castAdd m₁ i)) ∘ Fin.succ = ψA i := by
          ext j t; simp [ψ']
        simp only [convExpFin_succ, ψ', h', Fin.addCases_left, Fin.cons_zero]
        rw [show (Fin.cons ψ₀ (ψA i) : Fin (n + 1) → ℝ → ℂ) ∘ Fin.succ = ψA i by
          ext j t; simp]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [convExpFin_succ, ψ', h', Fin.addCases_right, Fin.cons_zero]
        rw [show (Fin.cons ψ₁ (ψB i) : Fin (n + 1) → ℝ → ℂ) ∘ Fin.succ = ψB i by
          ext j t; simp]

end IteratedLieStep

/-! ### Part D: Smooth real Lie group convolution factorization -/

/-- **Smooth real Lie-group Dixmier–Malliavin factorization**: on every $d$-dimensional Hausdorff
smooth real Lie group $L$ equipped with a Borel left Haar measure $\mu$, every smooth compactly
supported function $F \in C_c^\infty(L, \mathbb{C})$ admits a finite convolution factorization
$F(x) = \sum_{i=1}^m \int_L \varphi_{1,i}(y)\,\varphi_{2,i}(y^{-1} x)\,d\mu(y)$ with
$\varphi_{1,i}, \varphi_{2,i} \in C_c^\infty(L, \mathbb{C})$. -/
theorem exists_smoothCompactlySupported_conv_factorization {d : ℕ} {L : Type u} [Group L]
    [TopologicalSpace L] [T2Space L] {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) L}
    (hL : HasSmoothRealLieStructure d L cs) [MeasurableSpace L] [BorelSpace L]
    (μ : Measure L) [let _ := hL.isTopologicalGroup; μ.IsHaarMeasure]
    {F : L → ℂ} (hF : IsSmoothCompactlySupported cs F) :
    ∃ (m : ℕ) (φ₁ φ₂ : Fin m → L → ℂ),
      (∀ i : Fin m, IsSmoothCompactlySupported cs (φ₁ i)) ∧
      (∀ i : Fin m, IsSmoothCompactlySupported cs (φ₂ i)) ∧
      ∀ x : L, F x = ∑ i : Fin m, ∫ y : L, φ₁ i y * φ₂ i (y⁻¹ * x) ∂μ := by
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ L := (hasSmoothRealLieStructure_iff d L cs).mp hL
  have _ : IsTopologicalGroup L := hL.isTopologicalGroup
  obtain ⟨hF_md, hF_supp⟩ := (isSmoothCompactlySupported_iff cs F).mp hF
  obtain ⟨r, hr, hkern⟩ := exists_convExpFin_eq_haarConv_integral (d := d) (L := L) μ
  obtain ⟨m, ψ, h, hψ_cd, hψ_supp, hh_md, hh_supp, hfac⟩ :=
    exists_convExpFin_factorization hr (lieBasis (d := d) (L := L)) hF_md hF_supp
  have hk_ex : ∀ i : Fin m, ∃ kL : L → ℂ,
      ContMDiff (𝓡 d) 𝓘(ℝ, ℂ) ∞ kL ∧ HasCompactSupport kL ∧
      ∀ x : L, convExpFin (lieBasis (L := L)) (ψ i) (h i) x =
        ∫ y : L, kL y * h i (y⁻¹ * x) ∂μ := fun i ↦ by
    obtain ⟨kL, hk_md, hk_supp, hk_eq⟩ := hkern (ψ i) (hψ_cd i) (hψ_supp i)
    exact ⟨kL, hk_md, hk_supp, fun x ↦ hk_eq (h i) (hh_md i).continuous x⟩
  refine ⟨m, fun i ↦ (hk_ex i).choose, h,
    fun i ↦ (isSmoothCompactlySupported_iff cs _).mpr
      ⟨(hk_ex i).choose_spec.1, (hk_ex i).choose_spec.2.1⟩,
    fun i ↦ (isSmoothCompactlySupported_iff cs _).mpr ⟨hh_md i, hh_supp i⟩,
    fun x ↦ ?_⟩
  rw [hfac x]
  exact Finset.sum_congr rfl fun i _ ↦ (hk_ex i).choose_spec.2.2 x

/-! ### Part E: Compact-normal quotient Haar lifting for elementary Bruhat functions -/

private lemma isCompact_preimage_quotientGroup_mk {U : Type u} [Group U] [TopologicalSpace U]
    [IsTopologicalGroup U] [LocallyCompactSpace U] (N : Subgroup U)
    [hN : CompactSpace N] [T2Space (U ⧸ N)] {K : Set (U ⧸ N)} (hK : IsCompact K) :
    IsCompact ((QuotientGroup.mk : U → U ⧸ N) ⁻¹' K) := by
  have hnbhd : ∀ u : U, ∃ V : Set U, IsCompact V ∧ V ∈ 𝓝 u := fun u ↦ exists_compact_mem_nhds u
  let V : U → Set U := fun u ↦ (hnbhd u).choose
  have hV_comp : ∀ u, IsCompact (V u) := fun u ↦ (hnbhd u).choose_spec.1
  have hV_nhds : ∀ u, V u ∈ 𝓝 u := fun u ↦ (hnbhd u).choose_spec.2
  let W : U → Set (U ⧸ N) := fun u ↦ (QuotientGroup.mk : U → U ⧸ N) '' interior (V u)
  have hW_open : ∀ u, IsOpen (W u) := fun u ↦
    QuotientGroup.isOpenMap_coe _ isOpen_interior
  have hcov : K ⊆ ⋃ u : U, W u := fun q _ ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    exact Set.mem_iUnion.mpr ⟨u, u, mem_interior_iff_mem_nhds.mpr (hV_nhds u), rfl⟩
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover W hW_open hcov
  let C : Set U := ⋃ u ∈ s, V u
  have hC_comp : IsCompact C := s.isCompact_biUnion fun u _ ↦ hV_comp u
  have hN_comp : IsCompact (N : Set U) := isCompact_iff_compactSpace.mpr hN
  have hCN_comp : IsCompact (C * (N : Set U)) := hC_comp.mul hN_comp
  have hpre_sub : (QuotientGroup.mk : U → U ⧸ N) ⁻¹' K ⊆ C * (N : Set U) := by
    intro x hx
    obtain ⟨u, hu_s, c, hc_int, hc_eq⟩ := Set.mem_iUnion₂.mp (hs_cov hx)
    have hc_C : c ∈ C := Set.mem_biUnion hu_s (interior_subset hc_int)
    have hmemN : c⁻¹ * x ∈ (N : Set U) := by
      have heq : (c : U ⧸ N) = (x : U ⧸ N) := hc_eq
      exact (QuotientGroup.eq.mp heq)
    have hmul : x = c * (c⁻¹ * x) := by group
    rw [hmul]
    exact Set.mul_mem_mul hc_C hmemN
  have hpre_closed : IsClosed ((QuotientGroup.mk : U → U ⧸ N) ⁻¹' K) :=
    hK.isClosed.preimage QuotientGroup.continuous_mk
  exact hCN_comp.of_isClosed_subset hpre_closed hpre_sub

/-- **Elementary Bruhat convolution factorization**: on every locally compact Borel
topological group $G$ equipped with a left Haar measure $\mu$, every elementary Bruhat smooth
function $f$ admits a finite convolution factorization
$f(g) = \sum_{i=1}^m \int_G \psi_{1,i}(y)\,\psi_{2,i}(y^{-1} g)\,d\mu(y)$ with
$\psi_{1,i}, \psi_{2,i}$ elementary Bruhat smooth. -/
theorem exists_elementaryBruhatSmooth_conv_factorization {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {f : G → ℂ} (hf : IsElementaryBruhatSmooth G f) :
    ∃ (m : ℕ) (ψ₁ ψ₂ : Fin m → G → ℂ),
      (∀ i : Fin m, IsElementaryBruhatSmooth G (ψ₁ i)) ∧
      (∀ i : Fin m, IsElementaryBruhatSmooth G (ψ₂ i)) ∧
      ∀ g : G, f g = ∑ i : Fin m, ∫ y : G, ψ₁ i y * ψ₂ i (y⁻¹ * g) ∂μ := by
  classical
  obtain ⟨U, N, hN_norm, d, cs, hN_comp, hQ_t2, hlieQ, hf_out, φ, hφ_scs, hf_pull⟩ :=
    (isElementaryBruhatSmooth_iff G f).mp hf
  have _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let μU : Measure U := μ.comap ((↑) : U → G)
  have _ : μU.IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) μ (f := U.toSubgroup.subtype)
      U.isOpen.isOpenEmbedding_subtypeVal
  let _ : MeasurableSpace (U ⧸ N) := borel (U ⧸ N)
  have _ : BorelSpace (U ⧸ N) := ⟨rfl⟩
  let q : U →* U ⧸ N := QuotientGroup.mk' N
  have hq_meas : Measurable (q : U → U ⧸ N) := QuotientGroup.continuous_mk.measurable
  let ν : Measure (U ⧸ N) := μU.map q
  have _ : ν.IsHaarMeasure :=
    { toIsMulLeftInvariant :=
        MeasureTheory.isMulLeftInvariant_map q.toMulHom hq_meas QuotientGroup.mk_surjective
      lt_top_of_isCompact := fun K hK ↦ by
        dsimp only [ν]
        rw [Measure.map_apply hq_meas hK.isClosed.measurableSet]
        exact (isCompact_preimage_quotientGroup_mk N hK).measure_lt_top
      toIsOpenPosMeasure :=
        QuotientGroup.continuous_mk.isOpenPosMeasure_map QuotientGroup.mk_surjective }
  obtain ⟨m, φ₁, φ₂, hφ₁, hφ₂, hfac⟩ :=
    exists_smoothCompactlySupported_conv_factorization (d := d) (L := U ⧸ N) (cs := cs)
      hlieQ ν hφ_scs
  let ψ₁ : Fin m → G → ℂ := fun i g ↦ if hg : g ∈ (U : Set G) then φ₁ i (q ⟨g, hg⟩) else 0
  let ψ₂ : Fin m → G → ℂ := fun i g ↦ if hg : g ∈ (U : Set G) then φ₂ i (q ⟨g, hg⟩) else 0
  have hψ₁_elem : ∀ i : Fin m, IsElementaryBruhatSmooth G (ψ₁ i) := fun i ↦
    (isElementaryBruhatSmooth_iff G (ψ₁ i)).mpr
      ⟨U, N, hN_norm, d, cs, hN_comp, hQ_t2, hlieQ,
        fun g hg ↦ dite_eq_right hg, φ₁ i, hφ₁ i, fun u ↦ by simp [ψ₁, u.property, q]⟩
  have hψ₂_elem : ∀ i : Fin m, IsElementaryBruhatSmooth G (ψ₂ i) := fun i ↦
    (isElementaryBruhatSmooth_iff G (ψ₂ i)).mpr
      ⟨U, N, hN_norm, d, cs, hN_comp, hQ_t2, hlieQ,
        fun g hg ↦ dite_eq_right hg, φ₂ i, hφ₂ i, fun u ↦ by simp [ψ₂, u.property, q]⟩
  refine ⟨m, ψ₁, ψ₂, hψ₁_elem, hψ₂_elem, fun g ↦ ?_⟩
  by_cases hg : g ∈ (U : Set G)
  · let u : U := ⟨g, hg⟩
    have hfg : f g = φ (q u) := hf_pull u
    rw [hfg, hfac (q u)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hψ₁_zero_compl : ψ₁ i =ᵐ[μ.restrict (U : Set G)ᶜ] 0 :=
      ae_restrict_of_forall_mem U.isOpen.isClosed_compl.measurableSet fun y hy ↦ dite_eq_right hy
    have hcomap := MeasureTheory.integral_convolution_eq_comap_of_ae_restrict_compl_eq_zero
      (H := U) U.isOpen.measurableSet hψ₁_zero_compl (ψ₂ i) g
    simp only [smul_eq_mul] at hcomap
    rw [hcomap]
    have hcont_int : Continuous (fun y : U ⧸ N ↦ φ₁ i y * φ₂ i (y⁻¹ * q u)) :=
      (hφ₁ i).continuous.mul ((hφ₂ i).continuous.comp (continuous_inv.mul continuous_const))
    dsimp only [ν]
    rw [MeasureTheory.integral_map hq_meas.aemeasurable hcont_int.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    have hvU : (v : G) ∈ (U : Set G) := v.property
    have hvu : (v : G)⁻¹ * g ∈ (U : Set G) :=
        U.toSubgroup.mul_mem (U.toSubgroup.inv_mem v.property) hg
    have hv_eq : (⟨(v : G)⁻¹ * g, hvu⟩ : U) = v⁻¹ * u := by ext; rfl
    simp only [ψ₁, ψ₂, hvU, hvu, ↓reduceDIte, hv_eq, map_mul, map_inv]
  · rw [hf_out g hg]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hzero : ∀ y : G, ψ₁ i y * ψ₂ i (y⁻¹ * g) = 0 := fun y ↦ by
      by_cases hy : y ∈ (U : Set G)
      · have hnot : y⁻¹ * g ∉ (U : Set G) := fun hmem ↦ by
          have hg' : y * (y⁻¹ * g) ∈ (U : Set G) := U.toSubgroup.mul_mem hy hmem
          rw [mul_inv_cancel_left] at hg'
          exact hg hg'
        rw [show ψ₂ i (y⁻¹ * g) = 0 from dite_eq_right hnot, mul_zero]
      · rw [show ψ₁ i y = 0 from dite_eq_right hy, zero_mul]
    simp [hzero]

end FactorizationProof

end TopologicalGroup
