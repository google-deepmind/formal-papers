/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Harmonic.DistributionalSubharmonic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import PaperLib.Geometry.SymplecticFloer.DarbouxCompactness
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# `C^1_{loc}` Compactness and Weak Superharmonic Limits on Exhausting Balls

This module establishes Arzelà–Ascoli compactness in `C^1_{loc}(E)` for sequences of functions with
uniform local `C^{1,α}` bounds on exhausting balls, together with the strong minimum principle
for nonnegative weak superharmonic functions on a finite-dimensional real inner product space `E`:

## Main declarations

* `EllipticPDE.exists_contDiff_one_tendstoLocallyUniformly_of_uniform_c1r`: diagonal
  Arzelà–Ascoli extraction yielding a `C¹(E)` limit `v₀` and subsequence converging locally
  uniformly in both `v` and `fderiv ℝ v`.
* `EllipticPDE.pos_of_nonneg_weak_superharmonic_ne_zero` and
  `EllipticPDE.pos_of_nonneg_energy_superharmonic_ne_zero`: strong minimum principle on `E` for
  nonnegative nontrivial weak/energy superharmonic functions.
* `EllipticPDE.exists_contDiff_one_wholeSpace_of_exhausting_balls_weak_superharmonic`: passes
  uniform `C^{1,α}` estimates, nonnegativity, approximate weak superharmonicity, and nontriviality
  at `0` on exhausting balls to a strictly positive `C¹(E)` weak superharmonic limit `v₀`.
* `EllipticPDE.weak_superharmonic_const_zero_witness`: non-vacuity and sharpness witness.

## Source correspondence

* P. Poláčik, P. Quittner, Ph. Souplet, *Singularity and decay estimates in superlinear problems
  via Liouville-type theorems. I. Elliptic equations and systems*, Duke Math. J. **139** (2007),
  no. 3, Section 5.
* L. C. Evans, *Partial Differential Equations*, §2.2 (strong minimum principle).

## References

* Wenguo Liang, Zhengce Zhang, *Gradient estimates and Liouville-type theorems for the
  semilinear elliptic equation involving the nonlinear gradient source*, arXiv:2609.13738 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Uniformity
open TauCeti
open scoped ContDiff Distributions Gradient NNReal RealInnerProductSpace Topology

namespace EllipticPDE

section Compactness

private lemma uniformCauchySeqOn_comp_tendsto {α β : Type*} [UniformSpace β]
    {F : ℕ → α → β} {s : Set α} {ψ : ℕ → ℕ} (hF : UniformCauchySeqOn F atTop s)
    (hψ : Tendsto ψ atTop atTop) :
    UniformCauchySeqOn (fun j ↦ F (ψ j)) atTop s :=
  fun _ hu ↦ (hψ.prodMap hψ).eventually (hF _ hu)

private lemma uniformCauchySeqOn_of_shift {α β : Type*} [UniformSpace β]
    {F : ℕ → α → β} {s : Set α} {k₀ : ℕ}
    (hF : UniformCauchySeqOn (fun j ↦ F (k₀ + j)) atTop s) :
    UniformCauchySeqOn F atTop s := by
  intro u hu
  have h1 := ((tendsto_sub_atTop_nat k₀).prodMap (tendsto_sub_atTop_nat k₀)).eventually (hF u hu)
  have h2 : ∀ᶠ (m : ℕ × ℕ) in atTop ×ˢ atTop, k₀ ≤ m.1 ∧ k₀ ≤ m.2 :=
    (eventually_ge_atTop k₀).prod_mk (eventually_ge_atTop k₀)
  filter_upwards [h1, h2] with m hm ⟨hm1, hm2⟩ x hx
  have hspec := hm x hx
  dsimp only [Prod.map] at hspec
  rwa [Nat.add_sub_of_le hm1, Nat.add_sub_of_le hm2] at hspec

private lemma tendsto_at_of_tendstoLocallyUniformly {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [UniformSpace Y] {F : ℕ → X → Y} {f : X → Y} {p : Filter ℕ}
    (hF : TendstoLocallyUniformly F f p) (x : X) : Tendsto (fun j ↦ F j x) p (𝓝 (f x)) :=
  ((tendstoLocallyUniformly_iff_forall_isCompact.1 hF) {x}
    isCompact_singleton).tendsto_at (mem_singleton x)

/-- **`C^1_{loc}` Arzelà–Ascoli compactness on exhausting balls.** Let `E` be a finite-dimensional
real normed space and `v : ℕ → E → ℝ` satisfy uniform `C^{1,α}` bounds on every closed ball
`closedBall 0 r` (`r > 0`) for sufficiently large indices. Then there exist a `C¹` function
`v₀ : E → ℝ` and a strictly increasing subsequence `φ : ℕ → ℕ` such that `v (φ j) → v₀` and
`fderiv ℝ (v (φ j)) → fderiv ℝ v₀` locally uniformly on `E`. -/
theorem exists_contDiff_one_tendstoLocallyUniformly_of_uniform_c1r
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {v : ℕ → E → ℝ}
    (h_unif : ∀ r : ℝ, 0 < r →
      ∃ (K α : ℝ≥0) (M₀ M₁ : ℝ), 0 < α ∧
        ∃ k₀ : ℕ, ∀ k ≥ k₀,
          ContDiffOn ℝ 1 (v k) (ball 0 (r + 1)) ∧
          (∀ x ∈ closedBall 0 r, ‖v k x‖ ≤ M₀ ∧ ‖fderiv ℝ (v k) x‖ ≤ M₁) ∧
          HolderOnWith K α (fderiv ℝ (v k)) (closedBall 0 r)) :
    ∃ (v₀ : E → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ContDiff ℝ 1 v₀ ∧
      TendstoLocallyUniformly (fun j ↦ v (φ j)) v₀ atTop ∧
      TendstoLocallyUniformly (fun j ↦ fderiv ℝ (v (φ j))) (fderiv ℝ v₀) atTop := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : FiniteDimensional ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.finiteDimensional
  have : ProperSpace (E →L[ℝ] ℝ) := FiniteDimensional.proper ℝ (E →L[ℝ] ℝ)
  have : CompleteSpace (E →L[ℝ] ℝ) := FiniteDimensional.completeSpace ℝ (E →L[ℝ] ℝ)
  let B : ℕ → Set E := fun m ↦ closedBall 0 ((m : ℝ) + 1)
  have hB_pos : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) + 1 := fun _ ↦ by positivity
  choose K α M₀ M₁ hα k₀ hspec using fun m : ℕ ↦ h_unif ((m : ℝ) + 1) (hB_pos m)
  let P : ℕ → (ℕ → ℕ) → Prop := fun m ψ ↦
    UniformCauchySeqOn (fun j ↦ v (ψ j)) atTop (B m) ∧
      UniformCauchySeqOn (fun j ↦ fderiv ℝ (v (ψ j))) atTop (B m)
  have hstep : ∀ (m : ℕ) (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P m (φ ∘ ψ) := by
    intro m φ hφ
    let X := B m
    have : CompactSpace X := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 ((m : ℝ) + 1))
    let idx : ℕ → ℕ := fun j ↦ φ (k₀ m + j)
    have hidx_ge : ∀ j, k₀ m ≤ idx j := fun j ↦ (Nat.le_add_right (k₀ m) j).trans (hφ.id_le _)
    have hsub_ball : B m ⊆ ball (0 : E) (((m : ℝ) + 1) + 1) :=
      closedBall_subset_ball (by linarith)
    let F : ℕ → C(X, ℝ × (E →L[ℝ] ℝ)) := fun j ↦
      ⟨fun x ↦ (v (idx j) x.val, fderiv ℝ (v (idx j)) x.val), by
        have hcd := (hspec m (idx j) (hidx_ge j)).1
        exact (hcd.continuousOn.mono hsub_ball).domRestrict.prodMk
          ((hcd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub_ball).domRestrict⟩
    have hF_equi : Equicontinuous (fun j ↦ ⇑(F j)) := by
      intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      let K' : ℝ := max (K m : ℝ) 1
      let M' : ℝ := max (M₁ m) 1
      have hK' : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let δ : ℝ := min (ε / (2 * M')) ((ε / (2 * K')) ^ ((α m : ℝ)⁻¹))
      have hδ : 0 < δ := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
      refine ⟨δ, hδ, fun y hy j ↦ ?_⟩
      have hxy : dist y.val x.val < δ := hy
      have hspecj := hspec m (idx j) (hidx_ge j)
      have hv_lip : dist (v (idx j) y.val) (v (idx j) x.val) ≤ M' * dist y.val x.val := by
        rw [dist_eq_norm, dist_eq_norm]
        refine (convex_closedBall 0 ((m : ℝ) + 1)).norm_image_sub_le_of_norm_fderiv_le
          (fun z hz ↦ ((hspecj.1.differentiableOn one_ne_zero).differentiableAt
            (isOpen_ball.mem_nhds (hsub_ball hz))))
          (fun z hz ↦ (hspecj.2.1 z hz).2.trans (le_max_left _ _)) x.property y.property
      have hv_lt : dist (v (idx j) x.val) (v (idx j) y.val) < ε := by
        rw [dist_comm]
        calc dist (v (idx j) y.val) (v (idx j) x.val)
            ≤ M' * dist y.val x.val := hv_lip
          _ ≤ M' * (ε / (2 * M')) :=
              mul_le_mul_of_nonneg_left (hxy.le.trans (min_le_left _ _)) hM'.le
          _ = ε / 2 := by field_simp
          _ < ε := half_lt_self hε
      have hDv_le : dist (fderiv ℝ (v (idx j)) y.val) (fderiv ℝ (v (idx j)) x.val) ≤
          K' * dist y.val x.val ^ (α m : ℝ) := by
        have h0 := hspecj.2.2.dist_le y.property x.property
        exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      have hDv_lt : dist (fderiv ℝ (v (idx j)) x.val) (fderiv ℝ (v (idx j)) y.val) < ε := by
        rw [dist_comm]
        have hpow : dist y.val x.val ^ (α m : ℝ) ≤ ε / (2 * K') := by
          have h1 : dist y.val x.val ≤ (ε / (2 * K')) ^ ((α m : ℝ)⁻¹) :=
              hxy.le.trans (min_le_right _ _)
          calc dist y.val x.val ^ (α m : ℝ)
              ≤ ((ε / (2 * K')) ^ ((α m : ℝ)⁻¹)) ^ (α m : ℝ) :=
                Real.rpow_le_rpow dist_nonneg h1 (hα m).le
            _ = ε / (2 * K') := by
                rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (NNReal.coe_pos.2 (hα m)).ne',
                  Real.rpow_one]
        calc dist (fderiv ℝ (v (idx j)) y.val) (fderiv ℝ (v (idx j)) x.val)
            ≤ K' * dist y.val x.val ^ (α m : ℝ) := hDv_le
          _ ≤ K' * (ε / (2 * K')) := mul_le_mul_of_nonneg_left hpow hK'.le
          _ = ε / 2 := by field_simp
          _ < ε := half_lt_self hε
      exact max_lt hv_lt hDv_lt
    have hF_pt : ∀ x : X, ∃ Q : Set (ℝ × (E →L[ℝ] ℝ)), IsCompact Q ∧ ∀ j, F j x ∈ Q := fun x ↦ by
      refine ⟨closedBall (0 : ℝ) (max (M₀ m) 0) ×ˢ
          closedBall (0 : E →L[ℝ] ℝ) (max (M₁ m) 0),
        (isCompact_closedBall _ _).prod (isCompact_closedBall _ _), fun j ↦ ?_⟩
      have hspecj := (hspec m (idx j) (hidx_ge j)).2.1 x.val x.property
      exact ⟨mem_closedBall_zero_iff.2 (hspecj.1.trans (le_max_left _ _)),
        mem_closedBall_zero_iff.2 (hspecj.2.trans (le_max_left _ _))⟩
    obtain ⟨g, -, ψ₀, hψ₀, hlim⟩ :=
      (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hF_equi hF_pt).isSeqCompact
        (fun j ↦ subset_closure (mem_range_self j))
    have hlim' := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hlim
    rw [tendstoLocallyUniformly_iff_forall_isCompact] at hlim'
    have hunif : TendstoUniformlyOn (fun j (x : X) ↦ F (ψ₀ j) x) (⇑g) atTop univ :=
      hlim' univ isCompact_univ
    have hcauchy_prod : UniformCauchySeqOn (fun j (x : E) ↦
        (v (idx (ψ₀ j)) x, fderiv ℝ (v (idx (ψ₀ j))) x)) atTop (B m) := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 hunif.uniformCauchySeqOn ε hε
      exact ⟨N, fun a ha b hb x hx ↦ hN a ha b hb ⟨x, hx⟩ (mem_univ _)⟩
    let ψ : ℕ → ℕ := fun j ↦ k₀ m + ψ₀ j
    have hψ_mono : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_left (hψ₀ hab) (k₀ m)
    refine ⟨ψ, hψ_mono, ?_, ?_⟩
    · rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 hcauchy_prod ε hε
      exact ⟨N, fun a ha b hb x hx ↦ (max_lt_iff.1 (hN a ha b hb x hx)).1⟩
    · rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 hcauchy_prod ε hε
      exact ⟨N, fun a ha b hb x hx ↦ (max_lt_iff.1 (hN a ha b hb x hx)).2⟩
  have hsub : ∀ (m : ℕ) (φ ψ : ℕ → ℕ), StrictMono ψ → P m φ → P m (φ ∘ ψ) := by
    intro m φ ψ hψ ⟨h1, h2⟩
    exact ⟨uniformCauchySeqOn_comp_tendsto (F := fun j ↦ v (φ j)) h1 hψ.tendsto_atTop,
      uniformCauchySeqOn_comp_tendsto (F := fun j ↦ fderiv ℝ (v (φ j))) h2 hψ.tendsto_atTop⟩
  have hshift : ∀ (m s : ℕ) (φ : ℕ → ℕ), P m (fun j ↦ φ (s + j)) → P m φ := by
    intro m s φ ⟨h1, h2⟩
    exact ⟨uniformCauchySeqOn_of_shift h1, uniformCauchySeqOn_of_shift h2⟩
  obtain ⟨φ, hφ_mono, hφ_P⟩ := TauCeti.exists_diagonal_subseq P hstep hsub hshift
  let v₀ : E → ℝ := fun x ↦ limUnder atTop (fun j ↦ v (φ j) x)
  let Dv₀ : E → (E →L[ℝ] ℝ) := fun x ↦ limUnder atTop (fun j ↦ fderiv ℝ (v (φ j)) x)
  have hm_of_pt : ∀ x : E, ∃ m : ℕ, x ∈ B m := fun x ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact ⟨m, mem_closedBall_zero_iff.2 (by linarith)⟩
  have hv_pt : ∀ x : E, Tendsto (fun j ↦ v (φ j) x) atTop (𝓝 (v₀ x)) := fun x ↦ by
    obtain ⟨m, hm⟩ := hm_of_pt x
    exact ((hφ_P m).1.cauchySeq hm).tendsto_limUnder
  have hDv_pt : ∀ x : E, Tendsto (fun j ↦ fderiv ℝ (v (φ j)) x) atTop (𝓝 (Dv₀ x)) := fun x ↦ by
    obtain ⟨m, hm⟩ := hm_of_pt x
    exact ((hφ_P m).2.cauchySeq hm).tendsto_limUnder
  have hv_unif_B : ∀ m, TendstoUniformlyOn (fun j ↦ v (φ j)) v₀ atTop (B m) := fun m ↦
    (hφ_P m).1.tendstoUniformlyOn_of_tendsto fun x _ ↦ hv_pt x
  have hDv_unif_B : ∀ m, TendstoUniformlyOn (fun j ↦ fderiv ℝ (v (φ j))) Dv₀ atTop (B m) :=
    fun m ↦ (hφ_P m).2.tendstoUniformlyOn_of_tendsto fun x _ ↦ hDv_pt x
  have hm_of_compact : ∀ K : Set E, IsCompact K → ∃ m : ℕ, K ⊆ B m := fun K hK ↦ by
    obtain ⟨R, hRK⟩ := hK.isBounded.subset_closedBall (0 : E)
    obtain ⟨m, hm⟩ := exists_nat_gt R
    exact ⟨m, hRK.trans (closedBall_subset_closedBall (by linarith))⟩
  have hv_loc : TendstoLocallyUniformly (fun j ↦ v (φ j)) v₀ atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨m, hm⟩ := hm_of_compact K hK
    exact (hv_unif_B m).mono hm
  have hDv_loc : TendstoLocallyUniformly (fun j ↦ fderiv ℝ (v (φ j))) Dv₀ atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨m, hm⟩ := hm_of_compact K hK
    exact (hDv_unif_B m).mono hm
  have hv₀_hasFDeriv : ∀ x : E, HasFDerivAt v₀ (Dv₀ x) x := by
    intro x
    obtain ⟨m, hm⟩ := hm_of_pt x
    have hx_ball : x ∈ ball (0 : E) ((m : ℝ) + 2) :=
      mem_ball_zero_iff.2 (by have := mem_closedBall_zero_iff.1 hm; linarith)
    let k₀' := k₀ (m + 1)
    have hshift_f' : TendstoUniformlyOn (fun j ↦ fderiv ℝ (v (φ (j + k₀')))) Dv₀ atTop
        (ball 0 ((m : ℝ) + 2)) := by
      have hB : ball (0 : E) ((m : ℝ) + 2) ⊆ B (m + 1) :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall (by push_cast; linarith))
      intro u hu
      exact (tendsto_add_atTop_nat k₀').eventually ((hDv_unif_B (m + 1)).mono hB u hu)
    refine hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hshift_f' (fun j y hy ↦ ?_)
      (fun y _ ↦ (hv_pt y).comp (tendsto_add_atTop_nat k₀')) hx_ball
    have hge : k₀' ≤ φ (j + k₀') := (Nat.le_add_left k₀' j).trans (hφ_mono.id_le _)
    have hcd := (hspec (m + 1) (φ (j + k₀')) hge).1
    have hy_ball : y ∈ ball (0 : E) (((m + 1 : ℕ) : ℝ) + 1 + 1) := by
      refine ball_subset_ball ?_ hy
      push_cast; linarith
    exact ((hcd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hy_ball)).hasFDerivAt
  have hfd_eq : fderiv ℝ v₀ = Dv₀ := funext fun x ↦ (hv₀_hasFDeriv x).fderiv
  have hDv₀_cont : Continuous Dv₀ := by
    rw [← continuousOn_univ]
    refine continuousOn_of_locally_continuousOn fun x _ ↦ ?_
    obtain ⟨m, hm⟩ := hm_of_pt x
    have hx_ball : x ∈ ball (0 : E) ((m : ℝ) + 2) :=
      mem_ball_zero_iff.2 (by have := mem_closedBall_zero_iff.1 hm; linarith)
    refine ⟨ball 0 ((m : ℝ) + 2), isOpen_ball, hx_ball, ?_⟩
    have hsub : univ ∩ ball (0 : E) ((m : ℝ) + 2) ⊆ B (m + 1) := fun z hz ↦
      mem_closedBall_zero_iff.2 (by
        have hz' := mem_ball_zero_iff.1 hz.2
        change ‖z‖ ≤ ((m + 1 : ℕ) : ℝ) + 1
        push_cast; linarith)
    refine ((hDv_unif_B (m + 1)).mono hsub).continuousOn ?_
    refine (eventually_ge_atTop (k₀ (m + 1))).frequently.mono fun j hj ↦ ?_
    have hj' : k₀ (m + 1) ≤ φ j := hj.trans (hφ_mono.id_le j)
    have hcd := (hspec (m + 1) (φ j) hj').1
    refine (hcd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono fun z hz ↦ ?_
    have hz' := mem_ball_zero_iff.1 hz.2
    rw [mem_ball_zero_iff]
    push_cast; linarith
  have hv₀_c1 : ContDiff ℝ 1 v₀ := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hv₀_hasFDeriv x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    simpa only [Nat.cast_zero, contDiff_zero, hfd_eq] using hDv₀_cont
  exact ⟨v₀, φ, hφ_mono, hv₀_c1, hv_loc, hfd_eq ▸ hDv_loc⟩

end Compactness

section StrongMinimumPrinciple

/-- **Strong minimum principle for nonnegative weak superharmonic functions on `E`.** If `v : E → ℝ`
is continuous, nonnegative everywhere, satisfies `-Δv ≥ 0` distributionally
(`DistributionalSubharmonicOn` for `-v`), and is not identically zero, then `0 < v x` for every
`x : E`. -/
theorem pos_of_nonneg_weak_superharmonic_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {v : E → ℝ} (hv_cont : Continuous v)
    (hv_nn : ∀ x, 0 ≤ v x) (hv_sup : DistributionalSubharmonicOn μ (⊤ : Opens E) (-v))
    (hv_ne : ∃ x, v x ≠ 0) : ∀ x, 0 < v x := by
  have hsub : SubharmonicOn (-v) (⊤ : Opens E) :=
    hv_sup.subharmonicOn_of_continuousOn hv_cont.neg.continuousOn
  let Z : Set E := v ⁻¹' {0}
  have hZ_closed : IsClosed Z := isClosed_singleton.preimage hv_cont
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hvx : v x = 0 := hx
    obtain ⟨r, havg, hr⟩ :=
      ((hsub.frequently_le_setAverage x (mem_univ x)).and_eventually (self_mem_nhdsWithin)).exists
    change 0 < r at hr
    have havg' : ⨍ y in ball x r, v y ∂volume ≤ 0 := by
      rw [Pi.neg_apply, hvx, neg_zero] at havg
      have hneg_avg : ⨍ y in ball x r, (-v) y ∂volume = -⨍ y in ball x r, v y ∂volume := by
        simp only [Pi.neg_apply, setAverage_eq, integral_neg, smul_neg]
      linarith
    have hμ_pos : 0 < (volume : Measure E).real (ball x r) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
    have hint_le : ∫ y in ball x r, v y ∂volume ≤ 0 := by
      rw [setAverage_eq, smul_eq_mul] at havg'
      by_contra! hgt
      linarith [mul_pos (inv_pos.2 hμ_pos) hgt]
    have hv_int : IntegrableOn v (ball x r) volume :=
      (hv_cont.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
        ball_subset_closedBall
    have hint0 : ∫ y in ball x r, v y ∂volume = 0 :=
      le_antisymm hint_le (setIntegral_nonneg measurableSet_ball fun y _ ↦ hv_nn y)
    have hae : v =ᵐ[volume.restrict (ball x r)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y ↦ hv_nn y) hv_int).1 hint0
    have hball_sub : ball x r ⊆ Z := fun y hy ↦
      Measure.eqOn_open_of_ae_eq hae isOpen_ball hv_cont.continuousOn continuousOn_const hy
    exact Filter.mem_of_superset (ball_mem_nhds x hr) hball_sub
  have hclopen : Z = ∅ ∨ Z = univ := isClopen_iff.1 ⟨hZ_closed, hZ_open⟩
  have hZ_empty : Z = ∅ := by
    rcases hclopen with h | h
    · exact h
    · obtain ⟨x₀, hx₀⟩ := hv_ne
      exfalso
      have : x₀ ∈ Z := h.symm ▸ mem_univ x₀
      exact hx₀ this
  intro x
  have hxZ : x ∉ Z := by rw [hZ_empty]; exact notMem_empty x
  exact lt_of_le_of_ne (hv_nn x) (Ne.symm hxZ)

/-- **Strong minimum principle for nonnegative `C¹` energy superharmonic functions on `E`.** -/
theorem pos_of_nonneg_energy_superharmonic_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {v : E → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hv_nn : ∀ x, 0 ≤ v x)
    (hv_sup : ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x, ⟪∇ v x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ)
    (hv_ne : ∃ x, v x ≠ 0) : ∀ x, 0 < v x := by
  refine pos_of_nonneg_weak_superharmonic_ne_zero (μ := μ) hv_c1.continuous hv_nn ?_ hv_ne
  refine ⟨hv_c1.continuous.neg.continuousOn.locallyIntegrableOn (⊤ : Opens E).isOpen.measurableSet,
    fun φ hφ ↦ ?_⟩
  have hweak := (hasWeakFDerivOn_gradient_of_contDiffOn hv_c1.contDiffOn (μ := μ)
    (Ω := (⊤ : Opens E))).integral_laplacian_smul_eq_neg_integral_inner φ
  simp only [smul_eq_mul] at hweak
  have hneg : ∫ x, Δ (φ : E → ℝ) x * (-v) x ∂μ = -∫ x, Δ (φ : E → ℝ) x * v x ∂μ := by
    rw [← integral_neg]
    congr 1 with x
    simp only [Pi.neg_apply, mul_neg]
  have hcomm : ∫ x, ⟪∇ (φ : E → ℝ) x, ∇ v x⟫_ℝ ∂μ = ∫ x, ⟪∇ v x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  rw [hneg, hweak, neg_neg, hcomm]
  exact hv_sup φ hφ

end StrongMinimumPrinciple

section ExhaustingLimit

/-- **Whole-space positive weak superharmonic limit from exhausting balls.** Suppose
`v : ℕ → E → ℝ` satisfies:
1. uniform `C^{1,α}` bounds on every closed ball `closedBall 0 r` (`r > 0`) for large `k`;
2. nonnegativity on exhausting balls (`∀ r > 0, ∀ᶠ k, ∀ x ∈ closedBall 0 r, 0 ≤ v k x`);
3. approximate distributional superharmonicity on exhausting balls (`-Δv_k ≥ -ε_k`, `ε_k → 0`);
4. a uniform lower bound `c ≤ v k 0 + ‖fderiv ℝ (v k) 0‖` (`c > 0`) eventually.
Then a subsequence converges in `C^1_{loc}(E)` to a `C¹` function `v₀ : E → ℝ` that is strictly
positive everywhere on `E` and distributionally superharmonic
(`DistributionalSubharmonicOn μ ⊤ (-v₀)`). -/
theorem exists_contDiff_one_wholeSpace_of_exhausting_balls_weak_superharmonic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {v : ℕ → E → ℝ}
    (h_unif : ∀ r : ℝ, 0 < r →
      ∃ (K α : ℝ≥0) (M₀ M₁ : ℝ), 0 < α ∧
        ∃ k₀ : ℕ, ∀ k ≥ k₀,
          ContDiffOn ℝ 1 (v k) (ball 0 (r + 1)) ∧
          (∀ x ∈ closedBall 0 r, ‖v k x‖ ≤ M₀ ∧ ‖fderiv ℝ (v k) x‖ ≤ M₁) ∧
          HolderOnWith K α (fderiv ℝ (v k)) (closedBall 0 r))
    (h_nonneg : ∀ r : ℝ, 0 < r → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x ∈ closedBall 0 r, 0 ≤ v k x)
    (h_weak : ∀ r : ℝ, 0 < r → ∃ (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ φ : 𝓓((⊤ : Opens E), ℝ),
        (∀ x, 0 ≤ φ x) → tsupport (φ : E → ℝ) ⊆ ball 0 r →
          ∫ x, Δ (φ : E → ℝ) x * v k x ∂μ ≤ ε k * ∫ x, (φ : E → ℝ) x ∂μ)
    (h_nontriv : ∃ c > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, c ≤ v k 0 + ‖fderiv ℝ (v k) 0‖) :
    ∃ (v₀ : E → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ContDiff ℝ 1 v₀ ∧
      (∀ x, 0 < v₀ x) ∧
      DistributionalSubharmonicOn μ (⊤ : Opens E) (-v₀) ∧
      TendstoLocallyUniformly (fun j ↦ v (φ j)) v₀ atTop ∧
      TendstoLocallyUniformly (fun j ↦ fderiv ℝ (v (φ j))) (fderiv ℝ v₀) atTop := by
  obtain ⟨v₀, φ, hφ_mono, hv₀_c1, hv_loc, hDv_loc⟩ :=
    exists_contDiff_one_tendstoLocallyUniformly_of_uniform_c1r h_unif
  have hv₀_nn : ∀ x : E, 0 ≤ v₀ x := fun x ↦ by
    obtain ⟨k₀, hk₀⟩ := h_nonneg (‖x‖ + 1) (by positivity)
    have hpt : Tendsto (fun j ↦ v (φ j) x) atTop (𝓝 (v₀ x)) :=
      tendsto_at_of_tendstoLocallyUniformly hv_loc x
    refine ge_of_tendsto hpt ?_
    filter_upwards [eventually_ge_atTop k₀] with j hj
    exact hk₀ (φ j) (hj.trans (hφ_mono.id_le j)) x (mem_closedBall_zero_iff.2 (by linarith))
  have hv₀_sup : DistributionalSubharmonicOn μ (⊤ : Opens E) (-v₀) := by
    refine ⟨hv₀_c1.continuous.neg.continuousOn.locallyIntegrableOn
      (⊤ : Opens E).isOpen.measurableSet, fun ψ hψ ↦ ?_⟩
    obtain ⟨r, hr, hr_sub⟩ :=
      ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall_lt (0 : ℝ) (0 : E)
    have hball : tsupport (ψ : E → ℝ) ⊆ ball 0 (r + 1) :=
      hr_sub.trans (closedBall_subset_ball (by linarith))
    obtain ⟨ε, hε, k₀, hk₀⟩ := h_weak (r + 1) (by linarith)
    obtain ⟨_, _, _, _, _, k₁, hspec1⟩ := h_unif (r + 1) (by linarith)
    have hΔ_cont : Continuous (Δ (ψ : E → ℝ)) := (ψ.contDiff.of_le (by simp)).continuous_laplacian
    have hK_unif : TendstoUniformlyOn (fun j ↦ v (φ j)) v₀ atTop (tsupport (ψ : E → ℝ)) :=
      (tendstoLocallyUniformly_iff_forall_isCompact.1 hv_loc) _ ψ.hasCompactSupport.isCompact
    have hint_lim : Tendsto (fun j ↦ ∫ x, Δ (ψ : E → ℝ) x * v (φ j) x ∂μ) atTop
        (𝓝 (∫ x, Δ (ψ : E → ℝ) x * v₀ x ∂μ)) := by
      have : IsFiniteMeasure (μ.restrict (tsupport (ψ : E → ℝ))) :=
        isFiniteMeasure_restrict.2 ψ.hasCompactSupport.isCompact.measure_lt_top.ne
      obtain ⟨MΔ, hMΔ⟩ := ψ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
        hΔ_cont.continuousOn
      have hMΔ' : ∀ x, ‖Δ (ψ : E → ℝ) x‖ ≤ max MΔ 0 := fun x ↦ by
        by_cases hx : x ∈ tsupport (ψ : E → ℝ)
        · exact (hMΔ x hx).trans (le_max_left MΔ 0)
        · have h0 : Δ (ψ : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
            hx (TauCeti.tsupport_laplacian_subset (ψ : E → ℝ) h)
          rw [h0, norm_zero]
          exact le_max_right MΔ 0
      rw [Metric.tendsto_nhds]
      intro δ hδ
      let C : ℝ := (max MΔ 0 + 1) * (μ.real (tsupport (ψ : E → ℝ)) + 1)
      have hC : 0 < C := by positivity
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hK_unif (δ / (2 * C)) (by positivity),
          eventually_ge_atTop k₁] with j hj hj₁
      have hint0 : Integrable (fun x ↦ Δ (ψ : E → ℝ) x * v₀ x) μ := by
        simpa [TestFunction.laplacianCLM_apply, smul_eq_mul] using
          TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ E 𝓓((⊤ : Opens E), ℝ) ψ)
            (hv₀_c1.continuous.continuousOn.locallyIntegrableOn
              (⊤ : Opens E).isOpen.measurableSet)
      have hj1' : k₁ ≤ φ j := hj₁.trans (hφ_mono.id_le j)
      let B : Opens E := ⟨ball 0 (r + 1), isOpen_ball⟩
      let ψB : 𝓓(B, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hball⟩
      have hvj_loc : LocallyIntegrableOn (v (φ j)) B μ :=
        (((hspec1 (φ j) hj1').1).continuousOn.mono
          (ball_subset_ball (by linarith))).locallyIntegrableOn isOpen_ball.measurableSet
      have hint_j : Integrable (fun x ↦ Δ (ψ : E → ℝ) x * v (φ j) x) μ := by
        simpa [TestFunction.laplacianCLM_apply, smul_eq_mul, ψB] using
          TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ E 𝓓(B, ℝ) ψB) hvj_loc
      have h_diff : ∫ x, Δ (ψ : E → ℝ) x * v (φ j) x ∂μ - ∫ x, Δ (ψ : E → ℝ) x * v₀ x ∂μ =
          ∫ x in tsupport (ψ : E → ℝ), Δ (ψ : E → ℝ) x * (v (φ j) x - v₀ x) ∂μ := by
        rw [← integral_sub hint_j hint0, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
        · refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun x _ ↦ by ring
        · intro x hx
          have h0 : Δ (ψ : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
            hx (TauCeti.tsupport_laplacian_subset (ψ : E → ℝ) h)
          simp [h0]
      rw [Real.dist_eq, h_diff]
      have hint_d : IntegrableOn (fun x ↦ Δ (ψ : E → ℝ) x * (v (φ j) x - v₀ x))
          (tsupport (ψ : E → ℝ)) μ :=
        (hint_j.sub hint0).integrableOn.congr_fun
          (fun x _ ↦ by dsimp only [Pi.sub_apply]; ring) (isClosed_tsupport _).measurableSet
      calc |∫ x in tsupport (ψ : E → ℝ), Δ (ψ : E → ℝ) x * (v (φ j) x - v₀ x) ∂μ|
          ≤ ∫ x in tsupport (ψ : E → ℝ), ‖Δ (ψ : E → ℝ) x * (v (φ j) x - v₀ x)‖ ∂μ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun x ↦ Δ (ψ : E → ℝ) x * (v (φ j) x - v₀ x))
        _ ≤ ∫ _ in tsupport (ψ : E → ℝ), (max MΔ 0 + 1) * (δ / (2 * C)) ∂μ := by
            refine setIntegral_mono_on hint_d.norm
              (integrableOn_const ψ.hasCompactSupport.isCompact.measure_lt_top.ne)
              (isClosed_tsupport _).measurableSet fun x hx ↦ ?_
            have hux : ‖v (φ j) x - v₀ x‖ < δ / (2 * C) := by
              simpa only [dist_eq_norm, norm_sub_rev] using hj x hx
            rw [norm_mul]
            exact mul_le_mul ((hMΔ' x).trans (by linarith)) hux.le (norm_nonneg _) (by positivity)
        _ = (max MΔ 0 + 1) * (δ / (2 * C)) * μ.real (tsupport (ψ : E → ℝ)) := by
            simp [smul_eq_mul, mul_comm]
        _ ≤ (max MΔ 0 + 1) * (δ / (2 * C)) * (μ.real (tsupport (ψ : E → ℝ)) + 1) := by
            gcongr; linarith
        _ = δ / 2 := by simp only [C]; field_simp
        _ < δ := half_lt_self hδ
    have hrhs : Tendsto (fun j ↦ ε (φ j) * ∫ x, (ψ : E → ℝ) x ∂μ) atTop (𝓝 0) := by
      simpa using (hε.comp hφ_mono.tendsto_atTop).mul_const (∫ x, (ψ : E → ℝ) x ∂μ)
    have hnonpos : ∫ x, Δ (ψ : E → ℝ) x * v₀ x ∂μ ≤ 0 := by
      refine le_of_tendsto_of_tendsto hint_lim hrhs ?_
      filter_upwards [eventually_ge_atTop k₀] with j hj
      exact hk₀ (φ j) (hj.trans (hφ_mono.id_le j)) ψ hψ hball
    have hneg : ∫ x, Δ (ψ : E → ℝ) x * (-v₀) x ∂μ = -∫ x, Δ (ψ : E → ℝ) x * v₀ x ∂μ := by
      rw [← integral_neg]
      congr 1 with x
      simp only [Pi.neg_apply, mul_neg]
    rw [hneg]
    exact neg_nonneg.2 hnonpos
  have hv₀_ne0 : v₀ 0 ≠ 0 := by
    obtain ⟨c, hc, k₀, hk₀⟩ := h_nontriv
    have hlim_sum : Tendsto (fun j ↦ v (φ j) 0 + ‖fderiv ℝ (v (φ j)) 0‖) atTop
        (𝓝 (v₀ 0 + ‖fderiv ℝ v₀ 0‖)) :=
      (tendsto_at_of_tendstoLocallyUniformly hv_loc 0).add
        (tendsto_at_of_tendstoLocallyUniformly hDv_loc 0).norm
    have hge : c ≤ v₀ 0 + ‖fderiv ℝ v₀ 0‖ := by
      refine ge_of_tendsto hlim_sum ?_
      filter_upwards [eventually_ge_atTop k₀] with j hj
      exact hk₀ (φ j) (hj.trans (hφ_mono.id_le j))
    intro hv0
    have hmin : IsLocalMin v₀ 0 := Eventually.of_forall fun x ↦ by rw [hv0]; exact hv₀_nn x
    have hfd0 : fderiv ℝ v₀ 0 = 0 := hmin.fderiv_eq_zero
    rw [hv0, hfd0, norm_zero, add_zero] at hge
    linarith
  have hv₀_pos : ∀ x, 0 < v₀ x :=
    pos_of_nonneg_weak_superharmonic_ne_zero hv₀_c1.continuous hv₀_nn hv₀_sup ⟨0, hv₀_ne0⟩
  exact ⟨v₀, φ, hφ_mono, hv₀_c1, hv₀_pos, hv₀_sup, hv_loc, hDv_loc⟩

/-- **Non-vacuity and sharpness witness on `ℝ²`.**
1. The constant sequence `v_k ≡ 1` satisfies all hypotheses of
   `exists_contDiff_one_wholeSpace_of_exhausting_balls_weak_superharmonic` and produces a strictly
   positive weak superharmonic `C¹` limit.
2. Dropping the nontriviality lower bound at `0` fails strict positivity: `v_k ≡ 0` satisfies
   uniform `C^{1,α}` bounds, nonnegativity, and weak superharmonicity on all balls, yet every
   locally uniform limit satisfies `v₀ = 0`. -/
theorem weak_superharmonic_const_zero_witness :
    (∃ (v₀ : EuclideanSpace ℝ (Fin 2) → ℝ),
        ContDiff ℝ 1 v₀ ∧ (∀ x, 0 < v₀ x) ∧
          DistributionalSubharmonicOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) (-v₀)) ∧
      ((∀ r : ℝ, 0 < r →
          ∃ (K α : ℝ≥0) (M₀ M₁ : ℝ), 0 < α ∧
            ∃ k₀ : ℕ, ∀ k ≥ k₀,
              ContDiffOn ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) (ball 0 (r + 1)) ∧
              (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
                ‖(0 : ℝ)‖ ≤ M₀ ∧
                  ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x‖ ≤ M₁) ∧
              HolderOnWith K α (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)))
                (closedBall 0 r)) ∧
        ∀ v₀ : EuclideanSpace ℝ (Fin 2) → ℝ,
          TendstoLocallyUniformly (fun _ : ℕ ↦ fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) v₀
            atTop → ¬ ∀ x, 0 < v₀ x) := by
  have hunif_const : ∀ (c : ℝ) (r : ℝ), 0 < r →
      ∃ (K α : ℝ≥0) (M₀ M₁ : ℝ), 0 < α ∧
        ∃ k₀ : ℕ, ∀ k ≥ k₀,
          ContDiffOn ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) (ball 0 (r + 1)) ∧
          (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
            ‖c‖ ≤ M₀ ∧ ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) x‖ ≤ M₁) ∧
          HolderOnWith K α (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c))
            (closedBall 0 r) := fun c r _ ↦ by
    refine ⟨0, 1 / 2, |c|, 0, by norm_num, 0, fun _ _ ↦ ⟨contDiffOn_const, fun x _ ↦ ?_, ?_⟩⟩
    · simp [Real.norm_eq_abs]
    · rw [show (fderiv ℝ fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) = 0 from
        funext fun _ ↦ fderiv_const_apply _]
      exact HolderWith.zero.holderOnWith _
  have hweak_const : ∀ (c : ℝ) (r : ℝ), 0 < r →
      ∃ (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
        ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ),
          (∀ x, 0 ≤ φ x) → tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ ball 0 r →
            ∫ x, Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * c ∂volume ≤
              ε k * ∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ∂volume := fun c r _ ↦ by
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, 0, fun _ _ φ _ _ ↦ ?_⟩
    have hcd : ContDiffOn ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c)
        (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) := contDiffOn_const
    have hgreen := hcd.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
    simp only [smul_eq_mul, laplacian_const, Pi.zero_apply, mul_zero, integral_zero,
      zero_mul] at hgreen ⊢
    exact hgreen.le
  obtain ⟨v₀, -, -, hv₀_c1, hv₀_pos, hv₀_sup, -, -⟩ :=
    exists_contDiff_one_wholeSpace_of_exhausting_balls_weak_superharmonic
      (E := EuclideanSpace ℝ (Fin 2)) (μ := volume) (v := fun _ _ ↦ (1 : ℝ))
      (hunif_const 1)
      (fun _ _ ↦ ⟨0, fun _ _ _ _ ↦ zero_le_one⟩)
      (hweak_const 1)
      ⟨1, zero_lt_one, 0, fun _ _ ↦ by simp⟩
  refine ⟨⟨v₀, hv₀_c1, hv₀_pos, hv₀_sup⟩, hunif_const 0, fun w hw hpos ↦ ?_⟩
  have hpt : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (w 0)) :=
    tendsto_at_of_tendstoLocallyUniformly hw 0
  have hw0 : w 0 = 0 := tendsto_nhds_unique hpt tendsto_const_nhds
  exact (hpos 0).ne' hw0

end ExhaustingLimit

end EllipticPDE
