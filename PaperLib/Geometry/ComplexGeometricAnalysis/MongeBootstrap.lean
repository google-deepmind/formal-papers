/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeEvansKrylov

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Holder.Interpolation

/-!
# Arzelà–Ascoli Compactness and Nonlinear `C^{2, α} → C^∞` Monge–Ampère Bootstrapping

This module provides the regularity and compactness machinery for the continuity method on
compact Kähler manifolds:
1. Arzelà–Ascoli subsequence extraction for uniformly bounded `α`-Hölder and `C^{2, α}` sequences
   (`exists_subseq_tendstoUniformlyOn_of_holderOnWith`, `contDiffOn_two_holder_of_tendsto_c2alpha`,
   `exists_subseq_c2_tendsto_of_c2alpha_bound`, `exists_subseq_c2_tendsto_fin_of_c2alpha_bound`)
   and local-to-global Hölder patching (`exists_holderOnWith_of_locally_holder`).
2. Local `C^{m, α}` regularity predicate `IsCkHolderOn` with algebraic, matrix, and exponential
   closure properties.
3. Difference-quotient interior Schauder lemma and linear elliptic `C^{m, α} → C^{m+2, α}`
   bootstrap (`MongeRegularity.lean`).
4. Nonlinear complex Monge–Ampère `C^{2, α} → C^∞` bootstrap on Euclidean balls and compact Kähler
   manifolds (`MongeRegularity.lean`).
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter Matrix Metric Set TauCeti
open scoped ComplexConjugate ComplexOrder ContDiff Manifold MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace TauCeti.MongeAmpere

/-! ### Section 1: Arzelà–Ascoli Compactness, `C^{2, α}` Limits, and Local-to-Global Patching -/

section CompactnessAndPatching

/-- **Arzelà–Ascoli for uniformly bounded `α`-Hölder sequences on a compact set**:
if `f_k : X → Y` is uniformly bounded and uniformly `(H, α)`-Hölder (`α > 0`) on compact `K` with
values in a proper normed space `Y`, then a subsequence converges uniformly on `K` to a continuous
limit `g` satisfying the same bound and Hölder constant on `K`. -/
theorem exists_subseq_tendstoUniformlyOn_of_holderOnWith
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [ProperSpace Y]
    {K : Set X} (hK : IsCompact K) {α : ℝ≥0} (hα : 0 < α) {M : ℝ} {H : ℝ≥0}
    {f : ℕ → X → Y}
    (hbdd : ∀ k, ∀ x ∈ K, ‖f k x‖ ≤ M)
    (hhol : ∀ k, HolderOnWith H α (f k) K) :
    ∃ (φ : ℕ → ℕ) (g : X → Y), StrictMono φ ∧ ContinuousOn g K ∧
      TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop K ∧
      (∀ x ∈ K, ‖g x‖ ≤ M) ∧ HolderOnWith H α g K := by
  classical
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont_sub (k : ℕ) : Continuous (fun x : K ↦ f k x.val) :=
    ((hhol k).continuousOn hα).comp_continuous continuous_subtypeVal fun x ↦ x.property
  let F : ℕ → BoundedContinuousFunction K Y := fun k ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun x : K ↦ f k x.val, hcont_sub k⟩
  have hcomp_cl : IsCompact (closure (range F)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : Y) (max M 0))
      (isCompact_closedBall _ _) (range F) ?_ ?_
    · rintro _ x ⟨k, rfl⟩
      exact mem_closedBall_zero_iff.2 ((hbdd k x.val x.property).trans (le_max_left M 0))
    · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ (H : ℝ) * t ^ (α : ℝ)) ?_ _ ?_
      · have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα
        have hlim : Tendsto (fun t : ℝ ↦ (H : ℝ) * t ^ (α : ℝ)) (𝓝 0) (𝓝 0) := by
          simpa [Real.zero_rpow hα_pos.ne'] using
            tendsto_const_nhds.mul
              (Real.continuousAt_rpow_const 0 (α : ℝ) (Or.inr hα_pos.le)).tendsto
        exact hlim
      · rintro x y ⟨_, k, rfl⟩
        exact (holderOnWith_iff_dist_le.mp (hhol k)) x.val x.property y.val y.property
  obtain ⟨g_bcf, -, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_cl.tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
  let g : X → Y := fun x ↦ if hx : x ∈ K then g_bcf ⟨x, hx⟩ else 0
  have hg_eq : ∀ x (hx : x ∈ K), g x = g_bcf ⟨x, hx⟩ := fun x hx ↦ by simp [g, hx]
  have hg_cont : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : K.domRestrict g = g_bcf := by
      funext x
      exact hg_eq x.val x.property
    rw [heq]
    exact g_bcf.continuous
  have hunif : TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφ_lim) ε hε
    filter_upwards [eventually_ge_atTop N] with k hk x hx
    have hdist : dist (F (φ k) ⟨x, hx⟩) (g_bcf ⟨x, hx⟩) ≤ dist (F (φ k)) g_bcf :=
      BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : K)
    rw [dist_comm]
    calc dist (f (φ k) x) (g x) = dist (F (φ k) ⟨x, hx⟩) (g_bcf ⟨x, hx⟩) := by
            rw [hg_eq x hx]; rfl
      _ ≤ dist (F (φ k)) g_bcf := hdist
      _ < ε := hN k hk
  have hg_pt (x : X) (hx : x ∈ K) : Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) :=
    hunif.tendsto_at hx
  have hg_bdd : ∀ x ∈ K, ‖g x‖ ≤ M := fun x hx ↦
    le_of_tendsto (hg_pt x hx).norm (Eventually.of_forall fun k ↦ hbdd (φ k) x hx)
  have hg_hol : HolderOnWith H α g K := by
    rw [holderOnWith_iff_dist_le]
    intro x hx y hy
    have hdist_lim : Tendsto (fun k ↦ dist (f (φ k) x) (f (φ k) y)) atTop (𝓝 (dist (g x) (g y))) :=
      (hg_pt x hx).dist (hg_pt y hy)
    exact le_of_tendsto hdist_lim (Eventually.of_forall fun k ↦
      (holderOnWith_iff_dist_le.mp (hhol (φ k))) x hx y hy)
  exact ⟨φ, g, hφ_mono, hg_cont, hunif, hg_bdd, hg_hol⟩

/-- **Uniform `C^{2, α}` limit theorem**: if `u_k` is `C²` on an open set `U` with uniform
`(H, α)`-Hölder second derivatives and `(u_k, Du_k, D²u_k)` converges uniformly on `U` to
`(u₀, v₀, w₀)`, then `u₀` is `C²` on `U` with `Du₀ = v₀`, `D²u₀ = w₀`, and `D²u₀` is
`(H, α)`-Hölder on `U`. -/
theorem contDiffOn_two_holder_of_tendsto_c2alpha
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {H α : ℝ≥0}
    {u : ℕ → E → ℝ} {u₀ : E → ℝ}
    {v₀ : E → (E →L[ℝ] ℝ)} {w₀ : E → (E →L[ℝ] E →L[ℝ] ℝ)}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) U)
    (hlim0 : TendstoUniformlyOn u u₀ atTop U)
    (hlim1 : TendstoUniformlyOn (fun k ↦ fderiv ℝ (u k)) v₀ atTop U)
    (hlim2 : TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u k))) w₀ atTop U)
    (hhol : ∀ k, HolderOnWith H α (iteratedFDeriv ℝ 2 (u k)) U) :
    ContDiffOn ℝ 2 u₀ U ∧
      (∀ x ∈ U, fderiv ℝ u₀ x = v₀ x) ∧
      (∀ x ∈ U, fderiv ℝ (fderiv ℝ u₀) x = w₀ x) ∧
      HolderOnWith H α (iteratedFDeriv ℝ 2 u₀) U := by
  have hhas1 : ∀ x ∈ U, HasFDerivAt u₀ (v₀ x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn hU hlim1
      (fun k y hy ↦ ((hu k).contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
        |>.hasFDerivAt)
      (fun y hy ↦ hlim0.tendsto_at hy) hx
  have hf1 : ∀ x ∈ U, fderiv ℝ u₀ x = v₀ x := fun x hx ↦ (hhas1 x hx).fderiv
  have hhas2 : ∀ x ∈ U, HasFDerivAt (fderiv ℝ u₀) (w₀ x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn hU hlim2
      (fun k y hy ↦ ((hu k).contDiffAt (hU.mem_nhds hy)).hasFDerivAt_fderiv le_rfl)
      (fun y hy ↦ by rw [hf1 y hy]; exact hlim1.tendsto_at hy) hx
  have hf2 : ∀ x ∈ U, fderiv ℝ (fderiv ℝ u₀) x = w₀ x := fun x hx ↦ (hhas2 x hx).fderiv
  have hw₀_cont : ContinuousOn w₀ U :=
    hlim2.continuousOn <| (Eventually.of_forall fun k ↦
      ((hu k).fderiv_of_isOpen hU (m := 1) (by norm_num)).fderiv_of_isOpen hU (m := 0) (by norm_num)
        |>.continuousOn).frequently
  have hcd1_v : ContDiffOn ℝ 1 (fderiv ℝ u₀) U := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨fun x hx ↦ (hhas2 x hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hw₀_cont.congr fun x hx ↦ by
      rw [fderivWithin_of_isOpen hU hx, hf2 x hx]
  have hcd2 : ContDiffOn ℝ 2 u₀ U := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨fun x hx ↦ (hhas1 x hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact hcd1_v.congr fun x hx ↦ fderivWithin_of_isOpen hU hx
  have hhol_u₀ : HolderOnWith H α (iteratedFDeriv ℝ 2 u₀) U := by
    rw [← TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two, holderOnWith_iff_dist_le]
    intro x hx y hy
    have hptx : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (u k)) x) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ u₀) x)) := by
      rw [hf2 x hx]; exact hlim2.tendsto_at hx
    have hpty : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (u k)) y) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ u₀) y)) := by
      rw [hf2 y hy]; exact hlim2.tendsto_at hy
    exact le_of_tendsto (hptx.dist hpty) (Eventually.of_forall fun k ↦
      (holderOnWith_iff_dist_le.mp
        ((TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).mpr (hhol k))) x hx y hy)
  exact ⟨hcd2, hf1, hf2, hhol_u₀⟩

/-- Helper: a `C¹` map on a closed ball with derivative norm bounded by `M` is `α`-Hölder. -/
private theorem holderOnWith_of_norm_fderiv_le_closedBall
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x₀ : E} {R : ℝ} (hR : 0 < R) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) {g : E → Y}
    (hdiff : ∀ x ∈ closedBall x₀ R, DifferentiableAt ℝ g x)
    (hbound : ∀ x ∈ closedBall x₀ R, ‖fderiv ℝ g x‖ ≤ M) :
    HolderOnWith (M.toNNReal * ((2 * R) ^ (1 - (α : ℝ))).toNNReal) α g (closedBall x₀ R) := by
  have hconv : Convex ℝ (closedBall x₀ R) := convex_closedBall x₀ R
  rw [holderOnWith_iff_dist_le]
  intro x hx y hy
  have hlip : dist (g x) (g y) ≤ M * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    exact hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hy hx
  have hdist_le : dist x y ≤ 2 * R := by
    have hx' := mem_closedBall.mp hx
    have hy' := mem_closedBall.mp hy
    calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
      _ ≤ 2 * R := by linarith
  have hdiff_nn : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hα1)
  have hpow_nn : 0 ≤ (2 * R) ^ (1 - (α : ℝ)) := by positivity
  rw [NNReal.coe_mul, Real.coe_toNNReal M hM, Real.coe_toNNReal _ hpow_nn]
  by_cases hd0 : dist x y = 0
  · rw [hd0, mul_zero] at hlip
    rw [hd0, Real.zero_rpow (NNReal.coe_pos.mpr hα).ne', mul_zero]
    exact hlip
  · have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    have hsplit : dist x y = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
      rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
    have hrpow : dist x y ^ (1 - (α : ℝ)) ≤ (2 * R) ^ (1 - (α : ℝ)) :=
      Real.rpow_le_rpow dist_nonneg hdist_le hdiff_nn
    calc dist (g x) (g y) ≤ M * dist x y := hlip
      _ = M * dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
            conv_lhs => rw [hsplit]
            ring
      _ ≤ M * (2 * R) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by gcongr

/-- **Arzelà–Ascoli for uniformly bounded `C^{2, α}` sequences on a closed ball**:
from uniform `C²` and `α`-Hölder Hessian bounds on `closedBall x₀ R ⊆ U`, extract a subsequence
converging uniformly in `C²` on `closedBall x₀ R` to a `C^{2, α}` limit on `ball x₀ R`. -/
theorem exists_subseq_c2_tendsto_of_c2alpha_bound
    {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (hsub : closedBall x₀ R ⊆ U) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) {H : ℝ≥0} {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) U)
    (hC2 : ∀ k, ∀ x ∈ closedBall x₀ R,
      |u k x| ≤ M ∧ ‖fderiv ℝ (u k) x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 (u k) x‖ ≤ M)
    (hhol : ∀ k, HolderOnWith H α (iteratedFDeriv ℝ 2 (u k)) (closedBall x₀ R)) :
    ∃ (φ : ℕ → ℕ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
      (v₀ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      (w₀ : EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)),
      StrictMono φ ∧
      TendstoUniformlyOn (fun k ↦ u (φ k)) u₀ atTop (closedBall x₀ R) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (u (φ k))) v₀ atTop (closedBall x₀ R) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k)))) w₀ atTop (closedBall x₀ R) ∧
      ContDiffOn ℝ 2 u₀ (ball x₀ R) ∧
      (∀ x ∈ ball x₀ R, fderiv ℝ u₀ x = v₀ x) ∧
      (∀ x ∈ ball x₀ R, fderiv ℝ (fderiv ℝ u₀) x = w₀ x) ∧
      HolderOnWith H α (iteratedFDeriv ℝ 2 u₀) (ball x₀ R) := by
  have hcomp : IsCompact (closedBall x₀ R) := isCompact_closedBall x₀ R
  -- Step 1: Extract subsequence for `u`.
  have hu_hol (k : ℕ) :
      HolderOnWith (M.toNNReal * ((2 * R) ^ (1 - (α : ℝ))).toNNReal) α (u k) (closedBall x₀ R) :=
    holderOnWith_of_norm_fderiv_le_closedBall hR hα hα1 hM
      (fun x hx ↦ ((hu k).contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt (by norm_num))
      (fun x hx ↦ (hC2 k x hx).2.1)
  obtain ⟨φ₁, u₀, hφ₁, _, hlim0_1, _, _⟩ :=
    exists_subseq_tendstoUniformlyOn_of_holderOnWith hcomp hα
      (fun k x hx ↦ by simpa [Real.norm_eq_abs] using (hC2 k x hx).1) hu_hol
  -- Step 2: Further subsequence for `fderiv ℝ u`.
  have hdu_hol (k : ℕ) :
      HolderOnWith (M.toNNReal * ((2 * R) ^ (1 - (α : ℝ))).toNNReal) α
        (fderiv ℝ (u (φ₁ k))) (closedBall x₀ R) :=
    holderOnWith_of_norm_fderiv_le_closedBall hR hα hα1 hM
      (fun x hx ↦
        (((hu (φ₁ k)).contDiffAt
          (hU.mem_nhds (hsub hx))).hasFDerivAt_fderiv le_rfl).differentiableAt)
      (fun x hx ↦ by
        have hnorm : ‖fderiv ℝ (fderiv ℝ (u (φ₁ k))) x‖ = ‖iteratedFDeriv ℝ 2 (u (φ₁ k)) x‖ := by
          rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
        exact hnorm.le.trans (hC2 (φ₁ k) x hx).2.2)
  obtain ⟨φ₂, v₀, hφ₂, _, hlim1_2, _, _⟩ :=
    exists_subseq_tendstoUniformlyOn_of_holderOnWith hcomp hα
      (fun k x hx ↦ (hC2 (φ₁ k) x hx).2.1) hdu_hol
  -- Step 3: Further subsequence for `fderiv ℝ (fderiv ℝ u)`.
  obtain ⟨φ₃, w₀, hφ₃, _, hlim2_3, _, _⟩ :=
    exists_subseq_tendstoUniformlyOn_of_holderOnWith hcomp hα
      (fun k x hx ↦ by
        have hnorm : ‖fderiv ℝ (fderiv ℝ (u (φ₁ (φ₂ k)))) x‖ =
            ‖iteratedFDeriv ℝ 2 (u (φ₁ (φ₂ k))) x‖ := by
          rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
        exact hnorm.le.trans (hC2 (φ₁ (φ₂ k)) x hx).2.2)
      (fun k ↦ (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).mpr
        (hhol (φ₁ (φ₂ k))))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃
  have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
  have hlim0 : TendstoUniformlyOn (fun k ↦ u (φ k)) u₀ atTop (closedBall x₀ R) :=
    fun s hs ↦ (hφ₂.comp hφ₃).tendsto_atTop.eventually (hlim0_1 s hs)
  have hlim1 : TendstoUniformlyOn (fun k ↦ fderiv ℝ (u (φ k))) v₀ atTop (closedBall x₀ R) :=
    fun s hs ↦ hφ₃.tendsto_atTop.eventually (hlim1_2 s hs)
  have hlim2 :
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k)))) w₀ atTop (closedBall x₀ R) :=
    hlim2_3
  obtain ⟨hcd2, hf1, hf2, hhol_u₀⟩ := contDiffOn_two_holder_of_tendsto_c2alpha isOpen_ball
    (fun k ↦ (hu (φ k)).mono (ball_subset_closedBall.trans hsub))
    (hlim0.mono ball_subset_closedBall)
    (hlim1.mono ball_subset_closedBall)
    (hlim2.mono ball_subset_closedBall)
    (fun k ↦ (hhol (φ k)).mono ball_subset_closedBall)
  exact ⟨φ, u₀, v₀, w₀, hφ, hlim0, hlim1, hlim2, hcd2, hf1, hf2, hhol_u₀⟩

/-- **Simultaneous diagonal `C^{2, α}` subsequence extraction over a finite index set `Fin N`**. -/
theorem exists_subseq_c2_tendsto_fin_of_c2alpha_bound
    {d : ℕ} (N : ℕ) {U : Fin N → Set (EuclideanSpace ℝ (Fin d))} (hU : ∀ a, IsOpen (U a))
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {R : Fin N → ℝ} (hR : ∀ a, 0 < R a)
    (hsub : ∀ a, closedBall (x₀ a) (R a) ⊆ U a) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) {H : ℝ≥0} {u : ℕ → Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ k a, ContDiffOn ℝ 2 (u k a) (U a))
    (hC2 : ∀ k a, ∀ x ∈ closedBall (x₀ a) (R a),
      |u k a x| ≤ M ∧ ‖fderiv ℝ (u k a) x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 (u k a) x‖ ≤ M)
    (hhol : ∀ k a, HolderOnWith H α (iteratedFDeriv ℝ 2 (u k a)) (closedBall (x₀ a) (R a))) :
    ∃ (φ : ℕ → ℕ) (u₀ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
      (v₀ : Fin N → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      (w₀ : Fin N → EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)),
      StrictMono φ ∧
      ∀ a : Fin N,
        TendstoUniformlyOn (fun k ↦ u (φ k) a) (u₀ a) atTop (closedBall (x₀ a) (R a)) ∧
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (u (φ k) a)) (v₀ a) atTop
          (closedBall (x₀ a) (R a)) ∧
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k) a))) (w₀ a) atTop
          (closedBall (x₀ a) (R a)) ∧
        ContDiffOn ℝ 2 (u₀ a) (ball (x₀ a) (R a)) ∧
        (∀ x ∈ ball (x₀ a) (R a), fderiv ℝ (u₀ a) x = v₀ a x) ∧
        (∀ x ∈ ball (x₀ a) (R a), fderiv ℝ (fderiv ℝ (u₀ a)) x = w₀ a x) ∧
        HolderOnWith H α (iteratedFDeriv ℝ 2 (u₀ a)) (ball (x₀ a) (R a)) := by
  induction N with
  | zero =>
    exact ⟨id, Fin.elim0, Fin.elim0, Fin.elim0, strictMono_id, fun a ↦ Fin.elim0 a⟩
  | succ N ih =>
    obtain ⟨φ₁, u₁, v₁, w₁, hφ₁, hres₁⟩ := ih
      (U := fun a ↦ U a.castSucc) (fun a ↦ hU a.castSucc)
      (x₀ := fun a ↦ x₀ a.castSucc) (R := fun a ↦ R a.castSucc)
      (fun a ↦ hR a.castSucc) (fun a ↦ hsub a.castSucc)
      (u := fun k a ↦ u k a.castSucc)
      (fun k a ↦ hu k a.castSucc) (fun k a ↦ hC2 k a.castSucc) (fun k a ↦ hhol k a.castSucc)
    obtain ⟨φ₂, uLast, vLast, wLast, hφ₂, h0L, h1L, h2L, hcdL, hf1L, hf2L, hholL⟩ :=
      exists_subseq_c2_tendsto_of_c2alpha_bound (hU (Fin.last N)) (hR (Fin.last N))
        (hsub (Fin.last N)) hα hα1 hM
        (u := fun k ↦ u (φ₁ k) (Fin.last N))
        (fun k ↦ hu (φ₁ k) (Fin.last N))
        (fun k ↦ hC2 (φ₁ k) (Fin.last N))
        (fun k ↦ hhol (φ₁ k) (Fin.last N))
    refine ⟨φ₁ ∘ φ₂, Fin.snoc u₁ uLast, Fin.snoc v₁ vLast, Fin.snoc w₁ wLast,
      hφ₁.comp hφ₂, fun a ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · simp only [Fin.snoc_last]
      exact ⟨h0L, h1L, h2L, hcdL, hf1L, hf2L, hholL⟩
    · simp only [Fin.snoc_castSucc]
      obtain ⟨h0, h1, h2, hcd, hf1, hf2, hhl⟩ := hres₁ i
      exact ⟨fun s hs ↦ hφ₂.tendsto_atTop.eventually (h0 s hs),
        fun s hs ↦ hφ₂.tendsto_atTop.eventually (h1 s hs),
        fun s hs ↦ hφ₂.tendsto_atTop.eventually (h2 s hs),
        hcd, hf1, hf2, hhl⟩

/-- **Local-to-global Hölder patching on a compact set**: a continuous function on a compact metric
set `K` that is locally `α`-Hölder around every point of `K` is globally `α`-Hölder on `K`. -/
theorem exists_holderOnWith_of_locally_holder
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {K : Set X} (hK : IsCompact K) {α : ℝ≥0} {f : X → Y}
    (hcont : ContinuousOn f K)
    (hloc : ∀ x ∈ K, ∃ δ > 0, ∃ C : ℝ≥0, HolderOnWith C α f (K ∩ ball x δ)) :
    ∃ C : ℝ≥0, HolderOnWith C α f K := by
  by_cases hKne : K.Nonempty
  · choose δ hδ_pos C_loc hC_loc using fun x : K ↦ hloc x.val x.property
    have hcov : K ⊆ ⋃ x : K, ball x.val (δ x / 2) := fun y hy ↦
      mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (half_pos (hδ_pos ⟨y, hy⟩))⟩
    obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.val (δ x / 2))
      (fun _ ↦ isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      obtain ⟨y, hy⟩ := hKne
      have := ht_cov hy
      rw [mem_iUnion₂] at this
      obtain ⟨x, hx, _⟩ := this
      exact ⟨x, hx⟩
    obtain ⟨x_max, -, hx_max⟩ := Finset.exists_max_image t C_loc ht_ne
    obtain ⟨x_min, -, hx_min⟩ := Finset.exists_min_image t (fun x ↦ δ x / 2) ht_ne
    set r₀ : ℝ := δ x_min / 2
    have hr₀ : 0 < r₀ := half_pos (hδ_pos x_min)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
    have hM_nn : 0 ≤ M := by
      obtain ⟨y, hy⟩ := hKne
      exact (norm_nonneg _).trans (hM y hy)
    have hrpow_pos : 0 < r₀ ^ (α : ℝ) := Real.rpow_pos_of_pos hr₀ _
    set C_far : ℝ≥0 := ((2 * M) / r₀ ^ (α : ℝ)).toNNReal
    set C_tot : ℝ≥0 := max (C_loc x_max) C_far
    refine ⟨C_tot, holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ ?_⟩
    by_cases hnear : dist x y < r₀
    · have hxcov := ht_cov hx
      rw [mem_iUnion₂] at hxcov
      obtain ⟨p, hpt, hxp⟩ := hxcov
      have hrp : r₀ ≤ δ p / 2 := hx_min p hpt
      have hxp' : x ∈ K ∩ ball p.val (δ p) := ⟨hx, mem_ball.mpr (by
        have := mem_ball.mp hxp; linarith [hδ_pos p])⟩
      have hyp' : y ∈ K ∩ ball p.val (δ p) := ⟨hy, mem_ball.mpr (by
        have h1 := mem_ball.mp hxp
        have h2 := dist_triangle y x p.val
        rw [dist_comm y x] at h2
        linarith)⟩
      have hloc_le := (holderOnWith_iff_dist_le.mp (hC_loc p)) x hxp' y hyp'
      have hC_le : (C_loc p : ℝ) ≤ (C_tot : ℝ) :=
        NNReal.coe_le_coe.mpr ((hx_max p hpt).trans (le_max_left _ _))
      exact hloc_le.trans (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg dist_nonneg _))
    · have hnear' : r₀ ≤ dist x y := le_of_not_gt hnear
      have hdist_f : dist (f x) (f y) ≤ 2 * M := by
        rw [dist_eq_norm]
        calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM x hx) (hM y hy)
          _ = 2 * M := by ring
      have hpow_le : r₀ ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
        Real.rpow_le_rpow hr₀.le hnear' (NNReal.coe_nonneg α)
      have hC_far_coe : (C_far : ℝ) = (2 * M) / r₀ ^ (α : ℝ) :=
        Real.coe_toNNReal _ (div_nonneg (by linarith) hrpow_pos.le)
      have hC_le : (C_far : ℝ) ≤ (C_tot : ℝ) :=
        NNReal.coe_le_coe.mpr (le_max_right _ _)
      calc dist (f x) (f y) ≤ 2 * M := hdist_f
        _ = (2 * M) / r₀ ^ (α : ℝ) * r₀ ^ (α : ℝ) := (div_mul_cancel₀ _ hrpow_pos.ne').symm
        _ ≤ (2 * M) / r₀ ^ (α : ℝ) * dist x y ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_left hpow_le (div_nonneg (by linarith) hrpow_pos.le)
        _ = (C_far : ℝ) * dist x y ^ (α : ℝ) := by rw [hC_far_coe]
        _ ≤ (C_tot : ℝ) * dist x y ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg dist_nonneg _)
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨0, holderOnWith_iff_dist_le.mpr fun _ hx ↦ hx.elim⟩

end CompactnessAndPatching

/-! ### Section 2: Local `C^{m, α}` Regularity Predicate `IsCkHolderOn` -/

section LocalCkHolder

/-- Local `C^{m, α}` regularity on an open set `U`:
- `m = 0`: `f` is continuous on `U` and `α`-Hölder on every compact subset `K ⊆ U`;
- `m + 1`: `f` is `C¹` on `U` and every directional derivative `x ↦ fderiv ℝ f x v` satisfies
  `IsCkHolderOn α U m`. -/
def IsCkHolderOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (U : Set E) : ℕ → (E → F) → Prop
  | 0, f => ContinuousOn f U ∧ ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C α f K
  | m + 1, f => ContDiffOn ℝ 1 f U ∧ ∀ v : E, IsCkHolderOn α U m (fun x ↦ fderiv ℝ f x v)

@[simp]
theorem isCkHolderOn_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E} {f : E → F} :
    IsCkHolderOn α U 0 f ↔
      ContinuousOn f U ∧ ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C α f K := Iff.rfl

@[simp]
theorem isCkHolderOn_succ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E} {m : ℕ} {f : E → F} :
    IsCkHolderOn α U (m + 1) f ↔
      ContDiffOn ℝ 1 f U ∧ ∀ v : E, IsCkHolderOn α U m (fun x ↦ fderiv ℝ f x v) := Iff.rfl

/-- Restriction of `IsCkHolderOn` to a subset `U' ⊆ U`. -/
theorem IsCkHolderOn.mono {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U U' : Set E} {m : ℕ} {f : E → F}
    (hf : IsCkHolderOn α U m f) (hsub : U' ⊆ U) : IsCkHolderOn α U' m f := by
  induction m generalizing f with
  | zero => exact ⟨hf.1.mono hsub, fun K hK hKc ↦ hf.2 K (hK.trans hsub) hKc⟩
  | succ m ih => exact ⟨hf.1.mono hsub, fun v ↦ ih (hf.2 v)⟩

/-- Congruence of `IsCkHolderOn` on an open set `U`. -/
theorem IsCkHolderOn.congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {m : ℕ}
    {f g : E → F} (hf : IsCkHolderOn α U m f) (hfg : EqOn f g U) :
    IsCkHolderOn α U m g := by
  induction m generalizing f g with
  | zero =>
    refine ⟨hf.1.congr hfg.symm, fun K hK hKc ↦ ?_⟩
    obtain ⟨C, hC⟩ := hf.2 K hK hKc
    exact ⟨C, holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ by
      rw [← hfg (hK hx), ← hfg (hK hy)]
      exact (holderOnWith_iff_dist_le.mp hC) x hx y hy⟩
  | succ m ih =>
    refine ⟨hf.1.congr hfg.symm, fun v ↦ ih (hf.2 v) fun x hx ↦ ?_⟩
    have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, hfg⟩
    rw [hev.fderiv_eq]

/-- Every `C¹` function on an open set `U` is locally `α`-Hölder (`0 < α ≤ 1`). -/
theorem isCkHolderOn_zero_of_contDiffOn_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    (hα : 0 < α) (hα1 : α ≤ 1) {f : E → F} (hf : ContDiffOn ℝ 1 f U) :
    IsCkHolderOn α U 0 f := by
  refine ⟨hf.continuousOn, fun K hK hKc ↦
    exists_holderOnWith_of_locally_holder hKc (hf.continuousOn.mono hK) fun x hx ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU x (hK hx)
  have hcont_at : ContinuousAt (fderiv ℝ f) x :=
    (hf.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn.continuousAt
      (hU.mem_nhds (hK hx))
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont_at 1 zero_lt_one
  set s : ℝ := min (δ / 2) (ρ / 2)
  have hs_pos : 0 < s := lt_min (half_pos hδ_pos) (half_pos hρ_pos)
  have hs_sub : ball x s ⊆ U := (ball_subset_ball (by linarith [min_le_left (δ / 2) (ρ / 2)])).trans
    hδ_sub
  set M : ℝ := ‖fderiv ℝ f x‖ + 1
  have hM_nn : 0 ≤ M := by positivity
  have hlip : ∀ y ∈ ball x s, ∀ z ∈ ball x s, dist (f y) (f z) ≤ M * dist y z := by
    intro y hy z hz
    rw [dist_eq_norm, dist_eq_norm]
    refine (convex_ball x s).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ hz hy
    · intro w hw
      exact (hf.contDiffAt (hU.mem_nhds (hs_sub hw))).differentiableAt (by norm_num)
    · intro w hw
      have hw_ρ : dist w x < ρ := lt_of_lt_of_le (mem_ball.mp hw)
        ((min_le_right _ _).trans (by linarith))
      have hdist : ‖fderiv ℝ f w - fderiv ℝ f x‖ < 1 := by
        simpa [dist_eq_norm] using hρ hw_ρ
      have := norm_sub_norm_le (fderiv ℝ f w) (fderiv ℝ f x)
      linarith
  refine ⟨s, hs_pos, M.toNNReal * ((2 * s) ^ (1 - (α : ℝ))).toNNReal,
    holderOnWith_iff_dist_le.mpr fun y hy z hz ↦ ?_⟩
  have hdist_le : dist y z ≤ 2 * s := by
    have h1 := mem_ball.mp hy.2
    have h2 := mem_ball.mp hz.2
    calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ = dist y x + dist z x := by rw [dist_comm x z]
      _ ≤ 2 * s := by linarith
  have hdiff_nn : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hα1)
  rw [NNReal.coe_mul, Real.coe_toNNReal M hM_nn, Real.coe_toNNReal _ (by positivity)]
  by_cases hd0 : dist y z = 0
  · have h1 := hlip y hy.2 z hz.2
    rw [hd0, mul_zero] at h1
    rw [hd0, Real.zero_rpow (NNReal.coe_pos.mpr hα).ne', mul_zero]
    exact h1
  · have hd_pos : 0 < dist y z := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    have hsplit : dist y z = dist y z ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ) := by
      rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
    have hrpow : dist y z ^ (1 - (α : ℝ)) ≤ (2 * s) ^ (1 - (α : ℝ)) :=
      Real.rpow_le_rpow dist_nonneg hdist_le hdiff_nn
    calc dist (f y) (f z) ≤ M * dist y z := hlip y hy.2 z hz.2
      _ = M * dist y z ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ) := by
            conv_lhs => rw [hsplit]
            ring
      _ ≤ M * (2 * s) ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ) := by gcongr

/-- Lowering the order of `IsCkHolderOn` by one. -/
theorem IsCkHolderOn.of_succ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    (hα : 0 < α) (hα1 : α ≤ 1) {m : ℕ} {f : E → F}
    (hf : IsCkHolderOn α U (m + 1) f) : IsCkHolderOn α U m f := by
  induction m generalizing f with
  | zero => exact isCkHolderOn_zero_of_contDiffOn_one hU hα hα1 hf.1
  | succ m ih => exact ⟨hf.1, fun v ↦ ih (hf.2 v)⟩

/-- Monotonicity of `IsCkHolderOn` in the order `m`. -/
theorem IsCkHolderOn.of_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    (hα : 0 < α) (hα1 : α ≤ 1) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {f : E → F}
    (hf : IsCkHolderOn α U m₂ f) : IsCkHolderOn α U m₁ f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simpa using hf
  | succ k ih => exact ih (hf.of_succ hU hα hα1)

/-- `IsCkHolderOn α U m f` implies `ContDiffOn ℝ m f U` in finite dimensions. -/
theorem IsCkHolderOn.contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {m : ℕ} {f : E → F}
    (hf : IsCkHolderOn α U m f) : ContDiffOn ℝ m f U := by
  induction m generalizing f with
  | zero => exact contDiffOn_zero.mpr hf.1
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_apply hU.uniqueDiffOn]
    refine ⟨hf.1.differentiableOn one_ne_zero, by simp, fun v ↦ ?_⟩
    exact (ih (hf.2 v)).congr fun x hx ↦ by rw [fderivWithin_of_isOpen hU hx]

/-- Every `C^∞` function on an open set `U` is `IsCkHolderOn α U m` for all `m`. -/
theorem isCkHolderOn_of_contDiffOn_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    (hα : 0 < α) (hα1 : α ≤ 1) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) :
    IsCkHolderOn α U m f := by
  induction m generalizing f with
  | zero => exact isCkHolderOn_zero_of_contDiffOn_one hU hα hα1 (hf.of_le (by simp))
  | succ m ih =>
    refine ⟨hf.of_le (by simp), fun v ↦ ih ?_⟩
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
      hf.fderiv_of_isOpen hU (by simp)
    exact hfd.clm_apply contDiffOn_const

theorem IsCkHolderOn.const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    (hα : 0 < α) (hα1 : α ≤ 1) (m : ℕ) (c : F) :
    IsCkHolderOn α U m (fun _ : E ↦ c) :=
  isCkHolderOn_of_contDiffOn_infty hU hα hα1 contDiffOn_const m

theorem IsCkHolderOn.clm_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {m : ℕ} (L : F →L[ℝ] G) {f : E → F}
    (hf : IsCkHolderOn α U m f) : IsCkHolderOn α U m (fun x ↦ L (f x)) := by
  induction m generalizing f with
  | zero =>
    refine ⟨L.continuous.comp_continuousOn hf.1, fun K hK hKc ↦ ?_⟩
    obtain ⟨C, hC⟩ := hf.2 K hK hKc
    refine ⟨‖L‖₊ * C, holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ ?_⟩
    have h1 := (holderOnWith_iff_dist_le.mp hC) x hx y hy
    rw [dist_eq_norm] at h1 ⊢
    rw [← map_sub, NNReal.coe_mul, mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg L))
  | succ m ih =>
    refine ⟨L.contDiff.comp_contDiffOn hf.1, fun v ↦ ?_⟩
    refine (ih (hf.2 v)).congr hU fun x hx ↦ ?_
    have hd : DifferentiableAt ℝ f x :=
      (hf.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    exact ((L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv ▸ rfl :
      L (fderiv ℝ f x v) = fderiv ℝ (fun y ↦ L (f y)) x v)

theorem IsCkHolderOn.add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {m : ℕ}
    {f g : E → F} (hf : IsCkHolderOn α U m f) (hg : IsCkHolderOn α U m g) :
    IsCkHolderOn α U m (fun x ↦ f x + g x) := by
  induction m generalizing f g with
  | zero =>
    refine ⟨hf.1.add hg.1, fun K hK hKc ↦ ?_⟩
    obtain ⟨Cf, hCf⟩ := hf.2 K hK hKc
    obtain ⟨Cg, hCg⟩ := hg.2 K hK hKc
    refine ⟨Cf + Cg, holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ ?_⟩
    have h1 := (holderOnWith_iff_dist_le.mp hCf) x hx y hy
    have h2 := (holderOnWith_iff_dist_le.mp hCg) x hx y hy
    rw [dist_eq_norm] at h1 h2 ⊢
    rw [NNReal.coe_add, add_mul]
    calc ‖(f x + g x) - (f y + g y)‖ = ‖(f x - f y) + (g x - g y)‖ := by congr 1; abel
      _ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_add_le _ _
      _ ≤ (Cf : ℝ) * dist x y ^ (α : ℝ) + (Cg : ℝ) * dist x y ^ (α : ℝ) := add_le_add h1 h2
  | succ m ih =>
    refine ⟨hf.1.add hg.1, fun v ↦ ?_⟩
    refine (ih (hf.2 v) (hg.2 v)).congr hU fun x hx ↦ ?_
    have hdf : DifferentiableAt ℝ f x :=
      (hf.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hdg : DifferentiableAt ℝ g x :=
      (hg.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    exact ((hdf.hasFDerivAt.add hdg.hasFDerivAt).fderiv ▸ rfl :
      fderiv ℝ f x v + fderiv ℝ g x v = fderiv ℝ (fun y ↦ f y + g y) x v)

theorem IsCkHolderOn.neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {m : ℕ}
    {f : E → F} (hf : IsCkHolderOn α U m f) : IsCkHolderOn α U m (fun x ↦ -f x) :=
  hf.clm_comp hU (-ContinuousLinearMap.id ℝ F)

theorem IsCkHolderOn.sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {m : ℕ}
    {f g : E → F} (hf : IsCkHolderOn α U m f) (hg : IsCkHolderOn α U m g) :
    IsCkHolderOn α U m (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hU (hg.neg hU)

theorem IsCkHolderOn.smul_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {m : ℕ}
    (c : ℝ) {f : E → F} (hf : IsCkHolderOn α U m f) : IsCkHolderOn α U m (fun x ↦ c • f x) :=
  hf.clm_comp hU (c • ContinuousLinearMap.id ℝ F)

theorem IsCkHolderOn.finset_sum {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    (hα : 0 < α) (hα1 : α ≤ 1) {m : ℕ} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, IsCkHolderOn α U m (f i)) :
    IsCkHolderOn α U m (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCkHolderOn.const hU hα hα1 m (0 : F)
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add hU h2

theorem IsCkHolderOn.mul {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing A] [NormedAlgebra ℝ A] {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    (hα : 0 < α) (hα1 : α ≤ 1) {m : ℕ} {f g : E → A}
    (hf : IsCkHolderOn α U m f) (hg : IsCkHolderOn α U m g) :
    IsCkHolderOn α U m (fun x ↦ f x * g x) := by
  induction m generalizing f g with
  | zero =>
    refine ⟨hf.1.mul hg.1, fun K hK hKc ↦ ?_⟩
    obtain ⟨Cf, hCf⟩ := hf.2 K hK hKc
    obtain ⟨Cg, hCg⟩ := hg.2 K hK hKc
    obtain ⟨Mf, hMf⟩ := hKc.exists_bound_of_continuousOn (hf.1.mono hK)
    obtain ⟨Mg, hMg⟩ := hKc.exists_bound_of_continuousOn (hg.1.mono hK)
    set Mf' : ℝ≥0 := (max Mf 0).toNNReal
    set Mg' : ℝ≥0 := (max Mg 0).toNNReal
    refine ⟨Mf' * Cg + Mg' * Cf, holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ ?_⟩
    have h1 := (holderOnWith_iff_dist_le.mp hCf) x hx y hy
    have h2 := (holderOnWith_iff_dist_le.mp hCg) x hx y hy
    rw [dist_eq_norm] at h1 h2 ⊢
    have hfx : ‖f x‖ ≤ Mf' := by
      rw [Real.coe_toNNReal _ (le_max_right _ _)]
      exact (hMf x hx).trans (le_max_left _ _)
    have hgy : ‖g y‖ ≤ Mg' := by
      rw [Real.coe_toNNReal _ (le_max_right _ _)]
      exact (hMg y hy).trans (le_max_left _ _)
    calc ‖f x * g x - f y * g y‖ = ‖f x * (g x - g y) + (f x - f y) * g y‖ := by
            congr 1; ring
      _ ≤ ‖f x * (g x - g y)‖ + ‖(f x - f y) * g y‖ := norm_add_le _ _
      _ ≤ ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (Mf' : ℝ) * ((Cg : ℝ) * dist x y ^ (α : ℝ)) +
            ((Cf : ℝ) * dist x y ^ (α : ℝ)) * (Mg' : ℝ) := by
            gcongr
      _ = ((Mf' * Cg + Mg' * Cf : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring
  | succ m ih =>
    refine ⟨hf.1.mul hg.1, fun v ↦ ?_⟩
    have h1 := ih (hf.of_succ hU hα hα1) (hg.2 v)
    have h2 := ih (hf.2 v) (hg.of_succ hU hα hα1)
    refine (h1.add hU h2).congr hU fun x hx ↦ ?_
    have hdf : DifferentiableAt ℝ f x :=
      (hf.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hdg : DifferentiableAt ℝ g x :=
      (hg.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hprod := (hdf.hasFDerivAt.mul hdg.hasFDerivAt).fderiv
    have hval := congrArg (fun L : E →L[ℝ] A ↦ L v) hprod.symm
    simpa [Pi.mul_def, mul_comm] using hval

theorem IsCkHolderOn.finset_prod {E A ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing A] [NormedAlgebra ℝ A] {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    (hα : 0 < α) (hα1 : α ≤ 1) {m : ℕ} (s : Finset ι) {f : ι → E → A}
    (hf : ∀ i ∈ s, IsCkHolderOn α U m (f i)) :
    IsCkHolderOn α U m (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCkHolderOn.const hU hα hα1 m (1 : A)
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.prod_insert ha] using h1.mul hU hα hα1 h2

theorem IsCkHolderOn.inv {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {α : ℝ≥0} {U : Set E} (hU : IsOpen U) (hα : 0 < α) (hα1 : α ≤ 1) {m : ℕ}
    {f : E → 𝕜} (hf : IsCkHolderOn α U m f) (hne : ∀ x ∈ U, f x ≠ 0) :
    IsCkHolderOn α U m (fun x ↦ (f x)⁻¹) := by
  induction m generalizing f with
  | zero =>
    refine ⟨hf.1.inv₀ hne, fun K hK hKc ↦ ?_⟩
    by_cases hKne : K.Nonempty
    · obtain ⟨Cf, hCf⟩ := hf.2 K hK hKc
      obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hKne (hf.1.mono hK).norm
      set δ : ℝ := ‖f x₀‖
      have hδ : 0 < δ := norm_pos_iff.mpr (hne x₀ (hK hx₀))
      set Cinv : ℝ≥0 := (Cf : ℝ≥0) * (δ ^ 2)⁻¹.toNNReal
      refine ⟨Cinv, holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ ?_⟩
      have hfx : δ ≤ ‖f x‖ := hmin hx
      have hfy : δ ≤ ‖f y‖ := hmin hy
      have hdiff : (f x)⁻¹ - (f y)⁻¹ = (f y - f x) / (f x * f y) := by
        field_simp [hne x (hK hx), hne y (hK hy)]
      have h1 := (holderOnWith_iff_dist_le.mp hCf) x hx y hy
      rw [dist_eq_norm] at h1 ⊢
      rw [hdiff, norm_div, norm_mul, norm_sub_rev]
      have hCinv_coe : (Cinv : ℝ) = (Cf : ℝ) / δ ^ 2 := by
        simp [Cinv, Real.coe_toNNReal _ (by positivity : 0 ≤ (δ ^ 2)⁻¹), div_eq_mul_inv]
      rw [hCinv_coe, div_mul_eq_mul_div]
      calc ‖f x - f y‖ / (‖f x‖ * ‖f y‖) ≤ ‖f x - f y‖ / (δ * δ) :=
              div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by gcongr)
        _ = ‖f x - f y‖ / δ ^ 2 := by rw [sq]
        _ ≤ ((Cf : ℝ) * dist x y ^ (α : ℝ)) / δ ^ 2 :=
              div_le_div_of_nonneg_right h1 (by positivity)
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact ⟨0, holderOnWith_iff_dist_le.mpr fun _ hx ↦ hx.elim⟩
  | succ m ih =>
    have hcd : ContDiffOn ℝ 1 (fun x ↦ (f x)⁻¹) U := hf.1.inv hne
    have hinv_m : IsCkHolderOn α U m (fun x ↦ (f x)⁻¹) := ih (hf.of_succ hU hα hα1) hne
    refine ⟨hcd, fun v ↦ ?_⟩
    have hprod := ((hinv_m.neg hU).mul hU hα hα1 hinv_m).mul hU hα hα1 (hf.2 v)
    refine hprod.congr hU fun x hx ↦ ?_
    have hdf : DifferentiableAt ℝ f x :=
      (hf.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hinv_der :=
      ((hasDerivAt_inv (hne x hx)).hasFDerivAt.restrictScalars ℝ).comp x hdf.hasFDerivAt
    have hval := congrArg (fun L : E →L[ℝ] 𝕜 ↦ L v) hinv_der.fderiv.symm
    change -(f x)⁻¹ * (f x)⁻¹ * fderiv ℝ f x v = fderiv ℝ ((fun y ↦ y⁻¹) ∘ f) x v
    rw [← hval]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, sq, mul_inv]
    ring

theorem IsCkHolderOn.matrix_det {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing A] [NormedAlgebra ℝ A] {n : ℕ} {α : ℝ≥0} {U : Set E} (hU : IsOpen U)
    (hα : 0 < α) (hα1 : α ≤ 1) {m : ℕ} {M : E → Matrix (Fin n) (Fin n) A}
    (hM : ∀ i j, IsCkHolderOn α U m (fun x ↦ M x i j)) :
    IsCkHolderOn α U m (fun x ↦ (M x).det) := by
  have heq : (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin n, M x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, Algebra.smul_def, map_intCast]
  rw [heq]
  exact IsCkHolderOn.finset_sum hU hα hα1 Finset.univ fun σ _ ↦
    (IsCkHolderOn.finset_prod hU hα hα1 Finset.univ fun i _ ↦ hM (σ i) i).smul_const hU _

theorem IsCkHolderOn.matrix_inv {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {n : ℕ} {α : ℝ≥0} {U : Set E} (hU : IsOpen U) (hα : 0 < α) (hα1 : α ≤ 1) {m : ℕ}
    {M : E → Matrix (Fin n) (Fin n) 𝕜}
    (hM : ∀ i j, IsCkHolderOn α U m (fun x ↦ M x i j))
    (hunit : ∀ x ∈ U, (M x).det ≠ 0) (i j : Fin n) :
    IsCkHolderOn α U m (fun x ↦ (M x)⁻¹ i j) := by
  have hdet_inv : IsCkHolderOn α U m (fun x ↦ ((M x).det)⁻¹) :=
    (IsCkHolderOn.matrix_det hU hα hα1 hM).inv hU hα hα1 hunit
  have hadj : IsCkHolderOn α U m (fun x ↦ (M x).adjugate i j) := by
    have heq : (fun x ↦ (M x).adjugate i j) =
        fun x ↦ (Matrix.of fun r c ↦
          if r = j then Pi.single (M := fun _ : Fin n ↦ 𝕜) i (1 : 𝕜) c else M x r c).det := by
      funext x
      rw [Matrix.adjugate_apply]
      congr 1
      ext r c
      by_cases hr : r = j
      · subst hr; simp [Matrix.updateRow_self]
      · simp [hr]
    rw [heq]
    refine IsCkHolderOn.matrix_det hU hα hα1 fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr
      simpa using IsCkHolderOn.const hU hα hα1 m
        (Pi.single (M := fun _ : Fin n ↦ 𝕜) i (1 : 𝕜) c)
    · simpa [hr] using hM r c
  refine (hdet_inv.mul hU hα hα1 hadj).congr hU fun x hx ↦ ?_
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

theorem IsCkHolderOn.comp_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {U : Set E} (hU : IsOpen U) (hα : 0 < α) (hα1 : α ≤ 1) {m : ℕ}
    {f : E → ℝ} (hf : IsCkHolderOn α U m f) :
    IsCkHolderOn α U m (fun x ↦ Real.exp (f x)) := by
  induction m generalizing f with
  | zero =>
    refine ⟨Real.continuous_exp.comp_continuousOn hf.1, fun K hK hKc ↦ ?_⟩
    obtain ⟨Cf, hCf⟩ := hf.2 K hK hKc
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hf.1.mono hK)
    set L : ℝ≥0 := (Real.exp (max M 0)).toNNReal
    refine ⟨L * Cf, holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ ?_⟩
    have hfx : f x ≤ max M 0 := (le_abs_self _).trans ((hM x hx).trans (le_max_left _ _))
    have hfy : f y ≤ max M 0 := (le_abs_self _).trans ((hM y hy).trans (le_max_left _ _))
    have hexp_lip : |Real.exp (f x) - Real.exp (f y)| ≤ Real.exp (max M 0) * |f x - f y| := by
      have hconv : Convex ℝ (Set.Iic (max M 0)) := convex_Iic _
      have h1 := hconv.norm_image_sub_le_of_norm_fderiv_le
        (f := Real.exp) (fun z _ ↦ Real.differentiableAt_exp)
        (fun z hz ↦ by
          rw [← norm_deriv_eq_norm_fderiv, Real.deriv_exp, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos z)]
          exact Real.exp_le_exp.mpr hz) hfy hfx
      simpa [Real.norm_eq_abs] using h1
    have h1 := (holderOnWith_iff_dist_le.mp hCf) x hx y hy
    rw [Real.dist_eq] at h1 ⊢
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le, mul_assoc]
    exact hexp_lip.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
  | succ m ih =>
    refine ⟨Real.contDiff_exp.comp_contDiffOn hf.1, fun v ↦ ?_⟩
    refine ((ih (hf.of_succ hU hα hα1)).mul hU hα hα1 (hf.2 v)).congr hU fun x hx ↦ ?_
    have hdf : DifferentiableAt ℝ f x :=
      (hf.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hder := (hdf.hasFDerivAt.exp).fderiv
    change Real.exp (f x) * fderiv ℝ f x v = fderiv ℝ (fun y ↦ Real.exp (f y)) x v
    rw [hder]
    simp

/-- Classical `C²` plus local `α`-Hölder second derivative implies `IsCkHolderOn α U 2`. -/
theorem isCkHolderOn_two_of_contDiffOn_two_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f U)
    (hhol : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ 2 f) K) :
    IsCkHolderOn α U 2 f := by
  refine ⟨hf.of_le (by norm_num), fun v ↦ ⟨?_, fun w ↦ ?_⟩⟩
  · exact (hf.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const
  · have hfd2 : ContDiffOn ℝ 0 (fun x ↦ fderiv ℝ (fderiv ℝ f) x w v) U := by
      have h0 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ f)) U :=
        (hf.fderiv_of_isOpen hU (m := 1) (by norm_num)).fderiv_of_isOpen hU (m := 0) (by norm_num)
      exact (h0.clm_apply contDiffOn_const).clm_apply contDiffOn_const
    have hcongr : ∀ x ∈ U, fderiv ℝ (fderiv ℝ f) x w v =
        fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w := fun x hx ↦ by
      have hhas : HasFDerivAt (fun y ↦ fderiv ℝ f y v)
          ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
        (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
          ((hf.contDiffAt (hU.mem_nhds hx)).hasFDerivAt_fderiv le_rfl)
      rw [hhas.fderiv]
      rfl
    refine ⟨(contDiffOn_zero.mp hfd2).congr fun x hx ↦ (hcongr x hx).symm, fun K hK hKc ↦ ?_⟩
    obtain ⟨C, hC⟩ := hhol K hK hKc
    have hC2 := (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two f).mpr hC
    refine ⟨C * ‖w‖₊ * ‖v‖₊, holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ ?_⟩
    rw [← hcongr x (hK hx), ← hcongr y (hK hy)]
    have h1 := (holderOnWith_iff_dist_le.mp hC2) x hx y hy
    rw [dist_eq_norm] at h1 ⊢
    have hsub : fderiv ℝ (fderiv ℝ f) x w v - fderiv ℝ (fderiv ℝ f) y w v =
        (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) w v := rfl
    rw [hsub]
    calc ‖(fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) w v‖
        ≤ ‖(fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) w‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ * ‖w‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ((C : ℝ) * dist x y ^ (α : ℝ) * ‖w‖) * ‖v‖ := by gcongr
      _ = ((C * ‖w‖₊ * ‖v‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring

/-- On `EuclideanSpace ℝ (Fin d)`, `IsCkHolderOn α U (m + 1)` follows from checking the `d`
coordinate directional derivatives `e_k`. -/
theorem isCkHolderOn_succ_of_basis_fderiv
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hα : 0 < α) (hα1 : α ≤ 1) {m : ℕ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf1 : ContDiffOn ℝ 1 f U)
    (hdir : ∀ k : Fin d,
      IsCkHolderOn α U m (fun x ↦ fderiv ℝ f x (EuclideanSpace.single k 1))) :
    IsCkHolderOn α U (m + 1) f := by
  refine ⟨hf1, fun v ↦ ?_⟩
  have hsum : IsCkHolderOn α U m
      (fun x ↦ ∑ k : Fin d, v k • fderiv ℝ f x (EuclideanSpace.single k 1)) :=
    IsCkHolderOn.finset_sum hU hα hα1 Finset.univ fun k _ ↦ (hdir k).smul_const hU (v k)
  refine hsum.congr hU fun x _ ↦ ?_
  have hv : v = ∑ k : Fin d, v k • EuclideanSpace.single k (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul]

end LocalCkHolder

end TauCeti.MongeAmpere

end
