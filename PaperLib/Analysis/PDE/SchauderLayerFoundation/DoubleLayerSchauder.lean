/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Holder.BoundaryC1Holder
public import PaperLib.Analysis.Holder.DomainOperations
public import PaperLib.Analysis.Holder.HarmonicC1Holder
public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.Holder.BoundaryTrace
import PaperLib.Analysis.Holder.CkDomainNormal
import PaperLib.Analysis.Holder.ClosureC1Holder
import PaperLib.Analysis.PDE.SchauderLayerFoundation.AdjointCompactness
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.DoubleLayerKernel
import PaperLib.Analysis.PDE.SchauderLayerFoundation.TangentialKernel
import PaperLib.Analysis.PDE.SchauderLayerFoundation.MaueIntegration
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerKernel
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerLimit
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerSchauder
import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularKernels
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Holder.Bilinear

/-!
# Schauder Estimates and Compactness for the Double-Layer Potential

This file establishes interior and exterior-shell Schauder (`C^{1,α}`) mapping bounds for the
harmonic double-layer potential on bounded `C^{1,α}` domains in `ℝⁿ` (`n ≥ 3`, `0 < α < 1`),
Lyapunov–Tauber continuity of its normal derivative across the boundary, compactness of the
double-layer boundary operator on `C^{1,α}(∂Ω)`, and compactness of the single-layer boundary
operator on `C^{0,α}(∂Ω)`.

All declarations rely only on standard Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.doubleLayerPotential_interior_schauder`:
  boundedness of the
  interior double-layer potential from `BoundaryC1Holder α Ω` into `HarmonicClosureC1Holder α Ω`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.doubleLayerPotential_exteriorShell_schauder`:
  boundedness of the
  exterior-shell double-layer potential into `HarmonicClosureC1Holder α (ball 0 R \ closure Ω)` and
  Lyapunov–Tauber continuity of the normal derivative across `∂Ω`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.doubleLayerBoundaryOp_compact`:
  compactness of the double-layer
  boundary operator as an endomorphism of `BoundaryC1Holder α Ω`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.isCompactOperator_singleLayerBoundary_holder`:
  compactness of
  the single-layer boundary operator as an endomorphism of `HolderSpace α (frontier Ω) ℝ`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, 1983 (Chapters 4 and 6).
* G. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton University Press,
  1995 (Chapter 3).
-/

public section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open MeasureTheory Metric Set Filter TauCeti TauCeti.PDE HolderPotential
open scoped Topology InnerProductSpace NNReal

private theorem frontier_nonempty_of_isBoundedCkHolderDomain {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) : (frontier Ω).Nonempty := by
  by_contra hfr; rw [Set.not_nonempty_iff_eq_empty] at hfr
  have hcl : IsClopen Ω := ⟨by rw [← closure_eq_iff_isClosed, closure_eq_interior_union_frontier,
    hΩ.isOpen.interior_eq, hfr, Set.union_empty], hΩ.isOpen⟩
  obtain ⟨R, hR, hsub⟩ := exists_ball_containing_closure hΩ.isBounded
  have hpt := hsub (subset_closure (hcl.eq_univ hΩ.nonempty ▸ mem_univ
    (R • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))))
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hR, PiLp.norm_single, norm_one,
    mul_one] at hpt; linarith

private theorem exists_closest_frontier {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ z₀ : frontier Ω, ∀ y ∈ frontier Ω, ‖x - z₀.val‖ ≤ ‖x - y‖ := by
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_frontier_of_isBounded hΩ.isBounded).exists_isMinOn
    (frontier_nonempty_of_isBoundedCkHolderDomain hn hΩ)
    (continuous_const.sub continuous_id).norm.continuousOn
  exact ⟨⟨z₀, hz₀⟩, fun y hy ↦ hmin hy⟩

private theorem doubleLayerPotential_add_continuous {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (x : EuclideanSpace ℝ (Fin n))
    {f₁ f₂ : frontier Ω → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    doubleLayerPotential (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
        (extFrontierFun Ω fun w ↦ f₁ w + f₂ w) x =
      doubleLayerPotential (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω f₁) x +
        doubleLayerPotential (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω f₂) x := by
  have hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
  simp only [doubleLayerPotential_def]
  rw [show (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)
      (c1OutwardNormal hn₀ Ω y) * extFrontierFun Ω (fun w ↦ f₁ w + f₂ w) y) = (fun y ↦
      fderiv ℝ (laplaceFundamentalSolution n) (x - y) (c1OutwardNormal hn₀ Ω y) *
        extFrontierFun Ω f₁ y +
      fderiv ℝ (laplaceFundamentalSolution n) (x - y) (c1OutwardNormal hn₀ Ω y) *
        extFrontierFun Ω f₂ y) from by
    ext y
    have hfun : extFrontierFun Ω (fun w ↦ f₁ w + f₂ w) y =
        extFrontierFun Ω f₁ y + extFrontierFun Ω f₂ y := congrFun (extFrontierFun_add Ω f₁ f₂) y
    rw [hfun, mul_add],
    integral_add (integrable_doubleLayerKernel_mul_continuous hn hα₀ hΩ x hf₁)
      (integrable_doubleLayerKernel_mul_continuous hn hα₀ hΩ x hf₂), neg_add]

private noncomputable def doubleLayerGradCLM {n : ℕ} {α : ℝ≥0}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (L : HolderSpace α (frontier Ω) ℝ →L[ℝ] HarmonicClosureC1Holder α U) :
    BoundaryC1Holder α Ω →L[ℝ]
      HolderSpace α (closure U) (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  ∑ j : Fin n, ∑ i : Fin n,
    (HolderSpace.compLeftL ((ContinuousLinearMap.lsmul ℝ ℝ).flip (innerSL ℝ (e j)))).comp
      ((HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (e i))).comp
        (ClosureC1Holder.gradHolderCLM.comp (HarmonicClosureC1Holder.toClosureC1HolderCLM.comp
          (L.comp (tangentialCurlDerivCLM hΩ (e j) (e i))))))

private theorem doubleLayerGradCLM_apply {n : ℕ} {α : ℝ≥0}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (L : HolderSpace α (frontier Ω) ℝ →L[ℝ] HarmonicClosureC1Holder α U)
    (μ : BoundaryC1Holder α Ω) (z : closure U) (v : EuclideanSpace ℝ (Fin n)) :
    doubleLayerGradCLM hΩ L μ z v =
      ∑ i : Fin n, (L (tangentialCurlDerivCLM hΩ v (EuclideanSpace.single i 1) μ)).gradHolder
        z (EuclideanSpace.single i 1) := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have hlin : ∀ i : Fin n,
      (∑ j : Fin n, inner ℝ (e j) v • tangentialCurlDerivCLM hΩ (e j) (e i) μ) =
        tangentialCurlDerivCLM hΩ v (e i) μ := fun i ↦ by
    apply HolderSpace.ext; intro w; rw [HolderSpace.sum_apply]
    simp_rw [HolderSpace.smul_apply, smul_eq_mul, tangentialCurlDerivCLM_apply]
    conv_rhs => rw [← sum_single_inner_smul v]
    rw [inner_sum, inner_sum]
    simp_rw [real_inner_smul_right, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> ring
  rw [doubleLayerGradCLM, sum_apply]
  simp_rw [sum_apply, HolderSpace.sum_apply, sum_apply, ContinuousLinearMap.comp_apply,
    HolderSpace.compLeftL_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    smul_apply, smul_eq_mul, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
    ClosureC1Holder.gradHolderCLM_apply, HarmonicClosureC1Holder.toClosureC1HolderCLM_apply,
    HarmonicClosureC1Holder.gradHolder_eq]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hlin i, map_sum, ← HarmonicClosureC1Holder.toClosureC1HolderCLM_apply, map_sum,
    ← ClosureC1Holder.gradHolderCLM_apply, map_sum]
  simp only [map_smul, HolderSpace.sum_apply, sum_apply, HolderSpace.smul_apply, smul_apply,
    smul_eq_mul, ClosureC1Holder.gradHolderCLM_apply,
    HarmonicClosureC1Holder.toClosureC1HolderCLM_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private theorem exists_norm_fderiv_doubleLayerPotential_le_of_closedBall {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hcl : closure Ω ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : BoundaryC1Holder α Ω) {x : EuclideanSpace ℝ (Fin n)},
      x ∈ closedBall 0 R₀ \ frontier Ω →
        ‖fderiv ℝ (doubleLayerPotential (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω fun w ↦ μ w)) x‖ ≤ C * ‖μ‖ := by
  classical
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  obtain ⟨C_diff, hC_diff, hdiff⟩ :=
    exists_norm_fderiv_singleLayerPotential_sub_gradLim_le hn hα₀ hα₁ hΩ
  obtain ⟨C_lim, hC_lim, hlim⟩ := exists_norm_singleLayerGradLim_le hn hα₀ hα₁ hΩ
  let K : ℝ := ∑ j : Fin n, ∑ i : Fin n, ‖tangentialCurlDerivCLM hΩ (e j) (e i)‖
  let C : ℝ := (C_diff * (2 * R₀) ^ (α : ℝ) + (1 + C_lim)) * K + 1
  refine ⟨C, by positivity, fun μ x hx ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ := exists_closest_frontier hn hΩ x
  have hxz₀ : ‖x - z₀.val‖ ≤ 2 * R₀ := (norm_sub_le x z₀.val).trans (by
    linarith [mem_closedBall_zero_iff.mp hx.1,
      mem_ball_zero_iff.mp (hcl (frontier_subset_closure z₀.property))])
  have hxz₀_pow := Real.rpow_le_rpow (norm_nonneg _) hxz₀ α.coe_nonneg
  let cSide : ℝ := if x ∈ Ω then 1 else 0
  have hside : x ∈ Ω ∧ cSide = 1 ∨ x ∈ (closure Ω)ᶜ ∧ cSide = 0 := by
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl ⟨hxΩ, ite_eq_left_iff.mpr fun h ↦ absurd hxΩ h⟩
    · refine Or.inr ⟨?_, ite_eq_right_iff.mpr fun h ↦ absurd h hxΩ⟩
      rw [mem_compl_iff, closure_eq_interior_union_frontier, hΩ.isOpen.interior_eq]
      rintro (h1 | h2) <;> [exact hxΩ h1; exact hx.2 h2]
  have hcSide_bd : |cSide| ≤ 1 := by dsimp [cSide]; split_ifs <;> norm_num
  have hsingle_bd : ∀ (ν : HolderSpace α (frontier Ω) ℝ),
      ‖fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ ν w)) x‖ ≤
        (C_diff * (2 * R₀) ^ (α : ℝ) + (1 + C_lim)) * ‖ν‖ := fun ν ↦ by
    have htri := norm_add_le (fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ ν w)) x -
      singleLayerGradLim hn hα₀ hα₁ hΩ cSide ν z₀) (singleLayerGradLim hn hα₀ hα₁ hΩ cSide ν z₀)
    rw [sub_add_cancel] at htri
    calc _ ≤ _ := htri.trans (add_le_add (hdiff cSide ν hside z₀ hz₀) (hlim cSide ν z₀))
      _ ≤ C_diff * ‖ν‖ * (2 * R₀) ^ (α : ℝ) + (1 + C_lim) * ‖ν‖ := by gcongr
      _ = _ := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let df := fderiv ℝ (doubleLayerPotential (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
    (extFrontierFun Ω fun w ↦ μ w)) x
  rw [show df v = ∑ j : Fin n, (v.ofLp j) * df (e j) from by
    conv_lhs => rw [← sum_ofLp_single_smul v]
    simp_rw [map_sum, map_smul, smul_eq_mul]; rfl]
  have hterm : ∀ j : Fin n, ‖v.ofLp j * df (e j)‖ ≤
      ‖v‖ * ∑ i : Fin n, (C_diff * (2 * R₀) ^ (α : ℝ) + (1 + C_lim)) *
        (‖tangentialCurlDerivCLM hΩ (e j) (e i)‖ * ‖μ‖) := fun j ↦ by
    rw [norm_mul]; refine mul_le_mul (PiLp.norm_apply_le v j) ?_ (norm_nonneg _) (norm_nonneg _)
    change ‖fderiv ℝ (doubleLayerPotential (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
      (extFrontierFun Ω fun w ↦ μ w)) x (e j)‖ ≤ _
    rw [fderiv_doubleLayerPotential_eq_sum_singleLayer hn hΩ μ hx.2]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    let νij := tangentialCurlDerivCLM hΩ (e j) (e i) μ
    have hle1 := ((fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ νij w)) x).le_opNorm
      (e i)).trans (mul_le_mul_of_nonneg_right (hsingle_bd νij) (norm_nonneg _))
    rw [PiLp.norm_single, norm_one, mul_one] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_left ((tangentialCurlDerivCLM hΩ _ _).le_opNorm μ)
      (by positivity))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
  rw [show ∑ j : Fin n, ‖v‖ * ∑ i : Fin n, (C_diff * (2 * R₀) ^ (α : ℝ) + (1 + C_lim)) *
      (‖tangentialCurlDerivCLM hΩ (e j) (e i)‖ * ‖μ‖) =
      ((C_diff * (2 * R₀) ^ (α : ℝ) + (1 + C_lim)) * K) * ‖μ‖ * ‖v‖ by
    simp_rw [← Finset.mul_sum, mul_comm ‖v‖ _, ← Finset.sum_mul]; dsimp [K]; ring]
  have : (C_diff * (2 * R₀) ^ (α : ℝ) + (1 + C_lim)) * K ≤ C := by dsimp [C]; linarith
  gcongr

private theorem mem_interior_or_compl_closure_of_mem_closure {n : ℕ} {α : ℝ≥0}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (cSide : ℝ) (hside : (U ⊆ Ω ∧ cSide = 1) ∨ (U ⊆ (closure Ω)ᶜ ∧ cSide = 0))
    {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ closure U) (hxfr : x ∉ frontier Ω) :
    x ∈ Ω ∧ cSide = 1 ∨ x ∈ (closure Ω)ᶜ ∧ cSide = 0 := by
  rcases hside with ⟨hU, rfl⟩ | ⟨hU, rfl⟩
  · refine Or.inl ⟨?_, rfl⟩
    have hxcl := closure_mono hU hxU
    rw [closure_eq_interior_union_frontier, hΩ.isOpen.interior_eq] at hxcl
    exact hxcl.resolve_right hxfr
  · refine Or.inr ⟨?_, rfl⟩
    have hxcl := ((closure_mono (show U ⊆ Ωᶜ from fun _ ha h ↦ hU ha (subset_closure h))).trans
      hΩ.isOpen.isClosed_compl.closure_eq.subset) hxU
    rw [mem_compl_iff, closure_eq_interior_union_frontier, hΩ.isOpen.interior_eq]
    rintro (h1 | h2) <;> [exact hxcl h1; exact hxfr h2]

private theorem exists_dl_harmonicClosureC1Holder {n : ℕ} {α : ℝ≥0}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (cSide : ℝ)
    (hside : (U ⊆ Ω ∧ cSide = 1) ∨ (U ⊆ (closure Ω)ᶜ ∧ cSide = 0))
    (L : HolderSpace α (frontier Ω) ℝ →L[ℝ] HarmonicClosureC1Holder α U)
    (hL : ∀ (ν : HolderSpace α (frontier Ω) ℝ) (z : closure U),
      L ν z = singleLayerPotential Ω (extFrontierFun Ω fun w ↦ ν w) z.val) :
    ∃ W : BoundaryC1Holder α Ω →L[ℝ] HarmonicClosureC1Holder α U,
      ∀ (μ : BoundaryC1Holder α Ω) (z : closure U),
        (z.val ∉ frontier Ω → W μ z =
          doubleLayerPotential (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
            (extFrontierFun Ω fun w ↦ μ w) z.val) ∧
        (∀ hz : z.val ∈ frontier Ω, W μ z =
          (cSide - 2⁻¹) * μ ⟨z.val, hz⟩ +
          doubleLayerBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
            (extFrontierFun Ω fun w ↦ μ w) z.val) := by
  classical
  have : BoundedSpace (frontier Ω) :=
    boundedSpace_val_set_iff.mpr (hΩ.isBounded.closure.subset frontier_subset_closure)
  let hn₀ : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
  let dlp : BoundaryC1Holder α Ω → EuclideanSpace ℝ (Fin n) → ℝ := fun μ x ↦
    doubleLayerPotential hn₀ Ω (extFrontierFun Ω fun u ↦ μ u) x
  let inc0 := (HolderSpace.inclusionL (X := frontier Ω) (Y := ℝ) (α := α) (β := 0)
    bot_le).comp BoundaryC1Holder.valHolderCLM
  let Wbdry := (doubleLayerBoundaryOpHolderZeroCLM hn hα₀ hα₁ hΩ).comp inc0
  let bVal := fun (μ : BoundaryC1Holder α Ω) (w : frontier Ω) ↦ (cSide - 2⁻¹) * μ w + Wbdry μ w
  have hbVal_eq : ∀ μ (w : frontier Ω), bVal μ w = (cSide - 2⁻¹) * μ w +
      doubleLayerBoundaryOp hn₀ Ω (extFrontierFun Ω fun u ↦ μ u) w.val := fun μ w ↦ by
    dsimp [bVal, Wbdry, inc0]; rw [doubleLayerBoundaryOpHolderZeroCLM_apply]
    simp only [HolderSpace.inclusionL_apply, BoundaryC1Holder.valHolderCLM_apply,
      BoundaryC1Holder.valHolder_apply]
  let C_b : ℝ := |cSide - 2⁻¹| + ‖Wbdry‖; have hC_b : 0 ≤ C_b := by positivity
  have hbVal_sup : ∀ μ (w : frontier Ω), |bVal μ w| ≤ C_b * ‖μ‖ := fun μ w ↦ by
    have h1 : |(cSide - 2⁻¹) * μ w| ≤ |cSide - 2⁻¹| * ‖μ‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (BoundaryC1Holder.norm_apply_le μ w)
        (abs_nonneg _)
    exact (abs_add_le _ _).trans ((add_le_add h1 ((HolderSpace.norm_apply_le (Wbdry μ) w).trans
      (Wbdry.le_opNorm μ))).trans_eq (by dsimp [C_b]; ring))
  have hbVal_hol : ∀ μ (w₁ w₂ : frontier Ω),
      |bVal μ w₁ - bVal μ w₂| ≤ C_b * ‖μ‖ * ‖w₁.val - w₂.val‖ ^ (α : ℝ) := fun μ w₁ w₂ ↦ by
    have h1 : |μ w₁ - μ w₂| ≤ ‖μ‖ * ‖w₁.val - w₂.val‖ ^ (α : ℝ) := by
      have hh := (HolderSpace.holderWith_nnnorm μ.valHolder).dist_le w₁ w₂
      rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm, BoundaryC1Holder.valHolder_apply,
        BoundaryC1Holder.valHolder_apply] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (BoundaryC1Holder.norm_valHolder_le μ)
        (Real.rpow_nonneg (norm_nonneg _) _))
    have h1' : |(cSide - 2⁻¹) * (μ w₁ - μ w₂)| ≤
        |cSide - 2⁻¹| * (‖μ‖ * ‖w₁.val - w₂.val‖ ^ (α : ℝ)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h2 : |Wbdry μ w₁ - Wbdry μ w₂| ≤ ‖Wbdry‖ * ‖μ‖ * ‖w₁.val - w₂.val‖ ^ (α : ℝ) := by
      have hh := (HolderSpace.holderWith_nnnorm (Wbdry μ)).dist_le w₁ w₂
      rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (Wbdry.le_opNorm μ)
        (Real.rpow_nonneg (norm_nonneg _) _))
    rw [show bVal μ w₁ - bVal μ w₂ = (cSide - 2⁻¹) * (μ w₁ - μ w₂) + (Wbdry μ w₁ - Wbdry μ w₂) by
      dsimp [bVal]; ring]
    exact (abs_add_le _ _).trans ((add_le_add h1' h2).trans_eq (by dsimp [C_b]; ring))
  obtain ⟨R_U, hR_U, hclU⟩ := exists_ball_containing_closure hU_bdd
  obtain ⟨R_Ω, _, hclΩ⟩ := exists_ball_containing_closure hΩ.isBounded
  let R₀ := max R_U R_Ω; have hR₀ : 0 < R₀ := lt_of_lt_of_le hR_U (le_max_left _ _)
  have hclU₀ := hclU.trans (ball_subset_ball (le_max_left R_U R_Ω))
  have hclΩ₀ := hclΩ.trans (ball_subset_ball (le_max_right R_U R_Ω))
  obtain ⟨C_int, hC_int, hint_bd⟩ :=
    exists_doubleLayerPotential_sub_boundaryLimit_interior_le hn hα₀ hα₁ hΩ
  obtain ⟨C_ext, _, hext_bd⟩ :=
    exists_doubleLayerPotential_sub_boundaryLimit_exterior_le hn hα₀ hα₁ hΩ
  obtain ⟨C_grad, hC_grad, hgrad_bd⟩ :=
    exists_norm_fderiv_doubleLayerPotential_le_of_closedBall hn hα₀ hα₁ hΩ hR₀ hclΩ₀
  let C_lim := max C_int C_ext; have hC_lim0 : 0 ≤ C_lim := le_max_of_le_left hC_int.le
  let C_bw := C_lim + C_b * (2 : ℝ) ^ (α : ℝ)
  have hpt_bdry : ∀ (μ : BoundaryC1Holder α Ω) {x : EuclideanSpace ℝ (Fin n)},
      (x ∈ Ω ∧ cSide = 1 ∨ x ∈ (closure Ω)ᶜ ∧ cSide = 0) → ∀ (w : frontier Ω),
        |dlp μ x - bVal μ w| ≤ C_bw * ‖μ‖ * ‖x - w.val‖ ^ (α : ℝ) := fun μ x hx w ↦ by
    obtain ⟨z₀, hz₀⟩ := exists_closest_frontier hn hΩ x
    have h1 : |dlp μ x - bVal μ z₀| ≤ C_lim * ‖μ‖ * ‖x - w.val‖ ^ (α : ℝ) := by
      have hsub : |dlp μ x - bVal μ z₀| ≤ C_lim * ‖μ.valHolder‖ * ‖x - z₀.val‖ ^ (α : ℝ) := by
        rcases hx with ⟨hxΩ, rfl⟩ | ⟨hxΩ, rfl⟩
        · have hb := hint_bd μ.valHolder hxΩ z₀.property hz₀
          simp_rw [BoundaryC1Holder.valHolder_apply] at hb
          rw [hbVal_eq, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num]
          exact hb.trans (by dsimp [C_lim]; gcongr; exact le_max_left _ _)
        · have hb := hext_bd μ.valHolder hxΩ z₀.property hz₀
          simp_rw [BoundaryC1Holder.valHolder_apply] at hb
          rw [hbVal_eq, show (0 : ℝ) - 2⁻¹ = -2⁻¹ by norm_num]
          exact hb.trans (by dsimp [C_lim]; gcongr; exact le_max_right _ _)
      have := BoundaryC1Holder.norm_valHolder_le μ
      have := Real.rpow_le_rpow (norm_nonneg _) (hz₀ w.val w.property) α.coe_nonneg
      exact hsub.trans (by gcongr)
    have hpow : ‖z₀.val - w.val‖ ^ (α : ℝ) ≤ (2 : ℝ) ^ (α : ℝ) * ‖x - w.val‖ ^ (α : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le_norm_sub_add_norm_sub _ x _).trans
        (by rw [norm_sub_rev z₀.val x]; linarith [hz₀ w.val w.property])) α.coe_nonneg
    have h2 : |bVal μ z₀ - bVal μ w| ≤ C_b * ‖μ‖ * (2 : ℝ) ^ (α : ℝ) * ‖x - w.val‖ ^ (α : ℝ) :=
      ((hbVal_hol μ z₀ w).trans (mul_le_mul_of_nonneg_left hpow (by positivity))).trans_eq (by ring)
    exact ((abs_sub_le _ (bVal μ z₀) _).trans (add_le_add h1 h2)).trans_eq (by dsimp [C_bw]; ring)
  let C_hol := max (2 * C_bw) (C_grad * (2 * R₀) ^ (1 - (α : ℝ)))
  let C_sup := C_b + C_bw * (2 * R₀) ^ (α : ℝ); let C_tot := max C_sup C_hol
  let valFun : BoundaryC1Holder α Ω → closure U → ℝ := fun μ z ↦
    if hz : z.val ∈ frontier Ω then bVal μ ⟨z.val, hz⟩ else dlp μ z.val
  have hval_add : ∀ μ₁ μ₂ z, valFun (μ₁ + μ₂) z = valFun μ₁ z + valFun μ₂ z := fun μ₁ μ₂ z ↦ by
    dsimp [valFun, dlp]; split_ifs with hz
    · dsimp [bVal]; rw [BoundaryC1Holder.add_apply, map_add, HolderSpace.add_apply]; ring
    · simpa only [BoundaryC1Holder.add_apply] using doubleLayerPotential_add_continuous hn hα₀ hΩ
        z.val (μ₁.valHolder.continuous.congr fun w ↦ BoundaryC1Holder.valHolder_apply μ₁ w)
        (μ₂.valHolder.continuous.congr fun w ↦ BoundaryC1Holder.valHolder_apply μ₂ w)
  have hval_smul : ∀ c μ z, valFun (c • μ) z = c * valFun μ z := fun c μ z ↦ by
    dsimp [valFun, dlp]; split_ifs with hz
    · dsimp [bVal]; rw [BoundaryC1Holder.smul_apply, map_smul, HolderSpace.smul_apply, smul_eq_mul]
      ring
    · rw [show extFrontierFun Ω (fun w ↦ (c • μ) w) = c • extFrontierFun Ω (fun w ↦ μ w) by
        simp_rw [BoundaryC1Holder.smul_apply, smul_eq_mul]; exact extFrontierFun_smul Ω c _,
        doubleLayerPotential_smul_fun]
  have hmem_side : ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ closure U → x ∉ frontier Ω →
      x ∈ Ω ∧ cSide = 1 ∨ x ∈ (closure Ω)ᶜ ∧ cSide = 0 := fun hxU hxfr ↦
    mem_interior_or_compl_closure_of_mem_closure hΩ cSide hside hxU hxfr
  have hval_sup : ∀ μ z, |valFun μ z| ≤ C_tot * ‖μ‖ := fun μ z ↦ by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C_sup C_hol) (norm_nonneg _))
    dsimp [valFun]; split_ifs with hz
    · exact (hbVal_sup μ ⟨z.val, hz⟩).trans (mul_le_mul_of_nonneg_right
        (by dsimp [C_sup]; linarith [show 0 ≤ C_bw * (2 * R₀) ^ (α : ℝ) by positivity])
        (norm_nonneg _))
    · obtain ⟨z₀, _⟩ := exists_closest_frontier hn hΩ z.val
      have hpow := Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans (by
        linarith [mem_ball_zero_iff.mp (hclU₀ z.property),
          mem_ball_zero_iff.mp (hclΩ₀ (frontier_subset_closure z₀.property))]) :
        ‖z.val - z₀.val‖ ≤ 2 * R₀) α.coe_nonneg
      have htri := abs_add_le (bVal μ z₀) (dlp μ z.val - bVal μ z₀); rw [add_sub_cancel] at htri
      exact (htri.trans (add_le_add (hbVal_sup μ z₀) (hpt_bdry μ
          (hmem_side z.property hz) z₀))).trans
        ((by gcongr : C_b * ‖μ‖ + C_bw * ‖μ‖ * ‖z.val - z₀.val‖ ^ (α : ℝ) ≤
          C_b * ‖μ‖ + C_bw * ‖μ‖ * (2 * R₀) ^ (α : ℝ)).trans_eq (by dsimp [C_sup]; ring))
  have hval_hol : ∀ μ z₁ z₂, |valFun μ z₁ - valFun μ z₂| ≤ C_tot * ‖μ‖ * dist z₁ z₂ ^ (α : ℝ) := by
    intro μ z₁ z₂; have hC_bw0 : 0 ≤ C_bw := by dsimp [C_bw]; positivity
    have hhol0 : |valFun μ z₁ - valFun μ z₂| ≤ C_hol * ‖μ‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ) := by
      have hbw : C_bw ≤ C_hol := le_trans (by linarith) (le_max_left _ _)
      dsimp [valFun]; split_ifs with h1 h2 h2
      · have hle : C_b ≤ C_hol := by
          have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) α.coe_nonneg
          exact (by dsimp [C_bw]; nlinarith : C_b ≤ C_bw).trans hbw
        exact (hbVal_hol μ ⟨z₁.val, h1⟩ ⟨z₂.val, h2⟩).trans (by gcongr)
      · rw [abs_sub_comm, norm_sub_rev z₁.val z₂.val]
        exact (hpt_bdry μ (hmem_side z₂.property h2) ⟨z₁.val, h1⟩).trans (by gcongr)
      · exact (hpt_bdry μ (hmem_side z₁.property h1) ⟨z₂.val, h2⟩).trans (by gcongr)
      · by_cases hseg : ∃ w ∈ segment ℝ z₁.val z₂.val, w ∈ frontier Ω
        · obtain ⟨w, hw_seg, hw_fr⟩ := hseg
          rw [segment_eq_image] at hw_seg; obtain ⟨t, ht, rfl⟩ := hw_seg
          have hw1 : ‖z₁.val - ((1 - t) • z₁.val + t • z₂.val)‖ ≤ ‖z₁.val - z₂.val‖ := by
            rw [show z₁.val - ((1 - t) • z₁.val + t • z₂.val) = t • (z₁.val - z₂.val) by module,
              norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
            exact mul_le_of_le_one_left (norm_nonneg _) ht.2
          have hw2 : ‖z₂.val - ((1 - t) • z₁.val + t • z₂.val)‖ ≤ ‖z₁.val - z₂.val‖ := by
            rw [show z₂.val - ((1 - t) • z₁.val + t • z₂.val) =
                -((1 - t) • (z₁.val - z₂.val)) by module,
              norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
            exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
          let w0 : frontier Ω := ⟨(1 - t) • z₁.val + t • z₂.val, hw_fr⟩
          have htri := abs_sub_le (dlp μ z₁.val) (bVal μ w0) (dlp μ z₂.val)
          rw [abs_sub_comm (bVal μ w0)] at htri
          have := Real.rpow_le_rpow (norm_nonneg _) hw1 α.coe_nonneg
          have := Real.rpow_le_rpow (norm_nonneg _) hw2 α.coe_nonneg
          exact (htri.trans (add_le_add (hpt_bdry μ (hmem_side z₁.property h1) w0)
            (hpt_bdry μ (hmem_side z₂.property h2) w0))).trans ((by gcongr :
              C_bw * ‖μ‖ * ‖z₁.val - w0.val‖ ^ (α : ℝ) + C_bw * ‖μ‖ * ‖z₂.val - w0.val‖ ^ (α : ℝ) ≤
              _).trans ((by ring : C_bw * ‖μ‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ) + C_bw * ‖μ‖ *
                ‖z₁.val - z₂.val‖ ^ (α : ℝ) =
                    (2 * C_bw) * ‖μ‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ)).le.trans
                (by gcongr; exact le_max_left _ _)))
        · push Not at hseg
          have hz1_cb := ball_subset_closedBall (hclU₀ z₁.property)
          have hz2_cb := ball_subset_closedBall (hclU₀ z₂.property)
          have hseg_cb := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀).segment_subset
            hz1_cb hz2_cb
          have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := dlp μ) (C := C_grad * ‖μ‖)
            (fun w hw ↦ differentiableAt_doubleLayerPotential hn hΩ μ.valHolder (hseg w hw))
            (fun w hw ↦ hgrad_bd μ ⟨hseg_cb hw, hseg w hw⟩) (convex_segment z₁.val z₂.val)
            (right_mem_segment ℝ z₁.val z₂.val) (left_mem_segment ℝ z₁.val z₂.val)
          rw [Real.norm_eq_abs] at hmvt
          have hdiam : ‖z₁.val - z₂.val‖ ≤ 2 * R₀ := (norm_sub_le _ _).trans (by
            linarith [mem_closedBall_zero_iff.mp hz1_cb, mem_closedBall_zero_iff.mp hz2_cb])
          by_cases heq : z₁.val = z₂.val
          · simp only [heq, sub_self, abs_zero, norm_zero]; positivity
          · have hpos : 0 < ‖z₁.val - z₂.val‖ := norm_sub_pos_iff.mpr heq
            have hpow : ‖z₁.val - z₂.val‖ ≤
                (2 * R₀) ^ (1 - (α : ℝ)) * ‖z₁.val - z₂.val‖ ^ (α : ℝ) := by
              have h1 := Real.rpow_le_rpow (norm_nonneg _) hdiam (by linarith : 0 ≤ 1 - (α : ℝ))
              conv_lhs => rw [show ‖z₁.val - z₂.val‖ = ‖z₁.val - z₂.val‖ ^ (1 - (α : ℝ)) *
                ‖z₁.val - z₂.val‖ ^ (α : ℝ) by
                rw [← Real.rpow_add hpos]; ring_nf; exact (Real.rpow_one _).symm]
              exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) _)
            exact (hmvt.trans (mul_le_mul_of_nonneg_left hpow (by positivity))).trans
              ((by ring : C_grad * ‖μ‖ * ((2 * R₀) ^ (1 - (α : ℝ)) * ‖z₁.val - z₂.val‖ ^ (α : ℝ)) =
                (C_grad * (2 * R₀) ^ (1 - (α : ℝ))) * ‖μ‖ * ‖z₁.val - z₂.val‖ ^ (α : ℝ)).le.trans
                (by gcongr; exact le_max_right _ _))
    rw [Subtype.dist_eq, dist_eq_norm]; exact hhol0.trans (by gcongr; exact le_max_right _ _)
  let f : BoundaryC1Holder α Ω → EuclideanSpace ℝ (Fin n) → ℝ := fun μ x ↦
    if hx : x ∈ frontier Ω then bVal μ ⟨x, hx⟩ else dlp μ x
  let valCLM := mkFrontierHolderCLM hα₀ (fun μ z ↦ valFun μ z) C_tot (by positivity)
    hval_add hval_smul hval_sup hval_hol
  let gradCLM := doubleLayerGradCLM hΩ L
  have hU_disj : ∀ x ∈ U, x ∉ frontier Ω := fun x hx ↦ by
    rcases hside with ⟨hU, _⟩ | ⟨hU, _⟩
    · have := hU hx; rw [frontier, hΩ.isOpen.interior_eq]; exact fun h ↦ h.2 this
    · exact fun h ↦ hU hx (frontier_subset_closure h)
  have hf_eqOn : ∀ μ y, y ∈ U → f μ y = dlp μ y := fun μ y _ ↦
    dite_eq_right_iff.mpr fun h ↦ absurd h (hU_disj y ‹_›)
  let mkC1 : BoundaryC1Holder α Ω → ClosureC1Holder α U ℝ := fun μ ↦
    ClosureC1Holder.mkOfHolder (f μ) (valCLM μ) (gradCLM μ)
      (fun z ↦ by rw [mkFrontierHolderCLM_apply])
      (fun x hx ↦ by
        have hxU : x ∈ U := hU_open.interior_eq ▸ hx; have hxfr := hU_disj x hxU
        have hfderiv : fderiv ℝ (dlp μ) x = gradCLM μ ⟨x, subset_closure hxU⟩ := by
          ext v; dsimp only [dlp]
          rw [fderiv_doubleLayerPotential_eq_sum_singleLayer hn hΩ μ hxfr v,
            doubleLayerGradCLM_apply hΩ L μ ⟨x, subset_closure hxU⟩ v]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [gradHolder_of_eq_singleLayerPotential_mem hU_open L hL _ hxU]
        exact ((differentiableAt_doubleLayerPotential hn hΩ μ.valHolder hxfr).hasFDerivAt
          |>.congr_fderiv hfderiv).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) fun y hy ↦ hf_eqOn μ y hy))
      (fun z hz ↦ absurd (by rw [hU_open.interior_eq]; exact z.property) hz)
  have hharm : ∀ μ, InnerProductSpace.HarmonicOnNhd (mkC1 μ).extZero (interior U) := fun μ x hx ↦ by
    have hxU : x ∈ U := hU_open.interior_eq ▸ hx
    have hev : (mkC1 μ).extZero =ᶠ[𝓝 x] dlp μ :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) fun y hy ↦ by
        dsimp only [mkC1]; rw [ClosureC1Holder.extZero_of_mem _ (subset_closure hy),
          ← ClosureC1Holder.valHolder_apply, ClosureC1Holder.valHolder_mkOfHolder,
          mkFrontierHolderCLM_apply]; exact hf_eqOn μ y hy
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr
      (harmonicOnNhd_doubleLayerPotential hn hΩ μ.valHolder x (hU_disj x hxU))
  let mkHarm : BoundaryC1Holder α Ω → HarmonicClosureC1Holder α U := fun μ ↦
    HarmonicClosureC1Holder.mkOfHarmonic (mkC1 μ) (hharm μ)
  have hmk_apply : ∀ μ (z : closure U), mkHarm μ z = valFun μ z := fun μ z ↦
    (HarmonicClosureC1Holder.mkOfHarmonic_apply _ _ z).trans (by
      dsimp only [mkC1]; rw [← ClosureC1Holder.valHolder_apply,
        ClosureC1Holder.valHolder_mkOfHolder, mkFrontierHolderCLM_apply])
  let C_op := max ‖valCLM‖ ‖gradCLM‖
  have hmk_bd : ∀ μ, ‖mkHarm μ‖ ≤ C_op * ‖μ‖ := fun μ ↦ by
    dsimp only [mkHarm, mkC1]
    rw [HarmonicClosureC1Holder.norm_def, HarmonicClosureC1Holder.toClosureC1Holder_mkOfHarmonic,
      ClosureC1Holder.norm_def, ClosureC1Holder.valHolder_mkOfHolder,
      ClosureC1Holder.gradHolder_mkOfHolder]
    exact max_le ((valCLM.le_opNorm μ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _))) ((gradCLM.le_opNorm μ).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (norm_nonneg _)))
  let W_lin : BoundaryC1Holder α Ω →ₗ[ℝ] HarmonicClosureC1Holder α U :=
    { toFun := mkHarm
      map_add' := fun μ₁ μ₂ ↦ HarmonicClosureC1Holder.ext fun z ↦ by
        rw [HarmonicClosureC1Holder.add_apply, hmk_apply, hmk_apply, hmk_apply, hval_add]
      map_smul' := fun c μ ↦ HarmonicClosureC1Holder.ext fun z ↦ by
        rw [HarmonicClosureC1Holder.smul_apply, hmk_apply, hmk_apply, hval_smul]; rfl }
  refine ⟨W_lin.mkContinuous C_op hmk_bd, fun μ z ↦ ?_⟩
  rw [show W_lin.mkContinuous C_op hmk_bd μ z = valFun μ z from hmk_apply μ z]
  refine ⟨fun hz ↦ by dsimp [valFun, dlp]; split_ifs; rfl,
    fun hz ↦ by dsimp [valFun]; split_ifs; exact hbVal_eq μ ⟨z.val, hz⟩⟩

private theorem gradHolder_doubleLayer_eq_sum_singleLayerGradLim {n : ℕ} {α : ℝ≥0}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hU_open : IsOpen U)
    (cSide : ℝ) (hcSide : (U ⊆ Ω ∧ cSide = 1) ∨ (U ⊆ (closure Ω)ᶜ ∧ cSide = 0))
    (W : BoundaryC1Holder α Ω →L[ℝ] HarmonicClosureC1Holder α U)
    (hW : ∀ μ (z : closure U), z.val ∈ U →
      W μ z = doubleLayerPotential (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
        (extFrontierFun Ω fun w ↦ μ w) z.val)
    (L : HolderSpace α (frontier Ω) ℝ →L[ℝ] HarmonicClosureC1Holder α U)
    (hL_lim : ∀ (ν : HolderSpace α (frontier Ω) ℝ) (z : frontier Ω) (hzU : z.val ∈ closure U),
      (L ν).gradHolder ⟨z.val, hzU⟩ = singleLayerGradLim hn hα₀ hα₁ hΩ cSide ν z)
    (hL_eq : ∀ ν (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ U),
      (L ν).gradHolder ⟨x, subset_closure hx⟩ =
        fderiv ℝ (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ ν w)) x)
    (μ : BoundaryC1Holder α Ω) (z : frontier Ω) (hzU : z.val ∈ closure U)
    (v : EuclideanSpace ℝ (Fin n)) :
    (W μ).gradHolder ⟨z.val, hzU⟩ v =
      ∑ i : Fin n,
        singleLayerGradLim hn hα₀ hα₁ hΩ cSide
          (tangentialCurlDerivCLM hΩ v (EuclideanSpace.single i (1 : ℝ)) μ) z
          (EuclideanSpace.single i (1 : ℝ)) := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  obtain ⟨x, hxU, hlim_x⟩ := mem_closure_iff_seq_limit.mp hzU
  have hx_cl : Tendsto (fun k ↦ (⟨x k, subset_closure (hxU k)⟩ : closure U)) atTop
      (𝓝 ⟨z.val, hzU⟩) :=
    tendsto_subtype_rng.mpr hlim_x
  have hW_lim : Tendsto (fun k ↦ (W μ).gradHolder ⟨x k, subset_closure (hxU k)⟩ v) atTop
      (𝓝 ((W μ).gradHolder ⟨z.val, hzU⟩ v)) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (W μ).gradHolder.continuous).continuousAt.tendsto.comp hx_cl
  have hR_lim : Tendsto (fun k ↦ ∑ i : Fin n,
      (L (tangentialCurlDerivCLM hΩ v (e i) μ)).gradHolder ⟨x k, subset_closure (hxU k)⟩ (e i))
      atTop (𝓝 (∑ i : Fin n, (L (tangentialCurlDerivCLM hΩ v (e i) μ)).gradHolder
        ⟨z.val, hzU⟩ (e i))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ ((ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
      (L _).gradHolder.continuous).continuousAt.tendsto.comp hx_cl
  have heq_k : ∀ k : ℕ, (W μ).gradHolder ⟨x k, subset_closure (hxU k)⟩ v = ∑ i : Fin n,
      (L (tangentialCurlDerivCLM hΩ v (e i) μ)).gradHolder ⟨x k, subset_closure (hxU k)⟩ (e i) :=
    fun k ↦ by
      have hxfr : x k ∉ frontier Ω := by
        rcases hcSide with ⟨hU, _⟩ | ⟨hU, _⟩
        · have := hU (hxU k); rw [frontier, hΩ.isOpen.interior_eq]; exact fun h ↦ h.2 this
        · exact fun h ↦ hU (hxU k) (frontier_subset_closure h)
      have hder := ClosureC1Holder.hasFDerivAt_interior hU_open (W μ).toClosureC1Holder (hxU k)
        (fun y hy ↦ by rw [HarmonicClosureC1Holder.toClosureC1Holder_apply]
                       exact (hW μ ⟨y, subset_closure hy⟩ hy).symm)
      rw [HarmonicClosureC1Holder.gradHolder_eq, ← hder.fderiv,
        fderiv_doubleLayerPotential_eq_sum_singleLayer hn hΩ μ hxfr v]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hL_eq _ (x k) (hxU k)]
  rw [tendsto_nhds_unique hW_lim (hR_lim.congr fun k ↦ (heq_k k).symm)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hL_lim _ z hzU]

/-- Interior Schauder (`C^{1,α}`) regularity for the harmonic double-layer potential on a bounded
`C^{1,α}` domain `Ω` (`n ≥ 3`, `0 < α < 1`), giving a bounded linear extension operator from
`BoundaryC1Holder α Ω` into `HarmonicClosureC1Holder α Ω` with interior boundary trace
`(1/2) μ + W_{∂Ω} μ`. -/
theorem doubleLayerPotential_interior_schauder {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    let hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
    ∃ wPlus : HolderPotential.BoundaryC1Holder α Ω →L[ℝ]
        HolderPotential.HarmonicClosureC1Holder α Ω,
      (∀ μ (z : closure Ω),
        (z.val ∈ Ω → wPlus μ z =
          HolderPotential.doubleLayerPotential hn₀ Ω
            (HolderPotential.extFrontierFun Ω fun w ↦ μ w) z.val) ∧
        (∀ hx : z.val ∈ frontier Ω, wPlus μ z = (2 : ℝ)⁻¹ * μ ⟨z.val, hx⟩ +
          HolderPotential.doubleLayerBoundaryOp hn₀ Ω
            (HolderPotential.extFrontierFun Ω fun w ↦ μ w) z.val)) ∧
      ∀ μ : HolderPotential.BoundaryC1Holder α Ω,
        InnerProductSpace.HarmonicOnNhd
          (HolderPotential.doubleLayerPotential hn₀ Ω
            (HolderPotential.extFrontierFun Ω fun w ↦ μ w)) (frontier Ω)ᶜ ∧
        HolderPotential.IsHarmonicAtInfinity
          (HolderPotential.doubleLayerPotential hn₀ Ω
            (HolderPotential.extFrontierFun Ω fun w ↦ μ w)) := by
  obtain ⟨vPlus, hvPlus, _⟩ := singleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ
  obtain ⟨wPlus, hwPlus⟩ := exists_dl_harmonicClosureC1Holder hn hα₀ hα₁ hΩ hΩ.isOpen
    hΩ.isBounded 1 (Or.inl ⟨Subset.rfl, rfl⟩) vPlus hvPlus
  refine ⟨wPlus, fun μ z ↦ ⟨fun hz ↦ (hwPlus μ z).1 (by
    rw [frontier, hΩ.isOpen.interior_eq]; exact fun h ↦ h.2 hz), fun hx ↦ by
      have h2 := (hwPlus μ z).2 hx; rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] at h2; exact h2⟩,
    fun μ ↦ ⟨harmonicOnNhd_doubleLayerPotential hn hΩ μ.valHolder,
      isHarmonicAtInfinity_doubleLayerPotential hn hΩ μ.valHolder⟩⟩

/-- Exterior-shell Schauder (`C^{1,α}`) regularity for the harmonic double-layer potential on
`B(0, R) \ closure Ω`, together with Lyapunov–Tauber continuity of the normal derivative across
`∂Ω`. -/
theorem doubleLayerPotential_exteriorShell_schauder {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω))
    (wPlus : HolderPotential.BoundaryC1Holder α Ω →L[ℝ]
      HolderPotential.HarmonicClosureC1Holder α Ω)
    (hwPlus : ∀ μ (z : closure Ω), z.val ∈ Ω →
      wPlus μ z = HolderPotential.doubleLayerPotential (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn)
        Ω (HolderPotential.extFrontierFun Ω fun w ↦ μ w) z.val) :
    let hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
    ∃ wMinusShell : HolderPotential.BoundaryC1Holder α Ω →L[ℝ]
        HolderPotential.HarmonicClosureC1Holder α (Metric.ball 0 R \ closure Ω),
      ∀ μ : HolderPotential.BoundaryC1Holder α Ω,
        (∀ z : closure (Metric.ball 0 R \ closure Ω),
          (z.val ∈ (closure Ω)ᶜ → wMinusShell μ z =
            HolderPotential.doubleLayerPotential hn₀ Ω
              (HolderPotential.extFrontierFun Ω fun w ↦ μ w) z.val) ∧
          (∀ hx : z.val ∈ frontier Ω, wMinusShell μ z = -(2 : ℝ)⁻¹ * μ ⟨z.val, hx⟩ +
            HolderPotential.doubleLayerBoundaryOp hn₀ Ω
              (HolderPotential.extFrontierFun Ω fun w ↦ μ w) z.val)) ∧
        ∀ z : frontier Ω,
          HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩ (wPlus μ) z +
          HolderPotential.HarmonicClosureC1Holder.normalDerivCLM hΩsh (wMinusShell μ)
            ⟨z.val, (HolderPotential.frontier_sdiff_closure_of_isC1Domain
              (TauCeti.PDE.isC1Domain_ball hn₀ 0 hR)
              (HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸
                Set.mem_union_right _ z.property⟩ = 0 := by
  let hn₀ : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
  obtain ⟨vPlus, hvPlus, _⟩ := singleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ
  obtain ⟨vMinusShell, hvMinusShell⟩ :=
    singleLayerPotential_exteriorShell_schauder hn hα₀ hα₁ hΩ hR hcl
  obtain ⟨wMinusShell, hwMinusShell⟩ := exists_dl_harmonicClosureC1Holder hn hα₀ hα₁ hΩ
    hΩsh.isOpen hΩsh.isBounded 0 (Or.inr ⟨Set.sdiff_subset_compl _ _, rfl⟩) vMinusShell hvMinusShell
  refine ⟨wMinusShell, fun μ ↦ ⟨fun z ↦ ⟨fun hz ↦ (hwMinusShell μ z).1 fun h ↦
    hz (frontier_subset_closure h), fun hx ↦ by
      have h2 := (hwMinusShell μ z).2 hx; rw [show (0 : ℝ) - 2⁻¹ = -2⁻¹ by norm_num] at h2
      exact h2⟩, fun z ↦ ?_⟩⟩
  rw [HarmonicClosureC1Holder.normalDerivCLM_apply, HarmonicClosureC1Holder.normalDerivCLM_apply,
    c1OutwardNormal_sdiff_closure_inner (isC1Domain_ball hn₀ 0 hR)
      (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl z.property, map_neg]
  let ν₀ := c1OutwardNormal hn₀ Ω z.val
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have hz_sh : z.val ∈ frontier (ball 0 R \ closure Ω) :=
    (frontier_sdiff_closure_of_isC1Domain (isC1Domain_ball hn₀ 0 hR)
      (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸ Set.mem_union_right _ z.property
  rw [gradHolder_doubleLayer_eq_sum_singleLayerGradLim hn hα₀ hα₁ hΩ hΩ.isOpen 1
      (Or.inl ⟨Subset.rfl, rfl⟩) wPlus hwPlus vPlus
      (fun ν z' _ ↦ gradHolder_of_eq_singleLayerPotential_interior hn hα₀ hα₁ hΩ vPlus hvPlus ν z')
      (fun ν x hx ↦ gradHolder_of_eq_singleLayerPotential_mem hΩ.isOpen vPlus hvPlus ν hx)
      μ z (frontier_subset_closure z.property) ν₀,
    gradHolder_doubleLayer_eq_sum_singleLayerGradLim hn hα₀ hα₁ hΩ hΩsh.isOpen 0
      (Or.inr ⟨Set.sdiff_subset_compl _ _, rfl⟩) wMinusShell
      (fun μ' z' hz' ↦ (hwMinusShell μ' z').1 (fun h ↦ hz'.2 (frontier_subset_closure h)))
      vMinusShell (fun ν z' _ ↦ gradHolder_of_eq_singleLayerPotential_shell hn hα₀ hα₁ hΩ hR hcl
        vMinusShell hvMinusShell ν z')
      (fun ν x hx ↦ gradHolder_of_eq_singleLayerPotential_mem hΩsh.isOpen vMinusShell hvMinusShell
        ν hx) μ z (frontier_subset_closure hz_sh) ν₀,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  have hdiff : ∀ i : Fin n,
      singleLayerGradLim hn hα₀ hα₁ hΩ 1 (tangentialCurlDerivCLM hΩ ν₀ (e i) μ) z (e i) -
        singleLayerGradLim hn hα₀ hα₁ hΩ 0 (tangentialCurlDerivCLM hΩ ν₀ (e i) μ) z (e i) =
        -(inner ℝ (μ.tangGradHolder z) (e i) * inner ℝ (e i) ν₀) := fun i ↦ by
    rw [singleLayerGradLim_apply, singleLayerGradLim_apply]
    have h1 : inner ℝ ν₀ ν₀ = 1 := by rw [real_inner_self_eq_norm_sq,
      norm_c1OutwardNormal (isC1Domain_of_isBoundedCkHolderDomain hΩ) z.property, one_pow]
    have h2 := BoundaryC1Holder.tangGradHolder_inner_normal μ hΩ z
    rw [show (tangentialCurlDerivCLM hΩ ν₀ (e i) μ) z = inner ℝ (μ.tangGradHolder z) (e i) by
      rw [tangentialCurlDerivCLM_apply]; dsimp [ν₀] at h1 h2 ⊢; rw [h1, h2, one_mul, mul_zero,
        sub_zero]]
    ring
  dsimp only [e] at hdiff; simp_rw [hdiff, Finset.sum_neg_distrib, neg_eq_zero]
  rw [show ∑ i : Fin n, inner ℝ (μ.tangGradHolder z) (e i) * inner ℝ (e i) ν₀ =
      inner ℝ (μ.tangGradHolder z) ν₀ by
    conv_rhs => rw [← sum_single_inner_smul ν₀, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, mul_comm]]
  exact BoundaryC1Holder.tangGradHolder_inner_normal μ hΩ z

/-- Compactness of the single-layer boundary integral operator as an endomorphism of
`HolderSpace α (frontier Ω) ℝ` (`n ≥ 3`, `0 < α < 1`), proved by factoring through the bounded
smoothing operator `C^{0,0}(∂Ω) → C^{0,α}(∂Ω)` and the compact inclusion
`C^{0,α}(∂Ω) ↪ C^{0,0}(∂Ω)`. -/
theorem isCompactOperator_singleLayerBoundary_holder {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ S : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ]
        TauCeti.HolderSpace α (frontier Ω) ℝ,
      IsCompactOperator S ∧
      ∀ μ (z : frontier Ω),
        S μ z = HolderPotential.singleLayerBoundaryOp Ω
          (HolderPotential.extFrontierFun Ω fun w ↦ μ w) z.val := by
  have : CompactSpace (frontier Ω) :=
    isCompact_iff_compactSpace.mp (isCompact_frontier_of_isBounded hΩ.isBounded)
  have : BoundedSpace (frontier Ω) :=
    boundedSpace_val_set_iff.mpr (hΩ.isBounded.closure.subset frontier_subset_closure)
  obtain ⟨R, hR, hcl⟩ := exists_ball_containing_closure hΩ.isBounded
  obtain ⟨C, hC, hbd⟩ := exists_singleLayerPotential_holderOnWith_closedBall hn hα₀ hα₁ hΩ hR
  let Tfun : HolderSpace 0 (frontier Ω) ℝ → frontier Ω → ℝ := fun f z ↦
    singleLayerBoundaryOp Ω (extFrontierFun Ω fun w ↦ f w) z.val
  have hmeas : ∀ f : HolderSpace 0 (frontier Ω) ℝ,
      AEStronglyMeasurable (extFrontierFun Ω fun w ↦ f w) (euclideanSurfaceMeasure Ω) :=
    fun f ↦ aestronglyMeasurable_extFrontierFun_of_continuous f.continuous
  have hM : ∀ f : HolderSpace 0 (frontier Ω) ℝ,
      ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |extFrontierFun Ω (fun w ↦ f w) y| ≤ ‖f‖ := fun f ↦ by
    filter_upwards [ae_surface_of_frontier (fun y hy ↦ hy)] with y hy
    rw [extFrontierFun_of_mem _ hy]; exact HolderSpace.norm_apply_le f ⟨y, hy⟩
  let V0 := mkFrontierHolderCLM hα₀ Tfun C hC.le
    (fun f₁ f₂ z ↦ by
      simp only [Tfun, singleLayerBoundaryOp_def, singleLayerPotential_def]
      rw [show (fun y ↦ laplaceFundamentalSolution n (z.val - y) * extFrontierFun Ω (fun w ↦
          (f₁ + f₂) w) y) = (fun y ↦ laplaceFundamentalSolution n (z.val - y) * extFrontierFun Ω
            (fun w ↦ f₁ w) y + laplaceFundamentalSolution n (z.val - y) * extFrontierFun Ω
            (fun w ↦ f₂ w) y) by
          ext y; by_cases hy : y ∈ frontier Ω <;>
            simp [extFrontierFun_of_mem, extFrontierFun_of_notMem, hy, mul_add],
        integral_add (integrable_singleLayerKernel_mul hn hΩ (hmeas f₁) (hM f₁) z.val)
          (integrable_singleLayerKernel_mul hn hΩ (hmeas f₂) (hM f₂) z.val)])
    (fun c f z ↦ by
      simp only [Tfun, singleLayerBoundaryOp_def]
      rw [show extFrontierFun Ω (fun w ↦ (c • f) w) = c • extFrontierFun Ω (fun w ↦ f w) by
        ext y; by_cases hy : y ∈ frontier Ω <;>
          simp [extFrontierFun_of_mem, extFrontierFun_of_notMem, hy, smul_eq_mul],
        singleLayerPotential_smul_fun])
    (fun f z ↦ by
      simp only [Tfun, singleLayerBoundaryOp_def]
      exact (hbd _ (hmeas f) (hM f)).1 z.val
        (ball_subset_closedBall (hcl (frontier_subset_closure z.property))))
    (fun f z₁ z₂ ↦ by
      simp only [Tfun, singleLayerBoundaryOp_def, Subtype.dist_eq, dist_eq_norm]
      exact (hbd _ (hmeas f) (hM f)).2 z₁.val (ball_subset_closedBall (hcl (frontier_subset_closure
        z₁.property))) z₂.val (ball_subset_closedBall (hcl (frontier_subset_closure z₂.property))))
  refine ⟨V0.comp (HolderSpace.inclusionL (α := α) (β := 0) bot_le),
    (HolderSpace.isCompactOperator_inclusionL hα₀).clm_comp V0, fun μ z ↦ ?_⟩
  change V0 (HolderSpace.inclusionL (α := α) (β := 0) bot_le μ) z = _
  rw [mkFrontierHolderCLM_apply]; dsimp [Tfun]; simp only [HolderSpace.inclusionL_apply]

/-- Compactness of the double-layer boundary integral operator as an endomorphism of
`BoundaryC1Holder α Ω` (`n ≥ 3`, `0 < α < 1`). -/
theorem doubleLayerBoundaryOp_compact {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ Wop : HolderPotential.BoundaryC1Holder α Ω →L[ℝ]
        HolderPotential.BoundaryC1Holder α Ω,
      IsCompactOperator Wop ∧
      ∀ μ (z : frontier Ω),
        Wop μ z = HolderPotential.doubleLayerBoundaryOp
          (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (HolderPotential.extFrontierFun Ω fun w ↦ μ w) z.val := by
  have : CompactSpace (frontier Ω) :=
    isCompact_iff_compactSpace.mp (isCompact_frontier_of_isBounded hΩ.isBounded)
  have : BoundedSpace (frontier Ω) :=
    boundedSpace_val_set_iff.mpr (hΩ.isBounded.closure.subset frontier_subset_closure)
  let hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
  obtain ⟨vPlus, hvPlus, _⟩ := singleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ
  obtain ⟨wPlus, hwPlus, _⟩ := doubleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ
  let Wop : BoundaryC1Holder α Ω →L[ℝ] BoundaryC1Holder α Ω :=
    (HarmonicClosureC1Holder.boundaryTraceCLM hΩ).comp wPlus -
      (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω)
  have hWop_apply : ∀ μ (z : frontier Ω), Wop μ z =
      doubleLayerBoundaryOp hn₀ Ω (extFrontierFun Ω fun w ↦ μ w) z.val := fun μ z ↦ by
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      BoundaryC1Holder.sub_apply, BoundaryC1Holder.smul_apply, smul_eq_mul,
      HarmonicClosureC1Holder.boundaryTraceCLM_apply,
      (hwPlus μ ⟨z.val, frontier_subset_closure z.property⟩).2 z.property]; ring
  let inc0 := HolderSpace.inclusionL (X := frontier Ω) (Y := ℝ) (α := α) (β := 0) bot_le
  let inc0G := HolderSpace.inclusionL (X := frontier Ω)
    (Y := EuclideanSpace ℝ (Fin n)) (α := α) (β := 0) bot_le
  let K := (ContinuousLinearMap.inl ℝ (HolderSpace 0 (frontier Ω) ℝ)
      (HolderSpace 0 (frontier Ω) (EuclideanSpace ℝ (Fin n)))).comp
      (inc0.comp BoundaryC1Holder.valHolderCLM) +
    (ContinuousLinearMap.inr ℝ _ _).comp (inc0G.comp BoundaryC1Holder.tangGradHolderCLM)
  have hK_comp : IsCompactOperator K := IsCompactOperator.add
    (((HolderSpace.isCompactOperator_inclusionL hα₀).comp_clm
      BoundaryC1Holder.valHolderCLM).clm_comp (ContinuousLinearMap.inl ℝ _ _))
    (((HolderSpace.isCompactOperator_inclusionL hα₀).comp_clm
      BoundaryC1Holder.tangGradHolderCLM).clm_comp (ContinuousLinearMap.inr ℝ _ _))
  have hK_eq : ∀ μ, K μ = (inc0 μ.valHolder, inc0G μ.tangGradHolder) := fun μ ↦ by
    ext <;> simp [K, BoundaryC1Holder.valHolderCLM_apply, BoundaryC1Holder.tangGradHolderCLM_apply]
  have hK1 : ∀ μ, ‖inc0 μ.valHolder‖ ≤ ‖K μ‖ := fun μ ↦ by
    rw [hK_eq, Prod.norm_def]; exact le_max_left _ _
  have hK2 : ∀ μ, ‖inc0G μ.tangGradHolder‖ ≤ ‖K μ‖ := fun μ ↦ by
    rw [hK_eq, Prod.norm_def]; exact le_max_right _ _
  let W₀ := doubleLayerBoundaryOpHolderZeroCLM hn hα₀ hα₁ hΩ
  have hWop_val : ∀ μ, (Wop μ).valHolder = W₀ (inc0 μ.valHolder) := fun μ ↦ by
    ext z; rw [BoundaryC1Holder.valHolder_apply, hWop_apply,
      doubleLayerBoundaryOpHolderZeroCLM_apply]
    simp [inc0, BoundaryC1Holder.valHolder_apply]
  have hT_all := fun k j ↦ exists_tkerCLM_and_interp hn hα₀ hα₁ hΩ k j
  let T := fun k j ↦ (hT_all k j).choose
  have hT_eq : ∀ k j f (z : frontier Ω), T k j f z =
      ∫ y, tkerIntegrand hn Ω k j z.val (fun w ↦ f w) y ∂(euclideanSurfaceMeasure Ω) :=
    fun k j ↦ (hT_all k j).choose_spec.1
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  let cIn := fun i ↦ HolderSpace.compLeftL (X := frontier Ω) (α := α) (innerSL ℝ (e i))
  let cSm := fun j ↦ HolderSpace.compLeftL (X := frontier Ω) (α := α)
    ((ContinuousLinearMap.lsmul ℝ ℝ).flip (e j))
  let coord := fun i ↦ (cIn i).comp BoundaryC1Holder.tangGradHolderCLM
  let G := fun j ↦ W₀.comp (inc0.comp (coord j)) + ∑ i : Fin n, (T i j).comp (coord i)
  let Uop := ∑ j : Fin n, (cSm j).comp (G j)
  let νH := HolderPotential.c1OutwardNormalHolder hα₁.le hΩ
  let PT := ContinuousLinearMap.id ℝ (HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n))) -
    ((ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂.flip νH).comp ((innerSL ℝ).compHolder₂.flip νH)
  have hWop_tang : ∀ μ, (Wop μ).tangGradHolder = PT (Uop μ) := fun μ ↦ by
    refine HolderSpace.ext fun z ↦ ext_inner_right ℝ fun w ↦ ?_
    let ν₀ := c1OutwardNormal hn₀ Ω z.val; let v := w - inner ℝ w ν₀ • ν₀
    have hv : inner ℝ v ν₀ = 0 := by
      dsimp [v]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_c1OutwardNormal
            (isC1Domain_of_isBoundedCkHolderDomain hΩ) z.property, one_pow, mul_one,
          sub_self]
    have h1 : inner ℝ ((Wop μ).tangGradHolder z) w =
        (wPlus μ).gradHolder ⟨z.val, frontier_subset_closure z.property⟩ v -
          2⁻¹ * inner ℝ (μ.tangGradHolder z) v := by
      have htr := BoundaryC1Holder.tangGradHolder_ofClosureC1HolderCLM_apply hΩ
        (wPlus μ).toClosureC1Holder z
      rw [← HarmonicClosureC1Holder.gradHolder_eq] at htr; dsimp only [Wop]
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        BoundaryC1Holder.tangGradHolder_sub, BoundaryC1Holder.tangGradHolder_smul,
        HolderSpace.sub_apply, HolderSpace.smul_apply,
        show HarmonicClosureC1Holder.boundaryTraceCLM hΩ (wPlus μ) =
          BoundaryC1Holder.ofClosureC1HolderCLM hΩ (wPlus μ).toClosureC1Holder from
          BoundaryC1Holder.ext fun w' ↦ by rw [HarmonicClosureC1Holder.boundaryTraceCLM_apply,
            BoundaryC1Holder.ofClosureC1HolderCLM_apply,
            HarmonicClosureC1Holder.toClosureC1Holder_apply], htr]
      let g₀ := InnerProductSpace.toDualSymmL
        ((wPlus μ).gradHolder ⟨z.val, frontier_subset_closure z.property⟩)
      rw [inner_sub_left, real_inner_smul_left,
        show inner ℝ (g₀ - inner ℝ g₀ ν₀ • ν₀) w = inner ℝ g₀ v by
          dsimp [v]; rw [inner_sub_left, inner_sub_right, real_inner_smul_left,
            real_inner_smul_right, real_inner_comm ν₀ w]; ring,
        show inner ℝ g₀ v = (wPlus μ).gradHolder ⟨z.val, frontier_subset_closure z.property⟩ v by
          dsimp [g₀]; rw [InnerProductSpace.toDualSymmL_apply, InnerProductSpace.toDual_symm_apply],
        show inner ℝ (μ.tangGradHolder z) w = inner ℝ (μ.tangGradHolder z) v by
          dsimp [v]; rw [inner_sub_right, real_inner_smul_right,
            BoundaryC1Holder.tangGradHolder_inner_normal μ hΩ z, mul_zero, sub_zero]]
    have hq_v := gradHolder_doubleLayer_eq_sum_singleLayerGradLim hn hα₀ hα₁ hΩ hΩ.isOpen 1
      (Or.inl ⟨Subset.rfl, rfl⟩) wPlus (fun μ' z' hz' ↦ (hwPlus μ' z').1 hz') vPlus
      (fun ν z' _ ↦ gradHolder_of_eq_singleLayerPotential_interior hn hα₀ hα₁ hΩ vPlus hvPlus ν z')
      (fun ν x hx ↦ gradHolder_of_eq_singleLayerPotential_mem hΩ.isOpen vPlus hvPlus ν hx)
      μ z (frontier_subset_closure z.property) v
    have h2 := wPlus_tang_grad_sub_half_eq hn hα₀ hα₁ hΩ T hT_eq μ z v hv
    have hRHS : inner ℝ (PT (Uop μ) z) w = ∑ j : Fin n, v.ofLp j * G j μ z := by
      have hPTz : PT (Uop μ) z = Uop μ z - inner ℝ (Uop μ z) ν₀ • ν₀ := by
        dsimp [PT]; simp only [sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply, HolderSpace.sub_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.lsmul_apply,
          c1OutwardNormalHolder_apply, νH]; rw [innerSL_apply_apply]
      have hU_v : inner ℝ (Uop μ z) v = ∑ j : Fin n, v.ofLp j * G j μ z := by
        dsimp [Uop, cSm]; simp only [sum_apply, HolderSpace.sum_apply,
          ContinuousLinearMap.comp_apply, HolderSpace.compLeftL_apply]
        rw [sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ContinuousLinearMap.toSpanSingleton_apply, real_inner_smul_left, PiLp.inner_apply]
        simp [e, PiLp.single_apply, mul_comm]
      rw [hPTz, inner_sub_left, real_inner_smul_left, ← hU_v]; dsimp [v]
      rw [inner_sub_right, real_inner_smul_right,
        show ⟪ν₀, w⟫_ℝ = ⟪w, ν₀⟫_ℝ from real_inner_comm _ _]; ring
    rw [h1, hq_v, h2, hRHS]; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    dsimp [G, W₀]; rw [add_apply, HolderSpace.add_apply, sum_apply, HolderSpace.sum_apply,
      ContinuousLinearMap.comp_apply, doubleLayerBoundaryOpHolderZeroCLM_apply]
    rw [← show extFrontierFun Ω (fun w ↦ (inc0 (coord j μ)) w) =
        extFrontierFun Ω fun w ↦ inner ℝ (μ.tangGradHolder w) (e j) from by
      ext y; by_cases hy : y ∈ frontier Ω <;> simp [extFrontierFun_of_mem, extFrontierFun_of_notMem,
        hy, inc0, coord, cIn, HolderSpace.inclusionL_apply, HolderSpace.compLeftL_apply,
        BoundaryC1Holder.tangGradHolderCLM_apply, real_inner_comm]]
    simp only [ContinuousLinearMap.comp_apply]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      simp [coord, cIn, e, BoundaryC1Holder.tangGradHolderCLM_apply]
  let C_T : Fin n → Fin n → ℝ := fun k j ↦ (hT_all k j).choose_spec.2.choose
  have hC_T : ∀ k j, 0 ≤ C_T k j := fun k j ↦ (hT_all k j).choose_spec.2.choose_spec.1
  let M₀ := ‖PT‖ * ∑ j, ‖cSm j‖ * ∑ i, C_T i j * ‖coord i‖
  have hM₀ : 0 ≤ M₀ := mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC_T i j) (norm_nonneg _)))
  refine ⟨Wop, isCompactOperator_of_le_eps_add_compact Wop K hK_comp fun ε hε ↦ ?_, hWop_apply⟩
  let η : ℝ := min 1 ((ε / (M₀ + 1)) ^ (α : ℝ)⁻¹)
  have hη : 0 < η := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hη_pow : M₀ * η ^ (α : ℝ) ≤ ε := by
    have h1 := Real.rpow_le_rpow hη.le (min_le_right 1 ((ε / (M₀ + 1)) ^ (α : ℝ)⁻¹)) α.coe_nonneg
    rw [Real.rpow_inv_rpow (by positivity) hα₀.ne'] at h1
    exact (mul_le_mul_of_nonneg_left h1 hM₀).trans (by
      calc M₀ * (ε / (M₀ + 1)) ≤ (M₀ + 1) * (ε / (M₀ + 1)) := by gcongr; linarith
        _ = ε := by field_simp)
  choose Cη hCη hbdη using fun k j ↦ (hT_all k j).choose_spec.2.choose_spec.2 η hη
  let cIn0 := fun i ↦ HolderSpace.compLeftL (X := frontier Ω) (α := 0) (innerSL ℝ (e i))
  have hcomm : ∀ i μ, ‖inc0 ((coord i) μ)‖ ≤ ‖cIn0 i‖ * ‖K μ‖ := fun i μ ↦ by
    rw [show inc0 ((coord i) μ) = cIn0 i (inc0G μ.tangGradHolder) from HolderSpace.ext fun w ↦ by
      simp [inc0, inc0G, coord, cIn, cIn0, HolderSpace.inclusionL_apply,
        HolderSpace.compLeftL_apply, BoundaryC1Holder.tangGradHolderCLM_apply]]
    exact ((cIn0 i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK2 μ) (norm_nonneg _))
  let C_K := ‖W₀‖ + ‖PT‖ * ∑ j, ‖cSm j‖ * (‖W₀‖ * ‖cIn0 j‖ + ∑ i, Cη i j * ‖cIn0 i‖)
  have hCK_sub : 0 ≤ C_K - ‖W₀‖ := by
    dsimp [C_K]; rw [add_sub_cancel_left]
    exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _)
      (add_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hCη i j) (by positivity))))
  refine ⟨C_K, by linarith [norm_nonneg W₀], fun μ ↦ ?_⟩
  rw [BoundaryC1Holder.norm_def, hWop_val, hWop_tang]
  refine max_le (((W₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK1 μ) (norm_nonneg _))).trans
    (by linarith [show 0 ≤ ε * ‖μ‖ by positivity, mul_nonneg hCK_sub (norm_nonneg (K μ))])) ?_
  have hG_bd : ∀ j, ‖G j μ‖ ≤ (∑ i : Fin n, C_T i j * ‖coord i‖ * η ^ (α : ℝ)) * ‖μ‖ +
      (‖W₀‖ * ‖cIn0 j‖ + ∑ i : Fin n, Cη i j * ‖cIn0 i‖) * ‖K μ‖ := fun j ↦ by
    dsimp [G]; simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply]
    have hitem : ∀ i : Fin n, ‖T i j (coord i μ)‖ ≤
        C_T i j * ‖coord i‖ * η ^ (α : ℝ) * ‖μ‖ + Cη i j * (‖cIn0 i‖ * ‖K μ‖) := fun i ↦
      (hbdη i j (coord i μ)).trans (add_le_add (by
        calc (hT_all i j).choose_spec.2.choose * η ^ (α : ℝ) * ‖coord i μ‖
              = C_T i j * η ^ (α : ℝ) * ‖coord i μ‖ := rfl
          _ ≤ C_T i j * η ^ (α : ℝ) * (‖coord i‖ * ‖μ‖) := mul_le_mul_of_nonneg_left
              ((coord i).le_opNorm μ) (mul_nonneg (hC_T i j) (Real.rpow_nonneg hη.le _))
          _ = C_T i j * ‖coord i‖ * η ^ (α : ℝ) * ‖μ‖ := by ring)
        (mul_le_mul_of_nonneg_left (hcomm i μ) (hCη i j)))
    have hsum : ‖∑ i : Fin n, T i j (coord i μ)‖ ≤
        (∑ i : Fin n, C_T i j * ‖coord i‖ * η ^ (α : ℝ)) * ‖μ‖ +
        (∑ i : Fin n, Cη i j * ‖cIn0 i‖) * ‖K μ‖ :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hitem i).trans_eq
        (by simp_rw [Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]))
    exact ((norm_add_le _ _).trans (add_le_add ((W₀.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hcomm j μ) (norm_nonneg _))) hsum)).trans_eq (by ring)
  have hU_bd : ‖Uop μ‖ ≤ (∑ j, ‖cSm j‖ * ∑ i, C_T i j * ‖coord i‖) * η ^ (α : ℝ) * ‖μ‖ +
      (∑ j, ‖cSm j‖ * (‖W₀‖ * ‖cIn0 j‖ + ∑ i, Cη i j * ‖cIn0 i‖)) * ‖K μ‖ := by
    dsimp [Uop]; rw [sum_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ((cSm j).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hG_bd j) (norm_nonneg _))).trans_eq ?_)
    have hA_in : ∀ j, ‖cSm j‖ * ((∑ i, C_T i j * ‖coord i‖ * η ^ (α : ℝ)) * ‖μ‖) =
        (‖cSm j‖ * ∑ i, C_T i j * ‖coord i‖) * η ^ (α : ℝ) * ‖μ‖ := fun j ↦ by
      simp_rw [← Finset.sum_mul]; ring
    have hB_in : ∀ j, ‖cSm j‖ * ((‖W₀‖ * ‖cIn0 j‖ + ∑ i, Cη i j * ‖cIn0 i‖) * ‖K μ‖) =
        (‖cSm j‖ * (‖W₀‖ * ‖cIn0 j‖ + ∑ i, Cη i j * ‖cIn0 i‖)) * ‖K μ‖ := fun j ↦ by ring
    rw [Finset.sum_congr rfl fun j _ ↦ mul_add (‖cSm j‖) _ _, Finset.sum_add_distrib]
    simp_rw [hA_in, hB_in, ← Finset.sum_mul]
  refine (PT.le_opNorm (Uop μ)).trans ((mul_le_mul_of_nonneg_left hU_bd (norm_nonneg _)).trans ?_)
  rw [mul_add, show ‖PT‖ * ((∑ j, ‖cSm j‖ * ∑ i, C_T i j * ‖coord i‖) * η ^ (α : ℝ) * ‖μ‖) =
      M₀ * η ^ (α : ℝ) * ‖μ‖ by dsimp [M₀]; ring]
  exact add_le_add (mul_le_mul_of_nonneg_right hη_pow (norm_nonneg _)) (by
    dsimp [C_K]; linarith [show 0 ≤ ‖W₀‖ * ‖K μ‖ by positivity])

example : ∃ (n : ℕ) (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ) (hn : 3 ≤ n),
    0 < (α : ℝ) ∧ (α : ℝ) < 1 ∧ IsBoundedCkHolderDomain 1 (α : ℝ) Ω ∧ 0 < R ∧
    closure Ω ⊆ Metric.ball 0 R ∧
    IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω) ∧
    ∃ (wPlus : BoundaryC1Holder α Ω →L[ℝ] HarmonicClosureC1Holder α Ω)
      (wMinusShell : BoundaryC1Holder α Ω →L[ℝ]
        HarmonicClosureC1Holder α (Metric.ball 0 R \ closure Ω))
      (Wop : BoundaryC1Holder α Ω →L[ℝ] BoundaryC1Holder α Ω)
      (S : HolderSpace α (frontier Ω) ℝ →L[ℝ] HolderSpace α (frontier Ω) ℝ),
      IsCompactOperator Wop ∧ IsCompactOperator S ∧
      (∀ μ (z : closure Ω), z.val ∈ Ω → wPlus μ z = doubleLayerPotential
        (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω (extFrontierFun Ω fun w ↦ μ w) z.val) ∧
      (∀ μ (z : closure (Metric.ball 0 R \ closure Ω)), z.val ∈ (closure Ω)ᶜ → wMinusShell μ z =
        doubleLayerPotential (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω fun w ↦ μ w) z.val) ∧
      (∀ μ (z : frontier Ω), Wop μ z = doubleLayerBoundaryOp
        (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω (extFrontierFun Ω fun w ↦ μ w) z.val) ∧
      (∀ ν (z : frontier Ω), S ν z =
        singleLayerBoundaryOp Ω (extFrontierFun Ω fun w ↦ ν w) z.val) := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1; let α : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hα₀ : 0 < (α : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hα₁ : (α : ℝ) < 1 := by change (1 : ℝ) / 2 < 1; norm_num
  have hB : IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    isBoundedCkHolderDomain_ball (by norm_num) (by norm_num) α.coe_nonneg hα₁.le one_pos 0
  have hcl : closure B ⊆ Metric.ball 0 2 := by
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero]
    exact closedBall_subset_ball (by norm_num)
  have hsh := isBoundedCkHolderDomain_sdiff_closure (isBoundedCkHolderDomain_ball (by norm_num)
    (by norm_num) α.coe_nonneg hα₁.le (by norm_num : (0 : ℝ) < 2) 0) hB hcl
  obtain ⟨wPlus, hwPlus, _⟩ := doubleLayerPotential_interior_schauder (by norm_num) hα₀ hα₁ hB
  obtain ⟨wMinusShell, hwMinus⟩ := doubleLayerPotential_exteriorShell_schauder (by norm_num) hα₀ hα₁
    hB (by norm_num : (0 : ℝ) < 2) hcl hsh wPlus (fun μ z hz ↦ (hwPlus μ z).1 hz)
  obtain ⟨Wop, hWop_c, hWop⟩ := doubleLayerBoundaryOp_compact (by norm_num) hα₀ hα₁ hB
  obtain ⟨S, hS_c, hS⟩ := isCompactOperator_singleLayerBoundary_holder (by norm_num) hα₀ hα₁ hB
  exact ⟨3, α, B, 2, by norm_num, hα₀, hα₁, hB, by norm_num, hcl, hsh, wPlus, wMinusShell, Wop, S,
    hWop_c, hS_c, fun μ z hz ↦ (hwPlus μ z).1 hz, fun μ z hz ↦ ((hwMinus μ).1 z).1 hz, hWop, hS⟩

end PaperLib.Analysis.PDE.SchauderLayerFoundation
