/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeLaplacian
public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Holder.Jet.Basic

/-!
# Directional 2D Complex Laplacians, Scaled Schauder Wrapper, and Hölder Utilities

Analytical utilities supporting the Evans–Krylov `C^{2, α}` estimate and nonlinear bootstrapping
for the complex Monge–Ampère equation:
1. A dimension-polymorphic wrapper around `TauCeti.PDE` interior scaled Schauder estimates
   (`exists_holderOnWith_iteratedFDeriv_two_closedBall_dim`) and elementary `HolderOnWith`
   combinators;
2. Arbitrary-direction 2D complex Laplacians `vecLap γ` with concavity of `log det`
   (`vecLap_log_det_re_le`), Levi-matrix quadratic form identity
   (`re_dotProduct_star_leviMatrix_mulVec`), and 4th-derivative Clairaut commutation
   (`vecLap_leviMatrix_entry`, `vecLap_two_mul_leviMatrix_entry`);
3. Polarization entrywise bound `norm_entry_le_of_quadForm_le` for positive-semidefinite
   Hermitian matrices.
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter Matrix Metric Set TauCeti
open scoped ComplexConjugate ComplexOrder ContDiff Manifold MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace TauCeti.MongeAmpere

/-! ### Part 1: Scaled Schauder Dimension Wrapper and Basic Hölder Helpers -/

section SchauderWrapper

open TauCeti.PDE

/-- Dimension-polymorphic wrapper around the scaled interior Schauder `C^{2, α}` estimate
for any `d ≥ 1`. -/
theorem exists_holderOnWith_iteratedFDeriv_two_closedBall_dim
    {d : ℕ} (hd : 1 ≤ d) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
        {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} {Ka Mu K : ℝ≥0}
        {u : EuclideanSpace ℝ (Fin d) → ℝ},
        0 < r →
        UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
        (∀ i j, HolderOnWith Ka α (fun x ↦ a x i j) (ball x₀ (2 * r))) →
        Ka * r ^ (α : ℝ) ≤ M →
        ContDiffOn ℝ 2 u (ball x₀ (2 * r)) →
        (∀ x ∈ ball x₀ (2 * r), |u x| ≤ Mu) →
        (∀ ρ < 2 * r, ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ)) →
        HolderOnWith K α
          (fun x ↦ ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ (2 * r)) →
        HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * Mu + K)).toNNReal α
          (iteratedFDeriv ℝ 2 u) (closedBall x₀ r) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C, hC, hSch⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
      (n := m) hα hα1 lam Lam M
  refine ⟨C, hC, fun {a x₀ r Ka Mu K u} hr hEll ha hKa hu hMu _ hK ↦ ?_⟩
  have hK' : HolderOnWith K α
      (fun x ↦ ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ u x (0 : EuclideanSpace ℝ (Fin (m + 1))) + (0 : ℝ) * u x)
      (ball x₀ (2 * r)) := by
    simp only [map_zero, zero_mul, add_zero]
    exact hK
  exact hSch (b := 0) (c := 0) (Kb := 0) (Mb := 0) (Kc := 0) (Mc := 0)
    hr hEll ha hKa
    (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp) (by simp) (by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp) (by simp) (by simp)
    hu hMu hK'

/-- Lowering the Hölder exponent from `α₁` to `α₀ ≤ α₁` on a bounded set `s ⊆ closedBall 0 R`. -/
theorem ay_holder_mono_exp {X Y : Type*} [PseudoMetricSpace X] [Zero X]
    [PseudoMetricSpace Y] {f : X → Y} {s : Set X} {R : ℝ} (hR : 0 < R)
    (hs : s ⊆ closedBall (0 : X) R) {C α₀ α₁ : ℝ≥0} (hα0 : 0 < α₀) (hα : α₀ ≤ α₁)
    (hf : HolderOnWith C α₁ f s) :
    HolderOnWith (C * ((2 * R) ^ ((α₁ : ℝ) - (α₀ : ℝ))).toNNReal) α₀ f s := by
  rw [holderOnWith_iff_dist_le] at hf ⊢
  intro x hx y hy
  have hdist_le : dist x y ≤ 2 * R := by
    have hx' : dist x 0 ≤ R := mem_closedBall.mp (hs hx)
    have hy' : dist y 0 ≤ R := mem_closedBall.mp (hs hy)
    calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
      _ ≤ 2 * R := by linarith
  have hdiff_nn : (0 : ℝ) ≤ (α₁ : ℝ) - (α₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hα)
  have hpow_nn : 0 ≤ (2 * R) ^ ((α₁ : ℝ) - (α₀ : ℝ)) := by positivity
  have hcoe : ((C * ((2 * R) ^ ((α₁ : ℝ) - (α₀ : ℝ))).toNNReal : ℝ≥0) : ℝ) =
      (C : ℝ) * (2 * R) ^ ((α₁ : ℝ) - (α₀ : ℝ)) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hpow_nn]
  rw [hcoe]
  by_cases hd0 : dist x y = 0
  · have hα1_pos : (0 : ℝ) < (α₁ : ℝ) := lt_of_lt_of_le (NNReal.coe_pos.mpr hα0) hα
    have h1 := hf x hx y hy
    rw [hd0, Real.zero_rpow hα1_pos.ne', mul_zero] at h1
    rw [hd0, Real.zero_rpow (NNReal.coe_pos.mpr hα0).ne', mul_zero]
    exact h1
  · have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    have hsplit : dist x y ^ (α₁ : ℝ) =
        dist x y ^ ((α₁ : ℝ) - (α₀ : ℝ)) * dist x y ^ (α₀ : ℝ) := by
      rw [← Real.rpow_add hd_pos, sub_add_cancel]
    have hrpow : dist x y ^ ((α₁ : ℝ) - (α₀ : ℝ)) ≤ (2 * R) ^ ((α₁ : ℝ) - (α₀ : ℝ)) :=
      Real.rpow_le_rpow dist_nonneg hdist_le hdiff_nn
    calc dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α₁ : ℝ) := hf x hx y hy
      _ = (C : ℝ) * dist x y ^ ((α₁ : ℝ) - (α₀ : ℝ)) * dist x y ^ (α₀ : ℝ) := by
            rw [hsplit]; ring
      _ ≤ (C : ℝ) * (2 * R) ^ ((α₁ : ℝ) - (α₀ : ℝ)) * dist x y ^ (α₀ : ℝ) := by
            gcongr

/-- Sum of two real-valued Hölder functions. -/
theorem holderOnWith_add_real {X : Type*} [PseudoMetricSpace X] {f g : X → ℝ}
    {s : Set X} {Cf Cg α : ℝ≥0} (hf : HolderOnWith Cf α f s) (hg : HolderOnWith Cg α g s) :
    HolderOnWith (Cf + Cg) α (fun x ↦ f x + g x) s := by
  rw [holderOnWith_iff_dist_le] at hf hg ⊢
  intro x hx y hy
  simp only [Real.dist_eq, NNReal.coe_add]
  have h1 : |f x - f y| ≤ (Cf : ℝ) * dist x y ^ (α : ℝ) := by
    simpa [Real.dist_eq] using hf x hx y hy
  have h2 : |g x - g y| ≤ (Cg : ℝ) * dist x y ^ (α : ℝ) := by
    simpa [Real.dist_eq] using hg x hx y hy
  have htri : |(f x + g x) - (f y + g y)| ≤ |f x - f y| + |g x - g y| := by
    have : (f x + g x) - (f y + g y) = (f x - f y) + (g x - g y) := by ring
    rw [this]; exact abs_add_le _ _
  linarith

/-- Difference of two real-valued Hölder functions. -/
theorem holderOnWith_sub_real {X : Type*} [PseudoMetricSpace X] {f g : X → ℝ}
    {s : Set X} {Cf Cg α : ℝ≥0} (hf : HolderOnWith Cf α f s) (hg : HolderOnWith Cg α g s) :
    HolderOnWith (Cf + Cg) α (fun x ↦ f x - g x) s := by
  rw [holderOnWith_iff_dist_le] at hf hg ⊢
  intro x hx y hy
  simp only [Real.dist_eq, NNReal.coe_add]
  have h1 : |f x - f y| ≤ (Cf : ℝ) * dist x y ^ (α : ℝ) := by
    simpa [Real.dist_eq] using hf x hx y hy
  have h2 : |g x - g y| ≤ (Cg : ℝ) * dist x y ^ (α : ℝ) := by
    simpa [Real.dist_eq] using hg x hx y hy
  have htri : |(f x - g x) - (f y - g y)| ≤ |f x - f y| + |g x - g y| := by
    have : (f x - g x) - (f y - g y) = (f x - f y) + (-(g x - g y)) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  linarith

/-- Scalar multiple of a real-valued Hölder function. -/
theorem holderOnWith_const_mul_real {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    {s : Set X} {C α : ℝ≥0} (c : ℝ) (hf : HolderOnWith C α f s) :
    HolderOnWith (|c|.toNNReal * C) α (fun x ↦ c * f x) s := by
  rw [holderOnWith_iff_dist_le] at hf ⊢
  intro x hx y hy
  simp only [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg c)]
  have h1 : |f x - f y| ≤ (C : ℝ) * dist x y ^ (α : ℝ) := by
    simpa [Real.dist_eq] using hf x hx y hy
  have hEq : c * f x - c * f y = c * (f x - f y) := by ring
  rw [hEq, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

/-- Finite sum of real-valued Hölder functions. -/
theorem holderOnWith_finset_sum_real {X ι : Type*} [PseudoMetricSpace X]
    (I : Finset ι) (f : ι → X → ℝ) {s : Set X} {α : ℝ≥0} (C : ι → ℝ≥0)
    (hf : ∀ i ∈ I, HolderOnWith (C i) α (f i) s) :
    HolderOnWith (∑ i ∈ I, C i) α (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction with
  | empty =>
    rw [holderOnWith_iff_dist_le]
    intro x _ y _
    simp
  | insert a I ha ih =>
    rw [Finset.sum_insert ha]
    have hfun : (fun x ↦ ∑ i ∈ insert a I, f i x) = fun x ↦ f a x + ∑ i ∈ I, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact holderOnWith_add_real (hf a (Finset.mem_insert_self a I))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any `C¹` function on `ball 0 R₂` is `α`-Hölder (`α ≤ 1`) on every interior closed ball
`closedBall 0 R₁` (`R₁ < R₂`). -/
theorem exists_holderOnWith_of_contDiffOn_closedBall {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {R₁ R₂ : ℝ} (hR : R₁ < R₂)
    (hf : ContDiffOn ℝ 1 f (ball (0 : EuclideanSpace ℝ ι) R₂))
    {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ≥0, HolderOnWith C α f (closedBall (0 : EuclideanSpace ℝ ι) R₁) := by
  by_cases hR1 : R₁ < 0
  · refine ⟨0, ?_⟩
    rw [holderOnWith_iff_dist_le]
    intro x hx
    have : (0 : ℝ) ≤ dist x 0 := dist_nonneg
    have := mem_closedBall.mp hx
    linarith
  · push Not at hR1
    set R' : ℝ := (R₁ + R₂) / 2
    have hR1' : R₁ < R' := by dsimp only [R']; linarith
    have hR2' : R' < R₂ := by dsimp only [R']; linarith
    have hcb_sub : closedBall (0 : EuclideanSpace ℝ ι) R' ⊆ ball (0 : EuclideanSpace ℝ ι) R₂ :=
      closedBall_subset_ball hR2'
    have hcont0 : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ 0 f x‖) (closedBall 0 R') :=
      ((hf.continuousOn_iteratedFDerivWithin (m := 0) (by norm_num)
        isOpen_ball.uniqueDiffOn).mono hcb_sub).norm.congr fun x hx ↦ by
          dsimp only; rw [iteratedFDerivWithin_of_isOpen 0 isOpen_ball (hcb_sub hx)]
    have hcont1 : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ 1 f x‖) (closedBall 0 R') :=
      ((hf.continuousOn_iteratedFDerivWithin (m := 1) (by norm_num)
        isOpen_ball.uniqueDiffOn).mono hcb_sub).norm.congr fun x hx ↦ by
          dsimp only; rw [iteratedFDerivWithin_of_isOpen 1 isOpen_ball (hcb_sub hx)]
    obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R').exists_isMaxOn
      ⟨0, mem_closedBall_self (by linarith)⟩ hcont0
    obtain ⟨x₁, -, hx₁⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R').exists_isMaxOn
      ⟨0, mem_closedBall_self (by linarith)⟩ hcont1
    set M : ℝ≥0 := ‖iteratedFDeriv ℝ 0 f x₀‖₊
    set L : ℝ≥0 := ‖iteratedFDeriv ℝ 1 f x₁‖₊
    have hhol : HolderOnWith (L + 2 * M) α (iteratedFDeriv ℝ 0 f) (ball 0 R') :=
      (hf.mono (ball_subset_ball hR2'.le)).holderOnWith_iteratedFDeriv_of_lt
        isOpen_ball (convex_ball 0 R') (by norm_num) hα
        (fun x hx ↦ hx₀ (ball_subset_closedBall hx))
        (fun x hx ↦ hx₁ (ball_subset_closedBall hx))
    rw [TauCeti.holderOnWith_iteratedFDeriv_zero_iff] at hhol
    exact ⟨L + 2 * M, hhol.mono (closedBall_subset_ball hR1')⟩

/-- Any `C³` function on `ball 0 R₂` has `α`-Hölder second derivative (`α ≤ 1`) on every interior
closed ball `closedBall 0 ρ` (`ρ < R₂`). -/
theorem exists_holderOnWith_iteratedFDeriv_two_of_contDiffOn {ι : Type*} [Fintype ι]
    {u : EuclideanSpace ℝ ι → ℝ} {R₂ ρ : ℝ} (hρ : ρ < R₂)
    (hu : ContDiffOn ℝ 3 u (ball (0 : EuclideanSpace ℝ ι) R₂))
    {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u)
      (closedBall (0 : EuclideanSpace ℝ ι) ρ) := by
  by_cases hρ0 : ρ < 0
  · refine ⟨0, ?_⟩
    rw [holderOnWith_iff_dist_le]
    intro x hx
    have : (0 : ℝ) ≤ dist x 0 := dist_nonneg
    have := mem_closedBall.mp hx
    linarith
  · push Not at hρ0
    set R' : ℝ := (ρ + R₂) / 2
    have hR1' : ρ < R' := by dsimp only [R']; linarith
    have hR2' : R' < R₂ := by dsimp only [R']; linarith
    have hcb_sub : closedBall (0 : EuclideanSpace ℝ ι) R' ⊆ ball (0 : EuclideanSpace ℝ ι) R₂ :=
      closedBall_subset_ball hR2'
    have hcont2 : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ 2 u x‖) (closedBall 0 R') :=
      ((hu.continuousOn_iteratedFDerivWithin (m := 2) (by norm_num)
        isOpen_ball.uniqueDiffOn).mono hcb_sub).norm.congr fun x hx ↦ by
          dsimp only; rw [iteratedFDerivWithin_of_isOpen 2 isOpen_ball (hcb_sub hx)]
    have hcont3 : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ 3 u x‖) (closedBall 0 R') :=
      ((hu.continuousOn_iteratedFDerivWithin (m := 3) (by norm_num)
        isOpen_ball.uniqueDiffOn).mono hcb_sub).norm.congr fun x hx ↦ by
          dsimp only; rw [iteratedFDerivWithin_of_isOpen 3 isOpen_ball (hcb_sub hx)]
    obtain ⟨x₂, -, hx₂⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R').exists_isMaxOn
      ⟨0, mem_closedBall_self (by linarith)⟩ hcont2
    obtain ⟨x₃, -, hx₃⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R').exists_isMaxOn
      ⟨0, mem_closedBall_self (by linarith)⟩ hcont3
    set M : ℝ≥0 := ‖iteratedFDeriv ℝ 2 u x₂‖₊
    set L : ℝ≥0 := ‖iteratedFDeriv ℝ 3 u x₃‖₊
    have hhol : HolderOnWith (L + 2 * M) α (iteratedFDeriv ℝ 2 u) (ball 0 R') :=
      (hu.mono (ball_subset_ball hR2'.le)).holderOnWith_iteratedFDeriv_of_lt
        isOpen_ball (convex_ball 0 R') (by norm_num) hα
        (fun x hx ↦ hx₂ (ball_subset_closedBall hx))
        (fun x hx ↦ hx₃ (ball_subset_closedBall hx))
    exact ⟨L + 2 * M, hhol.mono (closedBall_subset_ball hR1')⟩

end SchauderWrapper

/-! ### Part 2: Arbitrary-Direction 2D Complex Laplacian and 4th-Derivative Commutation -/

section VectorLaplacian

variable {n : ℕ}

/-- Two-dimensional complex directional Laplacian `D_γ² f + D_{I γ}² f` along an arbitrary
complex direction `γ : Fin n → ℂ`. -/
def vecLap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (γ : Fin n → ℂ) (f : (Fin n → ℂ) → F) (w : Fin n → ℂ) : F :=
  fderiv ℝ (fderiv ℝ f) w γ γ + fderiv ℝ (fderiv ℝ f) w (Complex.I • γ) (Complex.I • γ)

theorem vecLap_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (γ : Fin n → ℂ) (f : (Fin n → ℂ) → F) (w : Fin n → ℂ) :
    vecLap γ f w =
      fderiv ℝ (fderiv ℝ f) w γ γ +
        fderiv ℝ (fderiv ℝ f) w (Complex.I • γ) (Complex.I • γ) := by
  rfl

@[simp]
theorem vecLap_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (γ : Fin n → ℂ) (c : F) (w : Fin n → ℂ) :
    vecLap γ (fun _ ↦ c) w = 0 := by
  simp [vecLap]

theorem vecLap_congr_of_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hfg : f =ᶠ[𝓝 w] g) (γ : Fin n → ℂ) :
    vecLap γ f w = vecLap γ g w := by
  have h2 := (hfg.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  simp only [vecLap, h2]

theorem vecLap_eq_dirDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f w) (γ : Fin n → ℂ) :
    vecLap γ f w =
      dirDeriv γ (dirDeriv γ f) w +
        dirDeriv (Complex.I • γ) (dirDeriv (Complex.I • γ) f) w := by
  simp only [vecLap, dirDeriv_dirDeriv_eq_fderiv_fderiv hf]

theorem vecLap_eventuallyEq_dirDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f w) (γ : Fin n → ℂ) :
    vecLap γ f =ᶠ[𝓝 w] fun z ↦
      dirDeriv γ (dirDeriv γ f) z +
        dirDeriv (Complex.I • γ) (dirDeriv (Complex.I • γ) f) z :=
  (hf.eventually (by norm_num)).mono fun _ hz ↦ vecLap_eq_dirDeriv hz γ

theorem contDiffAt_vecLap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ (m + 2) f w)
    (γ : Fin n → ℂ) : ContDiffAt ℝ m (vecLap γ f) w := by
  have h2 : ContDiffAt ℝ 2 f w := hf.of_le (by exact_mod_cast Nat.le_add_left 2 m)
  have hev := vecLap_eventuallyEq_dirDeriv h2 γ
  have hsum : ContDiffAt ℝ m (fun z ↦
      dirDeriv γ (dirDeriv γ f) z +
        dirDeriv (Complex.I • γ) (dirDeriv (Complex.I • γ) f) z) w :=
    (contDiffAt_dirDeriv (contDiffAt_dirDeriv hf _) _).add
      (contDiffAt_dirDeriv (contDiffAt_dirDeriv hf _) _)
  exact hsum.congr_of_eventuallyEq hev

theorem vecLap_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (Fin n → ℂ) → F} {w : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) (γ : Fin n → ℂ) :
    vecLap γ (fun z ↦ f z + g z) w = vecLap γ f w + vecLap γ g w := by
  have hfg : ContDiffAt ℝ 2 (fun z ↦ f z + g z) w := hf.add hg
  rw [vecLap_eq_dirDeriv hfg, vecLap_eq_dirDeriv hf, vecLap_eq_dirDeriv hg]
  have h1 (v : Fin n → ℂ) : dirDeriv v (fun z ↦ f z + g z) =ᶠ[𝓝 w]
      fun z ↦ dirDeriv v f z + dirDeriv v g z := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with z hfz hgz
    exact dirDeriv_add (hfz.differentiableAt (by norm_num)) (hgz.differentiableAt (by norm_num)) v
  have h2 (v : Fin n → ℂ) : dirDeriv v (dirDeriv v (fun z ↦ f z + g z)) w =
      dirDeriv v (dirDeriv v f) w + dirDeriv v (dirDeriv v g) w := by
    rw [dirDeriv_congr_of_eventuallyEq (h1 v)]
    exact dirDeriv_add
      ((contDiffAt_dirDeriv (m := 1) hf v).differentiableAt (by norm_num))
      ((contDiffAt_dirDeriv (m := 1) hg v).differentiableAt (by norm_num)) v
  rw [h2 γ, h2 (Complex.I • γ)]
  abel

theorem vecLap_const_mul {f : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (c : ℝ) (hf : ContDiffAt ℝ 2 f w) (γ : Fin n → ℂ) :
    vecLap γ (fun z ↦ c * f z) w = c * vecLap γ f w := by
  have hcf : ContDiffAt ℝ 2 (fun z ↦ c * f z) w := contDiffAt_const.mul hf
  rw [vecLap_eq_dirDeriv hcf, vecLap_eq_dirDeriv hf]
  have h1 (v : Fin n → ℂ) : dirDeriv v (fun z ↦ c * f z) =ᶠ[𝓝 w] fun z ↦ c * dirDeriv v f z :=
    (hf.eventually (by norm_num)).mono fun z hfz ↦
      dirDeriv_const_mul c (hfz.differentiableAt (by norm_num)) v
  have h2 (v : Fin n → ℂ) : dirDeriv v (dirDeriv v (fun z ↦ c * f z)) w =
      c * dirDeriv v (dirDeriv v f) w := by
    rw [dirDeriv_congr_of_eventuallyEq (h1 v)]
    exact dirDeriv_const_mul c
      ((contDiffAt_dirDeriv (m := 1) hf v).differentiableAt (by norm_num)) v
  rw [h2 γ, h2 (Complex.I • γ)]
  ring

theorem vecLap_re {f : (Fin n → ℂ) → ℂ} {w : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f w) (γ : Fin n → ℂ) :
    vecLap γ (fun z ↦ (f z).re) w = (vecLap γ f w).re := by
  have hre : ContDiffAt ℝ 2 (fun z ↦ (f z).re) w := Complex.reCLM.contDiff.contDiffAt.comp w hf
  rw [vecLap_eq_dirDeriv hre, vecLap_eq_dirDeriv hf, Complex.add_re]
  have h1 (v : Fin n → ℂ) : dirDeriv v (fun z ↦ (f z).re) =ᶠ[𝓝 w]
      fun z ↦ (dirDeriv v f z).re :=
    (hf.eventually (by norm_num)).mono fun z hfz ↦
      dirDeriv_re (hfz.differentiableAt (by norm_num)) v
  have h2 (v : Fin n → ℂ) : dirDeriv v (dirDeriv v (fun z ↦ (f z).re)) w =
      (dirDeriv v (dirDeriv v f) w).re := by
    rw [dirDeriv_congr_of_eventuallyEq (h1 v)]
    exact dirDeriv_re ((contDiffAt_dirDeriv (m := 1) hf v).differentiableAt (by norm_num)) v
  rw [h2 γ, h2 (Complex.I • γ)]

theorem vecLap_im {f : (Fin n → ℂ) → ℂ} {w : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f w) (γ : Fin n → ℂ) :
    vecLap γ (fun z ↦ (f z).im) w = (vecLap γ f w).im := by
  have him : ContDiffAt ℝ 2 (fun z ↦ (f z).im) w := Complex.imCLM.contDiff.contDiffAt.comp w hf
  rw [vecLap_eq_dirDeriv him, vecLap_eq_dirDeriv hf, Complex.add_im]
  have h1 (v : Fin n → ℂ) : dirDeriv v (fun z ↦ (f z).im) =ᶠ[𝓝 w]
      fun z ↦ (dirDeriv v f z).im :=
    (hf.eventually (by norm_num)).mono fun z hfz ↦
      dirDeriv_im (hfz.differentiableAt (by norm_num)) v
  have h2 (v : Fin n → ℂ) : dirDeriv v (dirDeriv v (fun z ↦ (f z).im)) w =
      (dirDeriv v (dirDeriv v f) w).im := by
    rw [dirDeriv_congr_of_eventuallyEq (h1 v)]
    exact dirDeriv_im ((contDiffAt_dirDeriv (m := 1) hf v).differentiableAt (by norm_num)) v
  rw [h2 γ, h2 (Complex.I • γ)]

private theorem vecLap_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (Fin n → ℂ) → F} {w : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) (γ : Fin n → ℂ) :
    vecLap γ (fun z ↦ f z - g z) w = vecLap γ f w - vecLap γ g w := by
  have hfg : ContDiffAt ℝ 2 (fun z ↦ f z - g z) w := hf.sub hg
  rw [vecLap_eq_dirDeriv hfg, vecLap_eq_dirDeriv hf, vecLap_eq_dirDeriv hg]
  have h1 (v : Fin n → ℂ) : dirDeriv v (fun z ↦ f z - g z) =ᶠ[𝓝 w]
      fun z ↦ dirDeriv v f z - dirDeriv v g z := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with z hfz hgz
    exact dirDeriv_sub (hfz.differentiableAt (by norm_num)) (hgz.differentiableAt (by norm_num)) v
  have h2 (v : Fin n → ℂ) : dirDeriv v (dirDeriv v (fun z ↦ f z - g z)) w =
      dirDeriv v (dirDeriv v f) w - dirDeriv v (dirDeriv v g) w := by
    rw [dirDeriv_congr_of_eventuallyEq (h1 v)]
    exact dirDeriv_sub
      ((contDiffAt_dirDeriv (m := 1) hf v).differentiableAt (by norm_num))
      ((contDiffAt_dirDeriv (m := 1) hg v).differentiableAt (by norm_num)) v
  rw [h2 γ, h2 (Complex.I • γ)]
  abel

private theorem dirDeriv_comm_pair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ 4 f w)
    (u₁ u₂ v₁ v₂ : Fin n → ℂ) :
    dirDeriv u₁ (dirDeriv u₂ (dirDeriv v₁ (dirDeriv v₂ f))) w =
      dirDeriv v₁ (dirDeriv v₂ (dirDeriv u₁ (dirDeriv u₂ f))) w := by
  have hfv₂ : ContDiffAt ℝ 3 (dirDeriv v₂ f) w := contDiffAt_dirDeriv (m := 3) hf v₂
  have hfu₂ : ContDiffAt ℝ 3 (dirDeriv u₂ f) w := contDiffAt_dirDeriv (m := 3) hf u₂
  have h1 : dirDeriv u₁ (dirDeriv u₂ (dirDeriv v₁ (dirDeriv v₂ f))) w =
      dirDeriv u₁ (dirDeriv v₁ (dirDeriv u₂ (dirDeriv v₂ f))) w :=
    dirDeriv_congr_of_eventuallyEq (dirDeriv_comm_eventually (hfv₂.of_le (by norm_num)) u₂ v₁) u₁
  have h2 : dirDeriv u₁ (dirDeriv v₁ (dirDeriv u₂ (dirDeriv v₂ f))) w =
      dirDeriv v₁ (dirDeriv u₁ (dirDeriv u₂ (dirDeriv v₂ f))) w :=
    dirDeriv_comm (contDiffAt_dirDeriv (m := 2) hfv₂ u₂) u₁ v₁
  have h3 : dirDeriv v₁ (dirDeriv u₁ (dirDeriv u₂ (dirDeriv v₂ f))) w =
      dirDeriv v₁ (dirDeriv u₁ (dirDeriv v₂ (dirDeriv u₂ f))) w :=
    dirDeriv_congr_of_eventuallyEq
      (dirDeriv_eventuallyEq (dirDeriv_comm_eventually (hf.of_le (by norm_num)) u₂ v₂) u₁) v₁
  have h4 : dirDeriv v₁ (dirDeriv u₁ (dirDeriv v₂ (dirDeriv u₂ f))) w =
      dirDeriv v₁ (dirDeriv v₂ (dirDeriv u₁ (dirDeriv u₂ f))) w :=
    dirDeriv_congr_of_eventuallyEq (dirDeriv_comm_eventually (hfu₂.of_le (by norm_num)) u₁ v₂) v₁
  rw [h1, h2, h3, h4]

private theorem vecLap_dirDeriv_dirDeriv_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℂ) → F} {w : Fin n → ℂ} (hf : ContDiffAt ℝ 4 f w)
    (γ a b : Fin n → ℂ) :
    vecLap γ (dirDeriv a (dirDeriv b f)) w = dirDeriv a (dirDeriv b (vecLap γ f)) w := by
  have h2 : ContDiffAt ℝ 2 f w := hf.of_le (by norm_num)
  have hab : ContDiffAt ℝ 2 (dirDeriv a (dirDeriv b f)) w :=
    contDiffAt_dirDeriv (m := 2) (contDiffAt_dirDeriv (m := 3) hf b) a
  have hcc (v : Fin n → ℂ) : ContDiffAt ℝ 2 (dirDeriv v (dirDeriv v f)) w :=
    contDiffAt_dirDeriv (m := 2) (contDiffAt_dirDeriv (m := 3) hf v) v
  rw [vecLap_eq_dirDeriv hab,
    dirDeriv_congr_of_eventuallyEq (dirDeriv_eventuallyEq (vecLap_eventuallyEq_dirDeriv h2 γ) b) a]
  have hadd_b : dirDeriv b (fun z ↦ dirDeriv γ (dirDeriv γ f) z +
      dirDeriv (Complex.I • γ) (dirDeriv (Complex.I • γ) f) z) =ᶠ[𝓝 w]
      fun z ↦ dirDeriv b (dirDeriv γ (dirDeriv γ f)) z +
        dirDeriv b (dirDeriv (Complex.I • γ) (dirDeriv (Complex.I • γ) f)) z := by
    filter_upwards [(hcc γ).eventually (by norm_num),
      (hcc (Complex.I • γ)).eventually (by norm_num)] with z hz₁ hz₂
    exact dirDeriv_add (hz₁.differentiableAt (by norm_num)) (hz₂.differentiableAt (by norm_num)) b
  rw [dirDeriv_congr_of_eventuallyEq hadd_b a,
    dirDeriv_add ((contDiffAt_dirDeriv (m := 1) (hcc γ) b).differentiableAt (by norm_num))
      ((contDiffAt_dirDeriv (m := 1) (hcc (Complex.I • γ)) b).differentiableAt (by norm_num)) a,
    dirDeriv_comm_pair hf γ γ a b, dirDeriv_comm_pair hf (Complex.I • γ) (Complex.I • γ) a b]

/-- Concavity of `log det` under the directional 2D Laplacian `vecLap γ`:
`vecLap γ (log det M) w ≤ Re tr(M(w)⁻¹ * vecLap γ M w)`. -/
theorem vecLap_log_det_re_le {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {w : Fin n → ℂ}
    (γ : Fin n → ℂ) (hpos : ∀ᶠ z in 𝓝 w, (M z).PosDef)
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun z ↦ M z i j) w) :
    vecLap γ (fun z ↦ Real.log (M z).det.re) w ≤
      (((M w)⁻¹ * Matrix.of fun i j ↦ vecLap γ (fun z ↦ M z i j) w).trace).re := by
  have hdet_cd : ContDiffAt ℝ 2 (fun z ↦ (M z).det.re) w := by
    have hdet_c : ContDiffAt ℝ 2 (fun z ↦ (M z).det) w := by
      simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul ?_
      have hfn : (fun x ↦ ∏ i : Fin n, M x (σ i) i) = ∏ i : Fin n, fun z ↦ M z (σ i) i := by
        funext x; simp [Finset.prod_apply]
      rw [hfn]
      exact Finset.prod_induction _ (fun g ↦ ContDiffAt ℝ 2 g w)
        (fun _ _ ha hb ↦ ha.mul hb) contDiffAt_const (fun i _ ↦ hM (σ i) i)
    exact Complex.reCLM.contDiff.contDiffAt.comp w hdet_c
  have hlog_cd : ContDiffAt ℝ 2 (fun z ↦ Real.log (M z).det.re) w :=
    hdet_cd.log (det_re_pos_of_posDef hpos.self_of_nhds).ne'
  have hline (v : Fin n → ℂ) :
      fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (M z).det.re)) w v v ≤
        (((M w)⁻¹ * Matrix.of fun i j ↦
          fderiv ℝ (fderiv ℝ (fun z ↦ M z i j)) w v v).trace).re := by
    rw [fderiv_fderiv_eq_deriv_deriv_line hlog_cd v]
    have haff : ContinuousAt (fun t : ℝ ↦ w + t • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have haff_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ w + t • v) 0 :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    have hpos_line : ∀ᶠ t in 𝓝 (0 : ℝ), (M (w + t • v)).PosDef := by
      have h0 : w + (0 : ℝ) • v = w := by simp
      exact haff.tendsto (h0 ▸ hpos)
    have hM_line (i j : Fin n) : ContDiffAt ℝ 2 (fun t : ℝ ↦ M (w + t • v) i j) 0 := by
      have h0 : w + (0 : ℝ) • v = w := by simp
      have hMi : ContDiffAt ℝ 2 (fun z ↦ M z i j) (w + (0 : ℝ) • v) := by
        rw [h0]; exact hM i j
      exact hMi.comp 0 haff_cd
    have hsec := second_deriv_log_det_re_le hpos_line hM_line
    simp only [zero_smul, add_zero] at hsec
    have hmat_eq : (Matrix.of fun i j ↦ deriv (deriv fun t : ℝ ↦ M (w + t • v) i j) 0) =
        Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (fun z ↦ M z i j)) w v v := by
      ext i j; simp only [Matrix.of_apply]
      exact (fderiv_fderiv_eq_deriv_deriv_line (hM i j) v).symm
    rwa [hmat_eq] at hsec
  have h1 := hline γ
  have h2 := hline (Complex.I • γ)
  have hmat_add : (Matrix.of fun i j ↦ vecLap γ (fun z ↦ M z i j) w) =
      (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (fun z ↦ M z i j)) w γ γ) +
        Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (fun z ↦ M z i j)) w
          (Complex.I • γ) (Complex.I • γ) := by
    ext i j; simp [vecLap]
  rw [vecLap, hmat_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  linarith

/-- Quadratic form of the Levi matrix along any direction `γ` equals `(1 / 4) * vecLap γ u w`. -/
theorem re_dotProduct_star_leviMatrix_mulVec (u : (Fin n → ℂ) → ℝ) (w γ : Fin n → ℂ) :
    (star γ ⬝ᵥ (leviMatrix (Pi.basisFun ℂ (Fin n)) u w *ᵥ γ)).re =
      (1 / 4 : ℝ) * vecLap γ u w := by
  let b₀ := Pi.basisFun ℂ (Fin n)
  have hγ_eq : γ = ∑ i : Fin n, γ i • b₀ i := by
    ext j; simp [b₀, Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]
  have hquad : star γ ⬝ᵥ (leviMatrix b₀ u w *ᵥ γ) = TauCeti.leviForm u w γ γ := by
    calc star γ ⬝ᵥ (leviMatrix b₀ u w *ᵥ γ)
        = ∑ i : Fin n, star (γ i) *
            ∑ j : Fin n, TauCeti.leviForm u w (b₀ i) (b₀ j) * γ j := by
            simp only [dotProduct, Matrix.mulVec, leviMatrix_apply, Pi.star_apply]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            starRingEnd ℂ (γ i) * (γ j * TauCeti.leviForm u w (b₀ i) (b₀ j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [RCLike.star_def]; ring
      _ = ∑ i : Fin n, TauCeti.leviForm u w (γ i • b₀ i) (∑ j : Fin n, γ j • b₀ j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_sum]
            simp only [map_smul, smul_eq_mul, Finset.mul_sum]
      _ = TauCeti.leviForm u w (∑ i : Fin n, γ i • b₀ i) (∑ j : Fin n, γ j • b₀ j) := by
            rw [map_sum (TauCeti.leviForm u w), LinearMap.sum_apply]
      _ = TauCeti.leviForm u w γ γ := by rw [← hγ_eq]
  rw [hquad, TauCeti.re_leviForm_apply, vecLap]
  ring

/-- 4th-derivative Clairaut commutation between `vecLap γ` and `leviMatrix`. -/
theorem vecLap_leviMatrix_entry {u : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (hu : ContDiffAt ℝ 4 u w) (γ : Fin n → ℂ) (i j : Fin n) :
    vecLap γ (fun z ↦ leviMatrix (Pi.basisFun ℂ (Fin n)) u z i j) w =
      leviMatrix (Pi.basisFun ℂ (Fin n)) (vecLap γ u) w i j := by
  let b₀ := Pi.basisFun ℂ (Fin n)
  have h2 : ContDiffAt ℝ 2 u w := hu.of_le (by norm_num)
  have hre_ev : (fun z ↦ (leviMatrix b₀ u z i j).re) =ᶠ[𝓝 w]
      fun z ↦ (4 : ℝ)⁻¹ * (dirDeriv (eReal i) (dirDeriv (eReal j) u) z +
        dirDeriv (eImag i) (dirDeriv (eImag j) u) z) := by
    filter_upwards [h2.eventually (by norm_num)] with z hz
    simp only [b₀, leviMatrix_apply, Pi.basisFun_apply, re_leviForm_apply, ← eReal_def]
    rw [smul_eReal_I, smul_eReal_I, dirDeriv_dirDeriv_eq_fderiv_fderiv hz,
      dirDeriv_dirDeriv_eq_fderiv_fderiv hz]
    ring
  have him_ev : (fun z ↦ (leviMatrix b₀ u z i j).im) =ᶠ[𝓝 w]
      fun z ↦ (4 : ℝ)⁻¹ * (dirDeriv (eImag i) (dirDeriv (eReal j) u) z -
        dirDeriv (eReal i) (dirDeriv (eImag j) u) z) := by
    filter_upwards [h2.eventually (by norm_num)] with z hz
    simp only [b₀, leviMatrix_apply, Pi.basisFun_apply, im_leviForm_apply, ← eReal_def]
    rw [smul_eReal_I, smul_eReal_I, dirDeriv_dirDeriv_eq_fderiv_fderiv hz,
      dirDeriv_dirDeriv_eq_fderiv_fderiv hz]
    ring
  have hdd_cd (a b : Fin n → ℂ) : ContDiffAt ℝ 2 (dirDeriv a (dirDeriv b u)) w :=
    contDiffAt_dirDeriv (m := 2) (contDiffAt_dirDeriv (m := 3) hu b) a
  have hL_cd : ContDiffAt ℝ 2 (fun z ↦ leviMatrix b₀ u z i j) w := by
    have hre_cd : ContDiffAt ℝ 2 (fun z ↦ (leviMatrix b₀ u z i j).re) w :=
      (contDiffAt_const.mul ((hdd_cd _ _).add (hdd_cd _ _))).congr_of_eventuallyEq hre_ev
    have him_cd : ContDiffAt ℝ 2 (fun z ↦ (leviMatrix b₀ u z i j).im) w :=
      (contDiffAt_const.mul ((hdd_cd _ _).sub (hdd_cd _ _))).congr_of_eventuallyEq him_ev
    have hcomb : (fun z ↦ leviMatrix b₀ u z i j) =
        fun z ↦ Complex.ofRealCLM ((leviMatrix b₀ u z i j).re) +
          Complex.I • Complex.ofRealCLM ((leviMatrix b₀ u z i j).im) := by
      funext z; apply Complex.ext <;> simp
    rw [hcomb]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w hre_cd).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp w him_cd).const_smul Complex.I)
  have hvl_cd : ContDiffAt ℝ 2 (vecLap γ u) w := contDiffAt_vecLap (m := 2) hu γ
  apply Complex.ext
  · rw [← vecLap_re hL_cd, vecLap_congr_of_eventuallyEq hre_ev,
      vecLap_const_mul _ ((hdd_cd _ _).add (hdd_cd _ _)),
      vecLap_add (hdd_cd _ _) (hdd_cd _ _),
      vecLap_dirDeriv_dirDeriv_comm hu γ (eReal i) (eReal j),
      vecLap_dirDeriv_dirDeriv_comm hu γ (eImag i) (eImag j),
      dirDeriv_dirDeriv_eq_fderiv_fderiv hvl_cd, dirDeriv_dirDeriv_eq_fderiv_fderiv hvl_cd]
    simp only [leviMatrix_apply, Pi.basisFun_apply, re_leviForm_apply, ← eReal_def]
    rw [smul_eReal_I, smul_eReal_I]; ring
  · rw [← vecLap_im hL_cd, vecLap_congr_of_eventuallyEq him_ev,
      vecLap_const_mul _ ((hdd_cd _ _).sub (hdd_cd _ _)),
      vecLap_sub (hdd_cd _ _) (hdd_cd _ _),
      vecLap_dirDeriv_dirDeriv_comm hu γ (eImag i) (eReal j),
      vecLap_dirDeriv_dirDeriv_comm hu γ (eReal i) (eImag j),
      dirDeriv_dirDeriv_eq_fderiv_fderiv hvl_cd, dirDeriv_dirDeriv_eq_fderiv_fderiv hvl_cd]
    simp only [leviMatrix_apply, Pi.basisFun_apply, im_leviForm_apply, ← eReal_def]
    rw [smul_eReal_I, smul_eReal_I]; ring

/-- Scaled 4th-derivative identity linking `vecLap γ (2 • L_u)` to `4 • L_{w_u}`, where
`w_u(z) = Re(γ* (2 • L_u(z)) γ)`. -/
theorem vecLap_two_mul_leviMatrix_entry {u : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ}
    (hu : ContDiffAt ℝ 4 u w) (γ : Fin n → ℂ) (i j : Fin n) :
    vecLap γ (fun z ↦ (2 : ℂ) * leviMatrix (Pi.basisFun ℂ (Fin n)) u z i j) w =
      (4 : ℂ) * leviMatrix (Pi.basisFun ℂ (Fin n))
        (fun z ↦ (star γ ⬝ᵥ (((2 : ℂ) • leviMatrix (Pi.basisFun ℂ (Fin n)) u z) *ᵥ γ)).re)
        w i j := by
  let b₀ := Pi.basisFun ℂ (Fin n)
  let wu : (Fin n → ℂ) → ℝ := fun z ↦
    (star γ ⬝ᵥ (((2 : ℂ) • leviMatrix b₀ u z) *ᵥ γ)).re
  have hwu_eq : ∀ z, vecLap γ u z = 2 * wu z := by
    intro z
    have hq := re_dotProduct_star_leviMatrix_mulVec u z γ
    have h2 : wu z = 2 * (star γ ⬝ᵥ (leviMatrix b₀ u z *ᵥ γ)).re := by
      dsimp only [wu]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]
      simp
    linarith
  have hmul2 : vecLap γ (fun z ↦ (2 : ℂ) * leviMatrix b₀ u z i j) w =
      (2 : ℂ) * vecLap γ (fun z ↦ leviMatrix b₀ u z i j) w := by
    have hsm : (fun z ↦ (2 : ℂ) * leviMatrix b₀ u z i j) =
        fun z ↦ (2 : ℝ) • leviMatrix b₀ u z i j := by
      funext z; simp [Complex.real_smul]
    rw [hsm]
    have hcd : ContDiffAt ℝ 2 (fun z ↦ leviMatrix b₀ u z i j) w := by
      have h2 : ContDiffAt ℝ 2 u w := hu.of_le (by norm_num)
      have hdd (a b : Fin n → ℂ) : ContDiffAt ℝ 2 (dirDeriv a (dirDeriv b u)) w :=
        contDiffAt_dirDeriv (m := 2) (contDiffAt_dirDeriv (m := 3) hu b) a
      have hre_ev : (fun z ↦ (leviMatrix b₀ u z i j).re) =ᶠ[𝓝 w]
          fun z ↦ (4 : ℝ)⁻¹ * (dirDeriv (eReal i) (dirDeriv (eReal j) u) z +
            dirDeriv (eImag i) (dirDeriv (eImag j) u) z) := by
        filter_upwards [h2.eventually (by norm_num)] with z hz
        simp only [b₀, leviMatrix_apply, Pi.basisFun_apply, re_leviForm_apply, ← eReal_def]
        rw [smul_eReal_I, smul_eReal_I, dirDeriv_dirDeriv_eq_fderiv_fderiv hz,
          dirDeriv_dirDeriv_eq_fderiv_fderiv hz]; ring
      have him_ev : (fun z ↦ (leviMatrix b₀ u z i j).im) =ᶠ[𝓝 w]
          fun z ↦ (4 : ℝ)⁻¹ * (dirDeriv (eImag i) (dirDeriv (eReal j) u) z -
            dirDeriv (eReal i) (dirDeriv (eImag j) u) z) := by
        filter_upwards [h2.eventually (by norm_num)] with z hz
        simp only [b₀, leviMatrix_apply, Pi.basisFun_apply, im_leviForm_apply, ← eReal_def]
        rw [smul_eReal_I, smul_eReal_I, dirDeriv_dirDeriv_eq_fderiv_fderiv hz,
          dirDeriv_dirDeriv_eq_fderiv_fderiv hz]; ring
      have hre_cd := (contDiffAt_const.mul ((hdd _ _).add (hdd _ _))).congr_of_eventuallyEq
        hre_ev
      have him_cd := (contDiffAt_const.mul ((hdd _ _).sub (hdd _ _))).congr_of_eventuallyEq
        him_ev
      have hcomb : (fun z ↦ leviMatrix b₀ u z i j) =
          fun z ↦ Complex.ofRealCLM ((leviMatrix b₀ u z i j).re) +
            Complex.I • Complex.ofRealCLM ((leviMatrix b₀ u z i j).im) := by
        funext z; apply Complex.ext <;> simp
      rw [hcomb]
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w hre_cd).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp w him_cd).const_smul Complex.I)
    have hvl_smul : vecLap γ (fun z ↦ (2 : ℝ) • leviMatrix b₀ u z i j) w =
        (2 : ℝ) • vecLap γ (fun z ↦ leviMatrix b₀ u z i j) w := by
      have hf1 : fderiv ℝ (fun y ↦ (2 : ℝ) • leviMatrix b₀ u y i j) =ᶠ[𝓝 w]
          fun z ↦ (2 : ℝ) • fderiv ℝ (fun y ↦ leviMatrix b₀ u y i j) z := by
        filter_upwards [hcd.eventually (by norm_num)] with z hz
        exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.const_smul (2 : ℝ)).fderiv
      have hf2 : fderiv ℝ (fderiv ℝ (fun y ↦ (2 : ℝ) • leviMatrix b₀ u y i j)) w =
          (2 : ℝ) • fderiv ℝ (fderiv ℝ (fun y ↦ leviMatrix b₀ u y i j)) w := by
        rw [hf1.fderiv_eq]
        have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ leviMatrix b₀ u y i j)) w :=
          (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        exact (hd2.hasFDerivAt.const_smul (2 : ℝ)).fderiv
      simp only [vecLap, hf2, FunLike.coe_smul, Pi.smul_apply, smul_add]
    rw [hvl_smul]; simp [Complex.real_smul]
  rw [hmul2, vecLap_leviMatrix_entry hu γ i j]
  have hwu_cd : ContDiffAt ℝ 2 wu w := by
    have hvl_cd : ContDiffAt ℝ 2 (vecLap γ u) w := contDiffAt_vecLap (m := 2) hu γ
    have hEq : wu = fun z ↦ (2 : ℝ)⁻¹ * vecLap γ u z := by
      funext z; rw [hwu_eq z]; ring
    rw [hEq]
    exact contDiffAt_const.mul hvl_cd
  have hlev_mul : leviMatrix b₀ (vecLap γ u) w i j = (2 : ℂ) * leviMatrix b₀ wu w i j := by
    have hfun : vecLap γ u = fun z ↦ (2 : ℝ) * wu z := funext hwu_eq
    rw [hfun]
    have h1 : fderiv ℝ (fun y ↦ (2 : ℝ) * wu y) =ᶠ[𝓝 w]
        fun z ↦ (2 : ℝ) • fderiv ℝ wu z := by
      filter_upwards [hwu_cd.eventually (by norm_num)] with z hz
      exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.const_mul (2 : ℝ)).fderiv
    have h2 : fderiv ℝ (fderiv ℝ (fun y ↦ (2 : ℝ) * wu y)) w =
        (2 : ℝ) • fderiv ℝ (fderiv ℝ wu) w := by
      rw [h1.fderiv_eq]
      have hd2 : DifferentiableAt ℝ (fderiv ℝ wu) w :=
        (hwu_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      exact (hd2.hasFDerivAt.const_smul (2 : ℝ)).fderiv
    apply Complex.ext
    · simp only [b₀, leviMatrix_apply, Pi.basisFun_apply, re_leviForm_apply, h2,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      ring
    · simp only [b₀, leviMatrix_apply, Pi.basisFun_apply, im_leviForm_apply, h2,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
      ring
  rw [hlev_mul]; ring

/-- Entrywise bound `‖A i j‖ ≤ 2 M` for a Hermitian matrix satisfying `0 ≤ v* A v ≤ M ‖v‖²`. -/
theorem norm_entry_le_of_quadForm_le {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (hq : ∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re ∧
      (star v ⬝ᵥ (A *ᵥ v)).re ≤ M * (star v ⬝ᵥ v).re)
    (i j : Fin n) : ‖A i j‖ ≤ 2 * M := by
  have hji : A j i = starRingEnd ℂ (A i j) := by
    have h := congrFun (congrFun hA.eq j) i
    simpa [Matrix.conjTranspose_apply, RCLike.star_def] using h.symm
  have hre_ji : (A j i).re = (A i j).re := by rw [hji, Complex.conj_re]
  have him_ji : (A j i).im = -(A i j).im := by rw [hji, Complex.conj_im]
  have hnorm_add (c : ℂ) (hc : ‖c‖ = 1) :
      (star (eReal i + c • eReal j) ⬝ᵥ (eReal i + c • eReal j)).re ≤ 4 := by
    have h1 : (star (eReal i + c • eReal j) ⬝ᵥ (eReal i + c • eReal j)).re =
        ∑ k : Fin n, ‖(eReal i + c • eReal j) k‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [h1]
    have htri : ∑ k : Fin n, ‖(eReal i + c • eReal j) k‖ ^ 2 ≤
        ∑ k : Fin n, (2 * ‖eReal i k‖ ^ 2 + 2 * ‖(c • eReal j) k‖ ^ 2) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have ht : ‖(eReal i + c • eReal j) k‖ ≤ ‖eReal i k‖ + ‖(c • eReal j) k‖ := norm_add_le _ _
      nlinarith [norm_nonneg ((eReal i + c • eReal j) k), norm_nonneg (eReal i k),
        norm_nonneg ((c • eReal j) k), sq_nonneg (‖eReal i k‖ - ‖(c • eReal j) k‖)]
    have hsum_e (r : Fin n) : ∑ k : Fin n, ‖eReal r k‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single r]
      · simp [eReal_def]
      · intro k _ hkr; simp [eReal_def, Pi.single_eq_of_ne hkr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hsum_c : ∑ k : Fin n, ‖(c • eReal j) k‖ ^ 2 = 1 := by
      have : ∀ k, ‖(c • eReal j) k‖ ^ 2 = ‖eReal j k‖ ^ 2 := fun k ↦ by
        simp [Pi.smul_apply, hc]
      simp_rw [this]; exact hsum_e j
    calc ∑ k : Fin n, ‖(eReal i + c • eReal j) k‖ ^ 2
        ≤ ∑ k : Fin n, (2 * ‖eReal i k‖ ^ 2 + 2 * ‖(c • eReal j) k‖ ^ 2) := htri
      _ = 2 * (∑ k : Fin n, ‖eReal i k‖ ^ 2) + 2 * (∑ k : Fin n, ‖(c • eReal j) k‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 := by rw [hsum_e i, hsum_c]; ring
  have hquad_exp (c : ℂ) :
      star (eReal i + c • eReal j) ⬝ᵥ (A *ᵥ (eReal i + c • eReal j)) =
        A i i + c * A i j + starRingEnd ℂ c * A j i + (starRingEnd ℂ c * c) * A j j := by
    rw [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct,
      dotProduct_smul]
    have hpair (a b : Fin n) : star (eReal a) ⬝ᵥ (A *ᵥ eReal b) = A a b := by
      simp [dotProduct, eReal_def, Pi.single_apply]
    simp only [hpair, smul_eq_mul, RCLike.star_def]
    ring
  have hre_abs : |(A i j).re| ≤ M := by
    have hp := hq (eReal i + (1 : ℂ) • eReal j)
    have hm := hq (eReal i + (-1 : ℂ) • eReal j)
    have hnp : (star (eReal i + (1 : ℂ) • eReal j) ⬝ᵥ (eReal i + (1 : ℂ) • eReal j)).re ≤ 4 :=
      hnorm_add 1 (by simp)
    have hnm : (star (eReal i + (-1 : ℂ) • eReal j) ⬝ᵥ (eReal i + (-1 : ℂ) • eReal j)).re ≤ 4 :=
      hnorm_add (-1) (by simp)
    have hqp : (star (eReal i + (1 : ℂ) • eReal j) ⬝ᵥ
        (A *ᵥ (eReal i + (1 : ℂ) • eReal j))).re = (A i i).re + (A j j).re + 2 * (A i j).re := by
      rw [hquad_exp 1]; simp [hre_ji]; ring
    have hqm : (star (eReal i + (-1 : ℂ) • eReal j) ⬝ᵥ
        (A *ᵥ (eReal i + (-1 : ℂ) • eReal j))).re = (A i i).re + (A j j).re - 2 * (A i j).re := by
      rw [hquad_exp (-1)]; simp [hre_ji]; ring
    rw [abs_le]
    constructor <;> nlinarith [hp.1, hp.2, hm.1, hm.2]
  have him_abs : |(A i j).im| ≤ M := by
    have hp := hq (eReal i + Complex.I • eReal j)
    have hm := hq (eReal i + (-Complex.I) • eReal j)
    have hnp : (star (eReal i + Complex.I • eReal j) ⬝ᵥ (eReal i + Complex.I • eReal j)).re ≤ 4 :=
      hnorm_add Complex.I (by simp)
    have hnm : (star (eReal i + (-Complex.I) • eReal j) ⬝ᵥ
        (eReal i + (-Complex.I) • eReal j)).re ≤ 4 :=
      hnorm_add (-Complex.I) (by simp)
    have hqp : (star (eReal i + Complex.I • eReal j) ⬝ᵥ
        (A *ᵥ (eReal i + Complex.I • eReal j))).re =
        (A i i).re + (A j j).re - 2 * (A i j).im := by
      rw [hquad_exp Complex.I]; simp [him_ji]; ring
    have hqm : (star (eReal i + (-Complex.I) • eReal j) ⬝ᵥ
        (A *ᵥ (eReal i + (-Complex.I) • eReal j))).re =
        (A i i).re + (A j j).re + 2 * (A i j).im := by
      rw [hquad_exp (-Complex.I)]; simp [him_ji]; ring
    rw [abs_le]
    constructor <;> nlinarith [hp.1, hp.2, hm.1, hm.2]
  calc ‖A i j‖ ≤ |(A i j).re| + |(A i j).im| := Complex.norm_le_abs_re_add_abs_im (A i j)
    _ ≤ 2 * M := by linarith

end VectorLaplacian

end TauCeti.MongeAmpere

end
