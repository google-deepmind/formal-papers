/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecificLimits.Absorption

/-!
# Scaled Interior `C^{2,α}` Schauder Bounds with Drift and `C²` Compactness

This module extends the scaled interior `C^{2,α}` Schauder estimate of
`TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled` to second-order non-divergence-form
elliptic operators with a Hölder-continuous first-order drift term `b · ∇u`, requiring only a
supremum bound on `u` and a Hölder bound on `L u` (with no a priori bounds on `Du` or `D²u`), and
establishes the companion Arzelà–Ascoli `C²` subsequential compactness theorem on closed Euclidean
balls.

## Main declarations

* `TauCeti.PDE.exists_c2alpha_interior_bounds_of_sum_smul_fderiv_fderiv_add_fderiv`: interior
  `C^{2,α}` Schauder estimate with lower-order drift on `closedBall x₀ r` from `|u| ≤ Mu` and
  `[L u]_{α; ball x₀ (2r)} ≤ K`, yielding uniform bounds on `[D²u]_α`, `‖Du‖`, and `‖D²u‖`.
* `TauCeti.PDE.exists_c2_subseq_of_uniform_c2alpha_ball`: Arzelà–Ascoli `C²` subsequential
  compactness on `closedBall x₀ r` for a sequence of `C²` functions with uniform `C^{2,α}` bounds.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### Scaled interior `C^{2,α}` Schauder estimate with drift -/

/-- **Interior scaled `C^{2,α}` Schauder estimate with lower-order drift.** Let `0 < α < 1`,
`r > 0`, and let ellipticity bounds `λ, Λ` and coefficient bounds `K_a, M_b, K_b` be given.
There exists `C > 0` (depending only on `n, α, λ, Λ, r, K_a, M_b, K_b`) such that for every ball
`ball x₀ (2r)`, every uniformly elliptic coefficient field `a` with entrywise `α`-Hölder constant
`K_a`, every drift `b` bounded by `M_b` and `α`-Hölder with constant `K_b`, and every `C²`
function `u` on `ball x₀ (2r)` with `|u| ≤ M_u`, `D²u` qualitatively `α`-Hölder on every smaller
closed ball, and `L u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu + b · ∇u` `α`-Hölder with constant `K` on `ball x₀ (2r)`,
both `[D²u]_{α; closedBall x₀ r}` and the suprema of `‖Du‖` and `‖D²u‖` on `closedBall x₀ r` are
bounded by `C (M_u + K)`. -/
theorem exists_c2alpha_interior_bounds_of_sum_smul_fderiv_fderiv_add_fderiv
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) {r : ℝ} (hr : 0 < r)
    (Ka Mb Kb : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : E} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : E → E}
        {u : E → ℝ} {Mu K : ℝ≥0},
        UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
        (∀ i j, HolderOnWith Ka α (fun x ↦ a x i j) (ball x₀ (2 * r))) →
        (∀ x ∈ ball x₀ (2 * r), ‖b x‖ ≤ Mb) →
        HolderOnWith Kb α b (ball x₀ (2 * r)) →
        ContDiffOn ℝ 2 u (ball x₀ (2 * r)) →
        (∀ x ∈ ball x₀ (2 * r), |u x| ≤ Mu) →
        (∀ ρ < 2 * r, ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ)) →
        HolderOnWith K α (fun x ↦ ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x))
          (ball x₀ (2 * r)) →
        HolderOnWith (C * (Mu + K)).toNNReal α (iteratedFDeriv ℝ 2 u) (closedBall x₀ r) ∧
          (∀ x ∈ closedBall x₀ r, ‖fderiv ℝ u x‖ ≤ C * (Mu + K)) ∧
          ∀ x ∈ closedBall x₀ r, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (Mu + K) := by
  set M : ℝ≥0 := Ka * r.toNNReal ^ (α : ℝ) + Mb * r.toNNReal + Kb * r.toNNReal ^ (1 + (α : ℝ))
  obtain ⟨Cs, hCs, hCs_est⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
      (n := n) hα hα1 lam Lam M
  set C_H0 : ℝ := Cs * max (r ^ (-(2 + (α : ℝ)))) 1
  set C_H1 : ℝ := Cs * max ((r / 4) ^ (-(2 + (α : ℝ)))) 1
  have hC_H0 : 0 ≤ C_H0 := by positivity
  have hC_H1 : 0 ≤ C_H1 := by positivity
  set C₁ : ℝ := 8 / r + C_H1 * (r / 8) ^ (1 + (α : ℝ))
  set C₂ : ℝ := 128 / r ^ 2 + 3 * C_H1 * (r / 8) ^ (α : ℝ)
  set C : ℝ := 1 + C_H0 + C₁ + C₂
  have hC_pos : 0 < C := by positivity
  have hCH0_le : C_H0 ≤ C := by
    simp only [C]
    linarith [show 0 ≤ C₁ by positivity, show 0 ≤ C₂ by positivity]
  have hC1_le : C₁ ≤ C := by simp only [C]; linarith [show 0 ≤ C₂ by positivity]
  have hC2_le : C₂ ≤ C := by simp only [C]; linarith [show 0 ≤ C₁ by positivity]
  have hM_coe : (M : ℝ) = Ka * r ^ (α : ℝ) + Mb * r + Kb * r ^ (1 + (α : ℝ)) := by
    simp only [M, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal r hr.le]
  refine ⟨C, hC_pos, fun {x₀ a b u Mu K} hA hKa hMb hKb hu hMu _ hK ↦ ?_⟩
  have hsub_hol : ∀ {y : E} {ρ : ℝ}, 0 < ρ → ρ ≤ r → ball y (2 * ρ) ⊆ ball x₀ (2 * r) →
      HolderOnWith (Cs * (ρ ^ (-(2 + (α : ℝ))) * Mu + K)).toNNReal α
        (iteratedFDeriv ℝ 2 u) (closedBall y ρ) := by
    intro y ρ hρ hρr hsub
    have hKa_le : (Ka : ℝ) * ρ ^ (α : ℝ) ≤ M := by
      rw [hM_coe]
      have h1 : (Ka : ℝ) * ρ ^ (α : ℝ) ≤ Ka * r ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ.le hρr α.coe_nonneg) Ka.coe_nonneg
      linarith [show (0 : ℝ) ≤ Mb * r by positivity,
        show (0 : ℝ) ≤ Kb * r ^ (1 + (α : ℝ)) by positivity]
    have hMb_le : (Mb : ℝ) * ρ ≤ M := by
      rw [hM_coe]
      have h1 : (Mb : ℝ) * ρ ≤ Mb * r := mul_le_mul_of_nonneg_left hρr Mb.coe_nonneg
      linarith [show (0 : ℝ) ≤ Ka * r ^ (α : ℝ) by positivity,
        show (0 : ℝ) ≤ Kb * r ^ (1 + (α : ℝ)) by positivity]
    have hKb_le : (Kb : ℝ) * ρ ^ (1 + (α : ℝ)) ≤ M := by
      rw [hM_coe]
      have h1 : (Kb : ℝ) * ρ ^ (1 + (α : ℝ)) ≤ Kb * r ^ (1 + (α : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ.le hρr (by positivity)) Kb.coe_nonneg
      linarith [show (0 : ℝ) ≤ Ka * r ^ (α : ℝ) by positivity,
        show (0 : ℝ) ≤ Mb * r by positivity]
    have hc0 : HolderOnWith (0 : ℝ≥0) α (fun _ : E ↦ (0 : ℝ)) (ball y (2 * ρ)) :=
      fun _ _ _ _ ↦ by simp
    have hK' : HolderOnWith K α (fun x ↦ ∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u x (b x) +
          (0 : ℝ) * u x) (ball y (2 * ρ)) := by
      simpa only [zero_mul, add_zero] using hK.mono hsub
    exact hCs_est (c := fun _ ↦ 0) (Kc := 0) (Mc := 0) hρ (hA.mono_set hsub)
      (fun i j ↦ (hKa i j).mono hsub) hKa_le (hKb.mono hsub) (fun x hx ↦ hMb x (hsub hx))
      hMb_le hKb_le hc0 (fun _ _ ↦ by simp) (by simp) (by simp)
      (hu.mono hsub) (fun x hx ↦ hMu x (hsub hx)) hK'
  have hMuK : (Mu : ℝ) ≤ (Mu : ℝ) + K := le_add_of_nonneg_right K.coe_nonneg
  have hhol_x : ∀ x ∈ closedBall x₀ r,
      HolderOnWith (C_H1 * ((Mu : ℝ) + K)).toNNReal α
        (iteratedFDeriv ℝ 2 u) (closedBall x (r / 4)) := by
    intro x hx
    have hball_sub : ball x (2 * (r / 4)) ⊆ ball x₀ (2 * r) := fun w hw ↦ by
      rw [mem_ball] at hw ⊢
      rw [mem_closedBall] at hx
      linarith [dist_triangle w x x₀]
    refine (hsub_hol (by positivity : 0 < r / 4) (by linarith) hball_sub).mono_const ?_
    rw [Real.le_toNNReal_iff_coe_le (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    have h1 : (r / 4) ^ (-(2 + (α : ℝ))) * (Mu : ℝ) + K ≤
        max ((r / 4) ^ (-(2 + (α : ℝ)))) 1 * ((Mu : ℝ) + K) := by
      have hm1 : (r / 4) ^ (-(2 + (α : ℝ))) ≤ max ((r / 4) ^ (-(2 + (α : ℝ)))) 1 := le_max_left _ _
      have hm2 : (1 : ℝ) ≤ max ((r / 4) ^ (-(2 + (α : ℝ)))) 1 := le_max_right _ _
      nlinarith [Mu.coe_nonneg, K.coe_nonneg]
    calc Cs * ((r / 4) ^ (-(2 + (α : ℝ))) * (Mu : ℝ) + K)
        ≤ Cs * (max ((r / 4) ^ (-(2 + (α : ℝ)))) 1 * ((Mu : ℝ) + K)) :=
          mul_le_mul_of_nonneg_left h1 hCs
      _ = C_H1 * ((Mu : ℝ) + K) := by simp only [C_H1, mul_assoc]
  refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine (hsub_hol hr le_rfl Subset.rfl).mono_const ?_
    rw [Real.le_toNNReal_iff_coe_le (by positivity), Real.coe_toNNReal _ (by positivity)]
    have h1 : r ^ (-(2 + (α : ℝ))) * (Mu : ℝ) + K ≤
        max (r ^ (-(2 + (α : ℝ)))) 1 * ((Mu : ℝ) + K) := by
      have hm1 : r ^ (-(2 + (α : ℝ))) ≤ max (r ^ (-(2 + (α : ℝ)))) 1 := le_max_left _ _
      have hm2 : (1 : ℝ) ≤ max (r ^ (-(2 + (α : ℝ)))) 1 := le_max_right _ _
      nlinarith [Mu.coe_nonneg, K.coe_nonneg]
    calc Cs * (r ^ (-(2 + (α : ℝ))) * (Mu : ℝ) + K)
        ≤ Cs * (max (r ^ (-(2 + (α : ℝ)))) 1 * ((Mu : ℝ) + K)) :=
          mul_le_mul_of_nonneg_left h1 hCs
      _ = C_H0 * ((Mu : ℝ) + K) := by simp only [C_H0, mul_assoc]
      _ ≤ C * ((Mu : ℝ) + K) := mul_le_mul_of_nonneg_right hCH0_le (by positivity)
  · have hcb_sub : closedBall x (r / 4) ⊆ ball x₀ (2 * r) := fun w hw ↦ by
      rw [mem_closedBall] at hx hw; rw [mem_ball]; linarith [dist_triangle w x x₀]
    have hM_sub : ∀ y ∈ closedBall x (r / 4), ‖u y‖ ≤ Mu := fun y hy ↦ by
      rw [Real.norm_eq_abs]; exact hMu y (hcb_sub hy)
    have h1 := (hhol_x x hx).norm_fderiv_le_of_contDiffOn isOpen_ball hu hcb_sub hM_sub
      (by linarith : 0 < r / 8) (closedBall_subset_closedBall (by linarith))
    rw [Real.coe_toNNReal _ (by positivity)] at h1
    calc ‖fderiv ℝ u x‖
        ≤ (Mu : ℝ) / (r / 8) + C_H1 * ((Mu : ℝ) + K) * (r / 8) ^ (1 + (α : ℝ)) := h1
      _ = 8 / r * (Mu : ℝ) + C_H1 * ((Mu : ℝ) + K) * (r / 8) ^ (1 + (α : ℝ)) := by ring
      _ ≤ 8 / r * ((Mu : ℝ) + K) + C_H1 * ((Mu : ℝ) + K) * (r / 8) ^ (1 + (α : ℝ)) := by gcongr
      _ = C₁ * ((Mu : ℝ) + K) := by simp only [C₁]; ring
      _ ≤ C * ((Mu : ℝ) + K) := mul_le_mul_of_nonneg_right hC1_le (by positivity)
  · have hcb_sub : closedBall x (r / 4) ⊆ ball x₀ (2 * r) := fun w hw ↦ by
      rw [mem_closedBall] at hx hw; rw [mem_ball]; linarith [dist_triangle w x x₀]
    have hM_sub : ∀ y ∈ closedBall x (r / 4), ‖u y‖ ≤ Mu := fun y hy ↦ by
      rw [Real.norm_eq_abs]; exact hMu y (hcb_sub hy)
    have h2 := (hhol_x x hx).norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hu hcb_sub hM_sub
      (by linarith : 0 < r / 8) (by rw [show 2 * (r / 8) = r / 4 by ring])
    rw [Real.coe_toNNReal _ (by positivity)] at h2
    calc ‖iteratedFDeriv ℝ 2 u x‖
        ≤ 2 * (Mu : ℝ) / (r / 8) ^ 2 + 3 * (C_H1 * ((Mu : ℝ) + K)) * (r / 8) ^ (α : ℝ) := h2
      _ = 128 / r ^ 2 * (Mu : ℝ) + 3 * (C_H1 * ((Mu : ℝ) + K)) * (r / 8) ^ (α : ℝ) := by ring
      _ ≤ 128 / r ^ 2 * ((Mu : ℝ) + K) +
            3 * (C_H1 * ((Mu : ℝ) + K)) * (r / 8) ^ (α : ℝ) := by gcongr
      _ = C₂ * ((Mu : ℝ) + K) := by simp only [C₂]; ring
      _ ≤ C * ((Mu : ℝ) + K) := mul_le_mul_of_nonneg_right hC2_le (by positivity)

/-! ### Arzelà–Ascoli `C²` subsequential compactness on closed balls -/

/-- A uniformly bounded, uniformly `β`-Hölder (`β > 0`) sequence of continuous maps from a closed
ball in `E` into a proper normed space admits a uniformly convergent subsequence with continuous
limit. -/
private theorem exists_tendstoUniformlyOn_subseq_of_holderOnWith
    {F : Type*} [NormedAddCommGroup F] [ProperSpace F]
    {x₀ : E} {r : ℝ} {β B : ℝ≥0} (hβ : 0 < β) {f : ℕ → E → F}
    (hcont : ∀ k, ContinuousOn (f k) (closedBall x₀ r))
    (hnorm : ∀ k, ∀ x ∈ closedBall x₀ r, ‖f k x‖ ≤ B)
    (hhol : ∀ k, HolderOnWith B β (f k) (closedBall x₀ r)) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧ ContinuousOn g (closedBall x₀ r) ∧
      TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop (closedBall x₀ r) := by
  classical
  let K : Set E := closedBall x₀ r
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ r)
  let V (k : ℕ) : BoundedContinuousFunction K F := BoundedContinuousFunction.mkOfCompact
    ⟨fun x ↦ f k x, (hcont k).comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  have hEqui : Equicontinuous ((↑) : range V → K → F) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ (B : ℝ) * t ^ (β : ℝ))
    · have hc : Continuous (fun t : ℝ ↦ (B : ℝ) * t ^ (β : ℝ)) :=
        continuous_const.mul (Real.continuous_rpow_const β.coe_nonneg)
      simpa only [Real.zero_rpow (NNReal.coe_pos.mpr hβ).ne', mul_zero] using hc.tendsto 0
    · intro x y q
      rcases q with ⟨_, k, rfl⟩
      exact (hhol k).dist_le x.property y.property
  have hCompact := BoundedContinuousFunction.arzela_ascoli
    (closedBall (0 : F) B) (isCompact_closedBall _ _) (range V)
    (fun q x hq ↦ by
      rcases hq with ⟨k, rfl⟩
      exact mem_closedBall_zero_iff.mpr (hnorm k x x.property)) hEqui
  obtain ⟨q, -, φ, hφ, hVlim⟩ := hCompact.tendsto_subseq
    (fun k ↦ subset_closure (mem_range_self k))
  have hUnif : TendstoUniformly (fun k ↦ (V (φ k) : K → F)) q atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hVlim
  let g (x : E) : F := if hx : x ∈ K then q ⟨x, hx⟩ else 0
  have hg : ∀ x (hx : x ∈ K), g x = q ⟨x, hx⟩ := fun x hx ↦ by
    dsimp only [g]
    rw [dite_eq_left hx]
  have hUnifOn : TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop K := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    convert hUnif using 1
    · funext k x
      rfl
    · funext x
      exact hg x x.property
  have hg_cont : ContinuousOn g K :=
    hUnifOn.continuousOn (Eventually.of_forall fun k ↦ hcont (φ k)).frequently
  exact ⟨φ, g, hφ, hg_cont, hUnifOn⟩

/-- **Arzelà–Ascoli `C²` subsequential compactness on closed balls.** If a sequence of `C²`
functions on `ball x₀ (2r)` satisfies uniform `C^{2,α}` bounds on `closedBall x₀ r` (`α > 0`),
then a subsequence converges uniformly together with its first and second Fréchet derivatives on
`closedBall x₀ r` to a function `v` that is continuous on `closedBall x₀ r` and `C²` on
`ball x₀ r`, with the limits of the derivatives agreeing with `fderiv ℝ v` and
`fderiv ℝ (fderiv ℝ v)` on `ball x₀ r`. -/
theorem exists_c2_subseq_of_uniform_c2alpha_ball
    {α : ℝ≥0} (hα : 0 < α) {x₀ : E} {r : ℝ} (hr : 0 < r) {u : ℕ → E → ℝ} {M : ℝ≥0}
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) (ball x₀ (2 * r)))
    (h0 : ∀ k, ∀ x ∈ closedBall x₀ r, |u k x| ≤ M)
    (h1 : ∀ k, ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ (u k) x‖ ≤ M)
    (h2 : ∀ k, ∀ x ∈ closedBall x₀ r, ‖iteratedFDeriv ℝ 2 (u k) x‖ ≤ M)
    (hhol : ∀ k, HolderOnWith M α (iteratedFDeriv ℝ 2 (u k)) (closedBall x₀ r)) :
    ∃ (φ : ℕ → ℕ) (v : E → ℝ) (v₁ : E → E →L[ℝ] ℝ) (v₂ : E → E →L[ℝ] E →L[ℝ] ℝ),
      StrictMono φ ∧
      ContinuousOn v (closedBall x₀ r) ∧
      ContDiffOn ℝ 2 v (ball x₀ r) ∧
      TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop (closedBall x₀ r) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (u (φ k))) v₁ atTop (closedBall x₀ r) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k)))) v₂ atTop (closedBall x₀ r) ∧
      ∀ x ∈ ball x₀ r, fderiv ℝ v x = v₁ x ∧ fderiv ℝ (fderiv ℝ v) x = v₂ x := by
  have hKsub : closedBall x₀ r ⊆ ball x₀ (2 * r) := closedBall_subset_ball (by linarith)
  have hBsub : ball x₀ r ⊆ ball x₀ (2 * r) := ball_subset_ball (by linarith)
  -- Uniform continuity and Hölder/Lipschitz bounds for `u`, `Du`, and `D²u` on `closedBall x₀ r`.
  have hu_cont : ∀ k, ContinuousOn (u k) (closedBall x₀ r) := fun k ↦
    (hu k).continuousOn.mono hKsub
  have hu_hol : ∀ k, HolderOnWith M 1 (u k) (closedBall x₀ r) := fun k ↦
    HolderOnWith.of_dist_le fun x hx y hy ↦ by
      rw [NNReal.coe_one, Real.rpow_one, dist_eq_norm, dist_eq_norm]
      exact (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ ((hu k).differentiableOn (by norm_num)).differentiableAt
          (isOpen_ball.mem_nhds (hKsub hz)))
        (fun z hz ↦ h1 k z hz) hy hx
  have hu1_cont : ∀ k, ContinuousOn (fderiv ℝ (u k)) (closedBall x₀ r) := fun k ↦
    ((hu k).fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn.mono hKsub
  have hu1_hol : ∀ k, HolderOnWith M 1 (fderiv ℝ (u k)) (closedBall x₀ r) := fun k ↦
    HolderOnWith.of_dist_le fun x hx y hy ↦ by
      rw [NNReal.coe_one, Real.rpow_one, dist_eq_norm, dist_eq_norm]
      exact (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (((hu k).fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn
          (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (hKsub hz)))
        (fun z hz ↦ by
          rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
          exact h2 k z hz) hy hx
  have hu2_hol : ∀ k, HolderOnWith M α (fderiv ℝ (fderiv ℝ (u k))) (closedBall x₀ r) := fun k ↦
    (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two (u k)).2 (hhol k)
  have hu2_cont : ∀ k, ContinuousOn (fderiv ℝ (fderiv ℝ (u k))) (closedBall x₀ r) := fun k ↦
    (hu2_hol k).continuousOn hα
  have hu2_norm : ∀ k, ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M := fun k x hx ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h2 k x hx
  -- Extract three nested subsequences converging uniformly on `closedBall x₀ r`.
  obtain ⟨φ₀, v, hφ₀, hv_cont, hv_unif⟩ :=
    exists_tendstoUniformlyOn_subseq_of_holderOnWith (F := ℝ) (β := 1) (B := M) one_pos
      hu_cont (fun k x hx ↦ by simpa only [Real.norm_eq_abs] using h0 k x hx) hu_hol
  obtain ⟨φ₁, v₁, hφ₁, -, hv₁_unif⟩ :=
    exists_tendstoUniformlyOn_subseq_of_holderOnWith (F := E →L[ℝ] ℝ) (β := 1) (B := M) one_pos
      (fun k ↦ hu1_cont (φ₀ k)) (fun k ↦ h1 (φ₀ k)) (fun k ↦ hu1_hol (φ₀ k))
  obtain ⟨φ₂, v₂, hφ₂, hv₂_cont, hv₂_unif⟩ :=
    exists_tendstoUniformlyOn_subseq_of_holderOnWith (F := E →L[ℝ] E →L[ℝ] ℝ) (β := α) (B := M) hα
      (fun k ↦ hu2_cont (φ₀ (φ₁ k))) (fun k ↦ hu2_norm (φ₀ (φ₁ k))) (fun k ↦ hu2_hol (φ₀ (φ₁ k)))
  set φ : ℕ → ℕ := φ₀ ∘ φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₀.comp (hφ₁.comp hφ₂)
  have hU0 : TendstoUniformlyOn (fun k ↦ u (φ k)) v atTop (closedBall x₀ r) :=
    fun U hU ↦ (hφ₁.comp hφ₂).tendsto_atTop.eventually (hv_unif U hU)
  have hU1 : TendstoUniformlyOn (fun k ↦ fderiv ℝ (u (φ k))) v₁ atTop (closedBall x₀ r) :=
    fun U hU ↦ hφ₂.tendsto_atTop.eventually (hv₁_unif U hU)
  have hU2 : TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k)))) v₂ atTop
      (closedBall x₀ r) := hv₂_unif
  -- Identify the first and second Fréchet derivatives of `v` on `ball x₀ r`.
  have hDv : ∀ x ∈ ball x₀ r, HasFDerivAt v (v₁ x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hU1.mono ball_subset_closedBall)
      (fun k y hy ↦ (((hu (φ k)).differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds (hBsub hy))).hasFDerivAt)
      (fun y hy ↦ hU0.tendsto_at (ball_subset_closedBall hy)) hx
  have hfderiv_v : ∀ x ∈ ball x₀ r, fderiv ℝ v x = v₁ x := fun x hx ↦ (hDv x hx).fderiv
  have hDv₁ : ∀ x ∈ ball x₀ r, HasFDerivAt v₁ (v₂ x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hU2.mono ball_subset_closedBall)
      (fun k y hy ↦ ((((hu (φ k)).fderiv_of_isOpen isOpen_ball (m := 1)
        (by norm_num)).differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds (hBsub hy))).hasFDerivAt)
      (fun y hy ↦ hU1.tendsto_at (ball_subset_closedBall hy)) hx
  have hD2v : ∀ x ∈ ball x₀ r, HasFDerivAt (fderiv ℝ v) (v₂ x) x := fun x hx ↦
    (hDv₁ x hx).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) hfderiv_v)
  have hfderiv2_v : ∀ x ∈ ball x₀ r, fderiv ℝ (fderiv ℝ v) x = v₂ x :=
    fun x hx ↦ (hD2v x hx).fderiv
  -- Deduce `ContDiffOn ℝ 2 v (ball x₀ r)` from continuity of `v₂`.
  have hv_c2 : ContDiffOn ℝ 2 v (ball x₀ r) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hDv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hD2v x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (hv₂_cont.mono ball_subset_closedBall).congr hfderiv2_v
  exact ⟨φ, v, v₁, v₂, hφ, hv_cont, hv_c2, hU0, hU1, hU2,
    fun x hx ↦ ⟨hfderiv_v x hx, hfderiv2_v x hx⟩⟩

end TauCeti.PDE
