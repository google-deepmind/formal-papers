/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Weighted Nonautonomous Hyperbolic Green's Operators and Contraction Engine

This module develops the abstract nonautonomous hyperbolic difference-equation engine on the
weighted bounded sequence space `ℤ →ᵇ E` for a real Banach space `E`: forward cocycle products
along bi-infinite sequences of continuous linear automorphisms `A : ℤ → (E ≃L[ℝ] E)`, an exact
weighted two-half discrete hyperbolic Green's right-inverse under uniform half-line dichotomy
bounds with a small jump mismatch `‖P 0 - Q 0‖ ≤ 1 / 2` at the origin, the Banach fixed-point
contraction engine for nonlinear single-jump shadowing equations, and `[Nontrivial]` positive and
negative sharpness witnesses.

## Main declarations

* `Dynamics.cocycleFwd`, `Dynamics.cocycleFwd_zero`, `Dynamics.cocycleFwd_succ`,
  `Dynamics.cocycleFwd_symm_succ`, `Dynamics.cocycleFwd_succ_left`,
  `Dynamics.cocycleFwd_symm_succ_left`: forward cocycle products along `A : ℤ → (E ≃L[ℝ] E)` and
  their step/inversion identities.
* `Dynamics.exists_weightedGreen`: exact weighted hyperbolic Green's right-inverse on `ℤ →ᵇ E`
  with explicit operator-norm bound `B * (4 * B / (1 - lam) + 1 / (1 - lam / μ) + 1 / (1 - lam))`.
* `Dynamics.exists_weighted_shadowing_seq`: fixed-point contraction engine in `ℤ →ᵇ E` solving
  nonlinear single-jump bi-infinite recurrence equations with exponential decay `μ ^ |k|`.
* `Dynamics.exists_nontrivial_weightedGreen`, `Dynamics.not_exists_bounded_weighted_rightInv_refl`:
  `[Nontrivial]` positive existence witness and negative non-hyperbolic sharpness witness.

## References

* Wen Huang, Zeng Lian, Xiao Ma, Leiye Xu, Yiwei Zhang, *Ergodic optimization theory for a class
  of typical maps*, arXiv:1904.01915 (2019) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction NNReal Topology

namespace Dynamics

section CocycleHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Product `A (m + k - 1) ∘ ... ∘ A m` along a bi-infinite cocycle `A : ℤ → (E ≃L[ℝ] E)`. -/
noncomputable def cocycleFwd (A : ℤ → (E ≃L[ℝ] E)) (m : ℤ) : ℕ → (E ≃L[ℝ] E)
  | 0 => ContinuousLinearEquiv.refl ℝ E
  | k + 1 => (cocycleFwd A m k).trans (A (m + k))

@[simp, grind =]
lemma cocycleFwd_zero (A : ℤ → (E ≃L[ℝ] E)) (m : ℤ) :
    cocycleFwd A m 0 = ContinuousLinearEquiv.refl ℝ E := rfl

@[simp, grind =]
lemma cocycleFwd_succ (A : ℤ → (E ≃L[ℝ] E)) (m : ℤ) (k : ℕ) (v : E) :
    cocycleFwd A m (k + 1) v = A (m + k) (cocycleFwd A m k v) := rfl

@[simp, grind =]
lemma cocycleFwd_symm_succ (A : ℤ → (E ≃L[ℝ] E)) (m : ℤ) (k : ℕ) (v : E) :
    (cocycleFwd A m (k + 1)).symm v = (cocycleFwd A m k).symm ((A (m + k)).symm v) := rfl

/-- Left-step decomposition for `Dynamics.cocycleFwd`: `cocycleFwd A m (k + 1)` applies `A m`
first, then `cocycleFwd A (m + 1) k`. -/
lemma cocycleFwd_succ_left (A : ℤ → (E ≃L[ℝ] E)) (m : ℤ) (k : ℕ) (v : E) :
    cocycleFwd A m (k + 1) v = cocycleFwd A (m + 1) k (A m v) := by
  induction k generalizing v with
  | zero => simp [cocycleFwd]
  | succ k ih =>
    rw [cocycleFwd_succ, ih, cocycleFwd_succ]
    congr 2; push_cast; ring

/-- Left-step decomposition for the inverse of `Dynamics.cocycleFwd`. -/
lemma cocycleFwd_symm_succ_left (A : ℤ → (E ≃L[ℝ] E)) (m : ℤ) (k : ℕ) (v : E) :
    (cocycleFwd A m (k + 1)).symm v = (A m).symm ((cocycleFwd A (m + 1) k).symm v) := by
  apply (cocycleFwd A m (k + 1)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, cocycleFwd_succ_left,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

end CocycleHelpers

section NormedSeriesHelpers

private lemma norm_tsum_le_geom {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {u : ℕ → E} {c r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : ∀ j : ℕ, ‖u j‖ ≤ c * r ^ j) : Summable u ∧ ‖∑' j : ℕ, u j‖ ≤ c * (1 - r)⁻¹ := by
  have hg := (summable_geometric_of_lt_one hr0 hr1).mul_left c
  have hsn : Summable fun j ↦ ‖u j‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu hg
  refine ⟨hsn.of_norm, (norm_tsum_le_tsum_norm hsn).trans <| (hsn.tsum_le_tsum hu hg).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

private lemma sum_range_rev_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ (n - (k + 1)) ≤ (1 - r)⁻¹ := by
  have hrev : ∑ k ∈ Finset.range n, r ^ (n - (k + 1)) = ∑ j ∈ Finset.range n, r ^ j :=
    Finset.sum_bij (fun k _ ↦ n - (k + 1))
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
      (fun j hj ↦ ⟨n - (j + 1), Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩) (fun _ _ ↦ rfl)
  rw [hrev]
  exact ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range n)
    fun k _ ↦ pow_nonneg hr0 k).trans_eq (tsum_geometric_of_lt_one hr0 hr1)

end NormedSeriesHelpers

section WeightedGreenHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def wgEta (μ : ℝ) (ζ : ℤ →ᵇ E) (k : ℤ) : E :=
  μ ^ k.natAbs • ζ k

private lemma wgEta_norm {μ : ℝ} (hμ0 : 0 < μ) (ζ : ℤ →ᵇ E) (k : ℤ) :
    ‖wgEta μ ζ k‖ ≤ μ ^ k.natAbs * ‖ζ‖ := by
  simp only [wgEta, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hμ0 _)]
  exact mul_le_mul_of_nonneg_left (ζ.norm_coe_le_norm k) (pow_nonneg hμ0.le _)

private noncomputable def wgBwdPosTerm (μ : ℝ) (A : ℤ → (E ≃L[ℝ] E))
    (P : ℕ → (E →L[ℝ] E)) (ζ : ℤ →ᵇ E) (n j : ℕ) : E :=
  (cocycleFwd A (n : ℤ) (j + 1)).symm
    (wgEta μ ζ (n + (j + 1) : ℕ) - P (n + (j + 1)) (wgEta μ ζ (n + (j + 1) : ℕ)))

private noncomputable def wgBwdPos (μ : ℝ) (A : ℤ → (E ≃L[ℝ] E))
    (P : ℕ → (E →L[ℝ] E)) (ζ : ℤ →ᵇ E) (n : ℕ) : E :=
  ∑' j : ℕ, wgBwdPosTerm μ A P ζ n j

private lemma wgBwdPos_step {μ : ℝ} {A : ℤ → (E ≃L[ℝ] E)} {P : ℕ → (E →L[ℝ] E)}
    {ζ : ℤ →ᵇ E} {n : ℕ} (hs : Summable (wgBwdPosTerm μ A P ζ n)) :
    A (n : ℤ) (wgBwdPos μ A P ζ n) =
      (wgEta μ ζ (n + 1 : ℕ) - P (n + 1) (wgEta μ ζ (n + 1 : ℕ))) +
        wgBwdPos μ A P ζ (n + 1) := by
  have hts := (A (n : ℤ)).toContinuousLinearMap.map_tsum hs
  have hmap : Summable (fun j ↦ (A (n : ℤ)).toContinuousLinearMap (wgBwdPosTerm μ A P ζ n j)) :=
    hs.map (A (n : ℤ)).toContinuousLinearMap (A (n : ℤ)).continuous
  change (A (n : ℤ)).toContinuousLinearMap (∑' j : ℕ, wgBwdPosTerm μ A P ζ n j) = _
  rw [hts, hmap.tsum_eq_zero_add]
  refine congrArg₂ (· + ·) (by simp [wgBwdPosTerm, cocycleFwd]) (tsum_congr fun j ↦ ?_)
  dsimp only [wgBwdPosTerm, ContinuousLinearEquiv.coe_coe]
  rw [cocycleFwd_symm_succ_left, ContinuousLinearEquiv.apply_symm_apply]
  congr 1; push_cast; ring_nf

private lemma wgBwdPos_sub {μ : ℝ} {A : ℤ → (E ≃L[ℝ] E)} {P : ℕ → (E →L[ℝ] E)}
    {ζ₁ ζ₂ : ℤ →ᵇ E} {n : ℕ}
    (hs₁ : Summable (wgBwdPosTerm μ A P ζ₁ n)) (hs₂ : Summable (wgBwdPosTerm μ A P ζ₂ n)) :
    wgBwdPos μ A P (ζ₁ - ζ₂) n = wgBwdPos μ A P ζ₁ n - wgBwdPos μ A P ζ₂ n := by
  dsimp only [wgBwdPos]; rw [← hs₁.tsum_sub hs₂]
  exact tsum_congr fun j ↦ by
    simp only [wgBwdPosTerm, wgEta, sub_apply, smul_sub, map_sub, sub_sub_sub_comm]

private noncomputable def wgFwdNegTerm (μ : ℝ) (A : ℤ → (E ≃L[ℝ] E))
    (Q : ℕ → (E →L[ℝ] E)) (ζ : ℤ →ᵇ E) (p j : ℕ) : E :=
  cocycleFwd A (-(p + j : ℕ) : ℤ) j (Q (p + j) (wgEta μ ζ (-(p + j : ℕ) : ℤ)))

private noncomputable def wgFwdNeg (μ : ℝ) (A : ℤ → (E ≃L[ℝ] E))
    (Q : ℕ → (E →L[ℝ] E)) (ζ : ℤ →ᵇ E) (p : ℕ) : E :=
  ∑' j : ℕ, wgFwdNegTerm μ A Q ζ p j

private lemma wgFwdNeg_step {μ : ℝ} {A : ℤ → (E ≃L[ℝ] E)} {Q : ℕ → (E →L[ℝ] E)}
    {ζ : ℤ →ᵇ E} {p : ℕ}
    (hs₀ : Summable (wgFwdNegTerm μ A Q ζ p)) (hs₁ : Summable (wgFwdNegTerm μ A Q ζ (p + 1))) :
    A (-(p + 1 : ℕ) : ℤ) (wgFwdNeg μ A Q ζ (p + 1)) =
      wgFwdNeg μ A Q ζ p - Q p (wgEta μ ζ (-(p : ℤ))) := by
  have hts := (A (-(p + 1 : ℕ) : ℤ)).toContinuousLinearMap.map_tsum hs₁
  change (A (-(p + 1 : ℕ) : ℤ)).toContinuousLinearMap (∑' j : ℕ, wgFwdNegTerm μ A Q ζ (p + 1) j) = _
  rw [hts, show wgFwdNeg μ A Q ζ p = ∑' j : ℕ, wgFwdNegTerm μ A Q ζ p j from rfl,
    hs₀.tsum_eq_zero_add,
    show wgFwdNegTerm μ A Q ζ p 0 = Q p (wgEta μ ζ (-(p : ℤ))) by simp [wgFwdNegTerm, cocycleFwd],
    add_sub_cancel_left]
  refine tsum_congr fun j ↦ ?_
  dsimp only [wgFwdNegTerm, ContinuousLinearEquiv.coe_coe]
  rw [show p + (j + 1) = p + 1 + j by omega, cocycleFwd_succ]; congr 2; push_cast; ring

private lemma wgFwdNeg_sub {μ : ℝ} {A : ℤ → (E ≃L[ℝ] E)} {Q : ℕ → (E →L[ℝ] E)}
    {ζ₁ ζ₂ : ℤ →ᵇ E} {p : ℕ}
    (hs₁ : Summable (wgFwdNegTerm μ A Q ζ₁ p)) (hs₂ : Summable (wgFwdNegTerm μ A Q ζ₂ p)) :
    wgFwdNeg μ A Q (ζ₁ - ζ₂) p = wgFwdNeg μ A Q ζ₁ p - wgFwdNeg μ A Q ζ₂ p := by
  dsimp only [wgFwdNeg]; rw [← hs₁.tsum_sub hs₂]
  exact tsum_congr fun j ↦ by simp only [wgFwdNegTerm, wgEta, sub_apply, smul_sub, map_sub]

private noncomputable def wgXiPos (μ : ℝ) (A : ℤ → (E ≃L[ℝ] E))
    (P : ℕ → (E →L[ℝ] E)) (v₀ : E) (ζ : ℤ →ᵇ E) (n : ℕ) : E :=
  cocycleFwd A 0 n (P 0 v₀) +
    (∑ k ∈ Finset.range n, cocycleFwd A ((k + 1 : ℕ) : ℤ) (n - (k + 1))
      (P (k + 1) (wgEta μ ζ ((k + 1 : ℕ) : ℤ)))) - wgBwdPos μ A P ζ n

private noncomputable def wgXiNeg (μ : ℝ) (A : ℤ → (E ≃L[ℝ] E))
    (Q : ℕ → (E →L[ℝ] E)) (v₀ : E) (ζ : ℤ →ᵇ E) (p : ℕ) : E :=
  (cocycleFwd A (-(p : ℤ)) p).symm (-(v₀ - Q 0 v₀)) + wgFwdNeg μ A Q ζ p -
    ∑ q ∈ Finset.range p, (cocycleFwd A (-(p : ℤ)) (p - q)).symm
      (wgEta μ ζ (-(q : ℤ)) - Q q (wgEta μ ζ (-(q : ℤ))))

private lemma wgXiPos_step {μ : ℝ} {A : ℤ → (E ≃L[ℝ] E)} {P : ℕ → (E →L[ℝ] E)}
    {v₀ : E} {ζ : ℤ →ᵇ E} {n : ℕ} (hs : Summable (wgBwdPosTerm μ A P ζ n)) :
    wgXiPos μ A P v₀ ζ (n + 1) - A (n : ℤ) (wgXiPos μ A P v₀ ζ n) =
      wgEta μ ζ (n + 1 : ℕ) := by
  dsimp only [wgXiPos]
  rw [map_sub, map_add, wgBwdPos_step hs, Finset.sum_range_succ, map_sum]
  have h1 : A (n : ℤ) (cocycleFwd A 0 n (P 0 v₀)) = cocycleFwd A 0 (n + 1) (P 0 v₀) := by
    rw [cocycleFwd_succ]; simp
  have h2 : ∑ k ∈ Finset.range n, A (n : ℤ) (cocycleFwd A ((k + 1 : ℕ) : ℤ) (n - (k + 1))
        (P (k + 1) (wgEta μ ζ ((k + 1 : ℕ) : ℤ)))) =
      ∑ k ∈ Finset.range n, cocycleFwd A ((k + 1 : ℕ) : ℤ) (n + 1 - (k + 1))
        (P (k + 1) (wgEta μ ζ ((k + 1 : ℕ) : ℤ))) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
      rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega, cocycleFwd_succ]; congr 2; omega
  have h3 : cocycleFwd A ((n + 1 : ℕ) : ℤ) (n + 1 - (n + 1))
      (P (n + 1) (wgEta μ ζ ((n + 1 : ℕ) : ℤ))) = P (n + 1) (wgEta μ ζ ((n + 1 : ℕ) : ℤ)) := by
    simp
  rw [h1, h2, h3]; abel

private lemma wgXiNeg_step {μ : ℝ} {A : ℤ → (E ≃L[ℝ] E)} {Q : ℕ → (E →L[ℝ] E)}
    {v₀ : E} {ζ : ℤ →ᵇ E} {p : ℕ}
    (hs₀ : Summable (wgFwdNegTerm μ A Q ζ p)) (hs₁ : Summable (wgFwdNegTerm μ A Q ζ (p + 1))) :
    wgXiNeg μ A Q v₀ ζ p - A (-(p + 1 : ℕ) : ℤ) (wgXiNeg μ A Q v₀ ζ (p + 1)) =
      wgEta μ ζ (-(p : ℤ)) := by
  dsimp only [wgXiNeg]
  rw [map_sub, map_add, wgFwdNeg_step hs₀ hs₁, Finset.sum_range_succ, map_add, map_sum]
  have hi : (-(p + 1 : ℕ) : ℤ) + 1 = -(p : ℤ) := by omega
  have h1 : A (-(p + 1 : ℕ) : ℤ)
      ((cocycleFwd A (-(p + 1 : ℕ) : ℤ) (p + 1)).symm (-(v₀ - Q 0 v₀))) =
      (cocycleFwd A (-(p : ℤ)) p).symm (-(v₀ - Q 0 v₀)) := by
    rw [cocycleFwd_symm_succ_left, ContinuousLinearEquiv.apply_symm_apply, hi]
  have h2 : ∑ q ∈ Finset.range p, A (-(p + 1 : ℕ) : ℤ)
        ((cocycleFwd A (-(p + 1 : ℕ) : ℤ) (p + 1 - q)).symm
          (wgEta μ ζ (-(q : ℤ)) - Q q (wgEta μ ζ (-(q : ℤ))))) =
      ∑ q ∈ Finset.range p, (cocycleFwd A (-(p : ℤ)) (p - q)).symm
        (wgEta μ ζ (-(q : ℤ)) - Q q (wgEta μ ζ (-(q : ℤ)))) :=
    Finset.sum_congr rfl fun q hq ↦ by
      have hqp : q < p := Finset.mem_range.mp hq
      rw [show p + 1 - q = (p - q) + 1 by omega, cocycleFwd_symm_succ_left,
        ContinuousLinearEquiv.apply_symm_apply, hi]
  have h3 : A (-(p + 1 : ℕ) : ℤ) ((cocycleFwd A (-(p + 1 : ℕ) : ℤ) (p + 1 - p)).symm
      (wgEta μ ζ (-(p : ℤ)) - Q p (wgEta μ ζ (-(p : ℤ))))) =
      wgEta μ ζ (-(p : ℤ)) - Q p (wgEta μ ζ (-(p : ℤ))) := by
    rw [show p + 1 - p = 1 by omega, cocycleFwd_symm_succ_left,
      ContinuousLinearEquiv.apply_symm_apply, cocycleFwd_zero,
      ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply]
  rw [h1, h2, h3]; abel

private lemma wgXiPos_sub {μ : ℝ} {A : ℤ → (E ≃L[ℝ] E)} {P : ℕ → (E →L[ℝ] E)}
    {v₁ v₂ : E} {ζ₁ ζ₂ : ℤ →ᵇ E} {n : ℕ}
    (hs₁ : Summable (wgBwdPosTerm μ A P ζ₁ n)) (hs₂ : Summable (wgBwdPosTerm μ A P ζ₂ n)) :
    wgXiPos μ A P (v₁ - v₂) (ζ₁ - ζ₂) n =
      wgXiPos μ A P v₁ ζ₁ n - wgXiPos μ A P v₂ ζ₂ n := by
  dsimp only [wgXiPos]
  have hs : ∑ k ∈ Finset.range n, cocycleFwd A ((k + 1 : ℕ) : ℤ) (n - (k + 1))
        (P (k + 1) (wgEta μ (ζ₁ - ζ₂) ((k + 1 : ℕ) : ℤ))) =
      ∑ k ∈ Finset.range n, cocycleFwd A ((k + 1 : ℕ) : ℤ) (n - (k + 1))
        (P (k + 1) (wgEta μ ζ₁ ((k + 1 : ℕ) : ℤ))) -
      ∑ k ∈ Finset.range n, cocycleFwd A ((k + 1 : ℕ) : ℤ) (n - (k + 1))
        (P (k + 1) (wgEta μ ζ₂ ((k + 1 : ℕ) : ℤ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [wgEta, sub_apply, smul_sub, map_sub]
  rw [map_sub, map_sub, wgBwdPos_sub hs₁ hs₂, hs]; abel

private lemma wgXiNeg_sub {μ : ℝ} {A : ℤ → (E ≃L[ℝ] E)} {Q : ℕ → (E →L[ℝ] E)}
    {v₁ v₂ : E} {ζ₁ ζ₂ : ℤ →ᵇ E} {p : ℕ}
    (hs₁ : Summable (wgFwdNegTerm μ A Q ζ₁ p)) (hs₂ : Summable (wgFwdNegTerm μ A Q ζ₂ p)) :
    wgXiNeg μ A Q (v₁ - v₂) (ζ₁ - ζ₂) p =
      wgXiNeg μ A Q v₁ ζ₁ p - wgXiNeg μ A Q v₂ ζ₂ p := by
  dsimp only [wgXiNeg]
  have h1 : (cocycleFwd A (-(p : ℤ)) p).symm (-((v₁ - v₂) - Q 0 (v₁ - v₂))) =
      (cocycleFwd A (-(p : ℤ)) p).symm (-(v₁ - Q 0 v₁)) -
      (cocycleFwd A (-(p : ℤ)) p).symm (-(v₂ - Q 0 v₂)) := by
    rw [← map_sub]; congr 1; rw [map_sub]; abel
  have hs : ∑ q ∈ Finset.range p, (cocycleFwd A (-(p : ℤ)) (p - q)).symm
        (wgEta μ (ζ₁ - ζ₂) (-(q : ℤ)) - Q q (wgEta μ (ζ₁ - ζ₂) (-(q : ℤ)))) =
      ∑ q ∈ Finset.range p, (cocycleFwd A (-(p : ℤ)) (p - q)).symm
        (wgEta μ ζ₁ (-(q : ℤ)) - Q q (wgEta μ ζ₁ (-(q : ℤ)))) -
      ∑ q ∈ Finset.range p, (cocycleFwd A (-(p : ℤ)) (p - q)).symm
        (wgEta μ ζ₂ (-(q : ℤ)) - Q q (wgEta μ ζ₂ (-(q : ℤ)))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by
      simp only [wgEta, sub_apply, smul_sub, map_sub, sub_sub_sub_comm]
  rw [h1, wgFwdNeg_sub hs₁ hs₂, hs]; abel

private lemma wgXi_glue {μ : ℝ} {A : ℤ → (E ≃L[ℝ] E)} {P Q : ℕ → (E →L[ℝ] E)}
    {v₀ : E} {ζ : ℤ →ᵇ E}
    (h : (ContinuousLinearMap.id ℝ E + (P 0 - Q 0)) v₀ =
      wgFwdNeg μ A Q ζ 0 + wgBwdPos μ A P ζ 0) :
    wgXiPos μ A P v₀ ζ 0 = wgXiNeg μ A Q v₀ ζ 0 := by
  simp only [wgXiPos, wgXiNeg, cocycleFwd_zero, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply, Finset.range_zero, Finset.sum_empty,
    add_zero, sub_zero, Nat.cast_zero, neg_zero]
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.id_apply,
    FunLike.coe_sub, Pi.sub_apply] at h
  rw [sub_eq_iff_eq_add, add_assoc, ← h]; abel

end WeightedGreenHelpers

section WeightedGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma norm_inv_one_add_le_two {Δ : E →L[ℝ] E} (hΔ : ‖Δ‖ ≤ 1 / 2) :
    ∃ S : E →L[ℝ] E,
      (ContinuousLinearMap.id ℝ E + Δ).comp S = ContinuousLinearMap.id ℝ E ∧
      ∀ w : E, ‖S w‖ ≤ 2 * ‖w‖ := by
  have hlt : ‖-Δ‖ < 1 := by rw [norm_neg]; linarith
  let u : (E →L[ℝ] E)ˣ := Units.oneSub (-Δ) hlt
  refine ⟨(u⁻¹ : (E →L[ℝ] E)ˣ), ?_, fun w ↦ ?_⟩
  · have hmul : (u : E →L[ℝ] E) * (u⁻¹ : (E →L[ℝ] E)ˣ) = 1 := u.mul_inv
    have hu : (u : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + Δ := by
      change (1 : E →L[ℝ] E) - (-Δ) = _; rw [sub_neg_eq_add]; rfl
    rw [← hu]; exact hmul
  · set v := ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) w
    have hmul : (ContinuousLinearMap.id ℝ E + Δ) v = w := by
      have h1 : (u : E →L[ℝ] E) * (u⁻¹ : (E →L[ℝ] E)ˣ) = 1 := u.mul_inv
      have h2 := DFunLike.congr_fun h1 w
      have hu : (u : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + Δ := by
        change (1 : E →L[ℝ] E) - (-Δ) = _; rw [sub_neg_eq_add]; rfl
      simpa [hu, v] using h2
    have hvw : v = w - Δ v := by
      rw [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.id_apply] at hmul
      exact eq_sub_of_add_eq hmul
    have hΔv : ‖Δ v‖ ≤ (1 / 2) * ‖v‖ :=
      (Δ.le_opNorm v).trans (mul_le_mul_of_nonneg_right hΔ (norm_nonneg v))
    have hnorm : ‖v‖ ≤ ‖w‖ + (1 / 2) * ‖v‖ := by
      calc ‖v‖ = ‖w - Δ v‖ := congrArg norm hvw
        _ ≤ ‖w‖ + ‖Δ v‖ := norm_sub_le _ _
        _ ≤ ‖w‖ + (1 / 2) * ‖v‖ := by linarith
    linarith

private lemma wgBwdPos_geom {B lam μ : ℝ} (hB : 0 ≤ B) (hlam0 : 0 < lam)
    (hlamμ : lam < μ) (hμ1 : μ < 1) {A : ℤ → (E ≃L[ℝ] E)} {P : ℕ → (E →L[ℝ] E)}
    (hP_bwd : ∀ (m k : ℕ) (v : E),
      ‖(cocycleFwd A m k).symm (v - P (m + k) v)‖ ≤ B * lam ^ k * ‖v‖)
    (ζ : ℤ →ᵇ E) (n : ℕ) :
    Summable (wgBwdPosTerm μ A P ζ n) ∧
      ‖wgBwdPos μ A P ζ n‖ ≤ B / (1 - lam) * μ ^ n * ‖ζ‖ := by
  have hμ0 : 0 < μ := hlam0.trans hlamμ
  have hlam1 : lam < 1 := hlamμ.trans hμ1
  have hlm0 : 0 ≤ lam * μ := mul_nonneg hlam0.le hμ0.le
  have hlm1 : lam * μ < 1 := by nlinarith
  have hden : (1 - lam * μ)⁻¹ ≤ (1 - lam)⁻¹ := inv_anti₀ (sub_pos.mpr hlam1) (by nlinarith)
  have hgeom := norm_tsum_le_geom hlm0 hlm1 (u := wgBwdPosTerm μ A P ζ n)
    (c := B * μ ^ n * ‖ζ‖ * (lam * μ)) fun j ↦ by
      calc ‖wgBwdPosTerm μ A P ζ n j‖
          ≤ B * lam ^ (j + 1) * ‖wgEta μ ζ (n + (j + 1) : ℕ)‖ := hP_bwd n (j + 1) _
        _ ≤ B * lam ^ (j + 1) * (μ ^ ((n + (j + 1) : ℕ) : ℤ).natAbs * ‖ζ‖) :=
            mul_le_mul_of_nonneg_left (wgEta_norm hμ0 ζ _) (by positivity)
        _ = (B * μ ^ n * ‖ζ‖ * (lam * μ)) * (lam * μ) ^ j := by
            simp only [Int.natAbs_natCast, pow_add, mul_pow, pow_succ]; ring
  refine ⟨hgeom.1, ?_⟩
  have hfrac : (lam * μ) * (1 - lam * μ)⁻¹ ≤ (1 - lam)⁻¹ :=
    (mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hlm1).le) hlm1.le).trans hden
  calc ‖wgBwdPos μ A P ζ n‖
      ≤ (B * μ ^ n * ‖ζ‖) * ((lam * μ) * (1 - lam * μ)⁻¹) := hgeom.2.trans_eq (by ring)
    _ ≤ (B * μ ^ n * ‖ζ‖) * (1 - lam)⁻¹ := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = B / (1 - lam) * μ ^ n * ‖ζ‖ := by rw [div_eq_mul_inv]; ring

private lemma wgFwdNeg_geom {B lam μ : ℝ} (hB : 0 ≤ B) (hlam0 : 0 < lam)
    (hlamμ : lam < μ) (hμ1 : μ < 1) {A : ℤ → (E ≃L[ℝ] E)} {Q : ℕ → (E →L[ℝ] E)}
    (hQ_fwd : ∀ (p k : ℕ) (v : E),
      ‖cocycleFwd A (-(p + k : ℕ) : ℤ) k (Q (p + k) v)‖ ≤ B * lam ^ k * ‖v‖)
    (ζ : ℤ →ᵇ E) (p : ℕ) :
    Summable (wgFwdNegTerm μ A Q ζ p) ∧
      ‖wgFwdNeg μ A Q ζ p‖ ≤ B / (1 - lam) * μ ^ p * ‖ζ‖ := by
  have hμ0 : 0 < μ := hlam0.trans hlamμ
  have hlam1 : lam < 1 := hlamμ.trans hμ1
  have hlm0 : 0 ≤ lam * μ := mul_nonneg hlam0.le hμ0.le
  have hlm1 : lam * μ < 1 := by nlinarith
  have hden : (1 - lam * μ)⁻¹ ≤ (1 - lam)⁻¹ := inv_anti₀ (sub_pos.mpr hlam1) (by nlinarith)
  have hgeom := norm_tsum_le_geom hlm0 hlm1 (u := wgFwdNegTerm μ A Q ζ p)
    (c := B * μ ^ p * ‖ζ‖) fun j ↦ by
      calc ‖wgFwdNegTerm μ A Q ζ p j‖
          ≤ B * lam ^ j * ‖wgEta μ ζ (-(p + j : ℕ) : ℤ)‖ := hQ_fwd p j _
        _ ≤ B * lam ^ j * (μ ^ (-(p + j : ℕ) : ℤ).natAbs * ‖ζ‖) :=
            mul_le_mul_of_nonneg_left (wgEta_norm hμ0 ζ _) (by positivity)
        _ = B * μ ^ p * ‖ζ‖ * (lam * μ) ^ j := by
            simp only [Int.natAbs_neg, Int.natAbs_natCast, pow_add, mul_pow]; ring
  refine ⟨hgeom.1, ?_⟩
  exact (hgeom.2.trans (mul_le_mul_of_nonneg_left hden (by positivity))).trans_eq
    (by rw [div_eq_mul_inv]; ring)

private lemma wgXiPos_norm {B lam μ : ℝ} (hB : 0 ≤ B) (hlam0 : 0 < lam)
    (hlamμ : lam < μ) (hμ1 : μ < 1) {A : ℤ → (E ≃L[ℝ] E)} {P : ℕ → (E →L[ℝ] E)}
    (hP_fwd : ∀ (m k : ℕ) (v : E), ‖cocycleFwd A m k (P m v)‖ ≤ B * lam ^ k * ‖v‖)
    (hP_bwd : ∀ (m k : ℕ) (v : E),
      ‖(cocycleFwd A m k).symm (v - P (m + k) v)‖ ≤ B * lam ^ k * ‖v‖)
    {v₀ : E} {ζ : ℤ →ᵇ E} (hv₀ : ‖v₀‖ ≤ 4 * B / (1 - lam) * ‖ζ‖) (n : ℕ) :
    ‖wgXiPos μ A P v₀ ζ n‖ ≤
      B * (4 * B / (1 - lam) + 1 / (1 - lam / μ) + 1 / (1 - lam)) * μ ^ n * ‖ζ‖ := by
  have hμ0 : 0 < μ := hlam0.trans hlamμ
  have hr0 : 0 ≤ lam / μ := div_nonneg hlam0.le hμ0.le
  have hr1 : lam / μ < 1 := (div_lt_one hμ0).mpr hlamμ
  have ht1 : ‖cocycleFwd A 0 n (P 0 v₀)‖ ≤ B * (4 * B / (1 - lam)) * μ ^ n * ‖ζ‖ :=
    ((hP_fwd 0 n v₀).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlam0.le hlamμ.le n) hB) hv₀ (norm_nonneg _)
      (by positivity))).trans_eq (by ring)
  have ht2 : ‖∑ k ∈ Finset.range n, cocycleFwd A ((k + 1 : ℕ) : ℤ) (n - (k + 1))
        (P (k + 1) (wgEta μ ζ ((k + 1 : ℕ) : ℤ)))‖ ≤ B * (1 / (1 - lam / μ)) * μ ^ n * ‖ζ‖ := by
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum
      (g := fun k ↦ B * μ ^ n * ‖ζ‖ * (lam / μ) ^ (n - (k + 1))) fun k hk ↦ ?_).trans ?_
    · have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
      calc ‖cocycleFwd A ((k + 1 : ℕ) : ℤ) (n - (k + 1))
              (P (k + 1) (wgEta μ ζ ((k + 1 : ℕ) : ℤ)))‖
          ≤ B * lam ^ (n - (k + 1)) * (μ ^ (k + 1) * ‖ζ‖) :=
            (hP_fwd (k + 1) (n - (k + 1)) _).trans (mul_le_mul_of_nonneg_left
              (by simpa only [Int.natAbs_natCast] using wgEta_norm hμ0 ζ ((k + 1 : ℕ) : ℤ))
              (by positivity))
        _ = B * μ ^ n * ‖ζ‖ * (lam / μ) ^ (n - (k + 1)) := by
            rw [div_pow, show μ ^ n = μ ^ (n - (k + 1)) * μ ^ (k + 1) by
              rw [← pow_add, Nat.sub_add_cancel hkn]]
            field_simp [pow_ne_zero _ hμ0.ne']
    · rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_range_rev_pow_le hr0 hr1 n) (by positivity)).trans_eq
        (by rw [one_div]; ring)
  calc ‖wgXiPos μ A P v₀ ζ n‖
      ≤ (‖cocycleFwd A 0 n (P 0 v₀)‖ + _) + ‖wgBwdPos μ A P ζ n‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add ht1 ht2) (wgBwdPos_geom hB hlam0 hlamμ hμ1 hP_bwd ζ n).2
    _ = B * (4 * B / (1 - lam) + 1 / (1 - lam / μ) + 1 / (1 - lam)) * μ ^ n * ‖ζ‖ := by ring

private lemma wgXiNeg_norm {B lam μ : ℝ} (hB : 0 ≤ B) (hlam0 : 0 < lam)
    (hlamμ : lam < μ) (hμ1 : μ < 1) {A : ℤ → (E ≃L[ℝ] E)} {Q : ℕ → (E →L[ℝ] E)}
    (hQ_fwd : ∀ (p k : ℕ) (v : E),
      ‖cocycleFwd A (-(p + k : ℕ) : ℤ) k (Q (p + k) v)‖ ≤ B * lam ^ k * ‖v‖)
    (hQ_bwd : ∀ (p k : ℕ) (v : E),
      ‖(cocycleFwd A (-(p + k : ℕ) : ℤ) k).symm (v - Q p v)‖ ≤ B * lam ^ k * ‖v‖)
    {v₀ : E} {ζ : ℤ →ᵇ E} (hv₀ : ‖v₀‖ ≤ 4 * B / (1 - lam) * ‖ζ‖) (p : ℕ) :
    ‖wgXiNeg μ A Q v₀ ζ p‖ ≤
      B * (4 * B / (1 - lam) + 1 / (1 - lam / μ) + 1 / (1 - lam)) * μ ^ p * ‖ζ‖ := by
  have hμ0 : 0 < μ := hlam0.trans hlamμ
  have hr0 : 0 ≤ lam / μ := div_nonneg hlam0.le hμ0.le
  have hr1 : lam / μ < 1 := (div_lt_one hμ0).mpr hlamμ
  have ht1 : ‖(cocycleFwd A (-(p : ℤ)) p).symm (-(v₀ - Q 0 v₀))‖ ≤
      B * (4 * B / (1 - lam)) * μ ^ p * ‖ζ‖ := by
    have hqb := hQ_bwd 0 p (-v₀); simp only [zero_add, norm_neg] at hqb
    rw [show -(v₀ - Q 0 v₀) = (-v₀) - Q 0 (-v₀) by rw [map_neg]; abel]
    exact (hqb.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlam0.le hlamμ.le p) hB) hv₀ (norm_nonneg _)
      (by positivity))).trans_eq (by ring)
  have ht3 : ‖∑ q ∈ Finset.range p, (cocycleFwd A (-(p : ℤ)) (p - q)).symm
        (wgEta μ ζ (-(q : ℤ)) - Q q (wgEta μ ζ (-(q : ℤ))))‖ ≤
      B * (1 / (1 - lam / μ)) * μ ^ p * ‖ζ‖ := by
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum
      (g := fun q ↦ B * μ ^ p * ‖ζ‖ * (lam / μ) ^ (p - (q + 1))) fun q hq ↦ ?_).trans ?_
    · have hqp : q < p := Finset.mem_range.mp hq
      have hqb := hQ_bwd q (p - q) (wgEta μ ζ (-(q : ℤ))); rw [Nat.add_sub_of_le hqp.le] at hqb
      calc ‖(cocycleFwd A (-(p : ℤ)) (p - q)).symm
              (wgEta μ ζ (-(q : ℤ)) - Q q (wgEta μ ζ (-(q : ℤ))))‖
          ≤ B * lam ^ (p - q) * (μ ^ q * ‖ζ‖) := hqb.trans (mul_le_mul_of_nonneg_left
            (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using wgEta_norm hμ0 ζ (-(q : ℤ)))
            (by positivity))
        _ = B * μ ^ p * ‖ζ‖ * (lam / μ) ^ (p - q) := by
            rw [div_pow, show μ ^ p = μ ^ (p - q) * μ ^ q by
              rw [← pow_add, Nat.sub_add_cancel hqp.le]]
            field_simp [pow_ne_zero _ hμ0.ne']
        _ ≤ B * μ ^ p * ‖ζ‖ * (lam / μ) ^ (p - (q + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [show p - q = (p - (q + 1)) + 1 by omega, pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg hr0 _) hr1.le
    · rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_range_rev_pow_le hr0 hr1 p) (by positivity)).trans_eq
        (by rw [one_div]; ring)
  calc ‖wgXiNeg μ A Q v₀ ζ p‖
      ≤ (‖(cocycleFwd A (-(p : ℤ)) p).symm (-(v₀ - Q 0 v₀))‖ + ‖wgFwdNeg μ A Q ζ p‖) + _ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add ht1 (wgFwdNeg_geom hB hlam0 hlamμ hμ1 hQ_fwd ζ p).2) ht3
    _ = B * (4 * B / (1 - lam) + 1 / (1 - lam / μ) + 1 / (1 - lam)) * μ ^ p * ‖ζ‖ := by ring

/-- Exact weighted hyperbolic Green's right-inverse for a two-half nonautonomous cocycle
`A : ℤ → (E ≃L[ℝ] E)` with invariant projections `P` on `n ≥ 0` and `Q` on `n ≤ 0` whose jump
mismatch at `0` satisfies `‖P 0 - Q 0‖ ≤ 1 / 2`. Operates directly on the rescaled Banach space
`ℤ →ᵇ E` via `ξ n = μ ^ n.natAbs • (G ζ n)`. -/
theorem exists_weightedGreen
    {B lam μ : ℝ} (hB : 1 ≤ B)
    (hlam0 : 0 < lam) (hlamμ : lam < μ) (hμ1 : μ < 1)
    (A : ℤ → (E ≃L[ℝ] E))
    (P : ℕ → (E →L[ℝ] E)) (Q : ℕ → (E →L[ℝ] E))
    (hP_fwd : ∀ (m k : ℕ) (v : E), ‖cocycleFwd A m k (P m v)‖ ≤ B * lam ^ k * ‖v‖)
    (hP_bwd : ∀ (m k : ℕ) (v : E),
      ‖(cocycleFwd A m k).symm (v - P (m + k) v)‖ ≤ B * lam ^ k * ‖v‖)
    (hQ_fwd : ∀ (p k : ℕ) (v : E),
      ‖cocycleFwd A (-(p + k : ℕ) : ℤ) k (Q (p + k) v)‖ ≤ B * lam ^ k * ‖v‖)
    (hQ_bwd : ∀ (p k : ℕ) (v : E),
      ‖(cocycleFwd A (-(p + k : ℕ) : ℤ) k).symm (v - Q p v)‖ ≤ B * lam ^ k * ‖v‖)
    (hjump : ‖P 0 - Q 0‖ ≤ 1 / 2) :
    ∃ G : (ℤ →ᵇ E) → (ℤ →ᵇ E),
      (∀ ζ : ℤ →ᵇ E,
        ‖G ζ‖ ≤ B * (4 * B / (1 - lam) + 1 / (1 - lam / μ) + 1 / (1 - lam)) * ‖ζ‖) ∧
      (∀ ζ₁ ζ₂ : ℤ →ᵇ E,
        ‖G ζ₁ - G ζ₂‖ ≤ B * (4 * B / (1 - lam) + 1 / (1 - lam / μ) + 1 / (1 - lam)) *
          ‖ζ₁ - ζ₂‖) ∧
      ∀ (ζ : ℤ →ᵇ E) (n : ℤ),
        μ ^ n.natAbs • G ζ n - A (n - 1) (μ ^ (n - 1).natAbs • G ζ (n - 1)) =
          μ ^ n.natAbs • ζ n := by
  have hB0 : 0 ≤ B := by linarith
  have hμ0 : 0 < μ := hlam0.trans hlamμ
  have hlam1 : lam < 1 := hlamμ.trans hμ1
  have hr1 : lam / μ < 1 := (div_lt_one hμ0).mpr hlamμ
  obtain ⟨Θinv, hΘ_comp, hΘ_norm⟩ := norm_inv_one_add_le_two hjump
  let C_G : ℝ := B * (4 * B / (1 - lam) + 1 / (1 - lam / μ) + 1 / (1 - lam))
  have hCG_nn : 0 ≤ C_G := by
    have : 0 < 1 - lam := sub_pos.mpr hlam1; have : 0 < 1 - lam / μ := sub_pos.mpr hr1; positivity
  have hbwd_s : ∀ ζ n, Summable (wgBwdPosTerm μ A P ζ n) := fun ζ n ↦
    (wgBwdPos_geom hB0 hlam0 hlamμ hμ1 hP_bwd ζ n).1
  have hfwd_s : ∀ ζ p, Summable (wgFwdNegTerm μ A Q ζ p) := fun ζ p ↦
    (wgFwdNeg_geom hB0 hlam0 hlamμ hμ1 hQ_fwd ζ p).1
  let v₀ : (ℤ →ᵇ E) → E := fun ζ ↦ Θinv (wgFwdNeg μ A Q ζ 0 + wgBwdPos μ A P ζ 0)
  have hv₀_norm : ∀ ζ : ℤ →ᵇ E, ‖v₀ ζ‖ ≤ 4 * B / (1 - lam) * ‖ζ‖ := fun ζ ↦ by
    have hf0 := (wgFwdNeg_geom hB0 hlam0 hlamμ hμ1 hQ_fwd ζ 0).2
    have hb0 := (wgBwdPos_geom hB0 hlam0 hlamμ hμ1 hP_bwd ζ 0).2
    simp only [pow_zero, mul_one] at hf0 hb0
    exact (hΘ_norm _).trans ((mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add hf0 hb0)) (by norm_num)).trans_eq (by ring))
  have hv₀_sub : ∀ ζ₁ ζ₂ : ℤ →ᵇ E, v₀ (ζ₁ - ζ₂) = v₀ ζ₁ - v₀ ζ₂ := fun ζ₁ ζ₂ ↦ by
    simp only [v₀, wgFwdNeg_sub (hfwd_s ζ₁ 0) (hfwd_s ζ₂ 0),
      wgBwdPos_sub (hbwd_s ζ₁ 0) (hbwd_s ζ₂ 0), ← map_sub]; congr 1; abel
  let ξ : (ℤ →ᵇ E) → ℤ → E := fun ζ n ↦
    if 0 ≤ n then wgXiPos μ A P (v₀ ζ) ζ n.natAbs else wgXiNeg μ A Q (v₀ ζ) ζ n.natAbs
  have hξ_nonneg : ∀ (ζ : ℤ →ᵇ E) (n : ℕ), ξ ζ (n : ℤ) = wgXiPos μ A P (v₀ ζ) ζ n :=
    fun ζ n ↦ by simp [ξ]
  have hξ_nonpos : ∀ (ζ : ℤ →ᵇ E) (p : ℕ), ξ ζ (-(p : ℤ)) = wgXiNeg μ A Q (v₀ ζ) ζ p :=
    fun ζ p ↦ by
      rcases p with _ | p
      · rw [Nat.cast_zero, neg_zero]
        exact (hξ_nonneg ζ 0).trans
          (wgXi_glue (DFunLike.congr_fun hΘ_comp (wgFwdNeg μ A Q ζ 0 + wgBwdPos μ A P ζ 0)))
      · dsimp only [ξ]; rw [ite_eq_right fun h ↦ by omega, Int.natAbs_neg, Int.natAbs_natCast]
  have hξ_sub : ∀ (ζ₁ ζ₂ : ℤ →ᵇ E) (n : ℤ), ξ (ζ₁ - ζ₂) n = ξ ζ₁ n - ξ ζ₂ n := fun ζ₁ ζ₂ n ↦ by
    dsimp only [ξ]; split_ifs
    · rw [hv₀_sub, wgXiPos_sub (hbwd_s ζ₁ _) (hbwd_s ζ₂ _)]
    · rw [hv₀_sub, wgXiNeg_sub (hfwd_s ζ₁ _) (hfwd_s ζ₂ _)]
  have hξ_norm : ∀ (ζ : ℤ →ᵇ E) (n : ℤ), ‖(μ ^ n.natAbs)⁻¹ • ξ ζ n‖ ≤ C_G * ‖ζ‖ := fun ζ n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hμ0 _)),
      inv_mul_le_iff₀ (pow_pos hμ0 _)]
    dsimp only [ξ]; split_ifs
    · exact (wgXiPos_norm hB0 hlam0 hlamμ hμ1 hP_fwd hP_bwd (hv₀_norm ζ) n.natAbs).trans_eq
        (by simp only [C_G]; ring)
    · exact (wgXiNeg_norm hB0 hlam0 hlamμ hμ1 hQ_fwd hQ_bwd (hv₀_norm ζ) n.natAbs).trans_eq
        (by simp only [C_G]; ring)
  let G : (ℤ →ᵇ E) → (ℤ →ᵇ E) := fun ζ ↦
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun n : ℤ ↦ (μ ^ n.natAbs)⁻¹ • ξ ζ n) (C_G * ‖ζ‖) (hξ_norm ζ)
  have hG_norm : ∀ ζ : ℤ →ᵇ E, ‖G ζ‖ ≤ C_G * ‖ζ‖ := fun ζ ↦
    (BoundedContinuousFunction.norm_le (mul_nonneg hCG_nn (norm_nonneg ζ))).mpr (hξ_norm ζ)
  have hG_sub : ∀ ζ₁ ζ₂ : ℤ →ᵇ E, G ζ₁ - G ζ₂ = G (ζ₁ - ζ₂) := fun ζ₁ ζ₂ ↦ by
    ext n
    change (μ ^ n.natAbs)⁻¹ • ξ ζ₁ n - (μ ^ n.natAbs)⁻¹ • ξ ζ₂ n =
      (μ ^ n.natAbs)⁻¹ • ξ (ζ₁ - ζ₂) n
    rw [hξ_sub, smul_sub]
  refine ⟨G, hG_norm, fun ζ₁ ζ₂ ↦ by rw [hG_sub]; exact hG_norm (ζ₁ - ζ₂), fun ζ n ↦ ?_⟩
  have hG_unscale : ∀ k : ℤ, μ ^ k.natAbs • G ζ k = ξ ζ k := fun k ↦ by
    change μ ^ k.natAbs • ((μ ^ k.natAbs)⁻¹ • ξ ζ k) = ξ ζ k
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hμ0.ne'), one_smul]
  rw [hG_unscale n, hG_unscale (n - 1)]
  by_cases hn : 0 < n
  · let m : ℕ := (n - 1).toNat
    rw [show n - 1 = (m : ℤ) by omega, show n = ((m + 1 : ℕ) : ℤ) by omega,
      hξ_nonneg ζ (m + 1), hξ_nonneg ζ m]
    exact wgXiPos_step (hbwd_s ζ m)
  · let p : ℕ := (-n).toNat
    rw [show n - 1 = -((p + 1 : ℕ) : ℤ) by omega, show n = -(p : ℤ) by omega,
      hξ_nonpos ζ p, hξ_nonpos ζ (p + 1)]
    exact wgXiNeg_step (hfwd_s ζ p) (hfwd_s ζ (p + 1))

end WeightedGreen

section WeightedContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Fixed-point engine in `ℤ →ᵇ E`: given a bounded right-inverse `G` to the linear difference
operator `ξ_n - A_{n-1} ξ_{n-1}`, solves `c_n + ξ_n = g_step n (c_{n-1} + ξ_{n-1})` with
single-jump error at `n = 0`. -/
theorem exists_weighted_shadowing_seq
    {μ C_G R e_bound ε_lip : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hCG : 0 < C_G) (hR_nn : 0 ≤ R) (hε : 0 < ε_lip)
    (hCGe : C_G * (μ⁻¹ * ε_lip) = 1 / 2) (hR_eq : 2 * C_G * e_bound = R)
    {A : ℤ → (E ≃L[ℝ] E)} {G : (ℤ →ᵇ E) → (ℤ →ᵇ E)}
    (hG_norm : ∀ ζ : ℤ →ᵇ E, ‖G ζ‖ ≤ C_G * ‖ζ‖)
    (hG_lip : ∀ ζ₁ ζ₂ : ℤ →ᵇ E, ‖G ζ₁ - G ζ₂‖ ≤ C_G * ‖ζ₁ - ζ₂‖)
    (hG_eq : ∀ (ζ : ℤ →ᵇ E) (n : ℤ),
      μ ^ n.natAbs • G ζ n - A (n - 1) (μ ^ (n - 1).natAbs • G ζ (n - 1)) = μ ^ n.natAbs • ζ n)
    {g_step : ℤ → E → E} {c : ℤ → E}
    (he_zero : ∀ n : ℤ, n ≠ 0 → g_step n (c (n - 1)) - c n = 0)
    (he_0 : ‖g_step 0 (c (-1)) - c 0‖ ≤ e_bound)
    (hR_lip : ∀ (n : ℤ) {v₁ v₂ : E}, ‖v₁‖ ≤ R → ‖v₂‖ ≤ R →
      ‖(g_step n (c (n - 1) + v₁) - g_step n (c (n - 1)) - A (n - 1) v₁) -
        (g_step n (c (n - 1) + v₂) - g_step n (c (n - 1)) - A (n - 1) v₂)‖ ≤
          ε_lip * ‖v₁ - v₂‖) :
    ∃ ξstar : ℤ → E,
      (∀ k : ℤ, ‖ξstar k‖ ≤ μ ^ k.natAbs * R) ∧
      ∀ n : ℤ, c n + ξstar n = g_step n (c (n - 1) + ξstar (n - 1)) := by
  classical
  have he_nn : 0 ≤ e_bound := by nlinarith
  let e_err : ℤ → E := fun n ↦ g_step n (c (n - 1)) - c n
  let R_nl : ℤ → E → E := fun n v ↦
    g_step n (c (n - 1) + v) - g_step n (c (n - 1)) - A (n - 1) v
  have hμ_ratio : ∀ n : ℤ, (μ ^ n.natAbs)⁻¹ * μ ^ (n - 1).natAbs ≤ μ⁻¹ := fun n ↦ by
    have hcase : (n - 1).natAbs + 1 = n.natAbs ∨ n.natAbs + 1 = (n - 1).natAbs := by omega
    rcases hcase with h1 | h2
    · rw [← h1, pow_succ, mul_inv, mul_comm (μ ^ (n - 1).natAbs)⁻¹, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hμ0.ne'), mul_one]
    · rw [← h2, pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hμ0.ne'), one_mul]
      exact hμ1.le.trans ((one_le_inv₀ hμ0).mpr hμ1.le)
  let B_R : Set (ℤ →ᵇ E) := Metric.closedBall (0 : ℤ →ᵇ E) R
  have hmem_norm : ∀ {ζ : ℤ →ᵇ E}, ζ ∈ B_R → ‖ζ‖ ≤ R := fun hζ ↦ by
    simpa [B_R, Metric.mem_closedBall, dist_zero_right] using hζ
  have hv_le : ∀ {ζ : ℤ →ᵇ E}, ζ ∈ B_R → ∀ n : ℤ, ‖μ ^ (n - 1).natAbs • ζ (n - 1)‖ ≤ R :=
    fun {ζ} hζ n ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hμ0 _)]
      exact (mul_le_mul_of_nonneg_left (ζ.norm_coe_le_norm _) (pow_nonneg hμ0.le _)).trans
        ((mul_le_of_le_one_left (norm_nonneg ζ) (pow_le_one₀ hμ0.le hμ1.le)).trans (hmem_norm hζ))
  have hΨ_bound : ∀ ζ ∈ B_R, ∀ n : ℤ,
      ‖(μ ^ n.natAbs)⁻¹ • (R_nl n (μ ^ (n - 1).natAbs • ζ (n - 1)) + e_err n)‖ ≤
        μ⁻¹ * ε_lip * ‖ζ‖ + e_bound := fun ζ hζ n ↦ by
    have hR1 : ‖R_nl n (μ ^ (n - 1).natAbs • ζ (n - 1))‖ ≤ ε_lip * (μ ^ (n - 1).natAbs * ‖ζ‖) := by
      have hlip := hR_lip n (hv_le hζ n) (v₂ := 0) (by simpa using hR_nn)
      change ‖R_nl n _ - R_nl n 0‖ ≤ _ at hlip
      rw [show R_nl n 0 = 0 by simp [R_nl], sub_zero, sub_zero] at hlip
      refine hlip.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hμ0 _)]
      exact mul_le_mul_of_nonneg_left (ζ.norm_coe_le_norm _) (pow_nonneg hμ0.le _)
    have he_n : (μ ^ n.natAbs)⁻¹ * ‖e_err n‖ ≤ e_bound := by
      by_cases hn : n = 0
      · subst hn; simpa [e_err] using he_0
      · rw [show e_err n = 0 from he_zero n hn, norm_zero, mul_zero]; exact he_nn
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hμ0 _))]
    calc (μ ^ n.natAbs)⁻¹ * ‖R_nl n (μ ^ (n - 1).natAbs • ζ (n - 1)) + e_err n‖
        ≤ (μ ^ n.natAbs)⁻¹ * ‖R_nl n (μ ^ (n - 1).natAbs • ζ (n - 1))‖ +
          (μ ^ n.natAbs)⁻¹ * ‖e_err n‖ := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ ((μ ^ n.natAbs)⁻¹ * μ ^ (n - 1).natAbs) * (ε_lip * ‖ζ‖) + e_bound :=
          (add_le_add (mul_le_mul_of_nonneg_left hR1 (by positivity)) he_n).trans_eq (by ring)
      _ ≤ μ⁻¹ * ε_lip * ‖ζ‖ + e_bound :=
          (add_le_add (mul_le_mul_of_nonneg_right (hμ_ratio n) (by positivity)) le_rfl).trans_eq
            (by ring)
  let Ψ : (ℤ →ᵇ E) → (ℤ →ᵇ E) := fun ζ ↦
    if hζ : ζ ∈ B_R then
      BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun n : ℤ ↦ (μ ^ n.natAbs)⁻¹ • (R_nl n (μ ^ (n - 1).natAbs • ζ (n - 1)) + e_err n))
        (μ⁻¹ * ε_lip * ‖ζ‖ + e_bound) (hΨ_bound ζ hζ)
    else 0
  have hΨ_apply : ∀ {ζ : ℤ →ᵇ E} (hζ : ζ ∈ B_R) (n : ℤ),
      Ψ ζ n = (μ ^ n.natAbs)⁻¹ • (R_nl n (μ ^ (n - 1).natAbs • ζ (n - 1)) + e_err n) :=
    fun hζ n ↦ by simp only [Ψ, hζ, ↓reduceDIte]; rfl
  let Φ : (ℤ →ᵇ E) → (ℤ →ᵇ E) := fun ζ ↦ G (Ψ ζ)
  have hΦ_maps : MapsTo Φ B_R B_R := fun ζ hζ ↦ by
    have hΨ_le : ‖Ψ ζ‖ ≤ μ⁻¹ * ε_lip * ‖ζ‖ + e_bound :=
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun n ↦ by
        rw [hΨ_apply hζ n]; exact hΨ_bound ζ hζ n
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖Φ ζ‖ ≤ C_G * (μ⁻¹ * ε_lip * ‖ζ‖ + e_bound) :=
          (hG_norm (Ψ ζ)).trans (mul_le_mul_of_nonneg_left hΨ_le hCG.le)
      _ = (C_G * (μ⁻¹ * ε_lip)) * ‖ζ‖ + C_G * e_bound := by ring
      _ ≤ (1 / 2) * R + C_G * e_bound := by rw [hCGe]; linarith [hmem_norm hζ]
      _ = R := by linarith
  have hΦ_contract : ContractingWith (1 / 2 : ℝ≥0) (hΦ_maps.restrict Φ B_R B_R) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ζ₁ ζ₂ ↦ ?_⟩
    have h1 : ‖Ψ ζ₁.val - Ψ ζ₂.val‖ ≤ μ⁻¹ * ε_lip * ‖ζ₁.val - ζ₂.val‖ := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun n ↦ ?_
      have hdiff : (Ψ ζ₁.val - Ψ ζ₂.val) n = (μ ^ n.natAbs)⁻¹ •
          (R_nl n (μ ^ (n - 1).natAbs • ζ₁.val (n - 1)) -
            R_nl n (μ ^ (n - 1).natAbs • ζ₂.val (n - 1))) := by
        change Ψ ζ₁.val n - Ψ ζ₂.val n = _
        rw [hΨ_apply ζ₁.property n, hΨ_apply ζ₂.property n, ← smul_sub, add_sub_add_right_eq_sub]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hμ0 _))]
      have hvsub : ‖μ ^ (n - 1).natAbs • ζ₁.val (n - 1) - μ ^ (n - 1).natAbs • ζ₂.val (n - 1)‖ ≤
          μ ^ (n - 1).natAbs * ‖ζ₁.val - ζ₂.val‖ := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hμ0 _)]
        exact mul_le_mul_of_nonneg_left ((ζ₁.val - ζ₂.val).norm_coe_le_norm (n - 1))
          (pow_nonneg hμ0.le _)
      calc (μ ^ n.natAbs)⁻¹ * ‖R_nl n _ - R_nl n _‖
          ≤ ((μ ^ n.natAbs)⁻¹ * μ ^ (n - 1).natAbs) * (ε_lip * ‖ζ₁.val - ζ₂.val‖) :=
            (mul_le_mul_of_nonneg_left ((hR_lip n (hv_le ζ₁.property n) (hv_le ζ₂.property n)).trans
              (mul_le_mul_of_nonneg_left hvsub hε.le)) (by positivity)).trans_eq (by ring)
        _ ≤ μ⁻¹ * ε_lip * ‖ζ₁.val - ζ₂.val‖ :=
            (mul_le_mul_of_nonneg_right (hμ_ratio n) (by positivity)).trans_eq (by ring)
    change dist (Φ ζ₁.val) (Φ ζ₂.val) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist ζ₁.val ζ₂.val
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖G (Ψ ζ₁.val) - G (Ψ ζ₂.val)‖ ≤ C_G * (μ⁻¹ * ε_lip * ‖ζ₁.val - ζ₂.val‖) :=
          (hG_lip _ _).trans (mul_le_mul_of_nonneg_left h1 hCG.le)
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖ζ₁.val - ζ₂.val‖ := by rw [← mul_assoc, hCGe]; norm_num
  obtain ⟨ζstar, hζstar_mem, hζstar_fix, -, -⟩ :=
    hΦ_contract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hΦ_maps
      (Metric.mem_closedBall_self hR_nn) (edist_ne_top _ _)
  refine ⟨fun k ↦ μ ^ k.natAbs • ζstar k, fun k ↦ ?_, fun n ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hμ0 _)]
    exact mul_le_mul_of_nonneg_left ((ζstar.norm_coe_le_norm k).trans (hmem_norm hζstar_mem))
      (pow_nonneg hμ0.le _)
  · have hrec := hG_eq (Ψ ζstar) n
    rw [show G (Ψ ζstar) = ζstar from hζstar_fix, hΨ_apply hζstar_mem n, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ hμ0.ne'), one_smul] at hrec
    dsimp only [R_nl, e_err] at hrec
    rw [← sub_eq_zero] at hrec ⊢; abel_nf at hrec ⊢; exact hrec

end WeightedContraction

section Witnesses

/-- `[Nontrivial]` positive witness for `Dynamics.exists_weightedGreen`: on any nontrivial real
Banach space `E`, the constant contracting cocycle `A _ = (1 / 2) • id` satisfies all hypotheses
with `B = 1`, `lam = 1 / 2`, `μ = 3 / 4`, yielding a bounded weighted Green's right-inverse `G` of
norm at most `13` on `ℤ →ᵇ E`. -/
theorem exists_nontrivial_weightedGreen (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] :
    ∃ (μ : ℝ) (A : ℤ → (E ≃L[ℝ] E)) (G : (ℤ →ᵇ E) → (ℤ →ᵇ E)),
      0 < μ ∧ μ < 1 ∧ (∀ ζ : ℤ →ᵇ E, ‖G ζ‖ ≤ 13 * ‖ζ‖) ∧
        (∀ (ζ : ℤ →ᵇ E) (n : ℤ),
          μ ^ n.natAbs • G ζ n - A (n - 1) (μ ^ (n - 1).natAbs • G ζ (n - 1)) =
            μ ^ n.natAbs • ζ n) ∧
        (∃ ζ₀ : ℤ →ᵇ E, ζ₀ ≠ 0 ∧ G ζ₀ ≠ 0) := by
  let A₀ : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 2 : ℝ) (by norm_num))
  let A : ℤ → (E ≃L[ℝ] E) := fun _ ↦ A₀
  let P : ℕ → (E →L[ℝ] E) := fun _ ↦ ContinuousLinearMap.id ℝ E
  have hcoc : ∀ (m : ℤ) (k : ℕ) (v : E), cocycleFwd A m k v = (1 / 2 : ℝ) ^ k • v :=
    fun m k ↦ by
      induction k with
      | zero => intro v; simp
      | succ k ih =>
        intro v; rw [cocycleFwd_succ, ih]; change (1 / 2 : ℝ) • ((1 / 2 : ℝ) ^ k • v) = _
        rw [smul_smul, pow_succ']
  have hP_fwd : ∀ (m k : ℕ) (v : E), ‖cocycleFwd A m k (P m v)‖ ≤ 1 * (1 / 2 : ℝ) ^ k * ‖v‖ := by
    intro m k v
    simp only [P, ContinuousLinearMap.id_apply, hcoc, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k), one_mul]
    exact le_rfl
  have hP_bwd : ∀ (m k : ℕ) (v : E),
      ‖(cocycleFwd A m k).symm (v - P (m + k) v)‖ ≤ 1 * (1 / 2 : ℝ) ^ k * ‖v‖ := by
    intro m k v
    simp only [P, ContinuousLinearMap.id_apply, sub_self, map_zero, norm_zero]
    positivity
  have hQ_fwd : ∀ (p k : ℕ) (v : E),
      ‖cocycleFwd A (-(p + k : ℕ) : ℤ) k (P (p + k) v)‖ ≤ 1 * (1 / 2 : ℝ) ^ k * ‖v‖ := by
    intro p k v
    simp only [P, ContinuousLinearMap.id_apply, hcoc, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k), one_mul]
    exact le_rfl
  have hQ_bwd : ∀ (p k : ℕ) (v : E),
      ‖(cocycleFwd A (-(p + k : ℕ) : ℤ) k).symm (v - P p v)‖ ≤ 1 * (1 / 2 : ℝ) ^ k * ‖v‖ := by
    intro p k v
    simp only [P, ContinuousLinearMap.id_apply, sub_self, map_zero, norm_zero]
    positivity
  obtain ⟨G, hG_norm, -, hG_eq⟩ := exists_weightedGreen (B := 1) (lam := 1 / 2) (μ := 3 / 4)
    le_rfl (by norm_num) (by norm_num) (by norm_num) A P P hP_fwd hP_bwd hQ_fwd hQ_bwd
    (by simp [P])
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let ζ₀ : ℤ →ᵇ E := BoundedContinuousFunction.const ℤ v₀
  have hζ₀_ne : ζ₀ ≠ 0 := fun h ↦ hv₀ (by simpa [ζ₀] using DFunLike.congr_fun h 0)
  have hGζ₀_ne : G ζ₀ ≠ 0 := fun h ↦ by
    have heq := hG_eq ζ₀ 0
    simp only [h, FunLike.coe_zero, Pi.zero_apply, smul_zero, map_zero,
      sub_zero, Int.natAbs_zero, pow_zero, one_smul, ζ₀, BoundedContinuousFunction.const_apply]
      at heq
    exact hv₀ heq.symm
  refine ⟨3 / 4, A, G, by norm_num, by norm_num, fun ζ ↦ ?_, hG_eq, ζ₀, hζ₀_ne, hGζ₀_ne⟩
  calc ‖G ζ‖ ≤ 1 * (4 * 1 / (1 - 1 / 2) + 1 / (1 - 1 / 2 / (3 / 4)) + 1 / (1 - 1 / 2)) * ‖ζ‖ :=
        hG_norm ζ
    _ = 13 * ‖ζ‖ := by norm_num

/-- Negative sharpness witness: for the non-hyperbolic identity cocycle
`A _ = ContinuousLinearEquiv.refl ℝ E`, any weight `μ ∈ (0, 1]`, and any nonzero vector `v₀ : E`,
there is no bounded sequence `ξ : ℤ →ᵇ E` solving the weighted difference equation for the constant
sequence `fun _ ↦ v₀` (in particular, `I - A` has no bounded right-inverse on `ℤ →ᵇ ℝ` at
constant `1`). -/
theorem not_exists_bounded_weighted_rightInv_refl {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {v₀ : E} (hv₀ : v₀ ≠ 0) :
    ¬ ∃ ξ : ℤ →ᵇ E, ∀ n : ℤ,
      μ ^ n.natAbs • ξ n -
        (ContinuousLinearEquiv.refl ℝ E) (μ ^ (n - 1).natAbs • ξ (n - 1)) =
        μ ^ n.natAbs • v₀ := by
  rintro ⟨ξ, hξ⟩
  let y : ℤ → E := fun n ↦ μ ^ n.natAbs • ξ n
  have hy : ∀ n : ℤ, y n - y (n - 1) = μ ^ n.natAbs • v₀ := fun n ↦ by
    simpa [y] using hξ n
  rcases hμ1.lt_or_eq with hlt | rfl
  · have hpos : ∀ N : ℕ, y N - y 0 = (∑ k ∈ Finset.range N, μ ^ (k + 1)) • v₀ := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        have hstep := hy ((N + 1 : ℕ) : ℤ)
        rw [show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by omega, Int.natAbs_natCast,
          Nat.cast_add, Nat.cast_one] at hstep
        calc y (N + 1) - y 0 = (y (N + 1) - y N) + (y N - y 0) := by abel
          _ = μ ^ (N + 1) • v₀ + (∑ k ∈ Finset.range N, μ ^ (k + 1)) • v₀ := by rw [hstep, ih]
          _ = (∑ k ∈ Finset.range (N + 1), μ ^ (k + 1)) • v₀ := by
              rw [Finset.sum_range_succ, add_comm, add_smul]
    have hneg : ∀ N : ℕ, y 0 - y (-(N : ℤ)) = (∑ k ∈ Finset.range N, μ ^ k) • v₀ := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        have hstep := hy (-(N : ℤ))
        rw [show (-(N : ℤ)) - 1 = -((N + 1 : ℕ) : ℤ) by omega, Int.natAbs_neg,
          Int.natAbs_natCast] at hstep
        calc y 0 - y (-((N + 1 : ℕ) : ℤ)) =
              (y 0 - y (-(N : ℤ))) + (y (-(N : ℤ)) - y (-((N + 1 : ℕ) : ℤ))) := by abel
          _ = (∑ k ∈ Finset.range N, μ ^ k) • v₀ + μ ^ N • v₀ := by rw [ih, hstep]
          _ = (∑ k ∈ Finset.range (N + 1), μ ^ k) • v₀ := by
              rw [Finset.sum_range_succ, add_smul]
    have htend_y : Tendsto (fun N : ℕ ↦ y N) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ ?_)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0.le hlt).mul_const ‖ξ‖)
      rw [show y (N : ℤ) = μ ^ N • ξ N by simp [y], norm_smul, Real.norm_eq_abs,
        abs_of_pos (pow_pos hμ0 _)]
      exact mul_le_mul_of_nonneg_left (ξ.norm_coe_le_norm _) (pow_nonneg hμ0.le _)
    have htend_yneg : Tendsto (fun N : ℕ ↦ y (-(N : ℤ))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ ?_)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0.le hlt).mul_const ‖ξ‖)
      rw [show y (-(N : ℤ)) = μ ^ N • ξ (-(N : ℤ)) by simp [y], norm_smul, Real.norm_eq_abs,
        abs_of_pos (pow_pos hμ0 _)]
      exact mul_le_mul_of_nonneg_left (ξ.norm_coe_le_norm _) (pow_nonneg hμ0.le _)
    have hgeom := (hasSum_geometric_of_lt_one hμ0.le hlt).tendsto_sum_nat
    have hlim1 : -y 0 = (μ * (1 - μ)⁻¹) • v₀ := tendsto_nhds_unique
      (by simpa [hpos] using htend_y.sub_const (y 0))
      (by simpa [Finset.mul_sum, pow_succ'] using (hgeom.const_mul μ).smul_const v₀)
    have hlim2 : y 0 = (1 - μ)⁻¹ • v₀ := tendsto_nhds_unique
      (by simpa [hneg] using (tendsto_const_nhds (x := y 0)).sub htend_yneg)
      (hgeom.smul_const v₀)
    have hsum : ((1 - μ)⁻¹ + μ * (1 - μ)⁻¹) • v₀ = 0 := by
      rw [add_smul, ← hlim2, ← hlim1, add_neg_cancel]
    have hc : (1 - μ)⁻¹ + μ * (1 - μ)⁻¹ ≠ 0 := by
      have : 0 < 1 - μ := sub_pos.mpr hlt
      positivity
    exact hv₀ ((smul_eq_zero.mp hsum).resolve_left hc)
  · have hpos : ∀ N : ℕ, ξ N - ξ 0 = (N : ℝ) • v₀ := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        have hstep := hy ((N + 1 : ℕ) : ℤ)
        simp only [y, one_pow, one_smul] at hstep
        rw [show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by omega, Nat.cast_add, Nat.cast_one] at hstep
        calc ξ (N + 1) - ξ 0 = (ξ (N + 1) - ξ N) + (ξ N - ξ 0) := by abel
          _ = v₀ + (N : ℝ) • v₀ := by rw [hstep, ih]
          _ = ((N + 1 : ℕ) : ℝ) • v₀ := by push_cast; rw [add_smul, one_smul]; abel
    have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖ξ‖ / ‖v₀‖)
    have h1 : (N : ℝ) * ‖v₀‖ ≤ 2 * ‖ξ‖ := by
      calc (N : ℝ) * ‖v₀‖ = ‖(N : ℝ) • v₀‖ := by
            rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
        _ = ‖ξ N - ξ 0‖ := congrArg norm (hpos N).symm
        _ ≤ ‖ξ N‖ + ‖ξ 0‖ := norm_sub_le _ _
        _ ≤ ‖ξ‖ + ‖ξ‖ := add_le_add (ξ.norm_coe_le_norm _) (ξ.norm_coe_le_norm _)
        _ = 2 * ‖ξ‖ := by ring
    exact (div_lt_iff₀ hv_pos).mp hN |>.not_ge h1

end Witnesses

end Dynamics
