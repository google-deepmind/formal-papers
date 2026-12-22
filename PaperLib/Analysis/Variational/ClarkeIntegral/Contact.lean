/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.ClarkeIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Linear Chain Rule, Split Contact Integrands, and Regularity under Relaxed Monotonicity

Clarke calculus for linear compositions, orthogonal normal/tangential decompositions of boundary
contact integrands, and exact Clarke directional-derivative formulas under relaxed monotonicity
(Migórski–Ochal–Sofonea Corollary 4.15; Migórski–Zeng Lemma 14):

1. **Linear chain rule and normal/tangential contact integrand decomposition**:
   - Chain-rule upper bound `clarkeDirDeriv (f ∘ L) v w ≤ clarkeDirDeriv f (L v) (L w)` and
     subgradient norm transfer under a continuous linear map `L : E →L[ℝ] F`.
   - Orthogonal normal/tangential splitting `normalComp` and `tangentialComp` with respect to a
     unit vector `ν`, Pythagoras identity, and inheritance of measurability, local Lipschitzness,
     linear subgradient growth, relaxed monotonicity, and perturbation bounds for split contact
     integrands `j x v = j_ν x (normalComp (ν x) v) + j_τ x (tangentialComp (ν x) v)`.
2. **Clarke regularity and exact integral directional derivatives under relaxed monotonicity**:
   - Pointwise Clarke regularity `tendsto_diffQuot_clarkeDirDeriv_of_relaxedMonotone`: if
     `f : E → ℝ` is locally Lipschitz on `Set.univ` and relaxed monotone, then its right-hand
     directional difference quotient `(f (v + t • w) - f v) / t` converges as `t → 0⁺` to
     `clarkeDirDeriv f v w`.
   - Exact additive split formula `clarkeDirDeriv_splitContactIntegrand_eq_of_relaxedMonotone` for
     relaxed-monotone normal/tangential contact superpotentials.
   - Exact `L²` integral directional-derivative formula
     `clarkeDirDeriv_integralFunctional_eq_of_relaxedMonotone`: under a.e. relaxed monotonicity,
     `clarkeDirDeriv (integralFunctional μ j) u v = ∫ x, clarkeDirDeriv (j x) (u x) (v x) ∂μ`.
3. **Non-vacuity and sharpness witnesses**:
   - Nonsmooth `|·|` integral functional on `Icc (0 : ℝ) 1` and nonconvex relaxed-monotone
     quadratic integrand `r ↦ -(1 / 2) * r ^ 2` with constant `α_j = 1`.

## Main declarations

* `TauCeti.locallyLipschitzOn_comp_continuousLinearMap`,
  `TauCeti.clarkeDirDeriv_comp_continuousLinearMap_le`,
  `TauCeti.norm_le_of_mem_clarkeSubdiff_comp_continuousLinearMap`.
* `TauCeti.normalComp`, `TauCeti.tangentialComp`, `TauCeti.normalCompCLM`,
  `TauCeti.tangentialCompCLM`, `TauCeti.sq_normalComp_add_sq_norm_tangentialComp`,
  `TauCeti.abs_normalComp_le`, `TauCeti.norm_tangentialComp_le`,
  `TauCeti.aestronglyMeasurable_splitContactIntegrand`,
  `TauCeti.locallyLipschitzOn_splitContactIntegrand`,
  `TauCeti.norm_le_of_mem_clarkeSubdiff_splitContactIntegrand`,
  `TauCeti.relaxedMonotone_splitContactIntegrand`,
  `TauCeti.norm_sub_le_of_mem_clarkeSubdiff_splitContactIntegrand`.
* `TauCeti.tendsto_diffQuot_clarkeDirDeriv_of_relaxedMonotone`,
  `TauCeti.clarkeDirDeriv_splitContactIntegrand_eq_of_relaxedMonotone`,
  `TauCeti.clarkeDirDeriv_integralFunctional_eq_of_relaxedMonotone`.
* `TauCeti.locallyLipschitzOn_integralFunctional_abs_Icc`,
  `TauCeti.clarkeDirDeriv_integralFunctional_abs_Icc_le`,
  `TauCeti.norm_le_of_mem_clarkeSubdiff_integralFunctional_abs_Icc`,
  `TauCeti.relaxedMonotone_clarkeSubdiff_integralFunctional_neg_half_sq`.

## References

* Yun-hua Weng, Tao Chen, Nan-jing Huang, Donal O'Regan, *A new class of fractional impulsive
  differential hemivariational inequalities with an application*, arXiv:2011.07789 (2020)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Chain rule for compositions with continuous linear maps -/

section ChainRule

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
variable [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local Lipschitzness of `f ∘ L` when `f : F → ℝ` is locally Lipschitz on `Set.univ` and
`L : E →L[ℝ] F` is a continuous linear map. -/
theorem locallyLipschitzOn_comp_continuousLinearMap {f : F → ℝ}
    (hf : LocallyLipschitzOn Set.univ f) (L : E →L[ℝ] F) :
    LocallyLipschitzOn Set.univ (f ∘ L) := by
  intro v _
  obtain ⟨K, U, hU, hlip⟩ := hf (mem_univ (L v))
  rw [nhdsWithin_univ] at hU
  refine ⟨K * ‖L‖₊, L ⁻¹' U,
    nhdsWithin_univ v ▸ L.continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  have h1 := hlip.dist_le_mul (L a) ha (L b) hb
  have h2 : dist (L a) (L b) ≤ ‖L‖ * dist a b := by
    rw [dist_eq_norm, dist_eq_norm, ← L.map_sub]
    exact L.le_opNorm (a - b)
  calc dist (f (L a)) (f (L b)) ≤ (K : ℝ) * dist (L a) (L b) := h1
    _ ≤ (K : ℝ) * (‖L‖ * dist a b) := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
    _ = ((K * ‖L‖₊ : ℝ≥0) : ℝ) * dist a b := by push_cast; ring

/-- **Linear chain-rule upper bound**: for `f : F → ℝ` locally Lipschitz on `Set.univ` and
`L : E →L[ℝ] F`, `clarkeDirDeriv (f ∘ L) v w ≤ clarkeDirDeriv f (L v) (L w)`. -/
theorem clarkeDirDeriv_comp_continuousLinearMap_le {f : F → ℝ}
    (hf : LocallyLipschitzOn Set.univ f) (L : E →L[ℝ] F) (v w : E) :
    clarkeDirDeriv (f ∘ L) v w ≤ clarkeDirDeriv f (L v) (L w) := by
  have hcomp_loc := locallyLipschitzOn_comp_continuousLinearMap hf L
  have htend : Tendsto (fun p : E × ℝ ↦ (L p.1, p.2))
      (𝓝 v ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (L v) ×ˢ 𝓝[>] (0 : ℝ)) :=
    (L.continuous.tendsto v).prodMap tendsto_id
  have hfun : (fun p : E × ℝ ↦ ((f ∘ L) (p.1 + p.2 • w) - (f ∘ L) p.1) / p.2) =
      (fun q : F × ℝ ↦ (f (q.1 + q.2 • L w) - f q.1) / q.2) ∘
        (fun p : E × ℝ ↦ (L p.1, p.2)) := by
    ext p; simp [Function.comp_apply, L.map_add, L.map_smul]
  have hcob := isCoboundedUnder_le_clarkeDirDeriv isOpen_univ hcomp_loc (mem_univ v) w
  rw [hfun] at hcob
  rw [clarkeDirDeriv_def, hfun, clarkeDirDeriv_def]
  exact Filter.limsup_le_limsup_of_le htend hcob
    (isBoundedUnder_le_clarkeDirDeriv isOpen_univ hf (mem_univ (L v)) (L w))

/-- Subgradient norm bound under composition with a continuous linear map `L : E →L[ℝ] F`:
if every `η ∈ clarkeSubdiff f (L v)` satisfies `‖η‖ ≤ c * (1 + ‖L v‖)` with `0 ≤ c`, then every
`ζ ∈ clarkeSubdiff (f ∘ L) v` satisfies `‖ζ‖ ≤ c * ‖L‖ * (1 + ‖L‖ * ‖v‖)`. -/
theorem norm_le_of_mem_clarkeSubdiff_comp_continuousLinearMap {f : F → ℝ} {c : ℝ}
    (hf : LocallyLipschitzOn Set.univ f) (hc : 0 ≤ c) (L : E →L[ℝ] F) {v : E}
    (hgrowth : ∀ η ∈ clarkeSubdiff f (L v), ‖η‖ ≤ c * (1 + ‖L v‖))
    {ζ : E →L[ℝ] ℝ} (hζ : ζ ∈ clarkeSubdiff (f ∘ L) v) :
    ‖ζ‖ ≤ c * ‖L‖ * (1 + ‖L‖ * ‖v‖) := by
  have hdir : ∀ w : E, ζ w ≤ c * ‖L‖ * (1 + ‖L‖ * ‖v‖) * ‖w‖ := fun w ↦ by
    have h1 : ζ w ≤ clarkeDirDeriv f (L v) (L w) :=
      (hζ w).trans (clarkeDirDeriv_comp_continuousLinearMap_le hf L v w)
    obtain ⟨η, hη, heq⟩ :=
      exists_mem_clarkeSubdiff_apply_eq isOpen_univ hf (mem_univ (L v)) (L w)
    rw [← heq] at h1
    calc ζ w ≤ η (L w) := h1
      _ ≤ |η (L w)| := le_abs_self _
      _ = ‖η (L w)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖η‖ * ‖L w‖ := η.le_opNorm (L w)
      _ ≤ (c * (1 + ‖L v‖)) * (‖L‖ * ‖w‖) :=
          mul_le_mul (hgrowth η hη) (L.le_opNorm w) (norm_nonneg _) (by positivity)
      _ ≤ (c * (1 + ‖L‖ * ‖v‖)) * (‖L‖ * ‖w‖) := by
          gcongr; exact L.le_opNorm v
      _ = c * ‖L‖ * (1 + ‖L‖ * ‖v‖) * ‖w‖ := by ring
  refine ζ.opNorm_le_bound (by positivity) fun w ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  have hneg := hdir (-w)
  rw [ζ.map_neg, norm_neg] at hneg
  exact ⟨by linarith, hdir w⟩

end ChainRule

/-! ### Pointwise Clarke regularity under relaxed monotonicity -/

section PointwiseRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Pointwise Clarke regularity under relaxed monotonicity**: if `f : E → ℝ` is locally
Lipschitz on `Set.univ` and satisfies the relaxed monotonicity bound
`clarkeDirDeriv f s₁ (s₂ - s₁) + clarkeDirDeriv f s₂ (s₁ - s₂) ≤ α * ‖s₁ - s₂‖ ^ 2` for all
`s₁, s₂ : E`, then `f` is Clarke regular everywhere: for all `v, w : E`, the right-hand
directional difference quotient `(f (v + t • w) - f v) / t` converges to `clarkeDirDeriv f v w`
as `t → 0⁺`. -/
theorem tendsto_diffQuot_clarkeDirDeriv_of_relaxedMonotone {f : E → ℝ} {α : ℝ}
    (hf : LocallyLipschitzOn Set.univ f)
    (hrm : ∀ s₁ s₂ : E,
      clarkeDirDeriv f s₁ (s₂ - s₁) + clarkeDirDeriv f s₂ (s₁ - s₂) ≤ α * ‖s₁ - s₂‖ ^ 2)
    (v w : E) :
    Tendsto (fun t : ℝ ↦ (f (v + t • w) - f v) / t)
      (𝓝[>] 0) (𝓝 (clarkeDirDeriv f v w)) := by
  have hlower_pt : ∀ t : ℝ, 0 < t →
      clarkeDirDeriv f v w - |α| * t * ‖w‖ ^ 2 ≤ (f (v + t • w) - f v) / t := by
    intro t ht
    by_cases hw : w = 0
    · subst hw; simp
    · obtain ⟨ζ, hζ, hζw⟩ := exists_mem_clarkeSubdiff_apply_eq isOpen_univ hf (mem_univ v) w
      have hne : v ≠ v + t • w := fun heq ↦ by
        have htw : t • w = 0 := by
          have hsub : (v + t • w) - v = v - v := congrArg (· - v) heq.symm
          simpa using hsub
        exact hw ((smul_eq_zero.1 htw).resolve_left ht.ne')
      obtain ⟨τ, hτ, θ, hθ, heq⟩ := lebourg_mvt isOpen_univ hf (subset_univ _) hne
      have hdiff : v + t • w - v = t • w := add_sub_cancel_left v (t • w)
      rw [hdiff] at hθ heq
      set s : ℝ := τ * t
      have hs_pos : 0 < s := mul_pos hτ.1 ht
      have hs_le : s ≤ t := mul_le_of_le_one_left ht.le hτ.2.le
      have hz_eq : v + τ • (t • w) = v + s • w := by rw [smul_smul]
      rw [hz_eq] at hθ
      have hquot : (f (v + t • w) - f v) / t = θ w := by
        rw [heq, θ.map_smul, smul_eq_mul, mul_div_cancel_left₀ _ ht.ne']
      have h1 : s * clarkeDirDeriv f v w ≤ clarkeDirDeriv f v ((v + s • w) - v) := by
        rw [add_sub_cancel_left, ← hζw]
        simpa [smul_eq_mul] using hζ (s • w)
      have h2 : -(s * θ w) ≤ clarkeDirDeriv f (v + s • w) (v - (v + s • w)) := by
        have hsub : v - (v + s • w) = -(s • w) := by abel
        rw [hsub]
        simpa [θ.map_neg, θ.map_smul, smul_eq_mul] using hθ (-(s • w))
      have hrm_app := hrm v (v + s • w)
      have hnorm_sq : ‖v - (v + s • w)‖ ^ 2 = s ^ 2 * ‖w‖ ^ 2 := by
        have hsub : v - (v + s • w) = -(s • w) := by abel
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow]
      have hsum : s * (clarkeDirDeriv f v w - (f (v + t • w) - f v) / t) ≤
          s * (|α| * t * ‖w‖ ^ 2) := by
        rw [hquot]
        calc s * (clarkeDirDeriv f v w - θ w)
            = s * clarkeDirDeriv f v w + -(s * θ w) := by ring
          _ ≤ clarkeDirDeriv f v ((v + s • w) - v) +
                clarkeDirDeriv f (v + s • w) (v - (v + s • w)) := add_le_add h1 h2
          _ ≤ α * ‖v - (v + s • w)‖ ^ 2 := hrm_app
          _ = α * (s ^ 2 * ‖w‖ ^ 2) := by rw [hnorm_sq]
          _ ≤ |α| * (s ^ 2 * ‖w‖ ^ 2) :=
                mul_le_mul_of_nonneg_right (le_abs_self α) (by positivity)
          _ = s * (|α| * s * ‖w‖ ^ 2) := by ring
          _ ≤ s * (|α| * t * ‖w‖ ^ 2) := by
                refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hs_le (abs_nonneg α)) (sq_nonneg ‖w‖)
      have hdiv := le_of_mul_le_mul_left hsum hs_pos
      linarith
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hcont : ContinuousAt (fun t : ℝ ↦ clarkeDirDeriv f v w - |α| * t * ‖w‖ ^ 2) 0 := by
      fun_prop
    have ht0 : Tendsto (fun t : ℝ ↦ clarkeDirDeriv f v w - |α| * t * ‖w‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (clarkeDirDeriv f v w)) := by
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h
    filter_upwards [ht0.eventually (lt_mem_nhds ha),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hlt ht_pos
    exact hlt.trans_le (hlower_pt t ht_pos)
  · have hev := Filter.eventually_lt_of_limsup_lt hb
      (isBoundedUnder_le_clarkeDirDeriv isOpen_univ hf (mem_univ v) w)
    have hpair : Tendsto (fun t : ℝ ↦ (v, t)) (𝓝[>] (0 : ℝ)) (𝓝 v ×ˢ 𝓝[>] (0 : ℝ)) :=
      (tendsto_const_nhds (x := v)).prodMk tendsto_id
    exact hpair.eventually hev

end PointwiseRegularity

/-! ### Normal/tangential contact integrand decomposition -/

section ContactDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normal component `v_ν = ⟪v, ν⟫` of `v : E` along a vector `ν : E`. -/
def normalComp (ν v : E) : ℝ := ⟪v, ν⟫

/-- Tangential component `v_τ = v - ⟪v, ν⟫ • ν` of `v : E` orthogonal to `ν : E`. -/
def tangentialComp (ν v : E) : E := v - ⟪v, ν⟫ • ν

/-- Definitional formula for `TauCeti.normalComp`. -/
theorem normalComp_def (ν v : E) : normalComp ν v = ⟪v, ν⟫ := rfl

/-- Definitional formula for `TauCeti.tangentialComp`. -/
theorem tangentialComp_def (ν v : E) : tangentialComp ν v = v - ⟪v, ν⟫ • ν := rfl

@[simp, grind =]
theorem normalComp_zero_right (ν : E) : normalComp ν 0 = 0 := by
  simp [normalComp_def]

@[simp, grind =]
theorem tangentialComp_zero_right (ν : E) : tangentialComp ν 0 = 0 := by
  simp [tangentialComp_def]

/-- Continuous linear map packaging `v ↦ normalComp ν v`. -/
def normalCompCLM (ν : E) : E →L[ℝ] ℝ := (innerSL ℝ ν).comp (ContinuousLinearMap.id ℝ E)

/-- Continuous linear map packaging `v ↦ tangentialComp ν v`. -/
def tangentialCompCLM (ν : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (normalCompCLM ν).smulRight ν

@[simp, grind =]
theorem normalCompCLM_apply (ν v : E) : normalCompCLM ν v = normalComp ν v := by
  simp [normalCompCLM, normalComp, real_inner_comm]

@[simp, grind =]
theorem tangentialCompCLM_apply (ν v : E) : tangentialCompCLM ν v = tangentialComp ν v := by
  simp [tangentialCompCLM, tangentialComp, normalCompCLM_apply, normalComp]

/-- Pythagoras identity for the normal/tangential decomposition along a unit vector `ν`:
`|normalComp ν v| ^ 2 + ‖tangentialComp ν v‖ ^ 2 = ‖v‖ ^ 2`. -/
theorem sq_normalComp_add_sq_norm_tangentialComp {ν : E} (hν : ‖ν‖ = 1) (v : E) :
    |normalComp ν v| ^ 2 + ‖tangentialComp ν v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [sq_abs, normalComp_def, tangentialComp_def]
  have hν_inner : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hsq : ‖v - ⟪v, ν⟫ • ν‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, ν⟫ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm ν v, hν_inner]
    ring
  linarith

/-- Normal component bound `|normalComp ν v| ≤ ‖v‖` for a unit vector `ν`. -/
theorem abs_normalComp_le {ν : E} (hν : ‖ν‖ = 1) (v : E) : |normalComp ν v| ≤ ‖v‖ := by
  rw [normalComp_def]
  calc |⟪v, ν⟫| = ‖⟪v, ν⟫‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖v‖ * ‖ν‖ := abs_real_inner_le_norm v ν
    _ = ‖v‖ := by rw [hν, mul_one]

/-- Tangential component bound `‖tangentialComp ν v‖ ≤ ‖v‖` for a unit vector `ν`. -/
theorem norm_tangentialComp_le {ν : E} (hν : ‖ν‖ = 1) (v : E) :
    ‖tangentialComp ν v‖ ≤ ‖v‖ := by
  have hpyth := sq_normalComp_add_sq_norm_tangentialComp hν v
  have hsq : ‖tangentialComp ν v‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith [sq_nonneg |normalComp ν v|]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg v)).2

/-- Operator norm bound `‖normalCompCLM ν‖ ≤ 1` for a unit vector `ν`. -/
theorem opNorm_normalCompCLM_le {ν : E} (hν : ‖ν‖ = 1) : ‖normalCompCLM ν‖ ≤ 1 :=
  (normalCompCLM ν).opNorm_le_bound zero_le_one fun v ↦ by
    rw [normalCompCLM_apply, Real.norm_eq_abs, one_mul]
    exact abs_normalComp_le hν v

/-- Operator norm bound `‖tangentialCompCLM ν‖ ≤ 1` for a unit vector `ν`. -/
theorem opNorm_tangentialCompCLM_le {ν : E} (hν : ‖ν‖ = 1) : ‖tangentialCompCLM ν‖ ≤ 1 :=
  (tangentialCompCLM ν).opNorm_le_bound zero_le_one fun v ↦ by
    rw [tangentialCompCLM_apply, one_mul]
    exact norm_tangentialComp_le hν v

/-- Carathéodory measurability of the split contact integrand
`j x v = j_ν x (normalComp (ν x) v) + j_τ x (tangentialComp (ν x) v)`. -/
theorem aestronglyMeasurable_splitContactIntegrand {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ν : α → E} {j_ν : α → ℝ → ℝ} {j_τ : α → E → ℝ}
    (hν_meas : AEStronglyMeasurable ν μ)
    (hjν_meas : ∀ r : ℝ, AEStronglyMeasurable (fun x ↦ j_ν x r) μ)
    (hjν_cont : ∀ᵐ x ∂μ, Continuous (j_ν x))
    (hjτ_meas : ∀ z : E, AEStronglyMeasurable (fun x ↦ j_τ x z) μ)
    (hjτ_cont : ∀ᵐ x ∂μ, Continuous (j_τ x)) (v : E) :
    AEStronglyMeasurable
      (fun x ↦ j_ν x (normalComp (ν x) v) + j_τ x (tangentialComp (ν x) v)) μ := by
  have hnorm_meas : AEStronglyMeasurable (fun x ↦ normalComp (ν x) v) μ :=
    (aestronglyMeasurable_const (b := v)).inner hν_meas
  have htang_meas : AEStronglyMeasurable (fun x ↦ tangentialComp (ν x) v) μ :=
    (aestronglyMeasurable_const (b := v)).sub (hnorm_meas.smul hν_meas)
  exact (aestronglyMeasurable_comp_of_caratheodory hjν_meas hjν_cont hnorm_meas).add
    (aestronglyMeasurable_comp_of_caratheodory hjτ_meas hjτ_cont htang_meas)

/-- Local Lipschitzness of the split contact integrand
`v ↦ j_ν (normalComp ν v) + j_τ (tangentialComp ν v)`. -/
theorem locallyLipschitzOn_splitContactIntegrand {ν : E} {j_ν : ℝ → ℝ} {j_τ : E → ℝ}
    (hjν_loc : LocallyLipschitzOn Set.univ j_ν) (hjτ_loc : LocallyLipschitzOn Set.univ j_τ) :
    LocallyLipschitzOn Set.univ (fun v ↦ j_ν (normalComp ν v) + j_τ (tangentialComp ν v)) := by
  have h1 : LocallyLipschitzOn Set.univ (j_ν ∘ normalCompCLM ν) :=
    locallyLipschitzOn_comp_continuousLinearMap hjν_loc (normalCompCLM ν)
  have h2 : LocallyLipschitzOn Set.univ (j_τ ∘ tangentialCompCLM ν) :=
    locallyLipschitzOn_comp_continuousLinearMap hjτ_loc (tangentialCompCLM ν)
  have heq : (fun v ↦ j_ν (normalComp ν v) + j_τ (tangentialComp ν v)) =
      (j_ν ∘ normalCompCLM ν) + (j_τ ∘ tangentialCompCLM ν) := by
    ext v; simp [Function.comp_apply]
  rw [heq]
  intro v hv
  obtain ⟨K₁, U₁, hU₁, hlip₁⟩ := h1 hv
  obtain ⟨K₂, U₂, hU₂, hlip₂⟩ := h2 hv
  refine ⟨K₁ + K₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  have hd1 := hlip₁.dist_le_mul a ha.1 b hb.1
  have hd2 := hlip₂.dist_le_mul a ha.2 b hb.2
  rw [Real.dist_eq, Pi.add_apply, Pi.add_apply]
  dsimp only [Function.comp_apply] at hd1 hd2 ⊢
  rw [Real.dist_eq] at hd1 hd2
  have htri : |(j_ν (normalCompCLM ν a) + j_τ (tangentialCompCLM ν a)) -
      (j_ν (normalCompCLM ν b) + j_τ (tangentialCompCLM ν b))| ≤
      |j_ν (normalCompCLM ν a) - j_ν (normalCompCLM ν b)| +
      |j_τ (tangentialCompCLM ν a) - j_τ (tangentialCompCLM ν b)| := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      abs_add_le (j_ν (normalCompCLM ν a) - j_ν (normalCompCLM ν b))
        (j_τ (tangentialCompCLM ν a) - j_τ (tangentialCompCLM ν b))
  push_cast
  linarith

/-- Linear Clarke subgradient growth of the split contact integrand
`v ↦ j_ν (normalComp ν v) + j_τ (tangentialComp ν v)` along a unit vector `ν` with constant
`c_ν + c_τ`. -/
theorem norm_le_of_mem_clarkeSubdiff_splitContactIntegrand {ν : E} (hν : ‖ν‖ = 1)
    {j_ν : ℝ → ℝ} {j_τ : E → ℝ} {c_ν c_τ : ℝ}
    (hjν_loc : LocallyLipschitzOn Set.univ j_ν) (hcν : 0 ≤ c_ν)
    (hjν_growth : ∀ r : ℝ, ∀ ξ ∈ clarkeSubdiff j_ν r, ‖ξ‖ ≤ c_ν * (1 + |r|))
    (hjτ_loc : LocallyLipschitzOn Set.univ j_τ) (hcτ : 0 ≤ c_τ)
    (hjτ_growth : ∀ z : E, ∀ ξ ∈ clarkeSubdiff j_τ z, ‖ξ‖ ≤ c_τ * (1 + ‖z‖))
    {v : E} {ζ : E →L[ℝ] ℝ}
    (hζ : ζ ∈ clarkeSubdiff (fun z ↦ j_ν (normalComp ν z) + j_τ (tangentialComp ν z)) v) :
    ‖ζ‖ ≤ (c_ν + c_τ) * (1 + ‖v‖) := by
  have hf1 : LocallyLipschitzOn Set.univ (j_ν ∘ normalCompCLM ν) :=
    locallyLipschitzOn_comp_continuousLinearMap hjν_loc (normalCompCLM ν)
  have hf2 : LocallyLipschitzOn Set.univ (j_τ ∘ tangentialCompCLM ν) :=
    locallyLipschitzOn_comp_continuousLinearMap hjτ_loc (tangentialCompCLM ν)
  have hfun : (fun z ↦ j_ν (normalComp ν z) + j_τ (tangentialComp ν z)) =
      (j_ν ∘ normalCompCLM ν) + (j_τ ∘ tangentialCompCLM ν) := by
    ext z; simp [Function.comp_apply]
  have hdir : ∀ w : E, ζ w ≤ (c_ν + c_τ) * (1 + ‖v‖) * ‖w‖ := fun w ↦ by
    have h1 : ζ w ≤ clarkeDirDeriv (j_ν ∘ normalCompCLM ν) v w +
        clarkeDirDeriv (j_τ ∘ tangentialCompCLM ν) v w := by
      have hz := hζ w
      rw [hfun] at hz
      exact hz.trans (clarkeDirDeriv_add_fun_le isOpen_univ hf1 hf2 (mem_univ v) w)
    have h2 : clarkeDirDeriv (j_ν ∘ normalCompCLM ν) v w ≤ c_ν * (1 + ‖v‖) * ‖w‖ := by
      have hc1 := clarkeDirDeriv_comp_continuousLinearMap_le hjν_loc (normalCompCLM ν) v w
      rw [normalCompCLM_apply, normalCompCLM_apply] at hc1
      have hc2 := (le_abs_self _).trans
        (abs_clarkeDirDeriv_le_of_clarkeSubdiff_growth hjν_loc
          (by simpa [Real.norm_eq_abs] using hjν_growth) (normalComp ν v) (normalComp ν w))
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hc2
      calc clarkeDirDeriv (j_ν ∘ normalCompCLM ν) v w
          ≤ c_ν * (1 + |normalComp ν v|) * |normalComp ν w| := hc1.trans hc2
        _ ≤ c_ν * (1 + ‖v‖) * ‖w‖ := by
            gcongr
            · exact abs_normalComp_le hν v
            · exact abs_normalComp_le hν w
    have h3 : clarkeDirDeriv (j_τ ∘ tangentialCompCLM ν) v w ≤ c_τ * (1 + ‖v‖) * ‖w‖ := by
      have hc1 := clarkeDirDeriv_comp_continuousLinearMap_le hjτ_loc (tangentialCompCLM ν) v w
      rw [tangentialCompCLM_apply, tangentialCompCLM_apply] at hc1
      have hc2 := (le_abs_self _).trans
        (abs_clarkeDirDeriv_le_of_clarkeSubdiff_growth hjτ_loc hjτ_growth
          (tangentialComp ν v) (tangentialComp ν w))
      calc clarkeDirDeriv (j_τ ∘ tangentialCompCLM ν) v w
          ≤ c_τ * (1 + ‖tangentialComp ν v‖) * ‖tangentialComp ν w‖ := hc1.trans hc2
        _ ≤ c_τ * (1 + ‖v‖) * ‖w‖ := by
            gcongr
            · exact norm_tangentialComp_le hν v
            · exact norm_tangentialComp_le hν w
    linarith
  refine ζ.opNorm_le_bound (by positivity) fun w ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  have hneg := hdir (-w)
  rw [ζ.map_neg, norm_neg] at hneg
  exact ⟨by linarith, hdir w⟩

/-- Relaxed monotonicity inheritance for the split contact integrand
`v ↦ j_ν (normalComp ν v) + j_τ (tangentialComp ν v)` along a unit vector `ν`, with constant
`max α_ν α_τ` via Pythagoras. -/
theorem relaxedMonotone_splitContactIntegrand {ν : E} (hν : ‖ν‖ = 1)
    {j_ν : ℝ → ℝ} {j_τ : E → ℝ} {α_ν α_τ : ℝ}
    (hjν_loc : LocallyLipschitzOn Set.univ j_ν) (hjτ_loc : LocallyLipschitzOn Set.univ j_τ)
    (hrm_ν : ∀ r₁ r₂ : ℝ,
      clarkeDirDeriv j_ν r₁ (r₂ - r₁) + clarkeDirDeriv j_ν r₂ (r₁ - r₂) ≤ α_ν * |r₁ - r₂| ^ 2)
    (hrm_τ : ∀ z₁ z₂ : E,
      clarkeDirDeriv j_τ z₁ (z₂ - z₁) + clarkeDirDeriv j_τ z₂ (z₁ - z₂) ≤ α_τ * ‖z₁ - z₂‖ ^ 2)
    (s₁ s₂ : E) :
    clarkeDirDeriv (fun z ↦ j_ν (normalComp ν z) + j_τ (tangentialComp ν z)) s₁ (s₂ - s₁) +
      clarkeDirDeriv (fun z ↦ j_ν (normalComp ν z) + j_τ (tangentialComp ν z)) s₂ (s₁ - s₂) ≤
        max α_ν α_τ * ‖s₁ - s₂‖ ^ 2 := by
  have hf1 : LocallyLipschitzOn Set.univ (j_ν ∘ normalCompCLM ν) :=
    locallyLipschitzOn_comp_continuousLinearMap hjν_loc (normalCompCLM ν)
  have hf2 : LocallyLipschitzOn Set.univ (j_τ ∘ tangentialCompCLM ν) :=
    locallyLipschitzOn_comp_continuousLinearMap hjτ_loc (tangentialCompCLM ν)
  have hfun : (fun z ↦ j_ν (normalComp ν z) + j_τ (tangentialComp ν z)) =
      (j_ν ∘ normalCompCLM ν) + (j_τ ∘ tangentialCompCLM ν) := by
    ext z; simp [Function.comp_apply]
  rw [hfun]
  have ha := clarkeDirDeriv_add_fun_le isOpen_univ hf1 hf2 (mem_univ s₁) (s₂ - s₁)
  have hb := clarkeDirDeriv_add_fun_le isOpen_univ hf1 hf2 (mem_univ s₂) (s₁ - s₂)
  have hc1 := clarkeDirDeriv_comp_continuousLinearMap_le hjν_loc (normalCompCLM ν) s₁ (s₂ - s₁)
  have hc2 := clarkeDirDeriv_comp_continuousLinearMap_le hjν_loc (normalCompCLM ν) s₂ (s₁ - s₂)
  have hd1 := clarkeDirDeriv_comp_continuousLinearMap_le hjτ_loc (tangentialCompCLM ν) s₁ (s₂ - s₁)
  have hd2 := clarkeDirDeriv_comp_continuousLinearMap_le hjτ_loc (tangentialCompCLM ν) s₂ (s₁ - s₂)
  simp only [map_sub, normalCompCLM_apply] at hc1 hc2
  simp only [map_sub, tangentialCompCLM_apply] at hd1 hd2
  have hν_bd := hrm_ν (normalComp ν s₁) (normalComp ν s₂)
  have hτ_bd := hrm_τ (tangentialComp ν s₁) (tangentialComp ν s₂)
  have hsub_ν : normalComp ν s₁ - normalComp ν s₂ = normalComp ν (s₁ - s₂) := by
    simp [normalComp_def, inner_sub_left]
  have hsub_τ : tangentialComp ν s₁ - tangentialComp ν s₂ = tangentialComp ν (s₁ - s₂) := by
    simp [tangentialComp_def, inner_sub_left, sub_smul]
    abel
  have hpyth := sq_normalComp_add_sq_norm_tangentialComp hν (s₁ - s₂)
  have hm1 : α_ν * |normalComp ν (s₁ - s₂)| ^ 2 ≤ max α_ν α_τ * |normalComp ν (s₁ - s₂)| ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hm2 : α_τ * ‖tangentialComp ν (s₁ - s₂)‖ ^ 2 ≤
      max α_ν α_τ * ‖tangentialComp ν (s₁ - s₂)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  rw [← hsub_ν] at hpyth hm1
  rw [← hsub_τ] at hpyth hm2
  have hpyth_mul :
      max α_ν α_τ * |normalComp ν s₁ - normalComp ν s₂| ^ 2 +
        max α_ν α_τ * ‖tangentialComp ν s₁ - tangentialComp ν s₂‖ ^ 2 =
      max α_ν α_τ * ‖s₁ - s₂‖ ^ 2 := by
    rw [← mul_add, hpyth]
  linarith

/-- **Exact Clarke directional derivative of a split contact integrand under relaxed
monotonicity**: along a unit vector `ν`, if `j_ν` and `j_τ` are locally Lipschitz on `Set.univ`
and relaxed monotone, then for all `v, w : E`,
`clarkeDirDeriv (fun z ↦ j_ν (normalComp ν z) + j_τ (tangentialComp ν z)) v w =
  clarkeDirDeriv j_ν (normalComp ν v) (normalComp ν w) +
    clarkeDirDeriv j_τ (tangentialComp ν v) (tangentialComp ν w)`. -/
theorem clarkeDirDeriv_splitContactIntegrand_eq_of_relaxedMonotone {ν : E} (hν : ‖ν‖ = 1)
    {j_ν : ℝ → ℝ} {j_τ : E → ℝ} {α_ν α_τ : ℝ}
    (hjν_loc : LocallyLipschitzOn Set.univ j_ν) (hjτ_loc : LocallyLipschitzOn Set.univ j_τ)
    (hrm_ν : ∀ r₁ r₂ : ℝ,
      clarkeDirDeriv j_ν r₁ (r₂ - r₁) + clarkeDirDeriv j_ν r₂ (r₁ - r₂) ≤ α_ν * |r₁ - r₂| ^ 2)
    (hrm_τ : ∀ z₁ z₂ : E,
      clarkeDirDeriv j_τ z₁ (z₂ - z₁) + clarkeDirDeriv j_τ z₂ (z₁ - z₂) ≤ α_τ * ‖z₁ - z₂‖ ^ 2)
    (v w : E) :
    clarkeDirDeriv (fun z ↦ j_ν (normalComp ν z) + j_τ (tangentialComp ν z)) v w =
      clarkeDirDeriv j_ν (normalComp ν v) (normalComp ν w) +
        clarkeDirDeriv j_τ (tangentialComp ν v) (tangentialComp ν w) := by
  let j : E → ℝ := fun z ↦ j_ν (normalComp ν z) + j_τ (tangentialComp ν z)
  have hj_loc : LocallyLipschitzOn Set.univ j :=
    locallyLipschitzOn_splitContactIntegrand hjν_loc hjτ_loc
  have hj_rm := relaxedMonotone_splitContactIntegrand hν hjν_loc hjτ_loc hrm_ν hrm_τ
  have ht_j := tendsto_diffQuot_clarkeDirDeriv_of_relaxedMonotone hj_loc hj_rm v w
  have hrm_ν' : ∀ r₁ r₂ : ℝ,
      clarkeDirDeriv j_ν r₁ (r₂ - r₁) + clarkeDirDeriv j_ν r₂ (r₁ - r₂) ≤ α_ν * ‖r₁ - r₂‖ ^ 2 :=
    fun r₁ r₂ ↦ by simpa [Real.norm_eq_abs] using hrm_ν r₁ r₂
  have ht_ν := tendsto_diffQuot_clarkeDirDeriv_of_relaxedMonotone hjν_loc hrm_ν'
    (normalComp ν v) (normalComp ν w)
  have ht_τ := tendsto_diffQuot_clarkeDirDeriv_of_relaxedMonotone hjτ_loc hrm_τ
    (tangentialComp ν v) (tangentialComp ν w)
  have ht_sum : Tendsto (fun t : ℝ ↦ (j (v + t • w) - j v) / t) (𝓝[>] 0)
      (𝓝 (clarkeDirDeriv j_ν (normalComp ν v) (normalComp ν w) +
        clarkeDirDeriv j_τ (tangentialComp ν v) (tangentialComp ν w))) := by
    refine (ht_ν.add ht_τ).congr fun t ↦ ?_
    have hn_lin : normalComp ν (v + t • w) = normalComp ν v + t • normalComp ν w := by
      simp [normalComp_def, inner_add_left, real_inner_smul_left, smul_eq_mul]
    have ht_lin : tangentialComp ν (v + t • w) = tangentialComp ν v + t • tangentialComp ν w := by
      simp [tangentialComp_def, inner_add_left, real_inner_smul_left, add_smul, smul_sub,
        smul_smul]
      abel
    dsimp only [j]
    rw [hn_lin, ht_lin]
    ring
  exact tendsto_nhds_unique ht_j ht_sum

/-- Pointwise perturbation transfer for split contact integrands: if `j_ν, j_νδ` and `j_τ, j_τδ`
have subdifferential distance bounded by `V_bar * |r|` and `V_bar * ‖z‖` respectively, then every
`ξ ∈ clarkeSubdiff j v` and `ξ_δ ∈ clarkeSubdiff j_δ v` for the split contact integrands along a
unit vector `ν` satisfy `‖ξ - ξ_δ‖ ≤ √2 * V_bar * ‖v‖`. -/
theorem norm_sub_le_of_mem_clarkeSubdiff_splitContactIntegrand {ν : E} (hν : ‖ν‖ = 1)
    {j_ν j_νδ : ℝ → ℝ} {j_τ j_τδ : E → ℝ} {V_bar : ℝ}
    (hjν_loc : LocallyLipschitzOn Set.univ j_ν) (hjνδ_loc : LocallyLipschitzOn Set.univ j_νδ)
    (hjτ_loc : LocallyLipschitzOn Set.univ j_τ) (hjτδ_loc : LocallyLipschitzOn Set.univ j_τδ)
    (hV : 0 ≤ V_bar)
    (hpert_ν : ∀ r : ℝ, ∀ η ∈ clarkeSubdiff j_ν r, ∀ η_δ ∈ clarkeSubdiff j_νδ r,
      ‖η - η_δ‖ ≤ V_bar * |r|)
    (hpert_τ : ∀ z : E, ∀ η ∈ clarkeSubdiff j_τ z, ∀ η_δ ∈ clarkeSubdiff j_τδ z,
      ‖η - η_δ‖ ≤ V_bar * ‖z‖)
    {v : E} {ξ ξ_δ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ clarkeSubdiff (fun z ↦ j_ν (normalComp ν z) + j_τ (tangentialComp ν z)) v)
    (hξδ : ξ_δ ∈ clarkeSubdiff (fun z ↦ j_νδ (normalComp ν z) + j_τδ (tangentialComp ν z)) v) :
    ‖ξ - ξ_δ‖ ≤ √2 * V_bar * ‖v‖ := by
  have hf1 := locallyLipschitzOn_comp_continuousLinearMap hjν_loc (normalCompCLM ν)
  have hf2 := locallyLipschitzOn_comp_continuousLinearMap hjτ_loc (tangentialCompCLM ν)
  have hg1 := locallyLipschitzOn_comp_continuousLinearMap hjνδ_loc (normalCompCLM ν)
  have hg2 := locallyLipschitzOn_comp_continuousLinearMap hjτδ_loc (tangentialCompCLM ν)
  have hfun : (fun z ↦ j_ν (normalComp ν z) + j_τ (tangentialComp ν z)) =
      (j_ν ∘ normalCompCLM ν) + (j_τ ∘ tangentialCompCLM ν) := by
    ext z; simp [Function.comp_apply]
  have hfunδ : (fun z ↦ j_νδ (normalComp ν z) + j_τδ (tangentialComp ν z)) =
      (j_νδ ∘ normalCompCLM ν) + (j_τδ ∘ tangentialCompCLM ν) := by
    ext z; simp [Function.comp_apply]
  have hdir : ∀ w : E, (ξ - ξ_δ) w ≤ √2 * V_bar * ‖v‖ * ‖w‖ := fun w ↦ by
    have h1 : ξ w ≤ clarkeDirDeriv j_ν (normalComp ν v) (normalComp ν w) +
        clarkeDirDeriv j_τ (tangentialComp ν v) (tangentialComp ν w) := by
      have hz := hξ w
      rw [hfun] at hz
      have hadd := hz.trans (clarkeDirDeriv_add_fun_le isOpen_univ hf1 hf2 (mem_univ v) w)
      have hc1 := clarkeDirDeriv_comp_continuousLinearMap_le hjν_loc (normalCompCLM ν) v w
      have hc2 := clarkeDirDeriv_comp_continuousLinearMap_le hjτ_loc (tangentialCompCLM ν) v w
      rw [normalCompCLM_apply, normalCompCLM_apply] at hc1
      rw [tangentialCompCLM_apply, tangentialCompCLM_apply] at hc2
      linarith
    have h2 : ξ_δ (-w) ≤ clarkeDirDeriv j_νδ (normalComp ν v) (-(normalComp ν w)) +
        clarkeDirDeriv j_τδ (tangentialComp ν v) (-(tangentialComp ν w)) := by
      have hz := hξδ (-w)
      rw [hfunδ] at hz
      have hadd := hz.trans (clarkeDirDeriv_add_fun_le isOpen_univ hg1 hg2 (mem_univ v) (-w))
      have hc1 := clarkeDirDeriv_comp_continuousLinearMap_le hjνδ_loc (normalCompCLM ν) v (-w)
      have hc2 := clarkeDirDeriv_comp_continuousLinearMap_le hjτδ_loc (tangentialCompCLM ν) v (-w)
      rw [(normalCompCLM ν).map_neg, normalCompCLM_apply, normalCompCLM_apply] at hc1
      rw [(tangentialCompCLM ν).map_neg, tangentialCompCLM_apply, tangentialCompCLM_apply] at hc2
      linarith
    obtain ⟨η₁, hη₁, heq₁⟩ := exists_mem_clarkeSubdiff_apply_eq isOpen_univ hjν_loc
      (mem_univ (normalComp ν v)) (normalComp ν w)
    obtain ⟨η₁δ, hη₁δ, heq₁δ⟩ := exists_mem_clarkeSubdiff_apply_eq isOpen_univ hjνδ_loc
      (mem_univ (normalComp ν v)) (-(normalComp ν w))
    obtain ⟨η₂, hη₂, heq₂⟩ := exists_mem_clarkeSubdiff_apply_eq isOpen_univ hjτ_loc
      (mem_univ (tangentialComp ν v)) (tangentialComp ν w)
    obtain ⟨η₂δ, hη₂δ, heq₂δ⟩ := exists_mem_clarkeSubdiff_apply_eq isOpen_univ hjτδ_loc
      (mem_univ (tangentialComp ν v)) (-(tangentialComp ν w))
    have hν_est : clarkeDirDeriv j_ν (normalComp ν v) (normalComp ν w) +
        clarkeDirDeriv j_νδ (normalComp ν v) (-(normalComp ν w)) ≤
        V_bar * |normalComp ν v| * |normalComp ν w| := by
      rw [← heq₁, ← heq₁δ, η₁δ.map_neg]
      calc η₁ (normalComp ν w) + -η₁δ (normalComp ν w)
          = (η₁ - η₁δ) (normalComp ν w) := by rw [sub_apply]; ring
        _ ≤ |(η₁ - η₁δ) (normalComp ν w)| := le_abs_self _
        _ = ‖(η₁ - η₁δ) (normalComp ν w)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖η₁ - η₁δ‖ * ‖normalComp ν w‖ := (η₁ - η₁δ).le_opNorm _
        _ ≤ (V_bar * |normalComp ν v|) * |normalComp ν w| := by
            rw [Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hpert_ν _ η₁ hη₁ η₁δ hη₁δ) (abs_nonneg _)
    have hτ_est : clarkeDirDeriv j_τ (tangentialComp ν v) (tangentialComp ν w) +
        clarkeDirDeriv j_τδ (tangentialComp ν v) (-(tangentialComp ν w)) ≤
        V_bar * ‖tangentialComp ν v‖ * ‖tangentialComp ν w‖ := by
      rw [← heq₂, ← heq₂δ, η₂δ.map_neg]
      calc η₂ (tangentialComp ν w) + -η₂δ (tangentialComp ν w)
          = (η₂ - η₂δ) (tangentialComp ν w) := by rw [sub_apply]; ring
        _ ≤ |(η₂ - η₂δ) (tangentialComp ν w)| := le_abs_self _
        _ = ‖(η₂ - η₂δ) (tangentialComp ν w)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖η₂ - η₂δ‖ * ‖tangentialComp ν w‖ := (η₂ - η₂δ).le_opNorm _
        _ ≤ (V_bar * ‖tangentialComp ν v‖) * ‖tangentialComp ν w‖ :=
            mul_le_mul_of_nonneg_right (hpert_τ _ η₂ hη₂ η₂δ hη₂δ) (norm_nonneg _)
    have hcs : |normalComp ν v| * |normalComp ν w| +
        ‖tangentialComp ν v‖ * ‖tangentialComp ν w‖ ≤ ‖v‖ * ‖w‖ := by
      have hpv := sq_normalComp_add_sq_norm_tangentialComp hν v
      have hpw := sq_normalComp_add_sq_norm_tangentialComp hν w
      have hsq : (|normalComp ν v| * |normalComp ν w| +
          ‖tangentialComp ν v‖ * ‖tangentialComp ν w‖) ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
        nlinarith [sq_nonneg (|normalComp ν v| * ‖tangentialComp ν w‖ -
          ‖tangentialComp ν v‖ * |normalComp ν w|)]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg v) (norm_nonneg w))).2
    have hlin : (ξ - ξ_δ) w = ξ w + ξ_δ (-w) := by
      rw [sub_apply, ξ_δ.map_neg]; ring
    have h1le : (1 : ℝ) ≤ √2 := by
      have hsq2 : (1 : ℝ) ^ 2 ≤ √2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact (abs_le_of_sq_le_sq' hsq2 (Real.sqrt_nonneg 2)).2
    calc (ξ - ξ_δ) w
        ≤ V_bar * (|normalComp ν v| * |normalComp ν w| +
            ‖tangentialComp ν v‖ * ‖tangentialComp ν w‖) := by linarith
      _ ≤ V_bar * (‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_left hcs hV
      _ ≤ √2 * V_bar * ‖v‖ * ‖w‖ := by
          nlinarith [mul_nonneg (mul_nonneg hV (norm_nonneg v)) (norm_nonneg w)]
  refine (ξ - ξ_δ).opNorm_le_bound (by positivity) fun w ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  have hneg := hdir (-w)
  rw [(ξ - ξ_δ).map_neg, norm_neg] at hneg
  exact ⟨by linarith, hdir w⟩

end ContactDecomposition

/-! ### Exact `L²` integral directional derivative under relaxed monotonicity -/

section IntegralRegularity

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsFiniteMeasure μ]

/-- **Exact `L²` Clarke directional derivative formula under relaxed monotonicity**: under
Carathéodory measurability, a.e. local Lipschitzness, linear Clarke subgradient growth,
`Integrable (fun x ↦ j x 0) μ`, and a.e. relaxed monotonicity
`clarkeDirDeriv (j x) s₁ (s₂ - s₁) + clarkeDirDeriv (j x) s₂ (s₁ - s₂) ≤ α_j * ‖s₁ - s₂‖ ^ 2`,
for all `u, v : Lp E 2 μ`,
`clarkeDirDeriv (integralFunctional μ j) u v = ∫ x, clarkeDirDeriv (j x) (u x) (v x) ∂μ`. -/
theorem clarkeDirDeriv_integralFunctional_eq_of_relaxedMonotone {j : α → E → ℝ} {c α_j : ℝ}
    (hj_meas : ∀ z : E, AEStronglyMeasurable (fun x ↦ j x z) μ)
    (hj_loc : ∀ᵐ x ∂μ, LocallyLipschitzOn Set.univ (j x))
    (hc : 0 ≤ c)
    (hj_growth : ∀ᵐ x ∂μ, ∀ z : E, ∀ ζ ∈ clarkeSubdiff (j x) z, ‖ζ‖ ≤ c * (1 + ‖z‖))
    (hj0 : Integrable (fun x ↦ j x 0) μ)
    (hrm : ∀ᵐ x ∂μ, ∀ s₁ s₂ : E,
      clarkeDirDeriv (j x) s₁ (s₂ - s₁) + clarkeDirDeriv (j x) s₂ (s₁ - s₂) ≤
        α_j * ‖s₁ - s₂‖ ^ 2)
    (u v : Lp E 2 μ) :
    clarkeDirDeriv (integralFunctional μ j) u v =
      ∫ x, clarkeDirDeriv (j x) (u x) (v x) ∂μ := by
  refine le_antisymm (clarkeDirDeriv_integralFunctional_le hj_meas hj_loc hc hj_growth hj0 u v) ?_
  let J : Lp E 2 μ → ℝ := integralFunctional μ j
  have hJ_loc : LocallyLipschitzOn Set.univ J :=
    locallyLipschitzOn_integralFunctional hj_meas hj_loc hc hj_growth hj0
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp only [t]; positivity
  have ht_le1 : ∀ n : ℕ, t n ≤ 1 := fun n ↦ by
    dsimp only [t]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht_tendsto : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ht_pos⟩
  let q : ℕ → α → ℝ := fun n x ↦ (j x (u x + t n • v x) - j x (u x)) / t n
  have hq_meas : ∀ n : ℕ, AEStronglyMeasurable (q n) μ := fun n ↦ by
    have h1 := integrable_comp_Lp_of_clarkeSubdiff_growth hj_meas hj_loc hc hj_growth hj0
      (u + t n • v)
    have h2 := integrable_comp_Lp_of_clarkeSubdiff_growth hj_meas hj_loc hc hj_growth hj0 u
    have hae : (fun x ↦ j x ((u + t n • v) x) - j x (u x)) =ᵐ[μ]
        fun x ↦ j x (u x + t n • v x) - j x (u x) := by
      filter_upwards [Lp.coeFn_add u (t n • v), Lp.coeFn_smul (t n) v] with x hadd hsmul
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
    exact (((h1.sub h2).congr hae).div_const (t n)).aestronglyMeasurable
  have hq_integral : ∀ n : ℕ, ∫ x, q n x ∂μ = (J (u + t n • v) - J u) / t n := fun n ↦ by
    have h1 := integrable_comp_Lp_of_clarkeSubdiff_growth hj_meas hj_loc hc hj_growth hj0
      (u + t n • v)
    have h2 := integrable_comp_Lp_of_clarkeSubdiff_growth hj_meas hj_loc hc hj_growth hj0 u
    have hae : (fun x ↦ j x (u x + t n • v x) - j x (u x)) =ᵐ[μ]
        fun x ↦ j x ((u + t n • v) x) - j x (u x) := by
      filter_upwards [Lp.coeFn_add u (t n • v), Lp.coeFn_smul (t n) v] with x hadd hsmul
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
    dsimp only [q, J]
    rw [integralFunctional_def, integralFunctional_def, integral_div, integral_congr_ae hae,
      integral_sub h1 h2]
  let bound : α → ℝ := fun x ↦ c * (1 + ‖u x‖ + ‖v x‖) * ‖v x‖
  have hbound_int : Integrable bound μ := by
    have hv1 : Integrable (fun x ↦ ‖v x‖) μ := ((Lp.memLp v).integrable one_le_two).norm
    have huv : Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ := by
      have hsq_u : Integrable (fun x ↦ ‖u x‖ ^ 2) μ := (Lp.memLp u).norm.integrable_sq
      have hsq_v : Integrable (fun x ↦ ‖v x‖ ^ 2) μ := (Lp.memLp v).norm.integrable_sq
      refine ((hsq_u.add hsq_v).const_mul (1 / 2 : ℝ)).mono'
        ((Lp.aestronglyMeasurable u).norm.mul (Lp.aestronglyMeasurable v).norm)
        (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      nlinarith [sq_nonneg (‖u x‖ - ‖v x‖)]
    have hvv : Integrable (fun x ↦ ‖v x‖ ^ 2) μ := (Lp.memLp v).norm.integrable_sq
    have heq : bound = fun x ↦ c * ((‖v x‖ + ‖u x‖ * ‖v x‖) + ‖v x‖ ^ 2) := by
      ext x; dsimp only [bound]; ring
    rw [heq]
    exact ((hv1.add huv).add hvv).const_mul c
  have hq_dom : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖q n x‖ ≤ bound x := fun n ↦ by
    filter_upwards [hj_loc, hj_growth] with x hx_loc hx_growth
    have htp := ht_pos n
    have hlip := abs_sub_le_of_clarkeSubdiff_growth hx_loc hc hx_growth
      (u x + t n • v x) (u x)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htp.le] at hlip
    have hshift : ‖u x + t n • v x‖ ≤ ‖u x‖ + ‖v x‖ := by
      calc ‖u x + t n • v x‖ ≤ ‖u x‖ + ‖t n • v x‖ := norm_add_le _ _
        _ = ‖u x‖ + t n * ‖v x‖ := by rw [norm_smul, Real.norm_of_nonneg htp.le]
        _ ≤ ‖u x‖ + 1 * ‖v x‖ := by gcongr; exact ht_le1 n
        _ = ‖u x‖ + ‖v x‖ := by ring
    have hmax : max ‖u x + t n • v x‖ ‖u x‖ ≤ ‖u x‖ + ‖v x‖ :=
      max_le hshift (le_add_of_nonneg_right (norm_nonneg _))
    dsimp only [q, bound]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos htp, div_le_iff₀ htp]
    calc |j x (u x + t n • v x) - j x (u x)|
        ≤ c * (1 + max ‖u x + t n • v x‖ ‖u x‖) * (t n * ‖v x‖) := hlip
      _ ≤ c * (1 + (‖u x‖ + ‖v x‖)) * (t n * ‖v x‖) := by gcongr
      _ = c * (1 + ‖u x‖ + ‖v x‖) * ‖v x‖ * t n := by ring
  have hq_lim : ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ q n x) atTop (𝓝 (clarkeDirDeriv (j x) (u x) (v x))) := by
    filter_upwards [hj_loc, hrm] with x hx_loc hx_rm
    exact (tendsto_diffQuot_clarkeDirDeriv_of_relaxedMonotone hx_loc hx_rm (u x) (v x)).comp
      ht_tendsto
  have hdct : Tendsto (fun n ↦ (J (u + t n • v) - J u) / t n) atTop
      (𝓝 (∫ x, clarkeDirDeriv (j x) (u x) (v x) ∂μ)) :=
    (tendsto_integral_of_dominated_convergence bound hq_meas hbound_int hq_dom hq_lim).congr
      hq_integral
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : clarkeDirDeriv J u v < clarkeDirDeriv J u v + ε := by linarith
  have hev := Filter.eventually_lt_of_limsup_lt hlt
    (isBoundedUnder_le_clarkeDirDeriv isOpen_univ hJ_loc (mem_univ u) v)
  have hpair : Tendsto (fun n ↦ (u, t n)) atTop (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) :=
    (tendsto_const_nhds (x := u)).prodMk ht_tendsto
  exact le_of_tendsto hdct ((hpair.eventually hev).mono fun _ hn ↦ hn.le)

end IntegralRegularity

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma lipschitzOnWith_one_abs_univ : LocallyLipschitzOn Set.univ (abs : ℝ → ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
    simpa [Real.dist_eq, one_mul] using
      abs_abs_sub_abs_le_abs_sub a b).locallyLipschitz.locallyLipschitzOn

private lemma norm_le_one_of_mem_clarkeSubdiff_abs (r : ℝ) {ζ : ℝ →L[ℝ] ℝ}
    (hζ : ζ ∈ clarkeSubdiff (abs : ℝ → ℝ) r) : ‖ζ‖ ≤ 1 * (1 + ‖r‖) := by
  have hlip : LipschitzOnWith 1 (abs : ℝ → ℝ) Set.univ :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simpa [Real.dist_eq, one_mul] using abs_abs_sub_abs_le_abs_sub a b).lipschitzOnWith
  have h1 : ‖ζ‖ ≤ (1 : ℝ≥0) :=
    norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith (x := r) univ_mem hlip hζ
  have h2 : (1 : ℝ) ≤ 1 * (1 + ‖r‖) := by linarith [norm_nonneg r]
  exact h1.trans h2

/-- Concrete nonsmooth witness on `Icc (0 : ℝ) 1` with `j x r = |r|`:
`integralFunctional (volume.restrict (Icc 0 1)) (fun _ r ↦ |r|)` is locally Lipschitz on `L²`. -/
theorem locallyLipschitzOn_integralFunctional_abs_Icc :
    LocallyLipschitzOn Set.univ
      (integralFunctional ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (fun _ (r : ℝ) ↦ |r|)) :=
  locallyLipschitzOn_integralFunctional
    (c := 1) (fun _ ↦ aestronglyMeasurable_const)
    (ae_of_all _ fun _ ↦ lipschitzOnWith_one_abs_univ) zero_le_one
    (ae_of_all _ fun _ r _ hζ ↦ norm_le_one_of_mem_clarkeSubdiff_abs r hζ)
    (by simp)

/-- Concrete nonsmooth Fatou upper-bound witness on `Icc (0 : ℝ) 1` with `j x r = |r|`:
the integral directional-derivative upper bound holds for all
`u, v : Lp ℝ 2 (volume.restrict (Icc 0 1))`. -/
theorem clarkeDirDeriv_integralFunctional_abs_Icc_le
    (u v : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :
    clarkeDirDeriv
        (integralFunctional ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
          (fun _ (r : ℝ) ↦ |r|)) u v ≤
      ∫ x, clarkeDirDeriv (abs : ℝ → ℝ) (u x) (v x)
        ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
  clarkeDirDeriv_integralFunctional_le
    (E := ℝ) (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
    (j := fun _ (r : ℝ) ↦ |r|) (c := 1)
    (fun _ ↦ aestronglyMeasurable_const)
    (ae_of_all _ fun _ ↦ lipschitzOnWith_one_abs_univ) zero_le_one
    (ae_of_all _ fun _ r _ hζ ↦ norm_le_one_of_mem_clarkeSubdiff_abs r hζ)
    (by simp) u v

/-- Concrete subgradient norm witness on `Icc (0 : ℝ) 1` with `j x r = |r|`:
every `ζ ∈ clarkeSubdiff (integralFunctional (volume.restrict (Icc 0 1)) (fun _ r ↦ |r|)) u`
satisfies `‖ζ‖ ≤ 1 + ‖u‖`. -/
theorem norm_le_of_mem_clarkeSubdiff_integralFunctional_abs_Icc
    {u : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))}
    {ζ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ] ℝ}
    (hζ : ζ ∈ clarkeSubdiff
      (integralFunctional ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (fun _ (r : ℝ) ↦ |r|)) u) :
    ‖ζ‖ ≤ 1 + ‖u‖ := by
  have h := norm_le_of_mem_clarkeSubdiff_integralFunctional
    (E := ℝ) (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
    (j := fun _ (r : ℝ) ↦ |r|) (c := 1)
    (fun _ ↦ aestronglyMeasurable_const)
    (ae_of_all _ fun _ ↦ lipschitzOnWith_one_abs_univ) zero_le_one
    (ae_of_all _ fun _ r _ hξ ↦ norm_le_one_of_mem_clarkeSubdiff_abs r hξ)
    (by simp) hζ
  have hvol : ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by
    simp [Measure.real, Real.volume_Icc]
  rw [hvol, Real.sqrt_one, one_mul] at h
  exact h

private lemma hasStrictFDerivAt_neg_half_sq (r : ℝ) :
    HasStrictFDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ 2)
      ((-r) • ContinuousLinearMap.id ℝ ℝ) r := by
  have h1 := (hasStrictDerivAt_pow 2 r).hasStrictFDerivAt.const_smul (-(1 / 2 : ℝ))
  convert h1 using 1
  ext; simp [smul_eq_mul]

private lemma locallyLipschitzOn_neg_half_sq :
    LocallyLipschitzOn Set.univ (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ 2) := by
  intro r _
  refine ⟨⟨|r| + 1, by positivity⟩, Metric.ball r 1,
    nhdsWithin_univ r ▸ Metric.ball_mem_nhds r zero_lt_one, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have ha_abs : |a| ≤ |r| + 1 := by
    have h : |a - r| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ha
    calc |a| = |(a - r) + r| := by ring_nf
      _ ≤ |a - r| + |r| := abs_add_le _ _
      _ ≤ |r| + 1 := by linarith
  have hb_abs : |b| ≤ |r| + 1 := by
    have h : |b - r| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hb
    calc |b| = |(b - r) + r| := by ring_nf
      _ ≤ |b - r| + |r| := abs_add_le _ _
      _ ≤ |r| + 1 := by linarith
  have hsum : (1 / 2 : ℝ) * |a + b| ≤ |r| + 1 := by
    have hab : |a + b| ≤ |a| + |b| := abs_add_le a b
    linarith
  calc |-(1 / 2 : ℝ) * a ^ 2 - -(1 / 2 : ℝ) * b ^ 2|
      = |(1 / 2 : ℝ) * (a + b) * (b - a)| := by ring_nf
    _ = ((1 / 2 : ℝ) * |a + b|) * |a - b| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sub_comm]
    _ ≤ (|r| + 1) * |a - b| := mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    _ = ((⟨|r| + 1, by positivity⟩ : ℝ≥0) : ℝ) * |a - b| := rfl

/-- Concrete nonconvex relaxed-monotone witness on `Icc (0 : ℝ) 1` with
`j x r = -(1 / 2) * r ^ 2` and relaxed-monotonicity constant `α_j = 1`:
for all `u₁, u₂` and Clarke subgradients `ζ₁, ζ₂`, `-‖u₁ - u₂‖ ^ 2 ≤ (ζ₁ - ζ₂) (u₁ - u₂)`. -/
theorem relaxedMonotone_clarkeSubdiff_integralFunctional_neg_half_sq
    {u₁ u₂ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))}
    {ζ₁ ζ₂ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ] ℝ}
    (hζ₁ : ζ₁ ∈ clarkeSubdiff
      (integralFunctional ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (fun _ (r : ℝ) ↦ -(1 / 2 : ℝ) * r ^ 2)) u₁)
    (hζ₂ : ζ₂ ∈ clarkeSubdiff
      (integralFunctional ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (fun _ (r : ℝ) ↦ -(1 / 2 : ℝ) * r ^ 2)) u₂) :
    -(1 : ℝ) * ‖u₁ - u₂‖ ^ 2 ≤ (ζ₁ - ζ₂) (u₁ - u₂) := by
  let f : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * t ^ 2
  have hf_growth : ∀ r : ℝ, ∀ ξ ∈ clarkeSubdiff f r, ‖ξ‖ ≤ 1 * (1 + ‖r‖) := fun r ξ hξ ↦ by
    have hsing := clarkeSubdiff_eq_singleton_of_hasStrictFDerivAt (hasStrictFDerivAt_neg_half_sq r)
    rw [hsing, mem_singleton_iff] at hξ
    subst hξ
    rw [norm_smul, norm_neg, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]
    linarith
  have hf_rm : ∀ s₁ s₂ : ℝ,
      clarkeDirDeriv f s₁ (s₂ - s₁) + clarkeDirDeriv f s₂ (s₁ - s₂) ≤ 1 * ‖s₁ - s₂‖ ^ 2 :=
    fun s₁ s₂ ↦ by
      rw [clarkeDirDeriv_eq_of_hasStrictFDerivAt (hasStrictFDerivAt_neg_half_sq s₁),
        clarkeDirDeriv_eq_of_hasStrictFDerivAt (hasStrictFDerivAt_neg_half_sq s₂)]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]
      linarith
  exact relaxedMonotone_clarkeSubdiff_integralFunctional
    (F := ℝ) (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
    (j := fun _ (r : ℝ) ↦ -(1 / 2 : ℝ) * r ^ 2) (c := 1) (α_j := 1)
    (fun _ ↦ aestronglyMeasurable_const) (ae_of_all _ fun _ ↦ locallyLipschitzOn_neg_half_sq)
    zero_le_one (ae_of_all _ fun _ ↦ hf_growth) (by simp)
    (ae_of_all _ fun _ ↦ hf_rm) hζ₁ hζ₂

end Witnesses

end VariationalAnalysis
