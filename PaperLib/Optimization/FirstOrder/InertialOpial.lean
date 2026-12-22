/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Analysis.ODE.QuasiFejer
import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.WeakConvergence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Continuous-Time Opial Convergence and Inertial Energy Inequalities

This module develops continuous-time weak trajectory convergence in real Hilbert spaces alongside
discrete and continuous second-order dissipative Lyapunov inequalities (Opial; Alvarez;
Alvarez–Attouch; Attouch–Goudou–Redont):

1. **Continuous-time Opial weak convergence lemma on `[0, +∞)`**: in a real inner product space
   `H`, if the anchor distances `‖x t - z‖` converge as `t → ∞` for every `z ∈ S`, then any two
   sequential weak cluster points of `x` along divergent time sequences that lie in `S` coincide
   (`Optimization.eq_of_tendsto_norm_sub_atTop_of_tendsto_toWeakSpace`). When `H` is complete, `S`
   is nonempty, and every sequential weak cluster point of `x` as `t → ∞` belongs to `S`, the full
   continuous-time trajectory `x t` converges weakly as `t → ∞` to a unique limit `x_star ∈ S`
   (`Optimization.opial_tendsto_toWeakSpace_atTop_of_tendsto_norm_sub`), proved without assuming
   first-countability of the weak topology by testing dual pairings along `atTop`.
2. **Alvarez–Attouch inertial scalar sequence convergence**: if a scalar sequence `h : ℕ → ℝ`
   satisfies the two-step inertial inequality `h (k + 1) - h k ≤ α k * (h k - h (k - 1)) + δ k`
   with `0 ≤ α k ≤ a < 1` and a nonnegative summable perturbation `δ`, then the positive-part
   increments `max 0 (h (k + 1) - h k)` are summable, and whenever `h` is bounded below, `h k`
   converges to a finite real limit
   (`Optimization.summable_posPart_sub_of_sub_le_mul_sub_add_summable`,
   `Optimization.exists_tendsto_of_sub_le_mul_sub_add_summable`).
3. **Attouch–Goudou–Redont second-order dissipative differential inequality**: if `h : ℝ → ℝ` is
   bounded below on `[0, ∞)` with locally absolutely continuous derivative `h'` satisfying
   `α * h' t + deriv h' t ≤ g t` almost everywhere on `[0, ∞)` for `α > 0` and an integrable
   forcing term `g` on `[0, ∞)`, then `h t` converges to a finite real limit as `t → ∞`
   (`Optimization.exists_tendsto_of_ae_add_deriv_le_integrableOn`, together with `C¹` and
   pointwise second-derivative specializations).
4. **Sharpness and examples**: harmonic partial sums demonstrate that `a < 1` is
   indispensable in the Alvarez–Attouch inequality even when `h ≥ 0` and `δ = 0`
   (`Optimization.not_exists_tendsto_inertial_boundary_a_eq_one`), `t ↦ Real.log (t + 1)`
   demonstrates that strict damping `0 < α` is indispensable in the second-order differential
   inequality even when `h ≥ 0` and `g = 0`
   (`Optimization.not_exists_tendsto_diff_ineq_boundary_alpha_eq_zero`), and exponentially damped
   rays `t ↦ Real.exp (-t) • v₀` instantiate the continuous-time Opial principle
   (`Optimization.opial_tendsto_exp_neg_smul`).

All declarations are proved under standard Lean axioms.

## Main declarations

- `Optimization.eq_of_tendsto_norm_sub_atTop_of_tendsto_toWeakSpace`
- `Optimization.opial_tendsto_toWeakSpace_atTop_of_tendsto_norm_sub`
- `Optimization.summable_posPart_sub_of_sub_le_seq_mul_sub_add_summable`
- `Optimization.exists_tendsto_of_sub_le_seq_mul_sub_add_summable`
- `Optimization.summable_posPart_sub_of_sub_succ_le_mul_sub_add_summable`
- `Optimization.exists_tendsto_of_sub_succ_le_mul_sub_add_summable`
- `Optimization.summable_posPart_sub_of_sub_le_mul_sub_add_summable`
- `Optimization.exists_tendsto_of_sub_le_mul_sub_add_summable`
- `Optimization.exists_tendsto_of_nonneg_of_sub_le_mul_sub_add_summable`
- `Optimization.exists_tendsto_of_ae_add_deriv_le_integrableOn`
- `Optimization.exists_tendsto_of_contDiffOn_add_deriv_le_integrableOn`
- `Optimization.exists_tendsto_of_add_deriv_le_integrableOn`
- `Optimization.not_exists_tendsto_inertial_boundary_a_eq_one`
- `Optimization.not_exists_tendsto_diff_ineq_boundary_alpha_eq_zero`
- `Optimization.opial_tendsto_exp_neg_smul`

## References

* Konstantin Sonntag, Sebastian Peitz, *Fast Multiobjective Gradient Methods with Nesterov
  Acceleration via Inertial Gradient-like Systems*, arXiv:2207.12707 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### 1. Continuous-Time Opial Weak Convergence Principle -/

section ContinuousOpial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniqueness of sequential weak cluster points in `S` along divergent time sequences for a
continuous-time trajectory `x : ℝ → H` whose anchor distances `‖x t - z‖` converge as `t → ∞` for
every `z ∈ S`. -/
theorem eq_of_tendsto_norm_sub_atTop_of_tendsto_toWeakSpace
    {S : Set H} {x : ℝ → H}
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t : ℝ ↦ ‖x t - z‖) atTop (𝓝 l))
    {t₁ t₂ : ℕ → ℝ} (ht₁ : Tendsto t₁ atTop atTop) (ht₂ : Tendsto t₂ atTop atTop)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (t₁ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (t₂ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
  have hdiff : Tendsto (fun t : ℝ ↦ ‖x t - z₁‖ ^ 2 - ‖x t - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : H) :
      ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have ht₁_diff : Tendsto (fun k ↦ ‖x (t₁ k) - z₁‖ ^ 2 - ‖x (t₁ k) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    hdiff.comp ht₁
  have ht₂_diff : Tendsto (fun k ↦ ‖x (t₂ k) - z₁‖ ^ 2 - ‖x (t₂ k) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    hdiff.comp ht₂
  have ht₁_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (t₁ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
  have ht₂_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (t₂ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
  have ht₁_rhs : Tendsto (fun k ↦ ‖x (t₁ k) - z₁‖ ^ 2 - ‖x (t₁ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ)) :=
    (tendsto_const_nhds.sub (ht₁_inner.const_mul 2)).congr fun k ↦ (hid (x (t₁ k))).symm
  have ht₂_rhs : Tendsto (fun k ↦ ‖x (t₂ k) - z₁‖ ^ 2 - ‖x (t₂ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ)) :=
    (tendsto_const_nhds.sub (ht₂_inner.const_mul 2)).congr fun k ↦ (hid (x (t₂ k))).symm
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique ht₁_diff ht₁_rhs
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique ht₂_diff ht₂_rhs
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by
    rw [inner_sub_right]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- **Continuous-time Opial weak convergence lemma.** In a complete real inner product space `H`,
if `S ⊆ H` is nonempty, `‖x t - z‖` converges as `t → ∞` for every `z ∈ S`, and every sequential
weak cluster point of `x` along a sequence `t_seq k → ∞` belongs to `S`, then `x t` converges
weakly as `t → ∞` to a unique point `x_star ∈ S`. -/
theorem opial_tendsto_toWeakSpace_atTop_of_tendsto_norm_sub [CompleteSpace H]
    {S : Set H} (hS : S.Nonempty) {x : ℝ → H}
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t : ℝ ↦ ‖x t - z‖) atTop (𝓝 l))
    (hcluster : ∀ t_seq : ℕ → ℝ, Tendsto t_seq atTop atTop → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (t_seq k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! x_star : H, x_star ∈ S ∧
      Tendsto (fun t : ℝ ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  have h_along_seq (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) :
      ∃ z_s ∈ S, Tendsto (fun n ↦ toWeakSpace ℝ H (x (s n))) atTop (𝓝 (toWeakSpace ℝ H z_s)) := by
    obtain ⟨z_s, ⟨hz_s, hlim_s⟩, -⟩ :=
      PaperLib.MonotoneOperator.opial_tendsto_toWeakSpace_of_tendsto_norm_sub hS
        (x := fun n ↦ x (s n)) (fun z hz ↦ let ⟨l, hl⟩ := hlim z hz; ⟨l, hl.comp hs⟩)
        (fun ψ hψ z hz ↦ hcluster (fun k ↦ s (ψ k)) (hs.comp hψ.tendsto_atTop) z hz)
    exact ⟨z_s, hz_s, hlim_s⟩
  obtain ⟨x_star, hx_star_mem, hx_nat⟩ :=
    h_along_seq (fun n : ℕ ↦ (n : ℝ)) tendsto_natCast_atTop_atTop
  have hfull :
      Tendsto (fun t : ℝ ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro φ
    refine tendsto_iff_seq_tendsto.mpr fun s hs ↦ ?_
    obtain ⟨z_s, hz_s, hlim_s⟩ := h_along_seq s hs
    have hz_eq : z_s = x_star :=
      eq_of_tendsto_norm_sub_atTop_of_tendsto_toWeakSpace hlim hs tendsto_natCast_atTop_atTop
        hz_s hx_star_mem hlim_s hx_nat
    exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hz_eq ▸ hlim_s)) φ
  refine ⟨x_star, ⟨hx_star_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

end ContinuousOpial

/-! ### 2. Alvarez–Attouch Inertial Scalar Sequence Convergence -/

section InertialScalar

private lemma summable_posPart_sub_of_posPart_rec {h δ : ℕ → ℝ} {a : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (hrec : ∀ k : ℕ, h (k + 2) - h (k + 1) ≤ a * max 0 (h (k + 1) - h k) + δ k) :
    Summable (fun k ↦ max 0 (h (k + 1) - h k)) := by
  let θ : ℕ → ℝ := fun k ↦ max 0 (h (k + 1) - h k)
  have hθ_nn (k : ℕ) : 0 ≤ θ k := le_max_left 0 _
  have hθ_step (k : ℕ) : θ (k + 1) ≤ a * θ k + δ k :=
    max_le (add_nonneg (mul_nonneg ha₀ (hθ_nn k)) (hδ_nn k)) (hrec k)
  have hsum_bound (K : ℕ) :
      ∑ k ∈ Finset.range K, θ k ≤ θ 0 + (a * θ 0 + ∑' k, δ k) / (1 - a) := by
    have h1 : ∑ k ∈ Finset.range K, θ (k + 1) ≤
        a * ∑ k ∈ Finset.range K, θ k + ∑ k ∈ Finset.range K, δ k := by
      calc ∑ k ∈ Finset.range K, θ (k + 1)
          ≤ ∑ k ∈ Finset.range K, (a * θ k + δ k) := Finset.sum_le_sum fun k _ ↦ hθ_step k
        _ = a * ∑ k ∈ Finset.range K, θ k + ∑ k ∈ Finset.range K, δ k := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.range K, θ k ≤ θ 0 + ∑ k ∈ Finset.range K, θ (k + 1) := by
      have hsucc := Finset.sum_range_succ θ K
      have hsucc' := Finset.sum_range_succ' θ K
      linarith [hθ_nn K]
    have ha_shift :
        a * ∑ k ∈ Finset.range K, θ k ≤ a * (θ 0 + ∑ k ∈ Finset.range K, θ (k + 1)) :=
      mul_le_mul_of_nonneg_left hshift ha₀
    have hδ_le : ∑ k ∈ Finset.range K, δ k ≤ ∑' k, δ k :=
      hδ_sum.sum_le_tsum (Finset.range K) fun k _ ↦ hδ_nn k
    have hsub_le : (∑ k ∈ Finset.range K, θ (k + 1)) * (1 - a) ≤ a * θ 0 + ∑' k, δ k := by
      linarith
    have hdiv : ∑ k ∈ Finset.range K, θ (k + 1) ≤ (a * θ 0 + ∑' k, δ k) / (1 - a) :=
      (le_div_iff₀ (sub_pos.mpr ha₁)).mpr hsub_le
    linarith
  exact summable_of_sum_range_le hθ_nn hsum_bound

private lemma exists_tendsto_of_summable_posPart_sub {h : ℕ → ℝ}
    (hbdd : BddBelow (Set.range h))
    (hθ_sum : Summable (fun k ↦ max 0 (h (k + 1) - h k))) :
    ∃ l : ℝ, Tendsto h atTop (𝓝 l) := by
  let θ : ℕ → ℝ := fun k ↦ max 0 (h (k + 1) - h k)
  let w : ℕ → ℝ := fun k ↦ h k - ∑ j ∈ Finset.range k, θ j
  have hw_anti : Antitone w := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [w]
    rw [Finset.sum_range_succ]
    have hle : h (k + 1) - h k ≤ θ k := le_max_right 0 _
    linarith
  obtain ⟨m, hm⟩ := hbdd
  have hw_bdd : BddBelow (Set.range w) := by
    refine ⟨m - ∑' j, θ j, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk : m ≤ h k := hm (mem_range_self k)
    have hsum_le : ∑ j ∈ Finset.range k, θ j ≤ ∑' j, θ j :=
      hθ_sum.sum_le_tsum (Finset.range k) fun j _ ↦ le_max_left 0 _
    dsimp only [w]
    linarith
  have hw_lim : Tendsto w atTop (𝓝 (⨅ k, w k)) := tendsto_atTop_ciInf hw_anti hw_bdd
  have hθ_lim : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, θ j) atTop (𝓝 (∑' j, θ j)) :=
    hθ_sum.hasSum.tendsto_sum_nat
  refine ⟨(⨅ k, w k) + ∑' j, θ j, ?_⟩
  simpa only [w, sub_add_cancel] using hw_lim.add hθ_lim

/-- **Alvarez–Attouch positive-part increment summability (variable momentum).** If `h : ℕ → ℝ`
satisfies `h (k + 1) - h k ≤ α k * (h k - h (k - 1)) + δ k` for all `k ≥ 1` with `0 ≤ α k ≤ a < 1`
and a nonnegative summable perturbation `δ`, then `k ↦ max 0 (h (k + 1) - h k)` is summable. -/
theorem summable_posPart_sub_of_sub_le_seq_mul_sub_add_summable
    {h α δ : ℕ → ℝ} {a : ℝ}
    (hα_nn : ∀ k, 0 ≤ α k) (hα_le : ∀ k, α k ≤ a) (ha₁ : a < 1)
    (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (hineq : ∀ k ≥ 1, h (k + 1) - h k ≤ α k * (h k - h (k - 1)) + δ k) :
    Summable (fun k ↦ max 0 (h (k + 1) - h k)) := by
  have ha₀ : 0 ≤ a := (hα_nn 0).trans (hα_le 0)
  refine summable_posPart_sub_of_posPart_rec ha₀ ha₁ (fun k ↦ hδ_nn (k + 1))
    ((summable_nat_add_iff 1).mpr hδ_sum) fun k ↦ ?_
  have hk := hineq (k + 1) (Nat.le_add_left 1 k)
  rw [Nat.add_sub_cancel] at hk
  have h1 : α (k + 1) * (h (k + 1) - h k) ≤ α (k + 1) * max 0 (h (k + 1) - h k) :=
    mul_le_mul_of_nonneg_left (le_max_right 0 _) (hα_nn (k + 1))
  have h2 : α (k + 1) * max 0 (h (k + 1) - h k) ≤ a * max 0 (h (k + 1) - h k) :=
    mul_le_mul_of_nonneg_right (hα_le (k + 1)) (le_max_left 0 _)
  linarith

/-- **Alvarez–Attouch inertial scalar sequence convergence (variable momentum).** If `h : ℕ → ℝ`
is bounded below and satisfies `h (k + 1) - h k ≤ α k * (h k - h (k - 1)) + δ k` for all `k ≥ 1`
with `0 ≤ α k ≤ a < 1` and a nonnegative summable sequence `δ`, then `h k` converges to a finite
real limit as `k → ∞`. -/
theorem exists_tendsto_of_sub_le_seq_mul_sub_add_summable
    {h α δ : ℕ → ℝ} {a : ℝ}
    (hbdd : BddBelow (Set.range h))
    (hα_nn : ∀ k, 0 ≤ α k) (hα_le : ∀ k, α k ≤ a) (ha₁ : a < 1)
    (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (hineq : ∀ k ≥ 1, h (k + 1) - h k ≤ α k * (h k - h (k - 1)) + δ k) :
    ∃ l : ℝ, Tendsto h atTop (𝓝 l) :=
  exists_tendsto_of_summable_posPart_sub hbdd
    (summable_posPart_sub_of_sub_le_seq_mul_sub_add_summable hα_nn hα_le ha₁ hδ_nn hδ_sum hineq)

/-- **Alvarez–Attouch positive-part increment summability (shifted-index form).** If `h : ℕ → ℝ`
satisfies `h (k + 2) - h (k + 1) ≤ a * (h (k + 1) - h k) + δ k` for all `k : ℕ` with `0 ≤ a < 1`
and a nonnegative summable sequence `δ`, then `k ↦ max 0 (h (k + 1) - h k)` is summable. -/
theorem summable_posPart_sub_of_sub_succ_le_mul_sub_add_summable
    {h δ : ℕ → ℝ} {a : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (hineq : ∀ k : ℕ, h (k + 2) - h (k + 1) ≤ a * (h (k + 1) - h k) + δ k) :
    Summable (fun k ↦ max 0 (h (k + 1) - h k)) :=
  summable_posPart_sub_of_posPart_rec ha₀ ha₁ hδ_nn hδ_sum fun k ↦ by
    linarith [hineq k, mul_le_mul_of_nonneg_left (le_max_right 0 (h (k + 1) - h k)) ha₀]

/-- **Alvarez–Attouch inertial scalar sequence convergence (shifted-index form).** If `h : ℕ → ℝ`
is bounded below and satisfies `h (k + 2) - h (k + 1) ≤ a * (h (k + 1) - h k) + δ k` for all
`k : ℕ` with `0 ≤ a < 1` and a nonnegative summable sequence `δ`, then `h k` converges to a finite
real limit as `k → ∞`. -/
theorem exists_tendsto_of_sub_succ_le_mul_sub_add_summable
    {h δ : ℕ → ℝ} {a : ℝ}
    (hbdd : BddBelow (Set.range h))
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (hineq : ∀ k : ℕ, h (k + 2) - h (k + 1) ≤ a * (h (k + 1) - h k) + δ k) :
    ∃ l : ℝ, Tendsto h atTop (𝓝 l) :=
  exists_tendsto_of_summable_posPart_sub hbdd
    (summable_posPart_sub_of_sub_succ_le_mul_sub_add_summable ha₀ ha₁ hδ_nn hδ_sum hineq)

/-- **Alvarez–Attouch positive-part increment summability.** If `h : ℕ → ℝ` satisfies
`h (k + 1) - h k ≤ a * (h k - h (k - 1)) + δ k` for all `k ≥ 1` with `0 ≤ a < 1` and a
nonnegative summable sequence `δ`, then `k ↦ max 0 (h (k + 1) - h k)` is summable. -/
theorem summable_posPart_sub_of_sub_le_mul_sub_add_summable
    {h δ : ℕ → ℝ} {a : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (hineq : ∀ k ≥ 1, h (k + 1) - h k ≤ a * (h k - h (k - 1)) + δ k) :
    Summable (fun k ↦ max 0 (h (k + 1) - h k)) :=
  summable_posPart_sub_of_sub_le_seq_mul_sub_add_summable (fun _ ↦ ha₀) (fun _ ↦ le_rfl) ha₁
    hδ_nn hδ_sum hineq

/-- **Alvarez–Attouch inertial scalar sequence convergence.** If `h : ℕ → ℝ` is bounded below and
satisfies `h (k + 1) - h k ≤ a * (h k - h (k - 1)) + δ k` for all `k ≥ 1` with `0 ≤ a < 1` and a
nonnegative summable sequence `δ`, then `h k` converges to a finite real limit as `k → ∞`. -/
theorem exists_tendsto_of_sub_le_mul_sub_add_summable
    {h δ : ℕ → ℝ} {a : ℝ}
    (hbdd : BddBelow (Set.range h))
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (hineq : ∀ k ≥ 1, h (k + 1) - h k ≤ a * (h k - h (k - 1)) + δ k) :
    ∃ l : ℝ, Tendsto h atTop (𝓝 l) :=
  exists_tendsto_of_summable_posPart_sub hbdd
    (summable_posPart_sub_of_sub_le_mul_sub_add_summable ha₀ ha₁ hδ_nn hδ_sum hineq)

/-- Nonnegative specialization of `exists_tendsto_of_sub_le_mul_sub_add_summable`: any nonnegative
sequence `h : ℕ → ℝ` satisfying `h (k + 1) - h k ≤ a * (h k - h (k - 1)) + δ k` for `k ≥ 1` with
`0 ≤ a < 1` and nonnegative summable `δ` converges to a finite real limit. -/
theorem exists_tendsto_of_nonneg_of_sub_le_mul_sub_add_summable
    {h δ : ℕ → ℝ} {a : ℝ}
    (h_nn : ∀ k, 0 ≤ h k)
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (hineq : ∀ k ≥ 1, h (k + 1) - h k ≤ a * (h k - h (k - 1)) + δ k) :
    ∃ l : ℝ, Tendsto h atTop (𝓝 l) :=
  exists_tendsto_of_sub_le_mul_sub_add_summable ⟨0, by rintro _ ⟨k, rfl⟩; exact h_nn k⟩
    ha₀ ha₁ hδ_nn hδ_sum hineq

end InertialScalar

/-! ### 3. Attouch–Goudou–Redont Second-Order Dissipative Differential Inequality -/

section SecondOrderDiffIneq

private lemma acOnInterval_of_hasDerivAt_Ici {f f' : ℝ → ℝ}
    (hd : ∀ t ≥ 0, HasDerivAt f (f' t) t) (hcont : ContinuousOn f' (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval f a b := by
  have hsub : uIcc a b ⊆ Ici 0 := by
    rw [uIcc_of_le hab]
    exact fun t ht ↦ ha.trans ht.1
  have hf_cont : ContinuousOn f (uIcc a b) := fun t ht ↦
    (hd t (hsub ht)).continuousAt.continuousWithinAt
  refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
    hf_cont countable_empty (fun t ht ↦ ?_) (hcont.mono hsub).intervalIntegrable
  rw [min_eq_left hab] at ht
  exact hd t (ha.trans ht.1.1.le)

private lemma acOnInterval_exp_mul (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (c * s)) a b :=
  ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
    (by fun_prop) countable_empty
    (fun s _ ↦ by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp)
    ((by fun_prop : Continuous (fun s : ℝ ↦ c * Real.exp (c * s))).intervalIntegrable a b)

/-- **Attouch–Goudou–Redont second-order dissipative differential inequality (almost-everywhere
form).** Let `h, h', g : ℝ → ℝ` and `α > 0`. Suppose `h` is bounded below on `[0, ∞)` with
derivative `h'` everywhere on `[0, ∞)`, `h'` is absolutely continuous on every compact interval
`[a, b] ⊆ [0, ∞)`, `g` is integrable on `[0, ∞)`, and `α * h' t + deriv h' t ≤ g t` almost
everywhere on `[0, ∞)`. Then `h t` converges to a finite real limit as `t → ∞`. -/
theorem exists_tendsto_of_ae_add_deriv_le_integrableOn
    {h h' g : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hbdd : BddBelow (h '' Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivAt h (h' t) t)
    (hac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval h' a b)
    (hg : IntegrableOn g (Ici 0))
    (hineq : ∀ᵐ t ∂volume.restrict (Ici 0), α * h' t + deriv h' t ≤ g t) :
    ∃ l : ℝ, Tendsto h atTop (𝓝 l) := by
  let G : ℝ → ℝ := fun s ↦ max (g s) 0
  have hG_nn (s : ℝ) : 0 ≤ G s := le_max_right _ _
  have hG : IntegrableOn G (Ici 0) :=
    hg.norm.mono' (hg.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (hG_nn s)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hh_ac (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : AbsolutelyContinuousOnInterval h a b := by
    have hsub : uIcc a b ⊆ Ici 0 := by
      rw [uIcc_of_le hab]
      exact fun t ht ↦ ha.trans ht.1
    have hf_cont : ContinuousOn h (uIcc a b) := fun t ht ↦
      (hderiv t (hsub ht)).continuousAt.continuousWithinAt
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
      hf_cont countable_empty (fun t ht ↦ ?_) (hac a b ha hab).continuousOn.intervalIntegrable
    rw [min_eq_left hab] at ht
    exact hderiv t (ha.trans ht.1.1.le)
  have hexpG_int {T : ℝ} (hT : 0 ≤ T) :
      IntervalIntegrable (fun s ↦ Real.exp (α * s) * G s) volume 0 T :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (hG.mono_set Icc_subset_Ici_self)).continuousOn_mul (by fun_prop)
  let J : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (α * s) * G s
  let I : ℝ → ℝ := fun t ↦ Real.exp (-α * t) * J t
  have hJ_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ J t :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ mul_nonneg (Real.exp_pos _).le (hG_nn s)
  have hI_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ I t :=
    mul_nonneg (Real.exp_pos _).le (hJ_nn ht)
  have hh'_le {t : ℝ} (ht : 0 ≤ t) : h' t ≤ h' 0 * Real.exp (-α * t) + I t := by
    have he_ac := acOnInterval_exp_mul α 0 t
    have hh'_ac := hac 0 t le_rfl ht
    have hq_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (α * s) * h' s) 0 t :=
      (he_ac.prodMk hh'_ac).comp_of_contDiffAt (φ := fun p : ℝ × ℝ ↦ p.1 * p.2)
        (fun _ _ ↦ contDiff_mul.contDiffAt)
    have hq_ae : ∀ᵐ s, s ∈ uIoc 0 t →
        HasDerivAt (fun u ↦ Real.exp (α * u) * h' u)
          (Real.exp (α * s) * (α * h' s + deriv h' s)) s := by
      filter_upwards [hh'_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hmem
      have he_d : HasDerivAt (fun u ↦ Real.exp (α * u)) (α * Real.exp (α * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul α).exp
      have hh'_d : HasDerivAt h' (deriv h' s) s := (hs (uIoc_subset_uIcc hmem)).hasDerivAt
      convert he_d.mul hh'_d using 1
      ring
    have hftc := hq_ac.integral_eq_sub_of_ae_hasDerivAt hq_ae
    simp only [mul_zero, Real.exp_zero, one_mul] at hftc
    have hae_le : ∀ᵐ s ∂volume.restrict (Icc 0 t),
        Real.exp (α * s) * (α * h' s + deriv h' s) ≤ Real.exp (α * s) * G s :=
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hineq).mono fun s hs ↦
        mul_le_mul_of_nonneg_left (hs.trans (le_max_left _ _)) (Real.exp_pos _).le
    have hint_le : Real.exp (α * t) * h' t - h' 0 ≤ J t := by
      rw [← hftc]
      exact intervalIntegral.integral_mono_ae_restrict ht
        (hq_ac.intervalIntegrable_of_ae_hasDerivAt hq_ae) (hexpG_int ht) hae_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (Real.exp_pos (-α * t)).le
    have hexp_cancel : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have hlhs : Real.exp (-α * t) * (Real.exp (α * t) * h' t - h' 0) =
        h' t - h' 0 * Real.exp (-α * t) := by
      calc Real.exp (-α * t) * (Real.exp (α * t) * h' t - h' 0)
          = (Real.exp (-α * t) * Real.exp (α * t)) * h' t - h' 0 * Real.exp (-α * t) := by ring
        _ = h' t - h' 0 * Real.exp (-α * t) := by rw [hexp_cancel, one_mul]
    rw [hlhs] at hmul
    dsimp only [I]
    linarith
  have hI_int_bound {T : ℝ} (hT : 0 ≤ T) :
      IntervalIntegrable I volume 0 T ∧
        ∫ t in (0 : ℝ)..T, I t ≤ α⁻¹ * ∫ t in Ici 0, G t := by
    have hJ_ac : AbsolutelyContinuousOnInterval J 0 T :=
      (hexpG_int hT).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have he_ac := acOnInterval_exp_mul (-α) 0 T
    have hI_cont : ContinuousOn I (uIcc 0 T) := he_ac.continuousOn.mul hJ_ac.continuousOn
    have hI_ii : IntervalIntegrable I volume 0 T := hI_cont.intervalIntegrable
    refine ⟨hI_ii, ?_⟩
    have he_ae : ∀ᵐ t, t ∈ uIoc 0 T →
        HasDerivAt (fun u ↦ Real.exp (-α * u)) (-α * Real.exp (-α * t)) t :=
      Eventually.of_forall fun t _ ↦ by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-α)).exp
    have hJ_ae : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt J (Real.exp (α * t) * G t) t := by
      filter_upwards [(hexpG_int hT).ae_hasDerivAt_integral] with t ht hmem
      exact ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
    have hibp := he_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hJ_ac he_ae hJ_ae
    have hlhs_eq : (∫ t in (0 : ℝ)..T, Real.exp (-α * t) * (Real.exp (α * t) * G t)) =
        ∫ t in (0 : ℝ)..T, G t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hc : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
        rw [← Real.exp_add]
        ring_nf
        exact Real.exp_zero
      calc Real.exp (-α * t) * (Real.exp (α * t) * G t)
          = (Real.exp (-α * t) * Real.exp (α * t)) * G t := by ring
        _ = G t := by rw [hc, one_mul]
    have hrhs_int : (∫ t in (0 : ℝ)..T, -α * Real.exp (-α * t) * J t) =
        -α * ∫ t in (0 : ℝ)..T, I t := by
      calc (∫ t in (0 : ℝ)..T, -α * Real.exp (-α * t) * J t)
          = ∫ t in (0 : ℝ)..T, -α * I t := by
              refine intervalIntegral.integral_congr fun t _ ↦ ?_
              dsimp only [I]
              ring
        _ = -α * ∫ t in (0 : ℝ)..T, I t := intervalIntegral.integral_const_mul (-α) I
    have hJ0 : J 0 = 0 := intervalIntegral.integral_same
    rw [hlhs_eq, hrhs_int, hJ0, mul_zero, sub_zero] at hibp
    have hG_le : ∫ t in (0 : ℝ)..T, G t ≤ ∫ t in Ici 0, G t := by
      rw [intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set hG (Eventually.of_forall hG_nn)
        (Eventually.of_forall fun _ hs ↦ hs.1.le)
    have hα_mul : α * ∫ t in (0 : ℝ)..T, I t ≤ ∫ t in Ici 0, G t := by
      dsimp only [I] at hibp
      linarith [hI_nn hT]
    exact (le_inv_mul_iff₀ hα).mpr hα_mul
  have hI_integrable : IntegrableOn I (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (α⁻¹ * ∫ t in Ici 0, G t) 0
      (b := fun n : ℕ ↦ (n : ℝ)) (l := atTop)
      (fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mp
        (hI_int_bound (Nat.cast_nonneg n)).1)
      tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnorm_eq : (∫ t in (0 : ℝ)..(n : ℝ), ‖I t‖) = ∫ t in (0 : ℝ)..(n : ℝ), I t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hn] at ht
      exact Real.norm_of_nonneg (hI_nn ht.1)
    rw [hnorm_eq]
    exact (hI_int_bound hn).2
  have hexp_integrable : IntegrableOn (fun t ↦ h' 0 * Real.exp (-α * t)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hexp : IntegrableOn (fun t ↦ Real.exp (-α * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0
    exact hexp.const_mul (h' 0)
  refine ODE.exists_tendsto_of_ae_deriv_le_integrableOn hh_ac hbdd
    (hexp_integrable.add hI_integrable) ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  exact Eventually.of_forall fun t ht ↦ by
    rw [(hderiv t ht).deriv]
    exact hh'_le ht

/-- `C¹`-derivative specialization of `exists_tendsto_of_ae_add_deriv_le_integrableOn`: if `h` is
bounded below on `[0, ∞)` with `ContDiffOn ℝ 1 h' (Ici 0)` and
`α * h' t + deriv h' t ≤ g t` almost everywhere on `[0, ∞)` for `α > 0` and integrable `g`, then
`h t` converges as `t → ∞`. -/
theorem exists_tendsto_of_contDiffOn_add_deriv_le_integrableOn
    {h h' g : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hbdd : BddBelow (h '' Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivAt h (h' t) t)
    (hh' : ContDiffOn ℝ 1 h' (Ici 0))
    (hg : IntegrableOn g (Ici 0))
    (hineq : ∀ᵐ t ∂volume.restrict (Ici 0), α * h' t + deriv h' t ≤ g t) :
    ∃ l : ℝ, Tendsto h atTop (𝓝 l) := by
  have hlip : LocallyLipschitzOn (Ici 0) h' := hh'.locallyLipschitzOn (convex_Ici 0)
  refine exists_tendsto_of_ae_add_deriv_le_integrableOn hα hbdd hderiv (fun a b ha hab ↦ ?_)
    hg hineq
  have hmap : MapsTo (id : ℝ → ℝ) (uIcc a b) (Ici 0) := by
    rw [uIcc_of_le hab]
    exact fun t ht ↦ ha.trans ht.1
  exact hlip.comp_absolutelyContinuousOnInterval hmap
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval

/-- Classical second-derivative specialization of `exists_tendsto_of_ae_add_deriv_le_integrableOn`:
if `h` is bounded below on `[0, ∞)`, `HasDerivAt h (h' t) t` and `HasDerivAt h' (h'' t) t` hold
for all `t ≥ 0` with `ContinuousOn h'' (Ici 0)`, `g` is integrable on `[0, ∞)`, and
`α * h' t + h'' t ≤ g t` holds for all `t ≥ 0` with `α > 0`, then `h t` converges as `t → ∞`. -/
theorem exists_tendsto_of_add_deriv_le_integrableOn
    {h h' h'' g : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hbdd : BddBelow (h '' Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivAt h (h' t) t)
    (hderiv' : ∀ t ≥ 0, HasDerivAt h' (h'' t) t)
    (hcont'' : ContinuousOn h'' (Ici 0))
    (hg : IntegrableOn g (Ici 0))
    (hineq : ∀ t ≥ 0, α * h' t + h'' t ≤ g t) :
    ∃ l : ℝ, Tendsto h atTop (𝓝 l) := by
  refine exists_tendsto_of_ae_add_deriv_le_integrableOn hα hbdd hderiv
    (fun a b ha hab ↦ acOnInterval_of_hasDerivAt_Ici hderiv' hcont'' ha hab) hg ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  exact Eventually.of_forall fun t ht ↦ by
    rw [(hderiv' t ht).deriv]
    exact hineq t ht

end SecondOrderDiffIneq

/-! ### 4. Sharpness and Examples -/

section Witnesses

/-- **Sharpness of `a < 1` in the Alvarez–Attouch inertial recurrence.** At the boundary parameter
`a = 1` with zero perturbation `δ = 0`, the harmonic partial sums
`h k = ∑ j ∈ Finset.range k, 1 / (j + 1)` are nonnegative (hence bounded below) and satisfy
`h (k + 1) - h k ≤ 1 * (h k - h (k - 1)) + 0` for every `k ≥ 1`, yet the positive-part increments
are not summable and `h` diverges to `+∞`. -/
theorem not_exists_tendsto_inertial_boundary_a_eq_one :
    let h : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1)
    (∀ k, 0 ≤ h k) ∧
      (∀ k ≥ 1, h (k + 1) - h k ≤ 1 * (h k - h (k - 1)) + 0) ∧
      ¬ Summable (fun k ↦ max 0 (h (k + 1) - h k)) ∧
      ¬ ∃ l : ℝ, Tendsto h atTop (𝓝 l) := by
  intro h
  have h_inc (k : ℕ) : h (k + 1) - h k = (1 : ℝ) / ((k : ℝ) + 1) := by
    dsimp only [h]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  refine ⟨fun k ↦ Finset.sum_nonneg fun j _ ↦ by positivity, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, h_inc (m + 1), h_inc m, one_mul, add_zero]
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · intro hsum
    have heq : (fun k : ℕ ↦ max 0 (h (k + 1) - h k)) = fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) := by
      ext k
      rw [h_inc k, max_eq_right (by positivity)]
    rw [heq] at hsum
    have hsum' : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using hsum
    exact Real.not_summable_one_div_natCast hsum'
  · rintro ⟨l, hl⟩
    have hatTop : Tendsto h atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
    exact not_tendsto_nhds_of_tendsto_atTop hatTop l hl

/-- **Sharpness of `0 < α` in the Attouch–Goudou–Redont differential inequality.** At the undamped
boundary `α = 0` with zero forcing `g = 0`, the logarithmic trajectory `h t = Real.log (t + 1)` is
nonnegative on `[0, ∞)` and satisfies `0 * h' t + h'' t ≤ 0` for all `t ≥ 0`, yet `h t` diverges
to `+∞` as `t → ∞`. -/
theorem not_exists_tendsto_diff_ineq_boundary_alpha_eq_zero :
    let h : ℝ → ℝ := fun t ↦ Real.log (t + 1)
    let h' : ℝ → ℝ := fun t ↦ (t + 1)⁻¹
    let h'' : ℝ → ℝ := fun t ↦ -((t + 1) ^ 2)⁻¹
    (∀ t ≥ 0, 0 ≤ h t) ∧
      (∀ t ≥ 0, HasDerivAt h (h' t) t) ∧
      (∀ t ≥ 0, HasDerivAt h' (h'' t) t) ∧
      (∀ t ≥ 0, 0 * h' t + h'' t ≤ 0) ∧
      ¬ ∃ l : ℝ, Tendsto h atTop (𝓝 l) := by
  intro h h' h''
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact Real.log_nonneg (by linarith)
  · intro t ht
    have hd : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
    simpa [h, h', one_div] using hd.log (by linarith)
  · intro t ht
    have hd : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
    simpa [h', h'', Function.comp_def] using
      (hasDerivAt_inv (by linarith : t + 1 ≠ 0)).comp t hd
  · intro t _
    dsimp only [h'']
    rw [zero_mul, zero_add, Left.neg_nonpos_iff]
    positivity
  · rintro ⟨l, hl⟩
    have hatTop : Tendsto h atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    exact not_tendsto_nhds_of_tendsto_atTop hatTop l hl

/-- **Hilbert-space trajectory example for continuous-time Opial convergence.** For any
initial vector `v₀` in a complete real inner product space `H`, the exponentially damped ray
`x t = Real.exp (-t) • v₀` satisfies all hypotheses of
`opial_tendsto_toWeakSpace_atTop_of_tendsto_norm_sub` with `S = {0}` and converges weakly (and in
norm) to the unique limit `0 ∈ S`. -/
theorem opial_tendsto_exp_neg_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (v₀ : H) :
    let x : ℝ → H := fun t ↦ Real.exp (-t) • v₀
    let S : Set H := {0}
    (∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t : ℝ ↦ ‖x t - z‖) atTop (𝓝 l)) ∧
      (∀ t_seq : ℕ → ℝ, Tendsto t_seq atTop atTop → ∀ z : H,
        Tendsto (fun k ↦ toWeakSpace ℝ H (x (t_seq k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) ∧
      ∃! x_star : H, x_star ∈ S ∧
        Tendsto (fun t : ℝ ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  intro x S
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hx_norm0 : Tendsto x atTop (𝓝 0) := by
    simpa [x, zero_smul] using hexp0.smul_const v₀
  have hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t : ℝ ↦ ‖x t - z‖) atTop (𝓝 l) := by
    rintro z (rfl : z = 0)
    refine ⟨0, ?_⟩
    simpa [sub_zero] using hx_norm0.norm
  have hcluster : ∀ t_seq : ℕ → ℝ, Tendsto t_seq atTop atTop → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (t_seq k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S := by
    intro t_seq ht_seq z hz
    have hx_weak0 : Tendsto (fun k ↦ toWeakSpace ℝ H (x (t_seq k)))
        atTop (𝓝 (toWeakSpace ℝ H 0)) :=
      ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp (hx_norm0.comp ht_seq)
    exact mem_singleton_iff.mpr ((toWeakSpace ℝ H).injective (tendsto_nhds_unique hz hx_weak0))
  exact ⟨hlim, hcluster,
    opial_tendsto_toWeakSpace_atTop_of_tendsto_norm_sub (singleton_nonempty 0) hlim hcluster⟩

end Witnesses

end Optimization
