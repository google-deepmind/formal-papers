/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Banach-Space Local Surjectivity (Graves' Theorem)

Local surjectivity and open-neighborhood image theorems for strictly Fréchet differentiable and
continuously differentiable maps between real Banach spaces, proven under standard Lean axioms:

1. **Graves' local surjectivity theorem**:
   - `LocalSurjectivity.exists_preimage_ball_of_hasStrictFDerivAt`: if `f : E → F` between real
     Banach spaces has a strict Fréchet derivative `f' : E →L[ℝ] F` at `x₀` that is surjective,
     then for every `r > 0` there exists `δ > 0` such that `Metric.ball (f x₀) δ` is contained
     in `f '' Metric.ball x₀ r`.
   - `LocalSurjectivity.exists_image_mem_nhds_of_hasStrictFDerivAt`: consequently `f` maps every
     neighborhood of `x₀` to a neighborhood of `f x₀`.
2. **Matching open neighborhoods and `C¹` specialization**:
   - `LocalSurjectivity.exists_open_nhds_image_eq_of_hasStrictFDerivAt`: when `f` is continuous on
     a set `V` and has a surjective strict Fréchet derivative at `x₀`, every open subset
     `V₀ ⊆ V` containing `x₀` contains an open neighborhood `V₁` of `x₀` whose image `f '' V₁` is
     an open neighborhood `W₁` of `f x₀`.
   - `LocalSurjectivity.exists_open_nhds_image_eq_of_contDiffOn`: specialization to `ContDiffOn ℝ 1`
     maps on an open set `V` with surjective `fderiv ℝ f x₀`.
3. **Non-vacuity and sharpness witnesses** on `ℝ`.

## Main declarations

* `LocalSurjectivity.exists_preimage_ball_of_hasStrictFDerivAt`
* `LocalSurjectivity.exists_image_mem_nhds_of_hasStrictFDerivAt`
* `LocalSurjectivity.exists_open_nhds_image_eq_of_hasStrictFDerivAt`
* `LocalSurjectivity.exists_open_nhds_image_eq_of_contDiffOn`
* `LocalSurjectivity.exists_localSurjectivity_real`
* `LocalSurjectivity.exists_not_localSurjectivity_zero_deriv`

## References

* Bernd Kolar, Markus Schöberl, *Linearized Controllability Analysis of Semilinear Partial
  Differential Equations*, arXiv:2005.12625 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace LocalSurjectivity

universe u v

section NormedSpace

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma exists_closedBall_strictFDeriv_bound
    {f : E → F} {f' : E →L[ℝ] F} {x₀ : E}
    (hf : HasStrictFDerivAt f f' x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ y₁ ∈ Metric.closedBall x₀ ρ, ∀ y₂ ∈ Metric.closedBall x₀ ρ,
      ‖f y₁ - f y₂ - f' (y₁ - y₂)‖ ≤ ε * ‖y₁ - y₂‖ := by
  have ho := (hasStrictFDerivAt_iff_isLittleO.mp hf).def hε
  rw [nhds_prod_eq] at ho
  rcases Filter.mem_prod_iff.mp ho with ⟨A, hA, B, hB, hAB⟩
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨min δ₁ δ₂ / 2, half_pos (lt_min hδ₁ hδ₂), fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have h1 : y₁ ∈ Metric.ball x₀ δ₁ := by
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hy₁
    linarith [min_le_left δ₁ δ₂, lt_min hδ₁ hδ₂]
  have h2 : y₂ ∈ Metric.ball x₀ δ₂ := by
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hy₂
    linarith [min_le_right δ₁ δ₂, lt_min hδ₁ hδ₂]
  exact hAB (Set.mk_mem_prod (hδ₁_sub h1) (hδ₂_sub h2))

end NormedSpace

section DomainComplete

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma exists_preimage_in_ball_of_bounds
    {f : E → F} {f' : E →L[ℝ] F} {x₀ : E}
    {C ρ r₀ : ℝ} (hC : 0 < C) (hr₀_le : r₀ ≤ ρ)
    (hinv : ∀ z : F, ∃ v : E, f' v = z ∧ ‖v‖ ≤ C * ‖z‖)
    (hlip : ∀ y₁ ∈ Metric.closedBall x₀ ρ, ∀ y₂ ∈ Metric.closedBall x₀ ρ,
      ‖f y₁ - f y₂ - f' (y₁ - y₂)‖ ≤ (2 * C)⁻¹ * ‖y₁ - y₂‖)
    {y : F} (hy : dist y (f x₀) < r₀ / (2 * C)) :
    ∃ x ∈ Metric.ball x₀ r₀, f x = y := by
  classical
  have hy_norm : ‖y - f x₀‖ < r₀ / (2 * C) := by
    simpa [dist_eq_norm] using hy
  have h2C_pos : 0 < 2 * C := by linarith
  have h2C_ne : 2 * C ≠ 0 := h2C_pos.ne'
  have h2C_bound : 2 * C * ‖y - f x₀‖ < r₀ := (lt_div_iff₀' h2C_pos).mp hy_norm
  let step : E → E := fun u ↦ u + Classical.choose (hinv (y - f u))
  let seq : ℕ → E := Nat.rec x₀ (fun _ u ↦ step u)
  have hseq_zero : seq 0 = x₀ := rfl
  have hseq_succ : ∀ n, seq (n + 1) = seq n + Classical.choose (hinv (y - f (seq n))) :=
    fun _ ↦ rfl
  have hv_eq : ∀ n, f' (Classical.choose (hinv (y - f (seq n)))) = y - f (seq n) :=
    fun n ↦ (Classical.choose_spec (hinv (y - f (seq n)))).1
  have hv_norm : ∀ n,
      ‖Classical.choose (hinv (y - f (seq n)))‖ ≤ C * ‖y - f (seq n)‖ :=
    fun n ↦ (Classical.choose_spec (hinv (y - f (seq n)))).2
  have hgeom_le : ∀ n,
      2 * C * (1 - (1 / 2 : ℝ) ^ n) * ‖y - f x₀‖ ≤ 2 * C * ‖y - f x₀‖ := by
    intro n
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    have h1 : 2 * C * (1 - (1 / 2 : ℝ) ^ n) ≤ 2 * C := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hmem_of_geom : ∀ n,
      dist (seq n) x₀ ≤ 2 * C * (1 - (1 / 2 : ℝ) ^ n) * ‖y - f x₀‖ →
      seq n ∈ Metric.closedBall x₀ ρ := by
    intro n hn
    rw [Metric.mem_closedBall]
    have h1 := hn.trans (hgeom_le n)
    linarith
  have hind : ∀ n,
      dist (seq n) x₀ ≤ 2 * C * (1 - (1 / 2 : ℝ) ^ n) * ‖y - f x₀‖ ∧
      ‖y - f (seq n)‖ ≤ (1 / 2 : ℝ) ^ n * ‖y - f x₀‖ := by
    intro n
    induction n with
    | zero =>
      simp [hseq_zero]
    | succ n ih =>
      rcases ih with ⟨hdist_n, hres_n⟩
      set v := Classical.choose (hinv (y - f (seq n)))
      have hv_bound : ‖v‖ ≤ C * ((1 / 2 : ℝ) ^ n * ‖y - f x₀‖) :=
        (hv_norm n).trans (mul_le_mul_of_nonneg_left hres_n hC.le)
      have hdist_step : dist (seq (n + 1)) (seq n) ≤ C * ((1 / 2 : ℝ) ^ n * ‖y - f x₀‖) := by
        rw [hseq_succ, dist_eq_norm, add_sub_cancel_left]
        exact hv_bound
      have hdist_succ :
          dist (seq (n + 1)) x₀ ≤ 2 * C * (1 - (1 / 2 : ℝ) ^ (n + 1)) * ‖y - f x₀‖ := by
        calc
          dist (seq (n + 1)) x₀ ≤ dist (seq (n + 1)) (seq n) + dist (seq n) x₀ :=
            dist_triangle _ _ _
          _ ≤ C * ((1 / 2 : ℝ) ^ n * ‖y - f x₀‖) +
                2 * C * (1 - (1 / 2 : ℝ) ^ n) * ‖y - f x₀‖ := add_le_add hdist_step hdist_n
          _ = 2 * C * (1 - (1 / 2 : ℝ) ^ (n + 1)) * ‖y - f x₀‖ := by ring
      refine ⟨hdist_succ, ?_⟩
      have hmem_n : seq n ∈ Metric.closedBall x₀ ρ := hmem_of_geom n hdist_n
      have hmem_succ : seq (n + 1) ∈ Metric.closedBall x₀ ρ := hmem_of_geom (n + 1) hdist_succ
      have hsub_eq : seq (n + 1) - seq n = v := by
        rw [hseq_succ, add_sub_cancel_left]
      have hdiff_eq :
          ‖y - f (seq (n + 1))‖ = ‖f (seq (n + 1)) - f (seq n) - f' (seq (n + 1) - seq n)‖ := by
        rw [hsub_eq, hv_eq n, ← norm_neg]
        congr 1
        abel
      calc
        ‖y - f (seq (n + 1))‖ = ‖f (seq (n + 1)) - f (seq n) - f' (seq (n + 1) - seq n)‖ :=
          hdiff_eq
        _ ≤ (2 * C)⁻¹ * ‖seq (n + 1) - seq n‖ := hlip _ hmem_succ _ hmem_n
        _ = (2 * C)⁻¹ * ‖v‖ := by rw [hsub_eq]
        _ ≤ (2 * C)⁻¹ * (C * ((1 / 2 : ℝ) ^ n * ‖y - f x₀‖)) :=
          mul_le_mul_of_nonneg_left hv_bound (by positivity)
        _ = (1 / 2 : ℝ) ^ (n + 1) * ‖y - f x₀‖ := by
          field_simp [h2C_ne]
          ring
  have hcauchy : CauchySeq seq := by
    refine cauchySeq_of_le_geometric_two (C := 2 * C * ‖y - f x₀‖) fun n ↦ ?_
    rw [dist_comm]
    calc
      dist (seq (n + 1)) (seq n) = ‖Classical.choose (hinv (y - f (seq n)))‖ := by
        rw [hseq_succ, dist_eq_norm, add_sub_cancel_left]
      _ ≤ C * ‖y - f (seq n)‖ := hv_norm n
      _ ≤ C * ((1 / 2 : ℝ) ^ n * ‖y - f x₀‖) :=
        mul_le_mul_of_nonneg_left (hind n).2 hC.le
      _ = 2 * C * ‖y - f x₀‖ / 2 / 2 ^ n := by
        field_simp [pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)]
        rw [mul_right_comm, ← mul_pow]
        norm_num
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_dist : dist x x₀ ≤ 2 * C * ‖y - f x₀‖ :=
    le_of_tendsto (hx_lim.dist tendsto_const_nhds)
      (Eventually.of_forall fun n ↦ (hind n).1.trans (hgeom_le n))
  have hx_ball : x ∈ Metric.ball x₀ r₀ := by
    rw [Metric.mem_ball]
    linarith
  have hx_ρ : x ∈ Metric.closedBall x₀ ρ := by
    rw [Metric.mem_closedBall]
    linarith
  have hf_lim : Tendsto (fun n ↦ f (seq n)) atTop (𝓝 (f x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim_zero :
        Tendsto (fun n ↦ ((2 * C)⁻¹ + ‖f'‖) * dist (seq n) x) atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.mp hx_lim).const_mul ((2 * C)⁻¹ + ‖f'‖)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlim_zero
    have hmem_n : seq n ∈ Metric.closedBall x₀ ρ := hmem_of_geom n (hind n).1
    rw [dist_eq_norm]
    calc
      ‖f (seq n) - f x‖ = ‖(f (seq n) - f x - f' (seq n - x)) + f' (seq n - x)‖ := by
        congr 1; abel
      _ ≤ ‖f (seq n) - f x - f' (seq n - x)‖ + ‖f' (seq n - x)‖ := norm_add_le _ _
      _ ≤ (2 * C)⁻¹ * ‖seq n - x‖ + ‖f'‖ * ‖seq n - x‖ :=
        add_le_add (hlip _ hmem_n _ hx_ρ) (f'.le_opNorm _)
      _ = ((2 * C)⁻¹ + ‖f'‖) * dist (seq n) x := by
        rw [dist_eq_norm]; ring
  have hy_lim : Tendsto (fun n ↦ f (seq n)) atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hpow_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hgeom : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * ‖y - f x₀‖) atTop (𝓝 0) := by
      simpa using hpow_lim.mul_const ‖y - f x₀‖
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hgeom
    rw [dist_comm, dist_eq_norm]
    exact (hind n).2
  exact ⟨x, hx_ball, tendsto_nhds_unique hf_lim hy_lim⟩

end DomainComplete

section Banach

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Banach-space local surjectivity theorem (Graves' theorem)**: if `f : E → F` between real
Banach spaces has a surjective strict Fréchet derivative `f' : E →L[ℝ] F` at `x₀`, then for every
`r > 0` there exists `δ > 0` such that `Metric.ball (f x₀) δ ⊆ f '' Metric.ball x₀ r`. -/
theorem exists_preimage_ball_of_hasStrictFDerivAt
    {f : E → F} {f' : E →L[ℝ] F} {x₀ : E}
    (hf : HasStrictFDerivAt f f' x₀) (hsurj : Function.Surjective f')
    {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, Metric.ball (f x₀) δ ⊆ f '' Metric.ball x₀ r := by
  obtain ⟨C, hC, hinv⟩ := f'.exists_preimage_norm_le hsurj
  obtain ⟨ρ, hρ, hlip⟩ :=
    exists_closedBall_strictFDeriv_bound hf (ε := (2 * C)⁻¹) (inv_pos.mpr (by linarith))
  set r₀ := min r ρ
  have hr₀_pos : 0 < r₀ := lt_min hr hρ
  refine ⟨r₀ / (2 * C), div_pos hr₀_pos (by linarith), fun y hy ↦ ?_⟩
  rw [Metric.mem_ball] at hy
  obtain ⟨x, hx_ball, hfx⟩ :=
    exists_preimage_in_ball_of_bounds hC (min_le_right r ρ) hinv hlip hy
  exact ⟨x, Metric.ball_subset_ball (min_le_left r ρ) hx_ball, hfx⟩

/-- If `f : E → F` between real Banach spaces has a surjective strict Fréchet derivative at `x₀`,
then `f` maps every neighborhood of `x₀` to a neighborhood of `f x₀`. -/
theorem exists_image_mem_nhds_of_hasStrictFDerivAt
    {f : E → F} {f' : E →L[ℝ] F} {x₀ : E}
    (hf : HasStrictFDerivAt f f' x₀) (hsurj : Function.Surjective f')
    {U : Set E} (hU : U ∈ 𝓝 x₀) :
    f '' U ∈ 𝓝 (f x₀) := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ, hδ, hδ_sub⟩ := exists_preimage_ball_of_hasStrictFDerivAt hf hsurj hr
  exact Filter.mem_of_superset (Metric.ball_mem_nhds (f x₀) hδ)
    (hδ_sub.trans (Set.image_mono hrU))

/-- **Open-neighborhood image theorem at a point of strict differentiability**: if `f : E → F`
between real Banach spaces is continuous on `V` and has a surjective strict Fréchet derivative
`f'` at `x₀`, then every open subset `V₀ ⊆ V` containing `x₀` contains an open neighborhood `V₁`
of `x₀` whose image `f '' V₁` is an open neighborhood `W₁` of `f x₀`. -/
theorem exists_open_nhds_image_eq_of_hasStrictFDerivAt
    {f : E → F} {f' : E →L[ℝ] F} {x₀ : E} {V V₀ : Set E}
    (hfcont : ContinuousOn f V)
    (hf : HasStrictFDerivAt f f' x₀) (hsurj : Function.Surjective f')
    (hV₀ : IsOpen V₀) (hV₀_sub : V₀ ⊆ V) (hx₀V₀ : x₀ ∈ V₀) :
    ∃ (V₁ : Set E) (W₁ : Set F),
      IsOpen V₁ ∧ x₀ ∈ V₁ ∧ V₁ ⊆ V₀ ∧ IsOpen W₁ ∧ f x₀ ∈ W₁ ∧ f '' V₁ = W₁ := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hV₀ x₀ hx₀V₀
  obtain ⟨δ, hδ, hδ_sub⟩ := exists_preimage_ball_of_hasStrictFDerivAt hf hsurj hr
  let W₁ : Set F := Metric.ball (f x₀) δ
  let V₁ : Set E := Metric.ball x₀ r ∩ f ⁻¹' W₁
  have hball_sub_V : Metric.ball x₀ r ⊆ V := hr_sub.trans hV₀_sub
  have hfcont_ball : ContinuousOn f (Metric.ball x₀ r) := hfcont.mono hball_sub_V
  have hV₁_open : IsOpen V₁ :=
    hfcont_ball.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
  have hx₀V₁ : x₀ ∈ V₁ := ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hδ⟩
  have hV₁_sub : V₁ ⊆ V₀ := Set.inter_subset_left.trans hr_sub
  have hW₁_open : IsOpen W₁ := Metric.isOpen_ball
  have hfx₀W₁ : f x₀ ∈ W₁ := Metric.mem_ball_self hδ
  have himg : f '' V₁ = W₁ := by
    ext y
    constructor
    · rintro ⟨x, ⟨_, hfx⟩, rfl⟩
      exact hfx
    · intro hy
      obtain ⟨x, hx_ball, rfl⟩ := hδ_sub hy
      exact ⟨x, ⟨hx_ball, hy⟩, rfl⟩
  exact ⟨V₁, W₁, hV₁_open, hx₀V₁, hV₁_sub, hW₁_open, hfx₀W₁, himg⟩

/-- **Open-neighborhood image theorem for `C¹` maps**: if `f : E → F` between real Banach spaces
is `C¹` on an open neighborhood `V` of `x₀` with surjective Fréchet derivative `fderiv ℝ f x₀`,
then every open subset `V₀ ⊆ V` containing `x₀` contains an open neighborhood `V₁` of `x₀` whose
image `f '' V₁` is an open neighborhood `W₁` of `f x₀`. -/
theorem exists_open_nhds_image_eq_of_contDiffOn
    {f : E → F} {x₀ : E} {V V₀ : Set E}
    (hV : IsOpen V) (hx₀ : x₀ ∈ V) (hf : ContDiffOn ℝ 1 f V)
    (hsurj : Function.Surjective (fderiv ℝ f x₀))
    (hV₀ : IsOpen V₀) (hV₀_sub : V₀ ⊆ V) (hx₀V₀ : x₀ ∈ V₀) :
    ∃ (V₁ : Set E) (W₁ : Set F),
      IsOpen V₁ ∧ x₀ ∈ V₁ ∧ V₁ ⊆ V₀ ∧ IsOpen W₁ ∧ f x₀ ∈ W₁ ∧ f '' V₁ = W₁ := by
  have hf_strict : HasStrictFDerivAt f (fderiv ℝ f x₀) x₀ :=
    (hf.contDiffAt (hV.mem_nhds hx₀)).hasStrictFDerivAt_fderiv one_ne_zero
  exact exists_open_nhds_image_eq_of_hasStrictFDerivAt
    hf.continuousOn hf_strict hsurj hV₀ hV₀_sub hx₀V₀

end Banach

section Witnesses

/-- Positive witness on `ℝ`: the nonlinear smooth map `x ↦ x + x * x` (which fails global
surjectivity) is strictly differentiable at `0` with derivative `id`, hence locally surjective. -/
theorem exists_localSurjectivity_real :
    ∃ (f : ℝ → ℝ) (x₀ : ℝ), f x₀ = 0 ∧
      ∀ r > 0, ∃ δ > 0, Metric.ball (0 : ℝ) δ ⊆ f '' Metric.ball x₀ r := by
  refine ⟨fun x : ℝ ↦ x + x * x, 0, by norm_num, fun r hr ↦ ?_⟩
  have hid : HasStrictFDerivAt (fun x : ℝ ↦ x) (ContinuousLinearMap.id ℝ ℝ) 0 :=
    hasStrictFDerivAt_id (0 : ℝ)
  have hsq : HasStrictFDerivAt (fun x : ℝ ↦ x * x)
      ((0 : ℝ) • ContinuousLinearMap.id ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 := by
    simpa [Pi.mul_def] using hid.mul hid
  have hf : HasStrictFDerivAt (fun x : ℝ ↦ x + x * x) (ContinuousLinearMap.id ℝ ℝ) 0 := by
    simpa [Pi.add_def] using hid.add hsq
  have hsurj : Function.Surjective (ContinuousLinearMap.id ℝ ℝ) := Function.surjective_id
  simpa using exists_preimage_ball_of_hasStrictFDerivAt hf hsurj hr

/-- Negative sharpness witness on `ℝ`: `x ↦ x * x` is smooth with `f 0 = 0` and vanishing
derivative at `0`, and fails local surjectivity around `0`. -/
theorem exists_not_localSurjectivity_zero_deriv :
    ∃ (f : ℝ → ℝ) (x₀ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f ∧ f x₀ = 0 ∧ fderiv ℝ f x₀ = 0 ∧
      ∀ r > 0, ∀ δ > 0, ¬ (Metric.ball (0 : ℝ) δ ⊆ f '' Metric.ball x₀ r) := by
  refine ⟨fun x : ℝ ↦ x * x, 0,
    (contDiff_id (𝕜 := ℝ) (E := ℝ)).mul (contDiff_id (𝕜 := ℝ) (E := ℝ)), by norm_num, ?_,
    fun r _ δ hδ hsub ↦ ?_⟩
  · have hid : HasFDerivAt (fun x : ℝ ↦ x) (ContinuousLinearMap.id ℝ ℝ) 0 :=
      hasFDerivAt_id (0 : ℝ)
    have hmul : HasFDerivAt (fun x : ℝ ↦ x * x)
        ((0 : ℝ) • ContinuousLinearMap.id ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 := by
      simpa [Pi.mul_def] using hid.mul hid
    simpa using hmul.fderiv
  · have hmem : -(δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
    obtain ⟨x, _, hfx⟩ := hsub hmem
    have hsq : 0 ≤ x * x := mul_self_nonneg x
    linarith

end Witnesses

end LocalSurjectivity
