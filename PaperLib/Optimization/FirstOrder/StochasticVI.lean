/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Positivity

/-!
# Stochastic Projected Variational Inequalities and Sublinear $O(1/k)$ Convergence

Deterministic harmonic recurrence bounds, one-step Euclidean projection inequalities, coercivity
domain-diameter bounds, and $O(1/k)$ mean-squared error convergence for stochastic projected
variational inequality methods on strongly monotone operators:

1. **Harmonic sublinear scalar recurrence (`Optimization.harmonic_sublinear_recurrence`)**: any real
   sequence `(d_k)` with `d 0 ≤ S` (`0 ≤ S`) and
   `d (k + 1) ≤ (1 - 2 / (k + 2)) * d k + S / (k + 2) ^ 2` satisfies `d k ≤ S / (k + 1)` for all
   `k : ℕ`.
2. **Projected VI step and Euclidean expansion (`Optimization.stochasticVIStep`,
   `Optimization.norm_hilbertProjection_sub_smul_sq_le`)**: metric projection step
   `P_K(z - γ • g)`, feasibility, fixed-point characterization on variational inequality solutions,
   and the one-step squared-distance inequality
   `‖P_K(z - γ • g) - zStar‖ ^ 2 ≤ ‖z - zStar‖ ^ 2 - 2 * γ * ⟪g, z - zStar⟫ + γ ^ 2 * ‖g‖ ^ 2`.
3. **Coercivity / initial-distance bounds (`Optimization.norm_sub_le_of_stronglyMonotone_zero`,
   `Optimization.norm_sub_le_two_mul_div_of_stronglyMonotone`)**: if `G` is `κ`-strongly monotone
   (`0 < κ`) on `K` with `zStar ∈ K`, `G zStar = 0`, and `∀ z ∈ K, ‖G z‖ ≤ M`, then
   `‖z - zStar‖ ≤ M / κ` and `(1 / 2) * ‖z - zStar‖ ^ 2 ≤ M ^ 2 / (2 * κ ^ 2)` for all `z ∈ K`,
   specializing for `M = 2 * C` (`0 ≤ C`) to `2 * C / κ` and `2 * C ^ 2 / κ ^ 2`.
4. **Stochastic projected VI $O(1/k)$ convergence (`Optimization.stochasticProjectedVI_half_mse_le`,
   `Optimization.stochasticProjectedVI_mse_le`)**: under step sizes `γ_k = 1 / (κ * (k + 2))`,
   unbiased inner-product expectations, and second-moment bound `𝔼[‖g_k‖ ^ 2] ≤ 4 * C ^ 2`, the
   iterates satisfy `𝔼[‖z_k - zStar‖ ^ 2] ≤ 4 * C ^ 2 / (κ ^ 2 * (k + 1))` for all `k : ℕ`.
5. **Non-vacuity and sharpness witnesses**: an explicit witness on `K = Set.Icc (-1 : ℝ) 1` with
   `G z = z`, `zStar = 0`, `C = 1 / 2`, `κ = 1`, and `P = Measure.dirac ()`, together with a
   monotone non-strongly-monotone counterexample (`G = 0`) remaining at distance `1`.

## Main declarations

- **Harmonic recurrence**: `Optimization.harmonic_sublinear_recurrence`.
- **Projected VI step & Euclidean expansion**: `Optimization.stochasticVIStep`,
  `Optimization.stochasticVIStep_def`, `Optimization.stochasticVIStep_mem`,
  `Optimization.stochasticVIStep_eq_self`, `Optimization.stochasticVIStep_zero_step`,
  `Optimization.stochasticVIStep_eq_self_iff`,
  `Optimization.norm_hilbertProjection_sub_smul_sq_le`,
  `Optimization.norm_stochasticVIStep_sub_sq_le`.
- **Coercivity bounds**: `Optimization.norm_sub_le_of_stronglyMonotone_zero`,
  `Optimization.half_norm_sub_sq_le_of_stronglyMonotone_zero`,
  `Optimization.norm_sub_le_two_mul_div_of_stronglyMonotone`,
  `Optimization.half_norm_sub_sq_le_two_mul_div_of_stronglyMonotone`.
- **Stochastic VI convergence**: `Optimization.stochasticProjectedVI_half_mse_le`,
  `Optimization.stochasticProjectedVI_mse_le`.
- **Witnesses**: `Optimization.exists_stochasticProjectedVI_witness`,
  `Optimization.exists_stochasticVIStep_not_tendsto_of_not_stronglyMonotone`.

## References

* Xiuyuan Cheng, Tingnan Gong, Yao Xie, *Point processes with event time uncertainty*,
  arXiv:2411.02694 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

open MeasureTheory Filter
open scoped Topology

/-! ### 1. Harmonic sublinear scalar recurrence -/

section ScalarRecurrence

private lemma one_sub_two_div_add_two_eq (k : ℕ) :
    1 - 2 / ((k : ℝ) + 2) = (k : ℝ) / ((k : ℝ) + 2) := by
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma one_sub_two_div_add_two_nonneg (k : ℕ) :
    0 ≤ 1 - 2 / ((k : ℝ) + 2) := by
  rw [one_sub_two_div_add_two_eq]
  positivity

/-- Harmonic sublinear scalar recurrence: if `0 ≤ S`, `d 0 ≤ S`, and
`d (k + 1) ≤ (1 - 2 / (k + 2)) * d k + S / (k + 2) ^ 2` for all `k : ℕ`, then
`d k ≤ S / (k + 1)` for all `k : ℕ`. -/
theorem harmonic_sublinear_recurrence {d : ℕ → ℝ} {S : ℝ} (hS : 0 ≤ S) (hd0 : d 0 ≤ S)
    (hstep : ∀ k : ℕ, d (k + 1) ≤ (1 - 2 / ((k : ℝ) + 2)) * d k + S / ((k : ℝ) + 2) ^ 2) :
    ∀ k : ℕ, d k ≤ S / ((k : ℝ) + 1) := by
  intro k
  induction k with
  | zero => simpa using hd0
  | succ k ih =>
    have hmul : (1 - 2 / ((k : ℝ) + 2)) * d k ≤
        (1 - 2 / ((k : ℝ) + 2)) * (S / ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left ih (one_sub_two_div_add_two_nonneg k)
    have hrhs : (1 - 2 / ((k : ℝ) + 2)) * (S / ((k : ℝ) + 1)) + S / ((k : ℝ) + 2) ^ 2 ≤
        S / ((k : ℝ) + 2) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hid : S / ((k : ℝ) + 2) -
          ((1 - 2 / ((k : ℝ) + 2)) * (S / ((k : ℝ) + 1)) + S / ((k : ℝ) + 2) ^ 2) =
          S / (((k : ℝ) + 1) * ((k : ℝ) + 2) ^ 2) := by
        field_simp
        ring
      have hpos : 0 ≤ S / (((k : ℝ) + 1) * ((k : ℝ) + 2) ^ 2) := by positivity
      linarith
    have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast]
    exact (hstep k).trans (by linarith)

end ScalarRecurrence

/-! ### 2. Projected VI step and one-step Euclidean expansion -/

section ProjectedVIStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single projected stochastic variational inequality update `P_K(z - γ • g)` onto a nonempty
complete convex subset `K` of a real inner product space `E`. -/
noncomputable def stochasticVIStep (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℝ) (z g : E) : E :=
  GameTheory.hilbertProjection K hne hcomp hconv (z - γ • g)

/-- Definitional unfolding of `Optimization.stochasticVIStep`. -/
theorem stochasticVIStep_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℝ) (z g : E) :
    stochasticVIStep K hne hcomp hconv γ z g =
      GameTheory.hilbertProjection K hne hcomp hconv (z - γ • g) :=
  rfl

/-- Every output of `Optimization.stochasticVIStep` belongs to the constraint set `K`. -/
theorem stochasticVIStep_mem (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℝ) (z g : E) :
    stochasticVIStep K hne hcomp hconv γ z g ∈ K :=
  GameTheory.hilbertProjection_mem K hne hcomp hconv (z - γ • g)

/-- A projected VI step at `z ∈ K` with zero direction `g = 0` leaves `z` unchanged. -/
@[simp]
theorem stochasticVIStep_eq_self {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (γ : ℝ) {z : E} (hz : z ∈ K) :
    stochasticVIStep K hne hcomp hconv γ z 0 = z := by
  rw [stochasticVIStep_def, smul_zero, sub_zero,
    GameTheory.hilbertProjection_eq_self hne hcomp hconv hz]

/-- A projected VI step at `z ∈ K` with zero step size `γ = 0` leaves `z` unchanged. -/
@[simp]
theorem stochasticVIStep_zero_step {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {z : E} (hz : z ∈ K) (g : E) :
    stochasticVIStep K hne hcomp hconv 0 z g = z := by
  rw [stochasticVIStep_def, zero_smul, sub_zero,
    GameTheory.hilbertProjection_eq_self hne hcomp hconv hz]

/-- Fixed-point characterization of `Optimization.stochasticVIStep`: for `0 < γ`,
`stochasticVIStep K hne hcomp hconv γ z (G z) = z` iff `z` solves `VI(K, G)`. -/
theorem stochasticVIStep_eq_self_iff {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {γ : ℝ} (hγ : 0 < γ) {z : E} :
    stochasticVIStep K hne hcomp hconv γ z (G z) = z ↔
      GameTheory.IsVariationalInequalitySol K G z :=
  (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv hγ).symm

/-- One-step Euclidean projection expansion: for any `zStar ∈ K`, `z, g : E`, and `γ : ℝ`,
`‖P_K(z - γ • g) - zStar‖ ^ 2 ≤ ‖z - zStar‖ ^ 2 - 2 * γ * ⟪g, z - zStar⟫ + γ ^ 2 * ‖g‖ ^ 2`. -/
theorem norm_hilbertProjection_sub_smul_sq_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {zStar : E} (hzStar : zStar ∈ K) (z g : E) (γ : ℝ) :
    ‖GameTheory.hilbertProjection K hne hcomp hconv (z - γ • g) - zStar‖ ^ 2 ≤
      ‖z - zStar‖ ^ 2 - 2 * γ * inner ℝ g (z - zStar) + γ ^ 2 * ‖g‖ ^ 2 := by
  have hproj_zStar : GameTheory.hilbertProjection K hne hcomp hconv zStar = zStar :=
    GameTheory.hilbertProjection_eq_self hne hcomp hconv hzStar
  have hnonexp : ‖GameTheory.hilbertProjection K hne hcomp hconv (z - γ • g) - zStar‖ ≤
      ‖(z - zStar) - γ • g‖ := by
    have h1 := (GameTheory.lipschitzWith_one_hilbertProjection K hne hcomp hconv).dist_le_mul
      (z - γ • g) zStar
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, hproj_zStar] at h1
    have hrew : (z - γ • g) - zStar = (z - zStar) - γ • g := by abel
    rwa [hrew] at h1
  have hsq : ‖GameTheory.hilbertProjection K hne hcomp hconv (z - γ • g) - zStar‖ ^ 2 ≤
      ‖(z - zStar) - γ • g‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
  have hexp : ‖(z - zStar) - γ • g‖ ^ 2 =
      ‖z - zStar‖ ^ 2 - 2 * γ * inner ℝ g (z - zStar) + γ ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (z - zStar) g, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  linarith

/-- One-step Euclidean expansion expressed in terms of `Optimization.stochasticVIStep`. -/
theorem norm_stochasticVIStep_sub_sq_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {zStar : E} (hzStar : zStar ∈ K) (γ : ℝ) (z g : E) :
    ‖stochasticVIStep K hne hcomp hconv γ z g - zStar‖ ^ 2 ≤
      ‖z - zStar‖ ^ 2 - 2 * γ * inner ℝ g (z - zStar) + γ ^ 2 * ‖g‖ ^ 2 :=
  norm_hilbertProjection_sub_smul_sq_le hne hcomp hconv hzStar z g γ

end ProjectedVIStep

/-! ### 3. Coercivity and initial-distance bounds -/

section CoercivityBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sub_le_of_stronglyMonotone_zero_of_nonneg {K : Set E} {κ M : ℝ} {G : E → E}
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K κ G) (hκ : 0 < κ)
    {zStar : E} (hzStar : zStar ∈ K) (hG0 : G zStar = 0) (hM : 0 ≤ M)
    (hbound : ∀ z ∈ K, ‖G z‖ ≤ M) :
    ∀ z ∈ K, ‖z - zStar‖ ≤ M / κ := by
  intro z hz
  rcases eq_or_lt_of_le (norm_nonneg (z - zStar)) with hzero | hpos
  · rw [← hzero]
    exact div_nonneg hM hκ.le
  · have hstr := hstrong z hz zStar hzStar
    rw [hG0, sub_zero] at hstr
    have hcs : inner ℝ (G z) (z - zStar) ≤ ‖G z‖ * ‖z - zStar‖ := real_inner_le_norm _ _
    have hmul_bound : ‖G z‖ * ‖z - zStar‖ ≤ M * ‖z - zStar‖ :=
      mul_le_mul_of_nonneg_right (hbound z hz) hpos.le
    have hκ_norm : κ * ‖z - zStar‖ ≤ M := by
      have hsq_le : (κ * ‖z - zStar‖) * ‖z - zStar‖ ≤ M * ‖z - zStar‖ := by
        calc (κ * ‖z - zStar‖) * ‖z - zStar‖
            = κ * ‖z - zStar‖ ^ 2 := by ring
          _ ≤ M * ‖z - zStar‖ := hstr.trans (hcs.trans hmul_bound)
      exact le_of_mul_le_mul_right hsq_le hpos
    exact (le_div_iff₀ hκ).mpr (by linarith)

/-- Coercivity / initial-distance norm bound: if `G` is `κ`-strongly monotone (`0 < κ`) on `K`,
`zStar ∈ K` satisfies `G zStar = 0`, and `‖G z‖ ≤ M` for all `z ∈ K`, then `‖z - zStar‖ ≤ M / κ`
for every `z ∈ K`. -/
theorem norm_sub_le_of_stronglyMonotone_zero {K : Set E} {κ M : ℝ} {G : E → E}
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K κ G) (hκ : 0 < κ)
    {zStar : E} (hzStar : zStar ∈ K) (hG0 : G zStar = 0)
    (hbound : ∀ z ∈ K, ‖G z‖ ≤ M) :
    ∀ z ∈ K, ‖z - zStar‖ ≤ M / κ :=
  norm_sub_le_of_stronglyMonotone_zero_of_nonneg hstrong hκ hzStar hG0
    ((norm_nonneg (G zStar)).trans (hbound zStar hzStar)) hbound

/-- Coercivity half-squared norm bound: under the hypotheses of
`Optimization.norm_sub_le_of_stronglyMonotone_zero`,
`(1 / 2) * ‖z - zStar‖ ^ 2 ≤ M ^ 2 / (2 * κ ^ 2)` for every `z ∈ K`. -/
theorem half_norm_sub_sq_le_of_stronglyMonotone_zero {K : Set E} {κ M : ℝ} {G : E → E}
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K κ G) (hκ : 0 < κ)
    {zStar : E} (hzStar : zStar ∈ K) (hG0 : G zStar = 0)
    (hbound : ∀ z ∈ K, ‖G z‖ ≤ M) :
    ∀ z ∈ K, (1 / 2 : ℝ) * ‖z - zStar‖ ^ 2 ≤ M ^ 2 / (2 * κ ^ 2) := by
  intro z hz
  have hnorm := norm_sub_le_of_stronglyMonotone_zero hstrong hκ hzStar hG0 hbound z hz
  have hsq : ‖z - zStar‖ ^ 2 ≤ (M / κ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hid : (1 / 2 : ℝ) * (M / κ) ^ 2 = M ^ 2 / (2 * κ ^ 2) := by ring
  linarith

/-- Specialization of `Optimization.norm_sub_le_of_stronglyMonotone_zero` to `M = 2 * C` (`0 ≤ C`):
`‖z - zStar‖ ≤ 2 * C / κ` for all `z ∈ K`. -/
theorem norm_sub_le_two_mul_div_of_stronglyMonotone {K : Set E} {κ C : ℝ} {G : E → E}
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K κ G) (hκ : 0 < κ)
    {zStar : E} (hzStar : zStar ∈ K) (hG0 : G zStar = 0) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ K, ‖G z‖ ≤ 2 * C) :
    ∀ z ∈ K, ‖z - zStar‖ ≤ 2 * C / κ :=
  norm_sub_le_of_stronglyMonotone_zero_of_nonneg hstrong hκ hzStar hG0
    (mul_nonneg zero_le_two hC) hbound

/-- Specialization of `Optimization.half_norm_sub_sq_le_of_stronglyMonotone_zero` to `M = 2 * C`
(`0 ≤ C`): `(1 / 2) * ‖z - zStar‖ ^ 2 ≤ 2 * C ^ 2 / κ ^ 2` for all `z ∈ K`. -/
theorem half_norm_sub_sq_le_two_mul_div_of_stronglyMonotone {K : Set E} {κ C : ℝ} {G : E → E}
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K κ G) (hκ : 0 < κ)
    {zStar : E} (hzStar : zStar ∈ K) (hG0 : G zStar = 0) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ K, ‖G z‖ ≤ 2 * C) :
    ∀ z ∈ K, (1 / 2 : ℝ) * ‖z - zStar‖ ^ 2 ≤ 2 * C ^ 2 / κ ^ 2 := by
  intro z hz
  have hnorm := norm_sub_le_two_mul_div_of_stronglyMonotone hstrong hκ hzStar hG0 hC hbound z hz
  have hsq : ‖z - zStar‖ ^ 2 ≤ (2 * C / κ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hid : (1 / 2 : ℝ) * (2 * C / κ) ^ 2 = 2 * C ^ 2 / κ ^ 2 := by ring
  linarith

end CoercivityBounds

/-! ### 4. Stochastic projected variational inequality O(1/k) convergence -/

section StochasticVIConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma iterate_mem_of_stochasticVIStep {Ω : Type*} {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {γ : ℕ → ℝ} {z g : ℕ → Ω → E}
    (hz0 : ∀ ω, z 0 ω ∈ K)
    (hz_step : ∀ k ω, z (k + 1) ω = stochasticVIStep K hne hcomp hconv (γ k) (z k ω) (g k ω)) :
    ∀ k ω, z k ω ∈ K := by
  intro k
  induction k with
  | zero => exact hz0
  | succ k _ =>
    intro ω
    rw [hz_step k ω]
    exact stochasticVIStep_mem K hne hcomp hconv (γ k) (z k ω) (g k ω)

/-- Half mean-squared error $O(1/k)$ convergence rate for stochastic projected variational
inequalities on a strongly monotone operator `G`:
`(1 / 2) * ∫ ω, ‖z k ω - zStar‖ ^ 2 ∂P ≤ 2 * C ^ 2 / (κ ^ 2 * (k + 1))`. -/
theorem stochasticProjectedVI_half_mse_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {κ C : ℝ}
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K κ G) (hκ : 0 < κ)
    {zStar : E} (hzStar : zStar ∈ K) (hG0 : G zStar = 0) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ K, ‖G z‖ ≤ 2 * C) (z g : ℕ → Ω → E)
    (hz0 : ∀ ω, z 0 ω ∈ K)
    (hz_step : ∀ k ω, z (k + 1) ω =
      stochasticVIStep K hne hcomp hconv (1 / (κ * ((k : ℝ) + 2))) (z k ω) (g k ω))
    (hint_z : ∀ k, Integrable (fun ω ↦ ‖z k ω - zStar‖ ^ 2) P)
    (hint_g : ∀ k, Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P)
    (hint_inner : ∀ k, Integrable (fun ω ↦ inner ℝ (g k ω) (z k ω - zStar)) P)
    (hint_G : ∀ k, Integrable (fun ω ↦ inner ℝ (G (z k ω)) (z k ω - zStar)) P)
    (hunbiased : ∀ k, ∫ ω, inner ℝ (g k ω) (z k ω - zStar) ∂P =
      ∫ ω, inner ℝ (G (z k ω)) (z k ω - zStar) ∂P)
    (hsecond : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ 4 * C ^ 2) :
    ∀ k : ℕ, (1 / 2 : ℝ) * ∫ ω, ‖z k ω - zStar‖ ^ 2 ∂P ≤
      2 * C ^ 2 / (κ ^ 2 * ((k : ℝ) + 1)) := by
  have hz_mem : ∀ k ω, z k ω ∈ K :=
    iterate_mem_of_stochasticVIStep hne hcomp hconv hz0 hz_step
  let d : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ∫ ω, ‖z k ω - zStar‖ ^ 2 ∂P
  let S : ℝ := 2 * C ^ 2 / κ ^ 2
  have hS : 0 ≤ S := by positivity
  have hd0 : d 0 ≤ S := by
    have hpt0 : ∀ ω, (1 / 2 : ℝ) * ‖z 0 ω - zStar‖ ^ 2 ≤ S := fun ω ↦
      half_norm_sub_sq_le_two_mul_div_of_stronglyMonotone hstrong hκ hzStar hG0 hC hbound
        (z 0 ω) (hz0 ω)
    have hint_half0 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖z 0 ω - zStar‖ ^ 2) P :=
      (hint_z 0).const_mul (1 / 2 : ℝ)
    have hmono := integral_mono hint_half0 (integrable_const S) hpt0
    rw [integral_const_mul] at hmono
    simpa [d] using hmono
  have hstep : ∀ k : ℕ, d (k + 1) ≤ (1 - 2 / ((k : ℝ) + 2)) * d k + S / ((k : ℝ) + 2) ^ 2 := by
    intro k
    let γ : ℝ := 1 / (κ * ((k : ℝ) + 2))
    have hγ_pos : 0 < γ := by positivity
    have hpt : ∀ ω, (1 / 2 : ℝ) * ‖z (k + 1) ω - zStar‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖z k ω - zStar‖ ^ 2 - γ * inner ℝ (g k ω) (z k ω - zStar) +
          (1 / 2 : ℝ) * γ ^ 2 * ‖g k ω‖ ^ 2 := by
      intro ω
      have h1 := norm_stochasticVIStep_sub_sq_le hne hcomp hconv hzStar γ (z k ω) (g k ω)
      rw [← hz_step k ω] at h1
      linarith
    have hint_lhs : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖z (k + 1) ω - zStar‖ ^ 2) P :=
      (hint_z (k + 1)).const_mul (1 / 2 : ℝ)
    have hint_t1 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖z k ω - zStar‖ ^ 2) P :=
      (hint_z k).const_mul (1 / 2 : ℝ)
    have hint_t2 : Integrable (fun ω ↦ γ * inner ℝ (g k ω) (z k ω - zStar)) P :=
      (hint_inner k).const_mul γ
    have hint_t12 : Integrable
        (fun ω ↦ (1 / 2 : ℝ) * ‖z k ω - zStar‖ ^ 2 - γ * inner ℝ (g k ω) (z k ω - zStar)) P :=
      hint_t1.sub hint_t2
    have hint_t3 : Integrable (fun ω ↦ (1 / 2 : ℝ) * γ ^ 2 * ‖g k ω‖ ^ 2) P :=
      (hint_g k).const_mul ((1 / 2 : ℝ) * γ ^ 2)
    have hint_rhs : Integrable (fun ω ↦
        (1 / 2 : ℝ) * ‖z k ω - zStar‖ ^ 2 - γ * inner ℝ (g k ω) (z k ω - zStar) +
          (1 / 2 : ℝ) * γ ^ 2 * ‖g k ω‖ ^ 2) P :=
      hint_t12.add hint_t3
    have hint_step : d (k + 1) ≤ d k - γ * ∫ ω, inner ℝ (g k ω) (z k ω - zStar) ∂P +
        (1 / 2 : ℝ) * γ ^ 2 * ∫ ω, ‖g k ω‖ ^ 2 ∂P := by
      have hmono := integral_mono hint_lhs hint_rhs hpt
      rw [integral_add hint_t12 hint_t3, integral_sub hint_t1 hint_t2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
      exact hmono
    have hpt_str : ∀ ω, κ * ‖z k ω - zStar‖ ^ 2 ≤ inner ℝ (G (z k ω)) (z k ω - zStar) := by
      intro ω
      have hstr := hstrong (z k ω) (hz_mem k ω) zStar hzStar
      rwa [hG0, sub_zero] at hstr
    have hmono_str := integral_mono ((hint_z k).const_mul κ) (hint_G k) hpt_str
    rw [integral_const_mul, ← hunbiased k] at hmono_str
    have hinner_ge : 2 * κ * d k ≤ ∫ ω, inner ℝ (g k ω) (z k ω - zStar) ∂P := by
      dsimp only [d]
      linarith
    have hdrift : -γ * ∫ ω, inner ℝ (g k ω) (z k ω - zStar) ∂P ≤ -(2 / ((k : ℝ) + 2)) * d k := by
      have hmul := mul_le_mul_of_nonneg_left hinner_ge hγ_pos.le
      have hid_γ : γ * (2 * κ * d k) = (2 / ((k : ℝ) + 2)) * d k := by
        dsimp only [γ]
        field_simp [hκ.ne']
      linarith
    have hvar : (1 / 2 : ℝ) * γ ^ 2 * ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ S / ((k : ℝ) + 2) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (hsecond k) (by positivity : 0 ≤ (1 / 2 : ℝ) * γ ^ 2)
      have hid_var : (1 / 2 : ℝ) * γ ^ 2 * (4 * C ^ 2) = S / ((k : ℝ) + 2) ^ 2 := by
        dsimp only [γ, S]
        field_simp [hκ.ne']
        ring
      linarith
    linarith
  have hrec := harmonic_sublinear_recurrence hS hd0 hstep
  intro k
  have hdiv : S / ((k : ℝ) + 1) = 2 * C ^ 2 / (κ ^ 2 * ((k : ℝ) + 1)) := by
    dsimp only [S]
    rw [div_div]
  simpa [d, hdiv] using hrec k

/-- Mean-squared error $O(1/k)$ convergence rate for stochastic projected variational
inequalities on a strongly monotone operator `G`:
`∫ ω, ‖z k ω - zStar‖ ^ 2 ∂P ≤ 4 * C ^ 2 / (κ ^ 2 * (k + 1))`. -/
theorem stochasticProjectedVI_mse_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {G : E → E} {κ C : ℝ}
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K κ G) (hκ : 0 < κ)
    {zStar : E} (hzStar : zStar ∈ K) (hG0 : G zStar = 0) (hC : 0 ≤ C)
    (hbound : ∀ z ∈ K, ‖G z‖ ≤ 2 * C) (z g : ℕ → Ω → E)
    (hz0 : ∀ ω, z 0 ω ∈ K)
    (hz_step : ∀ k ω, z (k + 1) ω =
      stochasticVIStep K hne hcomp hconv (1 / (κ * ((k : ℝ) + 2))) (z k ω) (g k ω))
    (hint_z : ∀ k, Integrable (fun ω ↦ ‖z k ω - zStar‖ ^ 2) P)
    (hint_g : ∀ k, Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P)
    (hint_inner : ∀ k, Integrable (fun ω ↦ inner ℝ (g k ω) (z k ω - zStar)) P)
    (hint_G : ∀ k, Integrable (fun ω ↦ inner ℝ (G (z k ω)) (z k ω - zStar)) P)
    (hunbiased : ∀ k, ∫ ω, inner ℝ (g k ω) (z k ω - zStar) ∂P =
      ∫ ω, inner ℝ (G (z k ω)) (z k ω - zStar) ∂P)
    (hsecond : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ 4 * C ^ 2) :
    ∀ k : ℕ, ∫ ω, ‖z k ω - zStar‖ ^ 2 ∂P ≤ 4 * C ^ 2 / (κ ^ 2 * ((k : ℝ) + 1)) := by
  intro k
  have hhalf := stochasticProjectedVI_half_mse_le P hne hcomp hconv hstrong hκ hzStar hG0 hC hbound
    z g hz0 hz_step hint_z hint_g hint_inner hint_G hunbiased hsecond k
  have hmul := mul_le_mul_of_nonneg_left hhalf zero_le_two
  have hid1 : (2 : ℝ) * ((1 / 2 : ℝ) * ∫ ω, ‖z k ω - zStar‖ ^ 2 ∂P) =
      ∫ ω, ‖z k ω - zStar‖ ^ 2 ∂P := by ring
  have hid2 : (2 : ℝ) * (2 * C ^ 2 / (κ ^ 2 * ((k : ℝ) + 1))) =
      4 * C ^ 2 / (κ ^ 2 * ((k : ℝ) + 1)) := by ring
  linarith

end StochasticVIConvergence

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def unitDiracIter (K : Set ℝ) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (G : ℝ → ℝ) (κ : ℝ) : ℕ → Unit → ℝ
  | 0, _ => 1
  | k + 1, ω =>
      stochasticVIStep K hne hcomp hconv (1 / (κ * ((k : ℝ) + 2)))
        (unitDiracIter K hne hcomp hconv G κ k ω)
        (G (unitDiracIter K hne hcomp hconv G κ k ω))

/-- Positive witness on `ℝ` (`K = Set.Icc (-1 : ℝ) 1`, `G z = z`, `zStar = 0`, `C = 1 / 2`,
`κ = 1`, `P = Measure.dirac ()`), verifying all hypotheses and $O(1/k)$ convergence bounds of
`Optimization.stochasticProjectedVI_half_mse_le` and
`Optimization.stochasticProjectedVI_mse_le`. -/
theorem exists_stochasticProjectedVI_witness :
    ∃ (K : Set ℝ) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
      (G : ℝ → ℝ) (κ C zStar : ℝ) (z g : ℕ → Unit → ℝ),
      0 < κ ∧ 0 ≤ C ∧
      GameTheory.IsStronglyMonotoneOperatorOn K κ G ∧
      zStar ∈ K ∧ G zStar = 0 ∧
      (∀ x ∈ K, ‖G x‖ ≤ 2 * C) ∧
      (∀ ω, z 0 ω ∈ K) ∧
      (∀ k ω, z (k + 1) ω =
        stochasticVIStep K hne hcomp hconv (1 / (κ * ((k : ℝ) + 2))) (z k ω) (g k ω)) ∧
      (∀ k, Integrable (fun ω ↦ ‖z k ω - zStar‖ ^ 2) (Measure.dirac ())) ∧
      (∀ k, Integrable (fun ω ↦ ‖g k ω‖ ^ 2) (Measure.dirac ())) ∧
      (∀ k, Integrable (fun ω ↦ inner ℝ (g k ω) (z k ω - zStar)) (Measure.dirac ())) ∧
      (∀ k, Integrable (fun ω ↦ inner ℝ (G (z k ω)) (z k ω - zStar)) (Measure.dirac ())) ∧
      (∀ k, ∫ ω, inner ℝ (g k ω) (z k ω - zStar) ∂(Measure.dirac ()) =
        ∫ ω, inner ℝ (G (z k ω)) (z k ω - zStar) ∂(Measure.dirac ())) ∧
      (∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂(Measure.dirac ()) ≤ 4 * C ^ 2) ∧
      (∀ k : ℕ, (1 / 2 : ℝ) * ∫ ω, ‖z k ω - zStar‖ ^ 2 ∂(Measure.dirac ()) ≤
        2 * C ^ 2 / (κ ^ 2 * ((k : ℝ) + 1))) ∧
      (∀ k : ℕ, ∫ ω, ‖z k ω - zStar‖ ^ 2 ∂(Measure.dirac ()) ≤
        4 * C ^ 2 / (κ ^ 2 * ((k : ℝ) + 1))) := by
  let K : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hne : K.Nonempty := ⟨0, by simp [K]⟩
  have hcomp : IsComplete K := isClosed_Icc.isComplete
  have hconv : Convex ℝ K := convex_Icc (-1 : ℝ) 1
  let G : ℝ → ℝ := fun z ↦ z
  have hκ : (0 : ℝ) < 1 := one_pos
  have hC : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn K 1 G := by
    intro x _ y _
    simp [G, sq]
  have hzStar : (0 : ℝ) ∈ K := by simp [K]
  have hG0 : G 0 = 0 := rfl
  have hbound : ∀ x ∈ K, ‖G x‖ ≤ 2 * (1 / 2 : ℝ) := by
    intro x hx
    rw [Real.norm_eq_abs, abs_le]
    norm_num
    exact ⟨hx.1, hx.2⟩
  let z : ℕ → Unit → ℝ := unitDiracIter K hne hcomp hconv G 1
  let g : ℕ → Unit → ℝ := fun k ω ↦ G (z k ω)
  have hz0 : ∀ ω, z 0 ω ∈ K := fun _ ↦ by simp [z, unitDiracIter, K]
  have hz_step : ∀ k ω, z (k + 1) ω =
      stochasticVIStep K hne hcomp hconv (1 / (1 * ((k : ℝ) + 2))) (z k ω) (g k ω) :=
    fun _ _ ↦ rfl
  have hz_mem : ∀ k ω, z k ω ∈ K :=
    iterate_mem_of_stochasticVIStep hne hcomp hconv hz0 hz_step
  have hint_z : ∀ k, Integrable (fun ω ↦ ‖z k ω - 0‖ ^ 2) (Measure.dirac ()) :=
    fun _ ↦ Integrable.of_finite
  have hint_g : ∀ k, Integrable (fun ω ↦ ‖g k ω‖ ^ 2) (Measure.dirac ()) :=
    fun _ ↦ Integrable.of_finite
  have hint_inner : ∀ k, Integrable (fun ω ↦ inner ℝ (g k ω) (z k ω - 0)) (Measure.dirac ()) :=
    fun _ ↦ Integrable.of_finite
  have hint_G : ∀ k, Integrable (fun ω ↦ inner ℝ (G (z k ω)) (z k ω - 0)) (Measure.dirac ()) :=
    fun _ ↦ Integrable.of_finite
  have hunbiased : ∀ k, ∫ ω, inner ℝ (g k ω) (z k ω - 0) ∂(Measure.dirac ()) =
      ∫ ω, inner ℝ (G (z k ω)) (z k ω - 0) ∂(Measure.dirac ()) := fun _ ↦ rfl
  have hsecond : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂(Measure.dirac ()) ≤ 4 * (1 / 2 : ℝ) ^ 2 := by
    intro k
    rw [integral_dirac]
    have hb := hbound (z k ()) (hz_mem k ())
    have hsq : ‖g k ()‖ ^ 2 ≤ (2 * (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    linarith
  have hhalf := stochasticProjectedVI_half_mse_le (Measure.dirac ()) hne hcomp hconv hstrong hκ
    hzStar hG0 hC hbound z g hz0 hz_step hint_z hint_g hint_inner hint_G hunbiased hsecond
  have hmse := stochasticProjectedVI_mse_le (Measure.dirac ()) hne hcomp hconv hstrong hκ
    hzStar hG0 hC hbound z g hz0 hz_step hint_z hint_g hint_inner hint_G hunbiased hsecond
  exact ⟨K, hne, hcomp, hconv, G, 1, 1 / 2, 0, z, g, hκ, hC, hstrong, hzStar, hG0, hbound,
    hz0, hz_step, hint_z, hint_g, hint_inner, hint_G, hunbiased, hsecond, hhalf, hmse⟩

/-- Sharpness counterexample for strong monotonicity: on `K = Set.Icc (-1 : ℝ) 1`, the zero
operator `G = 0` is monotone and bounded with `G 0 = 0`, yet not strongly monotone for any `κ > 0`.
Starting from `z₀ = 1` with step size `1 / (k + 2)`, all iterates remain at `1`
(`‖z k () - 0‖ ^ 2 = 1`) and fail to converge to `0`. -/
theorem exists_stochasticVIStep_not_tendsto_of_not_stronglyMonotone :
    ∃ (K : Set ℝ) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
      (G : ℝ → ℝ) (zStar : ℝ) (z g : ℕ → Unit → ℝ),
      GameTheory.IsMonotoneOperatorOn K G ∧
      (∀ κ > 0, ¬ GameTheory.IsStronglyMonotoneOperatorOn K κ G) ∧
      zStar ∈ K ∧ G zStar = 0 ∧
      (∀ ω, z 0 ω ∈ K) ∧
      (∀ k ω, z (k + 1) ω =
        stochasticVIStep K hne hcomp hconv (1 / ((k : ℝ) + 2)) (z k ω) (g k ω)) ∧
      (∀ k, ∫ ω, inner ℝ (g k ω) (z k ω - zStar) ∂(Measure.dirac ()) =
        ∫ ω, inner ℝ (G (z k ω)) (z k ω - zStar) ∂(Measure.dirac ())) ∧
      (∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂(Measure.dirac ()) = 0) ∧
      (∀ k, ‖z k () - zStar‖ ^ 2 = 1) ∧
      ¬ Filter.Tendsto
        (fun k ↦ ∫ ω, ‖z k ω - zStar‖ ^ 2 ∂(Measure.dirac ())) Filter.atTop (𝓝 0) := by
  let K : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hne : K.Nonempty := ⟨0, by simp [K]⟩
  have hcomp : IsComplete K := isClosed_Icc.isComplete
  have hconv : Convex ℝ K := convex_Icc (-1 : ℝ) 1
  let G : ℝ → ℝ := fun _ ↦ 0
  have hmono : GameTheory.IsMonotoneOperatorOn K G := by
    intro _ _ _ _
    simp [G]
  have hnot_str : ∀ κ > 0, ¬ GameTheory.IsStronglyMonotoneOperatorOn K κ G := by
    intro κ hκ hstr
    have h1 := hstr 1 (by simp [K]) 0 (by simp [K])
    simp [G] at h1
    linarith
  have hzStar : (0 : ℝ) ∈ K := by simp [K]
  have hG0 : G 0 = 0 := rfl
  let z : ℕ → Unit → ℝ := fun _ _ ↦ 1
  let g : ℕ → Unit → ℝ := fun _ _ ↦ 0
  have hz0 : ∀ ω, z 0 ω ∈ K := fun _ ↦ by simp [z, K]
  have hz_step : ∀ k ω, z (k + 1) ω =
      stochasticVIStep K hne hcomp hconv (1 / ((k : ℝ) + 2)) (z k ω) (g k ω) := by
    intro k ω
    have hmem : (1 : ℝ) ∈ K := by simp [K]
    change (1 : ℝ) = stochasticVIStep K hne hcomp hconv (1 / ((k : ℝ) + 2)) 1 0
    rw [stochasticVIStep_eq_self hne hcomp hconv _ hmem]
  have hunbiased : ∀ k, ∫ ω, inner ℝ (g k ω) (z k ω - 0) ∂(Measure.dirac ()) =
      ∫ ω, inner ℝ (G (z k ω)) (z k ω - 0) ∂(Measure.dirac ()) := fun _ ↦ rfl
  have hvar : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂(Measure.dirac ()) = 0 := by
    intro k
    simp [g]
  have hnorm_sq : ∀ k, ‖z k () - 0‖ ^ 2 = 1 := by
    intro k
    simp [z]
  have hnot_tendsto : ¬ Filter.Tendsto
      (fun k ↦ ∫ ω, ‖z k ω - 0‖ ^ 2 ∂(Measure.dirac ())) Filter.atTop (𝓝 0) := by
    have hconst : (fun k ↦ ∫ ω, ‖z k ω - 0‖ ^ 2 ∂(Measure.dirac ())) = fun _ ↦ (1 : ℝ) := by
      ext k
      rw [integral_dirac]
      exact hnorm_sq k
    rw [hconst, tendsto_const_nhds_iff]
    norm_num
  exact ⟨K, hne, hcomp, hconv, G, 0, z, g, hmono, hnot_str, hzStar, hG0, hz0, hz_step,
    hunbiased, hvar, hnorm_sq, hnot_tendsto⟩

end Witnesses

end Optimization
