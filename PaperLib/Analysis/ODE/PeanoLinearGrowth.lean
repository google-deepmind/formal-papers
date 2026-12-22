/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.PeanoDissipative
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Global Cauchy–Peano Existence, One-Sided Lipschitz Uniqueness, and Continuous Dependence

This module develops global existence, uniqueness, and continuous dependence on initial data for
nonautonomous ordinary differential equations `z'(t) = g t (z t)` on `[a, b]` without two-sided
spatial Lipschitz hypotheses:

1. **Locally one-sided Lipschitz vector fields** (`ODE.IsLocallyOneSidedLipschitzOn`): a
   time-dependent vector field `g : ℝ → E → E` on a real inner product space `E` is locally
   one-sided Lipschitz on `[a, b]` if every compact set `U ⊆ E` admits a uniform one-sided
   Lipschitz constant `H : ℝ` for all `t ∈ [a, b]`. On proper inner product spaces, this is
   equivalent to the closed-ball condition on `Metric.closedBall 0 R` (`0 ≤ R`).
2. **A priori linear-growth Grönwall bounds**
   (`ODE.norm_le_linearGrowthBound_of_hasDerivWithinAt_of_continuousOn`,
   `ODE.norm_le_linearGrowthBound_of_hasDerivWithinAt`,
   `ODE.norm_le_linearGrowthMul_of_hasDerivWithinAt`):
   on any real normed space `E`, every trajectory satisfying `‖g t (z t)‖ ≤ K * (1 + ‖z t‖)`
   (`K ≥ 0`) on `[a, b]` obeys `‖z t‖ ≤ (‖z a‖ + K * (b - a)) * Real.exp (K * (t - a))` via
   `TauCeti.le_mul_exp_of_le_add_mul_integral`.
3. **Global Cauchy–Peano existence under linear growth**
   (`ODE.exists_global_hasDerivWithinAt_of_linearGrowth`,
   `ODE.exists_global_contDiffOn_one_of_linearGrowth`): on a proper real normed space `E`,
   partitioning `[a, b]` into `N := Nat.ceil (2 * K * (b - a)) + 1` subintervals and iteratively
   gluing local Cauchy–Peano solutions from
   `ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn` yields a global continuous (and
   `ContDiffOn ℝ 1` when `a < b`) solution on `[a, b]`.
4. **Canonical flow, global uniqueness, and continuous dependence**: the canonical global flow
   `ODE.linearGrowthFlow` (with its regularity and a priori Grönwall bounds) is defined on any
   proper real normed space `E`. On a proper real inner product space `E`, local one-sided
   Lipschitzness implies global `EqOn` uniqueness
   (`ODE.solution_unique_of_isLocallyOneSidedLipschitzOn`,
   `ODE.existsUnique_global_hasDerivWithinAt_of_linearGrowth`), and compactness–uniqueness
   extraction via Arzelà–Ascoli yields uniform continuous dependence on initial values
   (`ODE.tendsto_linearGrowthFlow_of_tendsto`, `ODE.tendsto_linearGrowthFlow_apply_of_tendsto`).
5. **Counterexamples and sharpness examples**: non-uniqueness under linear growth without local
   one-sided Lipschitzness (`g(t, x) = 3 * |x| ^ (2 / 3)`), a globally dissipative non-Lipschitz
   linear-growth flow (`-Real.sqrt |x| * sign x`), and finite-time blowup without linear growth
   (`g(t, x) = 1 + x ^ 2`).

## Main declarations

- `ODE.IsLocallyOneSidedLipschitzOn`, `ODE.isLocallyOneSidedLipschitzOn_def`,
  `ODE.isLocallyOneSidedLipschitzOn_iff`, `ODE.IsLocallyOneSidedLipschitzOn.mono_interval`,
  `ODE.isOneSidedLipschitzOn_iff_inner_sub_left`, `ODE.isLocallyOneSidedLipschitzOn_iff_closedBall`.
- `ODE.norm_le_linearGrowthBound_of_hasDerivWithinAt_of_continuousOn`,
  `ODE.norm_le_linearGrowthBound_of_hasDerivWithinAt`,
  `ODE.norm_le_linearGrowthMul_of_hasDerivWithinAt`.
- `ODE.exists_global_hasDerivWithinAt_of_linearGrowth`,
  `ODE.exists_global_contDiffOn_one_of_linearGrowth`.
- `ODE.solution_unique_of_isLocallyOneSidedLipschitzOn`,
  `ODE.existsUnique_global_hasDerivWithinAt_of_linearGrowth`,
  `ODE.linearGrowthFlow`, `ODE.linearGrowthFlow_def`, `ODE.linearGrowthFlow_init`,
  `ODE.continuous_linearGrowthFlow`, `ODE.hasDerivWithinAt_linearGrowthFlow`,
  `ODE.contDiffOn_one_linearGrowthFlow`, `ODE.norm_le_linearGrowthFlow`,
  `ODE.eqOn_linearGrowthFlow`, `ODE.eqOn_linearGrowthFlow_of_hasDerivWithinAt`,
  `ODE.tendsto_linearGrowthFlow_of_tendsto`, `ODE.tendsto_linearGrowthFlow_apply_of_tendsto`.
- `ODE.linearGrowth_nonunique_witness`,
  `ODE.not_isOneSidedLipschitzOn_three_mul_abs_rpow_two_thirds`,
  `ODE.dissipative_root_linearGrowthFlow_witness`,
  `ODE.not_exists_global_sq_add_one_witness`.

## References

* Natalia Czyżewska, Paweł M. Morkisz, Paweł Przybyłowicz, *Euler scheme for approximation of
  solution of nonlinear ODEs under inexact information*, arXiv:2209.07482 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology RealInnerProductSpace

namespace ODE

/-! ### 1. Locally One-Sided Lipschitz Vector Fields -/

section LocalOneSidedLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A time-dependent vector field `g : ℝ → E → E` is **locally one-sided Lipschitz on `[a, b]`**
if every compact subset `U ⊆ E` admits a uniform real constant `H` such that `g t` is
`H`-one-sided Lipschitz on `U` for all `t ∈ [a, b]`. -/
def IsLocallyOneSidedLipschitzOn (g : ℝ → E → E) (a b : ℝ) : Prop :=
  ∀ U : Set E, IsCompact U → ∃ H : ℝ, ∀ t ∈ Icc a b, IsOneSidedLipschitzOn (g t) H U

/-- Defining equality for `ODE.IsLocallyOneSidedLipschitzOn`. -/
theorem isLocallyOneSidedLipschitzOn_def (g : ℝ → E → E) (a b : ℝ) :
    IsLocallyOneSidedLipschitzOn g a b =
      (∀ U : Set E, IsCompact U → ∃ H : ℝ, ∀ t ∈ Icc a b, IsOneSidedLipschitzOn (g t) H U) :=
  rfl

/-- Characterization of `ODE.IsLocallyOneSidedLipschitzOn`. -/
@[simp, grind =]
theorem isLocallyOneSidedLipschitzOn_iff {g : ℝ → E → E} {a b : ℝ} :
    IsLocallyOneSidedLipschitzOn g a b ↔
      ∀ U : Set E, IsCompact U → ∃ H : ℝ, ∀ t ∈ Icc a b, IsOneSidedLipschitzOn (g t) H U :=
  Iff.rfl

/-- Restriction of `ODE.IsLocallyOneSidedLipschitzOn` to a subinterval `[a, b] ⊆ [c, d]`. -/
theorem IsLocallyOneSidedLipschitzOn.mono_interval {g : ℝ → E → E} {a b c d : ℝ}
    (hg : IsLocallyOneSidedLipschitzOn g c d) (hac : c ≤ a) (hbd : b ≤ d) :
    IsLocallyOneSidedLipschitzOn g a b := by
  rw [isLocallyOneSidedLipschitzOn_iff] at hg ⊢
  intro U hU
  obtain ⟨H, hH⟩ := hg U hU
  exact ⟨H, fun t ht ↦ hH t (Icc_subset_Icc hac hbd ht)⟩

/-- Symmetry of the real inner product: `IsOneSidedLipschitzOn g L s` is equivalent to
`⟪x - y, g x - g y⟫ ≤ L * ‖x - y‖ ^ 2` for all `x, y ∈ s`. -/
theorem isOneSidedLipschitzOn_iff_inner_sub_left {g : E → E} {L : ℝ} {s : Set E} :
    IsOneSidedLipschitzOn g L s ↔ ∀ x ∈ s, ∀ y ∈ s, ⟪x - y, g x - g y⟫ ≤ L * ‖x - y‖ ^ 2 := by
  rw [isOneSidedLipschitzOn_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [real_inner_comm]

/-- On a proper real inner product space, `ODE.IsLocallyOneSidedLipschitzOn g a b` is equivalent
to having a uniform one-sided Lipschitz constant on every closed ball `Metric.closedBall 0 R`
with `0 ≤ R`. -/
theorem isLocallyOneSidedLipschitzOn_iff_closedBall [ProperSpace E] {g : ℝ → E → E} {a b : ℝ} :
    IsLocallyOneSidedLipschitzOn g a b ↔
      ∀ R : ℝ, 0 ≤ R →
        ∃ H : ℝ, ∀ t ∈ Icc a b, IsOneSidedLipschitzOn (g t) H (closedBall (0 : E) R) := by
  rw [isLocallyOneSidedLipschitzOn_iff]
  constructor
  · intro hg R _
    exact hg (closedBall (0 : E) R) (isCompact_closedBall 0 R)
  · intro hball U hU
    obtain ⟨r, hr⟩ := hU.isBounded.subset_closedBall (0 : E)
    obtain ⟨H, hH⟩ := hball (max r 0) (le_max_right r 0)
    have hUsub : U ⊆ closedBall (0 : E) (max r 0) :=
      hr.trans (closedBall_subset_closedBall (le_max_left r 0))
    exact ⟨H, fun t ht ↦ (hH t ht).mono_set hUsub⟩

end LocalOneSidedLipschitz

/-! ### 2. A Priori Linear-Growth Grönwall Bounds -/

section LinearGrowthGronwall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A priori linear-growth Grönwall bound (continuous + right-derivative form)**: if `a ≤ b`,
`0 ≤ K`, `z` is continuous on `[a, b]`, has right derivative `g t (z t)` on `[a, b)`, and
`‖g t (z t)‖ ≤ K * (1 + ‖z t‖)` on `[a, b)`, then
`‖z t‖ ≤ (‖z a‖ + K * (b - a)) * Real.exp (K * (t - a))` for all `t ∈ [a, b]`. -/
theorem norm_le_linearGrowthBound_of_hasDerivWithinAt_of_continuousOn
    {g : ℝ → E → E} {z : ℝ → E} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hz : ContinuousOn z (Icc a b))
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt z (g t (z t)) (Ici t) t)
    (hbound : ∀ t ∈ Ico a b, ‖g t (z t)‖ ≤ K * (1 + ‖z t‖)) :
    ∀ t ∈ Icc a b, ‖z t‖ ≤ (‖z a‖ + K * (b - a)) * Real.exp (K * (t - a)) := by
  let φ : ℝ → ℝ := fun s ↦ ‖z s‖
  have hφ : ContinuousOn φ (Icc a b) := hz.norm
  let ψ : ℝ → ℝ := fun s ↦ K * (1 + φ s)
  have hψ : ContinuousOn ψ (Icc a b) := continuousOn_const.mul (continuousOn_const.add hφ)
  have hψ_int : IntegrableOn ψ (Icc a b) := hψ.integrableOn_Icc
  let B : ℝ → ℝ := fun r ↦ ‖z a‖ + ∫ s in a..r, ψ s
  have hB_cont : ContinuousOn B (Icc a b) := by
    have hprim : ContinuousOn (fun r ↦ ∫ s in a..r, ψ s) (Icc a b) := by
      have h0 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (by rwa [uIcc_of_le hab] : IntegrableOn ψ (uIcc a b))
      rwa [uIcc_of_le hab] at h0
    exact continuousOn_const.add hprim
  have hB_deriv : ∀ r ∈ Ico a b, HasDerivWithinAt B (ψ r) (Ici r) r := by
    intro r hr
    have hmem : Icc a b ∈ 𝓝[>] r := Icc_mem_nhdsGT_of_mem hr
    have hsub : uIcc a r ⊆ Icc a b := by
      rw [uIcc_of_le hr.1]
      exact Icc_subset_Icc_right hr.2.le
    have hint_prim : HasDerivWithinAt (fun u ↦ ∫ s in a..u, ψ s) (ψ r) (Ici r) r :=
      intervalIntegral.integral_hasDerivWithinAt_right (hψ_int.mono_set hsub).intervalIntegrable
        ((hψ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r).filter_mono
          (nhdsWithin_le_of_mem hmem))
        ((hψ r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin hmem)
    exact hint_prim.const_add ‖z a‖
  have hint_le : ∀ t ∈ Icc a b, φ t ≤ (‖z a‖ + K * (b - a)) + K * ∫ s in a..t, φ s := by
    intro t ht
    have hnorm_le : ‖z t‖ ≤ B t :=
      image_norm_le_of_norm_deriv_right_le_deriv_boundary' hz hderiv
        (by simp [B]) hB_cont hB_deriv hbound ht
    have hsub_Icc : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hφ_at : IntervalIntegrable φ volume a t := by
      have hi : IntegrableOn φ (uIcc a t) := (hφ.mono hsub_Icc).integrableOn_Icc.mono_set
        (by rw [uIcc_of_le ht.1])
      exact hi.intervalIntegrable
    have h1_at : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume a t := intervalIntegrable_const
    have hB_eq : B t = ‖z a‖ + K * (t - a) + K * ∫ s in a..t, φ s := by
      simp only [B, ψ]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1_at hφ_at,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    rw [hB_eq] at hnorm_le
    have hK_ta : K * (t - a) ≤ K * (b - a) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hK
    linarith
  intro t ht
  exact TauCeti.le_mul_exp_of_le_add_mul_integral hφ.integrableOn_Icc hK
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hint_le s hs) ht (hint_le t ht)

/-- **A priori linear-growth Grönwall bound (`Icc` `HasDerivWithinAt` form)**: if `a ≤ b`,
`0 ≤ K`, `HasDerivWithinAt z (g t (z t)) (Icc a b) t` and `‖g t (z t)‖ ≤ K * (1 + ‖z t‖)` for all
`t ∈ [a, b]`, then `‖z t‖ ≤ (‖z a‖ + K * (b - a)) * Real.exp (K * (t - a))` for all
`t ∈ [a, b]`. -/
theorem norm_le_linearGrowthBound_of_hasDerivWithinAt
    {g : ℝ → E → E} {z : ℝ → E} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, ‖g t (z t)‖ ≤ K * (1 + ‖z t‖)) :
    ∀ t ∈ Icc a b, ‖z t‖ ≤ (‖z a‖ + K * (b - a)) * Real.exp (K * (t - a)) :=
  norm_le_linearGrowthBound_of_hasDerivWithinAt_of_continuousOn hab hK
    (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht ↦ hbound t (Ico_subset_Icc_self ht))

/-- Simplified multiplicative linear-growth Grönwall bound on `[a, b]`. -/
theorem norm_le_linearGrowthMul_of_hasDerivWithinAt
    {g : ℝ → E → E} {z : ℝ → E} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, ‖g t (z t)‖ ≤ K * (1 + ‖z t‖)) :
    ∀ t ∈ Icc a b, ‖z t‖ ≤ max 1 (K * (b - a)) * Real.exp (K * (b - a)) * (1 + ‖z a‖) := by
  intro t ht
  have h1 := norm_le_linearGrowthBound_of_hasDerivWithinAt hab hK hderiv hbound t ht
  have hmax1 : 1 ≤ max 1 (K * (b - a)) := le_max_left _ _
  have hmax2 : K * (b - a) ≤ max 1 (K * (b - a)) := le_max_right _ _
  have hcoeff : ‖z a‖ + K * (b - a) ≤ max 1 (K * (b - a)) * (1 + ‖z a‖) := by
    have hza : ‖z a‖ ≤ max 1 (K * (b - a)) * ‖z a‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hmax1
    linarith
  have hexp : Real.exp (K * (t - a)) ≤ Real.exp (K * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hK)
  have hnonneg : 0 ≤ ‖z a‖ + K * (b - a) :=
    add_nonneg (norm_nonneg _) (mul_nonneg hK (sub_nonneg.mpr hab))
  calc
    ‖z t‖ ≤ (‖z a‖ + K * (b - a)) * Real.exp (K * (t - a)) := h1
    _ ≤ (max 1 (K * (b - a)) * (1 + ‖z a‖)) * Real.exp (K * (b - a)) :=
      mul_le_mul hcoeff hexp (Real.exp_pos _).le (by positivity)
    _ = max 1 (K * (b - a)) * Real.exp (K * (b - a)) * (1 + ‖z a‖) := by ring

end LinearGrowthGronwall

/-! ### 3. Global Cauchy–Peano Existence Under Linear Growth -/

section LinearGrowthExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivWithinAt_singleton_Icc (z : ℝ → E) (d : E) (a : ℝ) :
    HasDerivWithinAt z d (Icc a a) a := by
  rw [Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton]
  exact tendsto_const_nhds.congr' (by simp [Filter.EventuallyEq])

/-- **Global Cauchy–Peano existence under linear growth**: on a proper real normed space `E`, if
`a ≤ b`, `0 ≤ K`, `g : ℝ → E → E` is jointly continuous on `[a, b] × E`, and
`‖g t x‖ ≤ K * (1 + ‖x‖)` on `[a, b] × E`, then for every `ξ : E` there exists a globally
continuous curve `z : ℝ → E` with `z a = ξ`, `HasDerivWithinAt z (g t (z t)) (Icc a b) t` for all
`t ∈ [a, b]`, and the a priori Grönwall bound
`‖z t‖ ≤ (‖ξ‖ + K * (b - a)) * Real.exp (K * (t - a))`. -/
theorem exists_global_hasDerivWithinAt_of_linearGrowth [ProperSpace E]
    {g : ℝ → E → E} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hg_bound : ∀ t ∈ Icc a b, ∀ x, ‖g t x‖ ≤ K * (1 + ‖x‖)) (ξ : E) :
    ∃ z : ℝ → E, Continuous z ∧ z a = ξ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ‖z t‖ ≤ (‖ξ‖ + K * (b - a)) * Real.exp (K * (t - a))) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨fun _ ↦ ξ, continuous_const, rfl, ?_, ?_⟩
    · intro τ hτ
      have hτ_eq : τ = a := le_antisymm hτ.2 hτ.1
      subst hτ_eq
      exact hasDerivWithinAt_singleton_Icc (fun _ ↦ ξ) (g τ ξ) τ
    · intro τ hτ
      have hτ_eq : τ = a := le_antisymm hτ.2 hτ.1
      subst hτ_eq
      simp
  let N : ℕ := Nat.ceil (2 * K * (b - a)) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let Δ : ℝ := (b - a) / N
  have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr hlt) hN_pos
  have h2KΔ : 2 * K * Δ ≤ 1 := by
    have hceil : 2 * K * (b - a) ≤ (N : ℝ) := by
      have h1 : 2 * K * (b - a) ≤ (Nat.ceil (2 * K * (b - a)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 * K * (b - a)) : ℝ) ≤ (N : ℝ) := by
        norm_cast
        exact Nat.le_succ _
      exact h1.trans h2
    calc
      2 * K * Δ = (2 * K * (b - a)) / (N : ℝ) := by dsimp [Δ]; ring
      _ ≤ (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hceil hN_pos.le
      _ = 1 := div_self hN_pos.ne'
  let ts : ℕ → ℝ := fun k ↦ a + k * Δ
  have hts_zero : ts 0 = a := by simp [ts]
  have hts_N : ts N = b := by
    dsimp [ts, Δ]
    field_simp [hN_pos.ne']
    ring
  have hts_mono : Monotone ts := fun i j hij ↦ by
    dsimp [ts]
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    linarith [mul_le_mul_of_nonneg_right hij' hΔ_pos.le]
  have hts_succ : ∀ k, ts (k + 1) = ts k + Δ := fun k ↦ by
    dsimp [ts]
    push_cast
    ring
  have hstep : ∀ k : ℕ, k ≤ N →
      ∃ z : ℝ → E, Continuous z ∧ z a = ξ ∧
        ∀ τ ∈ Icc a (ts k), HasDerivWithinAt z (g τ (z τ)) (Icc a (ts k)) τ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ ξ, continuous_const, rfl, fun τ hτ ↦ ?_⟩
      rw [hts_zero] at hτ ⊢
      have hτ_eq : τ = a := le_antisymm hτ.2 hτ.1
      subst hτ_eq
      exact hasDerivWithinAt_singleton_Icc (fun _ ↦ ξ) (g τ ξ) τ
    | succ k ih =>
      intro hkN
      obtain ⟨z, hz_cont, hza, hz_deriv⟩ := ih (Nat.le_of_succ_le hkN)
      let xk : E := z (ts k)
      let R : ℝ := 1 + ‖xk‖
      have hR_pos : 0 < R := by positivity
      let L : ℝ := 2 * K * R
      have hL_nonneg : 0 ≤ L := by positivity
      have htk_ge : a ≤ ts k := hts_zero ▸ hts_mono (Nat.zero_le k)
      have htk_le_next : ts k ≤ ts (k + 1) := hts_mono (Nat.le_succ k)
      have hnext_le_b : ts (k + 1) ≤ b := hts_N ▸ hts_mono hkN
      have hsub_Icc : Icc (ts k) (ts (k + 1)) ⊆ Icc a b :=
        Icc_subset_Icc htk_ge hnext_le_b
      have hw_cont : ContinuousOn (uncurry g) (Icc (ts k) (ts (k + 1)) ×ˢ closedBall xk R) :=
        hg_cont.mono (Set.prod_mono hsub_Icc (subset_univ _))
      have hw_bound : ∀ τ ∈ Icc (ts k) (ts (k + 1)), ∀ y ∈ closedBall xk R, ‖g τ y‖ ≤ L := by
        intro τ hτ y hy
        rw [mem_closedBall, dist_eq_norm] at hy
        have hy_norm : ‖y‖ ≤ R + ‖xk‖ := by
          have htri : ‖y‖ ≤ ‖y - xk‖ + ‖xk‖ := by
            calc
              ‖y‖ = ‖(y - xk) + xk‖ := by simp
              _ ≤ ‖y - xk‖ + ‖xk‖ := norm_add_le _ _
          linarith
        have h1y : 1 + ‖y‖ ≤ 2 * R := by dsimp [R]; linarith
        calc
          ‖g τ y‖ ≤ K * (1 + ‖y‖) := hg_bound τ (hsub_Icc hτ) y
          _ ≤ K * (2 * R) := mul_le_mul_of_nonneg_left h1y hK
          _ = L := by dsimp [L]; ring
      have hstep_len : L * max (ts (k + 1) - ts k) (ts k - ts k) ≤ R := by
        have hdiff : ts (k + 1) - ts k = Δ := by rw [hts_succ]; ring
        rw [sub_self, hdiff, max_eq_left hΔ_pos.le]
        calc
          L * Δ = (2 * K * Δ) * R := by dsimp [L]; ring
          _ ≤ 1 * R := mul_le_mul_of_nonneg_right h2KΔ hR_pos.le
          _ = R := one_mul R
      obtain ⟨w, hw_cont_w, hw_init, _, hw_deriv⟩ :=
        exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
          (left_mem_Icc.mpr htk_le_next) hR_pos.le hL_nonneg hstep_len hw_cont hw_bound
      let u : ℝ → E := fun τ ↦ if τ ≤ ts k then z τ else w τ
      have hu_cont : Continuous u :=
        hz_cont.if_le hw_cont_w continuous_id continuous_const fun τ hτ ↦ by
          rw [hτ, hw_init]
      have hu_left : EqOn u z (Iic (ts k)) := fun τ hτ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hτ h
      have hu_right : EqOn u w (Ici (ts k)) := fun τ hτ ↦ by
        rcases eq_or_lt_of_le hτ with rfl | hgt
        · dsimp [u]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hw_init]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd hgt (not_lt.mpr h)
      have hua : u a = ξ := by
        rw [hu_left (show a ≤ ts k from htk_ge), hza]
      refine ⟨u, hu_cont, hua, fun τ hτ ↦ ?_⟩
      have hIcc_union : Icc a (ts k) ∪ Icc (ts k) (ts (k + 1)) = Icc a (ts (k + 1)) :=
        Icc_union_Icc_eq_Icc htk_ge htk_le_next
      rcases lt_trichotomy τ (ts k) with hlt_tk | rfl | hgt_tk
      · have hτ_left : τ ∈ Icc a (ts k) := ⟨hτ.1, hlt_tk.le⟩
        have hderiv_z : HasDerivWithinAt u (g τ (u τ)) (Icc a (ts k)) τ := by
          have hgz : u τ = z τ := hu_left hlt_tk.le
          rw [hgz]
          exact (hz_deriv τ hτ_left).congr (fun s hs ↦ hu_left hs.2) hgz
        have hmem_nhds : Icc a (ts k) ∈ 𝓝[Icc a (ts (k + 1))] τ := by
          refine mem_nhdsWithin.mpr ⟨Iio (ts k), isOpen_Iio, hlt_tk, ?_⟩
          intro s ⟨hs_lt, hs_Icc⟩
          exact ⟨hs_Icc.1, hs_lt.le⟩
        exact hderiv_z.mono_of_mem_nhdsWithin hmem_nhds
      · have hderiv_left : HasDerivWithinAt u (g (ts k) (u (ts k))) (Icc a (ts k)) (ts k) := by
          have hgz : u (ts k) = z (ts k) := hu_left le_rfl
          rw [hgz]
          exact (hz_deriv (ts k) ⟨htk_ge, le_rfl⟩).congr (fun s hs ↦ hu_left hs.2) hgz
        have hderiv_right :
            HasDerivWithinAt u (g (ts k) (u (ts k))) (Icc (ts k) (ts (k + 1))) (ts k) := by
          have hgw : u (ts k) = w (ts k) := hu_right le_rfl
          rw [hgw]
          exact (hw_deriv (ts k) ⟨le_rfl, htk_le_next⟩).congr (fun s hs ↦ hu_right hs.1) hgw
        rw [← hIcc_union]
        exact hderiv_left.union hderiv_right
      · have hτ_right : τ ∈ Icc (ts k) (ts (k + 1)) := ⟨hgt_tk.le, hτ.2⟩
        have hderiv_w : HasDerivWithinAt u (g τ (u τ)) (Icc (ts k) (ts (k + 1))) τ := by
          have hgw : u τ = w τ := hu_right hgt_tk.le
          rw [hgw]
          exact (hw_deriv τ hτ_right).congr (fun s hs ↦ hu_right hs.1) hgw
        have hmem_nhds : Icc (ts k) (ts (k + 1)) ∈ 𝓝[Icc a (ts (k + 1))] τ := by
          refine mem_nhdsWithin.mpr ⟨Ioi (ts k), isOpen_Ioi, hgt_tk, ?_⟩
          intro s ⟨hs_gt, hs_Icc⟩
          exact ⟨hs_gt.le, hs_Icc.2⟩
        exact hderiv_w.mono_of_mem_nhdsWithin hmem_nhds
  obtain ⟨z, hz_cont, hza, hz_deriv⟩ := hstep N le_rfl
  rw [hts_N] at hz_deriv
  refine ⟨z, hz_cont, hza, hz_deriv, ?_⟩
  simpa only [hza] using norm_le_linearGrowthBound_of_hasDerivWithinAt hab hK hz_deriv
    (fun t ht ↦ hg_bound t ht (z t))

/-- **Global `C¹` Cauchy–Peano existence under linear growth** when `a < b`: yields additionally
`ContDiffOn ℝ 1 z (Icc a b)`. -/
theorem exists_global_contDiffOn_one_of_linearGrowth [ProperSpace E]
    {g : ℝ → E → E} {a b K : ℝ} (hab : a < b) (hK : 0 ≤ K)
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hg_bound : ∀ t ∈ Icc a b, ∀ x, ‖g t x‖ ≤ K * (1 + ‖x‖)) (ξ : E) :
    ∃ z : ℝ → E, Continuous z ∧ ContDiffOn ℝ 1 z (Icc a b) ∧ z a = ξ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ‖z t‖ ≤ (‖ξ‖ + K * (b - a)) * Real.exp (K * (t - a))) := by
  obtain ⟨z, hz_cont, hza, hz_deriv, hz_bound⟩ :=
    exists_global_hasDerivWithinAt_of_linearGrowth hab.le hK hg_cont hg_bound ξ
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hdiff : DifferentiableOn ℝ z (Icc a b) := fun t ht ↦ (hz_deriv t ht).differentiableWithinAt
  have hcomp : ContinuousOn (fun t ↦ g t (z t)) (Icc a b) :=
    hg_cont.comp (continuousOn_id.prodMk hz_cont.continuousOn) fun t ht ↦ ⟨ht, mem_univ _⟩
  have hdwithin : ContinuousOn (derivWithin z (Icc a b)) (Icc a b) :=
    hcomp.congr fun t ht ↦ (hz_deriv t ht).derivWithin (hu t ht)
  exact ⟨z, hz_cont, (contDiffOn_one_iff_derivWithin hu).mpr ⟨hdiff, hdwithin⟩, hza, hz_deriv,
    hz_bound⟩

end LinearGrowthExistence

/-! ### 4. Global Uniqueness, Canonical Flow, and Peano-Uniqueness Continuity -/

section LinearGrowthFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Global uniqueness under local one-sided Lipschitzness**: on any real inner product space `E`,
if `g` is locally one-sided Lipschitz on `[a, b]` and two continuous curves `z₁, z₂` on `[a, b]`
satisfy `HasDerivWithinAt zᵢ (g t (zᵢ t)) (Ici t) t` on `[a, b)` with `z₁ a = z₂ a`, then
`EqOn z₁ z₂ (Icc a b)`. -/
theorem solution_unique_of_isLocallyOneSidedLipschitzOn
    {g : ℝ → E → E} {z₁ z₂ : ℝ → E} {a b : ℝ}
    (hg_losl : IsLocallyOneSidedLipschitzOn g a b)
    (hz₁_cont : ContinuousOn z₁ (Icc a b)) (hz₂_cont : ContinuousOn z₂ (Icc a b))
    (hz₁_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt z₁ (g t (z₁ t)) (Ici t) t)
    (hz₂_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt z₂ (g t (z₂ t)) (Ici t) t)
    (hinit : z₁ a = z₂ a) :
    EqOn z₁ z₂ (Icc a b) := by
  let U : Set E := (z₁ '' Icc a b) ∪ (z₂ '' Icc a b)
  have hU_compact : IsCompact U :=
    (isCompact_Icc.image_of_continuousOn hz₁_cont).union
      (isCompact_Icc.image_of_continuousOn hz₂_cont)
  rw [isLocallyOneSidedLipschitzOn_iff] at hg_losl
  obtain ⟨H, hH⟩ := hg_losl U hU_compact
  exact solution_unique_of_isOneSidedLipschitzOn
    (fun t ht ↦ hH t (Ico_subset_Icc_self ht))
    hz₁_cont hz₁_deriv (fun t ht ↦ Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    hz₂_cont hz₂_deriv (fun t ht ↦ Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    hinit

/-- **Global existence and uniqueness** under linear growth and local one-sided Lipschitzness on a
proper real inner product space `E`. -/
theorem existsUnique_global_hasDerivWithinAt_of_linearGrowth [ProperSpace E]
    {g : ℝ → E → E} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hg_bound : ∀ t ∈ Icc a b, ∀ x, ‖g t x‖ ≤ K * (1 + ‖x‖))
    (hg_losl : IsLocallyOneSidedLipschitzOn g a b) (ξ : E) :
    ∃ z : ℝ → E, Continuous z ∧ z a = ξ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ‖z t‖ ≤ (‖ξ‖ + K * (b - a)) * Real.exp (K * (t - a))) ∧
      (∀ w : ℝ → E, ContinuousOn w (Icc a b) → w a = ξ →
        (∀ t ∈ Ico a b, HasDerivWithinAt w (g t (w t)) (Ici t) t) → EqOn w z (Icc a b)) := by
  obtain ⟨z, hz_cont, hza, hz_deriv, hz_bound⟩ :=
    exists_global_hasDerivWithinAt_of_linearGrowth hab hK hg_cont hg_bound ξ
  refine ⟨z, hz_cont, hza, hz_deriv, hz_bound, fun w hw_cont hwa hw_deriv ↦ ?_⟩
  exact solution_unique_of_isLocallyOneSidedLipschitzOn hg_losl hw_cont hz_cont.continuousOn
    hw_deriv
    (fun t ht ↦ (hz_deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (hwa.trans hza.symm)

/-- Canonical global solution flow `ODE.linearGrowthFlow g a b ξ : ℝ → E` selecting a global
continuous curve `z` with `z a = ξ` solving `HasDerivWithinAt z (g t (z t)) (Icc a b) t` on
`[a, b]` when one exists, and defaulting to `fun _ ↦ ξ` otherwise. -/
noncomputable def linearGrowthFlow (g : ℝ → E → E) (a b : ℝ) (ξ : E) : ℝ → E :=
  @dite _ (∃ z : ℝ → E, Continuous z ∧ z a = ξ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ _ ↦ ξ)

/-- Defining equality for `ODE.linearGrowthFlow`. -/
theorem linearGrowthFlow_def (g : ℝ → E → E) (a b : ℝ) (ξ : E) :
    linearGrowthFlow g a b ξ =
      @dite _ (∃ z : ℝ → E, Continuous z ∧ z a = ξ ∧
          ∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ _ ↦ ξ) :=
  rfl

/-- At the initial time `a`, `ODE.linearGrowthFlow g a b ξ a = ξ`. -/
@[simp, grind =]
theorem linearGrowthFlow_init (g : ℝ → E → E) (a b : ℝ) (ξ : E) :
    linearGrowthFlow g a b ξ a = ξ := by
  rw [linearGrowthFlow_def]
  by_cases h : ∃ z : ℝ → E, Continuous z ∧ z a = ξ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t
  · rw [dite_eq_left h]
    exact (Classical.choose_spec h).2.1
  · rw [dite_eq_right h]

/-- Global continuity of `ODE.linearGrowthFlow g a b ξ` on `ℝ`. -/
theorem continuous_linearGrowthFlow (g : ℝ → E → E) (a b : ℝ) (ξ : E) :
    Continuous (linearGrowthFlow g a b ξ) := by
  rw [linearGrowthFlow_def]
  by_cases h : ∃ z : ℝ → E, Continuous z ∧ z a = ξ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t
  · rw [dite_eq_left h]
    exact (Classical.choose_spec h).1
  · rw [dite_eq_right h]
    exact continuous_const

variable [ProperSpace E]

/-- Within-interval derivative of `ODE.linearGrowthFlow g a b ξ` on `[a, b]` under linear growth. -/
theorem hasDerivWithinAt_linearGrowthFlow {g : ℝ → E → E} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hg_bound : ∀ t ∈ Icc a b, ∀ x, ‖g t x‖ ≤ K * (1 + ‖x‖)) (ξ : E) :
    ∀ t ∈ Icc a b,
      HasDerivWithinAt (linearGrowthFlow g a b ξ)
        (g t (linearGrowthFlow g a b ξ t)) (Icc a b) t := by
  obtain ⟨z, hz_cont, hza, hz_deriv, _⟩ :=
    exists_global_hasDerivWithinAt_of_linearGrowth hab hK hg_cont hg_bound ξ
  have hex : ∃ w : ℝ → E, Continuous w ∧ w a = ξ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt w (g t (w t)) (Icc a b) t :=
    ⟨z, hz_cont, hza, hz_deriv⟩
  rw [linearGrowthFlow_def, dite_eq_left hex]
  exact (Classical.choose_spec hex).2.2

/-- `ContDiffOn ℝ 1` regularity of `ODE.linearGrowthFlow g a b ξ` on `[a, b]` when `a < b`. -/
theorem contDiffOn_one_linearGrowthFlow {g : ℝ → E → E} {a b K : ℝ} (hab : a < b) (hK : 0 ≤ K)
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hg_bound : ∀ t ∈ Icc a b, ∀ x, ‖g t x‖ ≤ K * (1 + ‖x‖)) (ξ : E) :
    ContDiffOn ℝ 1 (linearGrowthFlow g a b ξ) (Icc a b) := by
  have hderiv := hasDerivWithinAt_linearGrowthFlow hab.le hK hg_cont hg_bound ξ
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hdiff : DifferentiableOn ℝ (linearGrowthFlow g a b ξ) (Icc a b) :=
    fun t ht ↦ (hderiv t ht).differentiableWithinAt
  have hcomp : ContinuousOn (fun t ↦ g t (linearGrowthFlow g a b ξ t)) (Icc a b) :=
    hg_cont.comp (continuousOn_id.prodMk (continuous_linearGrowthFlow g a b ξ).continuousOn)
      fun t ht ↦ ⟨ht, mem_univ _⟩
  have hdwithin : ContinuousOn (derivWithin (linearGrowthFlow g a b ξ) (Icc a b)) (Icc a b) :=
    hcomp.congr fun t ht ↦ (hderiv t ht).derivWithin (hu t ht)
  exact (contDiffOn_one_iff_derivWithin hu).mpr ⟨hdiff, hdwithin⟩

/-- A priori Grönwall norm bound for `ODE.linearGrowthFlow g a b ξ` on `[a, b]`. -/
theorem norm_le_linearGrowthFlow {g : ℝ → E → E} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hg_bound : ∀ t ∈ Icc a b, ∀ x, ‖g t x‖ ≤ K * (1 + ‖x‖)) (ξ : E) :
    ∀ t ∈ Icc a b,
      ‖linearGrowthFlow g a b ξ t‖ ≤ (‖ξ‖ + K * (b - a)) * Real.exp (K * (t - a)) := by
  have hderiv := hasDerivWithinAt_linearGrowthFlow hab hK hg_cont hg_bound ξ
  simpa only [linearGrowthFlow_init] using
    norm_le_linearGrowthBound_of_hasDerivWithinAt hab hK hderiv
      fun t ht ↦ hg_bound t ht (linearGrowthFlow g a b ξ t)

/-- Any continuous right-differentiable solution on `[a, b)` starting at `ξ` agrees on `[a, b]`
with `ODE.linearGrowthFlow g a b ξ` when `g` is locally one-sided Lipschitz on `[a, b]`. -/
theorem eqOn_linearGrowthFlow {g : ℝ → E → E} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hg_bound : ∀ t ∈ Icc a b, ∀ x, ‖g t x‖ ≤ K * (1 + ‖x‖))
    (hg_losl : IsLocallyOneSidedLipschitzOn g a b) {ξ : E} {z : ℝ → E}
    (hz_cont : ContinuousOn z (Icc a b)) (hz_init : z a = ξ)
    (hz_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt z (g t (z t)) (Ici t) t) :
    EqOn z (linearGrowthFlow g a b ξ) (Icc a b) := by
  have hflow_deriv := hasDerivWithinAt_linearGrowthFlow hab hK hg_cont hg_bound ξ
  exact solution_unique_of_isLocallyOneSidedLipschitzOn hg_losl hz_cont
    (continuous_linearGrowthFlow g a b ξ).continuousOn hz_deriv
    (fun t ht ↦ (hflow_deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (by simp [hz_init])

/-- Any `HasDerivWithinAt` solution on `[a, b]` starting at `ξ` agrees on `[a, b]` with
`ODE.linearGrowthFlow g a b ξ` when `g` is locally one-sided Lipschitz on `[a, b]`. -/
theorem eqOn_linearGrowthFlow_of_hasDerivWithinAt {g : ℝ → E → E} {a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hg_bound : ∀ t ∈ Icc a b, ∀ x, ‖g t x‖ ≤ K * (1 + ‖x‖))
    (hg_losl : IsLocallyOneSidedLipschitzOn g a b) {ξ : E} {z : ℝ → E}
    (hz_init : z a = ξ)
    (hz_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt z (g t (z t)) (Icc a b) t) :
    EqOn z (linearGrowthFlow g a b ξ) (Icc a b) :=
  eqOn_linearGrowthFlow hab hK hg_cont hg_bound hg_losl
    (fun t ht ↦ (hz_deriv t ht).continuousWithinAt) hz_init
    (fun t ht ↦ (hz_deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))

/-- Helper: extract a strictly increasing subsequence from a sequence failing convergence. -/
private lemma exists_strictMono_dist_ge_of_not_tendsto {X : Type*} [PseudoMetricSpace X]
    {u : ℕ → X} {u₀ : X} (h : ¬ Tendsto u atTop (𝓝 u₀)) :
    ∃ ε > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ε ≤ dist (u (φ k)) u₀ := by
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, hfreq⟩ := h
  have hstep : ∀ n : ℕ, ∃ m > n, ε ≤ dist (u m) u₀ := fun n ↦ by
    obtain ⟨m, hm_ge, hm_dist⟩ := hfreq (n + 1)
    exact ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hm_ge, hm_dist⟩
  let φ : ℕ → ℕ := Nat.rec (hfreq 0).choose fun _ k ↦ (hstep k).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hstep (φ k)).choose_spec.1
  have hφ_dist : ∀ k, ε ≤ dist (u (φ k)) u₀ := by
    intro k
    cases k with
    | zero => exact (hfreq 0).choose_spec.2
    | succ k => exact (hstep (φ k)).choose_spec.2
  exact ⟨ε, hε, φ, hφ_mono, hφ_dist⟩

/-- **Continuous dependence on initial values (Peano–uniqueness compactness extraction)**: if
`a ≤ b`, `0 ≤ K`, `g` is jointly continuous on `[a, b] × E` with linear growth `K * (1 + ‖x‖)`
and locally one-sided Lipschitz on `[a, b]`, and `ξs n → ξ`, then
`linearGrowthFlow g a b (ξs n)` converges uniformly on `[a, b]` to `linearGrowthFlow g a b ξ`. -/
theorem tendsto_linearGrowthFlow_of_tendsto {g : ℝ → E → E} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hg_bound : ∀ t ∈ Icc a b, ∀ x, ‖g t x‖ ≤ K * (1 + ‖x‖))
    (hg_losl : IsLocallyOneSidedLipschitzOn g a b) {ξs : ℕ → E} {ξ : E}
    (hξ : Tendsto ξs atTop (𝓝 ξ)) :
    TendstoUniformlyOn (fun n ↦ linearGrowthFlow g a b (ξs n))
      (linearGrowthFlow g a b ξ) atTop (Icc a b) := by
  classical
  have hbdd_ξ : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ n, ‖ξs n‖ ≤ R₀ := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hξ 1 one_pos
    let S₀ : ℝ := (Finset.range (N₀ + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun n ↦ ‖ξs n‖
    let R₀ : ℝ := max (‖ξ‖ + 1) S₀
    refine ⟨R₀, le_trans (by positivity) (le_max_left _ _), fun n ↦ ?_⟩
    by_cases hn : n < N₀ + 1
    · exact (Finset.le_sup' (fun m ↦ ‖ξs m‖) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · have hn_ge : N₀ ≤ n := by omega
      have hdist := (hN₀ n hn_ge).le
      rw [dist_eq_norm] at hdist
      have htri : ‖ξs n‖ ≤ ‖ξs n - ξ‖ + ‖ξ‖ := by
        calc
          ‖ξs n‖ = ‖(ξs n - ξ) + ξ‖ := by simp
          _ ≤ ‖ξs n - ξ‖ + ‖ξ‖ := norm_add_le _ _
      have hmax : ‖ξ‖ + 1 ≤ R₀ := le_max_left _ _
      linarith
  obtain ⟨R₀, hR₀_nonneg, hR₀⟩ := hbdd_ξ
  let R : ℝ := (R₀ + K * (b - a)) * Real.exp (K * (b - a))
  have hR_nonneg : 0 ≤ R := by positivity
  have hz_bound : ∀ n, ∀ t ∈ Icc a b, ‖linearGrowthFlow g a b (ξs n) t‖ ≤ R := by
    intro n t ht
    have h1 := norm_le_linearGrowthFlow hab hK hg_cont hg_bound (ξs n) t ht
    have h2 : ‖ξs n‖ + K * (b - a) ≤ R₀ + K * (b - a) := by linarith [hR₀ n]
    have h3 : Real.exp (K * (t - a)) ≤ Real.exp (K * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hK)
    exact h1.trans (mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity))
  let M : ℝ := K * (1 + R)
  have hM_nonneg : 0 ≤ M := by positivity
  let Mnn : ℝ≥0 := ⟨M, hM_nonneg⟩
  let γ : ℕ → C(Icc a b, E) := fun n ↦
    ⟨fun t ↦ linearGrowthFlow g a b (ξs n) t,
      (continuous_linearGrowthFlow g a b (ξs n)).continuousOn.domRestrict⟩
  let γstar : C(Icc a b, E) :=
    ⟨fun t ↦ linearGrowthFlow g a b ξ t,
      (continuous_linearGrowthFlow g a b ξ).continuousOn.domRestrict⟩
  have hγ_lip : ∀ n, LipschitzWith Mnn (γ n) := by
    intro n
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
    have hderiv := hasDerivWithinAt_linearGrowthFlow hab hK hg_cont hg_bound (ξs n)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := linearGrowthFlow g a b (ξs n))
      (f' := fun r ↦ g r (linearGrowthFlow g a b (ξs n) r))
      (s := Icc a b) (C := M)
      hderiv
      (fun r hr ↦ (hg_bound r hr _).trans
        (mul_le_mul_of_nonneg_left (by linarith [hz_bound n r hr]) hK))
      (convex_Icc a b) t.property s.property
    rw [Real.norm_eq_abs] at hmv
    exact hmv
  have hcompact_range : IsCompact (closure (Set.range γ)) := by
    have hequi : Equicontinuous (fun n ↦ ⇑(γ n)) :=
      Metric.equicontinuous_of_continuity_modulus (fun d ↦ (Mnn : ℝ) * d)
        (by simpa only [mul_zero] using
          ((continuous_const_mul (Mnn : ℝ)).continuousAt (x := (0 : ℝ))).tendsto)
        (fun n ↦ ⇑(γ n)) fun x y n ↦ (hγ_lip n).dist_le_mul x y
    exact ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun t ↦
      ⟨closedBall (0 : E) R, isCompact_closedBall 0 R, fun n ↦ by
        rw [mem_closedBall_zero_iff]
        exact hz_bound n t t.property⟩
  have hγ_tendsto : Tendsto γ atTop (𝓝 γstar) := by
    by_contra hnot
    obtain ⟨ε, hε, φ, hφ_mono, hφ_dist⟩ := exists_strictMono_dist_ge_of_not_tendsto hnot
    obtain ⟨γ_lim, -, ψ, hψ_mono, hlim⟩ := hcompact_range.tendsto_subseq
      (fun k ↦ subset_closure (mem_range_self (φ k)))
    let χ : ℕ → ℕ := φ ∘ ψ
    have hχ_mono : StrictMono χ := hφ_mono.comp hψ_mono
    have hlim' : Tendsto (fun k ↦ γ (χ k)) atTop (𝓝 γ_lim) := hlim
    let w : ℝ → E := fun t ↦ γ_lim (projIcc a b hab t)
    have hw_cont : Continuous w := γ_lim.continuous.comp continuous_projIcc
    have hw_eq : ∀ (t : ℝ) (ht : t ∈ Icc a b), w t = γ_lim ⟨t, ht⟩ := fun t ht ↦ by
      simp only [w, projIcc_of_mem hab ht]
    have hpt_lim : ∀ t ∈ Icc a b,
        Tendsto (fun k ↦ linearGrowthFlow g a b (ξs (χ k)) t) atTop (𝓝 (w t)) := by
      intro t ht
      have heval : Continuous fun f : C(Icc a b, E) ↦ f (⟨t, ht⟩ : Icc a b) :=
        continuous_eval_const (⟨t, ht⟩ : Icc a b)
      have hconv := (heval.continuousAt.tendsto).comp hlim'
      rw [hw_eq t ht]
      exact hconv
    have hwa : w a = ξ := by
      have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
      have h1 := hpt_lim a ha_mem
      have h2 : Tendsto (fun k ↦ linearGrowthFlow g a b (ξs (χ k)) a) atTop (𝓝 ξ) := by
        simpa only [Function.comp_def, linearGrowthFlow_init] using hξ.comp hχ_mono.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    have hw_int : ∀ t ∈ Icc a b, w t = ξ + ∫ s in a..t, g s (w s) := by
      intro t ht
      have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
      have hk_eq : ∀ k, linearGrowthFlow g a b (ξs (χ k)) t - ξs (χ k) =
          ∫ s in a..t, g s (linearGrowthFlow g a b (ξs (χ k)) s) := by
        intro k
        have hderiv := hasDerivWithinAt_linearGrowthFlow hab hK hg_cont hg_bound (ξs (χ k))
        have hcont_g : ContinuousOn (fun s ↦ g s (linearGrowthFlow g a b (ξs (χ k)) s)) (Icc a t) :=
          (hg_cont.mono (Set.prod_mono hsub (subset_univ _))).comp
            (continuousOn_id.prodMk
              (continuous_linearGrowthFlow g a b (ξs (χ k))).continuousOn)
            fun s hs ↦ ⟨hs, mem_univ _⟩
        have hint_g : IntervalIntegrable
            (fun s ↦ g s (linearGrowthFlow g a b (ξs (χ k)) s)) volume a t := by
          rw [← uIcc_of_le ht.1] at hcont_g
          exact hcont_g.intervalIntegrable
        have hderiv_Ioo : ∀ s ∈ Ioo a t,
            HasDerivAt (linearGrowthFlow g a b (ξs (χ k)))
              (g s (linearGrowthFlow g a b (ξs (χ k)) s)) s := fun s hs ↦
          (hderiv s (Ioo_subset_Icc_self ⟨hs.1, hs.2.trans_le ht.2⟩)).hasDerivAt
            (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
          (continuous_linearGrowthFlow g a b (ξs (χ k))).continuousOn hderiv_Ioo hint_g
        simpa only [linearGrowthFlow_init] using hftc.symm
      have hint_lim : Tendsto
          (fun k ↦ ∫ s in a..t, g s (linearGrowthFlow g a b (ξs (χ k)) s))
          atTop (𝓝 (∫ s in a..t, g s (w s))) := by
        simp_rw [intervalIntegral.integral_of_le ht.1]
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M)
          (fun k ↦ ?_) (continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (fun k ↦ ?_) ?_
        · have hsub_Ioc : Ioc a t ⊆ Icc a b := Ioc_subset_Icc_self.trans hsub
          have hc :
              ContinuousOn (fun s ↦ g s (linearGrowthFlow g a b (ξs (χ k)) s)) (Ioc a t) :=
            (hg_cont.mono (Set.prod_mono hsub_Ioc (subset_univ _))).comp
              (continuousOn_id.prodMk (continuous_linearGrowthFlow g a b (ξs (χ k))).continuousOn)
              fun s hs ↦ ⟨hs, mem_univ _⟩
          exact hc.aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hs_mem : s ∈ Icc a b := hsub ⟨hs.1.le, hs.2⟩
          exact (hg_bound s hs_mem _).trans
            (mul_le_mul_of_nonneg_left (by linarith [hz_bound (χ k) s hs_mem]) hK)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hs_mem : s ∈ Icc a b := hsub ⟨hs.1.le, hs.2⟩
          have hpair : Tendsto (fun k ↦ (s, linearGrowthFlow g a b (ξs (χ k)) s))
              atTop (𝓝 (s, w s)) :=
            tendsto_const_nhds.prodMk_nhds (hpt_lim s hs_mem)
          have hcont_at : ContinuousWithinAt (uncurry g) (Icc a b ×ˢ univ) (s, w s) :=
            hg_cont (s, w s) ⟨hs_mem, mem_univ _⟩
          have hmem_within : ∀ k, (s, linearGrowthFlow g a b (ξs (χ k)) s) ∈ Icc a b ×ˢ univ :=
            fun _ ↦ ⟨hs_mem, mem_univ _⟩
          exact hcont_at.tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hpair, Eventually.of_forall hmem_within⟩)
      have h_lhs : Tendsto (fun k ↦ linearGrowthFlow g a b (ξs (χ k)) t - ξs (χ k))
          atTop (𝓝 (w t - ξ)) :=
        (hpt_lim t ht).sub (hξ.comp hχ_mono.tendsto_atTop)
      have heq_sub : w t - ξ = ∫ s in a..t, g s (w s) :=
        tendsto_nhds_unique h_lhs (hint_lim.congr fun k ↦ (hk_eq k).symm)
      exact (eq_add_of_sub_eq heq_sub).trans (add_comm _ _)
    have hw_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt w (g t (w t)) (Icc a b) t := by
      intro t ht
      let F : ℝ → E := fun s ↦ g (projIcc a b hab s) (w (projIcc a b hab s))
      have hF_cont : Continuous F :=
        hg_cont.comp_continuous
          ((continuous_subtypeVal.comp (continuous_projIcc (h := hab))).prodMk
            (hw_cont.comp (continuous_subtypeVal.comp (continuous_projIcc (h := hab)))))
          fun s ↦ ⟨(projIcc a b hab s).property, mem_univ _⟩
      have hprim : HasDerivAt (fun r ↦ ξ + ∫ s in a..r, F s) (g t (w t)) t := by
        simpa only [F, projIcc_of_mem hab ht] using
          (hF_cont.integral_hasStrictDerivAt a t).hasDerivAt.const_add ξ
      have hEq : ∀ r ∈ Icc a b, w r = ξ + ∫ s in a..r, F s := fun r hr ↦ by
        rw [hw_int r hr]
        refine congrArg (ξ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
        have hs_mem : s ∈ Icc a b := by
          rw [uIcc_of_le hr.1] at hs
          exact ⟨hs.1, hs.2.trans hr.2⟩
        simp only [F, projIcc_of_mem hab hs_mem]
      exact hprim.hasDerivWithinAt.congr hEq (hEq t ht)
    have heq_flow : EqOn w (linearGrowthFlow g a b ξ) (Icc a b) :=
      eqOn_linearGrowthFlow_of_hasDerivWithinAt hab hK hg_cont hg_bound hg_losl hwa hw_deriv
    have hγ_eq : γ_lim = γstar := by
      ext t
      rw [← hw_eq t.val t.property, heq_flow t.property]
      rfl
    rw [hγ_eq] at hlim'
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim' ε hε
    exact (hN N le_rfl).not_ge (hφ_dist (ψ N))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hγ_tendsto ε hε
  refine eventually_atTop.mpr ⟨N₁, fun n hn t ht ↦ ?_⟩
  have hdist : dist (γ n) γstar < ε := hN₁ n hn
  have hpt : dist (γ n (⟨t, ht⟩ : Icc a b)) (γstar (⟨t, ht⟩ : Icc a b)) ≤ dist (γ n) γstar :=
    ContinuousMap.dist_apply_le_dist (⟨t, ht⟩ : Icc a b)
  rw [dist_comm]
  exact hpt.trans_lt hdist

/-- Pointwise continuous dependence of `ODE.linearGrowthFlow g a b ξ t` on initial state `ξ`. -/
theorem tendsto_linearGrowthFlow_apply_of_tendsto {g : ℝ → E → E} {a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hg_bound : ∀ t ∈ Icc a b, ∀ x, ‖g t x‖ ≤ K * (1 + ‖x‖))
    (hg_losl : IsLocallyOneSidedLipschitzOn g a b) {ξs : ℕ → E} {ξ : E}
    (hξ : Tendsto ξs atTop (𝓝 ξ)) {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun n ↦ linearGrowthFlow g a b (ξs n) t) atTop (𝓝 (linearGrowthFlow g a b ξ t)) :=
  (tendsto_linearGrowthFlow_of_tendsto hab hK hg_cont hg_bound hg_losl hξ).tendsto_at ht

end LinearGrowthFlow

/-! ### 5. Domain-Authentic Positive and Sharpness Witnesses -/

section Witnesses

/-- **Non-uniqueness without local one-sided Lipschitzness**: on `ℝ`, the continuous vector field
`g(t, x) = 3 * |x| ^ (2 / 3)` satisfies the linear-growth bound `‖g t x‖ ≤ 3 * (1 + ‖x‖)`
everywhere, yet the initial value problem `z'(t) = g(t, z(t))` with `z(0) = 0` admits two distinct
`C¹` global solutions `z₁(t) = 0` and `z₂(t) = t ^ 3`. -/
theorem linearGrowth_nonunique_witness :
    let g : ℝ → ℝ → ℝ := fun _ x ↦ 3 * |x| ^ ((2 : ℝ) / 3)
    Continuous (uncurry g) ∧
    (∀ t x : ℝ, ‖g t x‖ ≤ 3 * (1 + ‖x‖)) ∧
    ∃ z₁ z₂ : ℝ → ℝ, ContDiff ℝ 1 z₁ ∧ ContDiff ℝ 1 z₂ ∧ z₁ 0 = 0 ∧ z₂ 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt z₁ (g t (z₁ t)) t) ∧
      (∀ t : ℝ, HasDerivAt z₂ (g t (z₂ t)) t) ∧
      z₁ 1 ≠ z₂ 1 := by
  let g : ℝ → ℝ → ℝ := fun _ x ↦ 3 * |x| ^ ((2 : ℝ) / 3)
  refine ⟨?_, ?_, fun _ ↦ 0, fun t ↦ t ^ 3, contDiff_const, (contDiff_id.pow 3),
    rfl, by norm_num, ?_, ?_, by norm_num⟩
  · have hcont_abs : Continuous fun p : ℝ × ℝ ↦ |p.2| := continuous_abs.comp continuous_snd
    exact continuous_const.mul (hcont_abs.rpow_const fun _ ↦ Or.inr (by norm_num))
  · intro _ x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    have hpow : |x| ^ ((2 : ℝ) / 3) ≤ 1 + |x| := by
      rcases le_or_gt |x| 1 with hx | hx
      · calc
          |x| ^ ((2 : ℝ) / 3) ≤ (1 : ℝ) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow (abs_nonneg x) hx (by norm_num)
          _ = 1 := Real.one_rpow _
          _ ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg x)
      · calc
          |x| ^ ((2 : ℝ) / 3) ≤ |x| ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
          _ = |x| := Real.rpow_one _
          _ ≤ 1 + |x| := le_add_of_nonneg_left zero_le_one
    linarith
  · intro t
    simpa [g] using hasDerivAt_const t (0 : ℝ)
  · intro t
    have hpow : |(t : ℝ) ^ 3| ^ ((2 : ℝ) / 3) = t ^ 2 := by
      rw [abs_pow, ← Real.rpow_natCast |t| 3, ← Real.rpow_mul (abs_nonneg t),
        show ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    exact (hasDerivAt_pow 3 t).congr_deriv (by dsimp [g]; rw [hpow])

/-- Negative witness: `x ↦ 3 * |x| ^ (2 / 3)` is **not** `IsOneSidedLipschitzOn` on
`Metric.closedBall (0 : ℝ) 1` for any constant `L : ℝ`. -/
theorem not_isOneSidedLipschitzOn_three_mul_abs_rpow_two_thirds (L : ℝ) :
    ¬ IsOneSidedLipschitzOn (fun x : ℝ ↦ 3 * |x| ^ ((2 : ℝ) / 3)) L (closedBall (0 : ℝ) 1) := by
  rw [isOneSidedLipschitzOn_iff]
  push Not
  let ε : ℝ := min 1 (1 / (max L 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hL_eps : L * ε ≤ 1 := by
    have h1 : ε ≤ 1 / (max L 1) := min_le_right _ _
    have hmax_pos : 0 < max L 1 := by positivity
    calc
      L * ε ≤ max L 1 * ε := mul_le_mul_of_nonneg_right (le_max_left L 1) hε_pos.le
      _ ≤ max L 1 * (1 / max L 1) := mul_le_mul_of_nonneg_left h1 hmax_pos.le
      _ = 1 := mul_one_div_cancel hmax_pos.ne'
  refine ⟨ε ^ 3, ?_, 0, mem_closedBall_self zero_le_one, ?_⟩
  · rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε_pos.le 3)]
    exact pow_le_one₀ hε_pos.le hε_le_one
  · have hpow : |ε ^ 3| ^ ((2 : ℝ) / 3) = ε ^ 2 := by
      rw [abs_pow, abs_of_nonneg hε_pos.le, ← Real.rpow_natCast ε 3,
        ← Real.rpow_mul hε_pos.le,
        show ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [Real.inner_apply, abs_zero, Real.zero_rpow (by norm_num), mul_zero, sub_zero, sub_zero,
      hpow, Real.norm_eq_abs, sq_abs]
    have hε5_pos : 0 < ε ^ 5 := pow_pos hε_pos 5
    have hlt : L * ε < 3 := by linarith
    calc
      L * (ε ^ 3) ^ 2 = (L * ε) * ε ^ 5 := by ring
      _ < 3 * ε ^ 5 := mul_lt_mul_of_pos_right hlt hε5_pos
      _ = 3 * ε ^ 2 * ε ^ 3 := by ring

/-- **Non-Lipschitz globally dissipative linear-growth flow witness**: on `ℝ`, the continuous
signed square-root field `g(t, x) = -sign(x) * √|x|` satisfies linear growth `|g t x| ≤ 1 + |x|`,
is globally dissipative (`IsDissipativeOn (g t) univ`, hence `IsLocallyOneSidedLipschitzOn g a b`),
fails local Lipschitzness at `0` on every ball `Metric.ball 0 r` (`r > 0`), yet admits a unique
global `linearGrowthFlow` converging uniformly on `[a, b]` as initial values converge. -/
theorem dissipative_root_linearGrowthFlow_witness :
    let g : ℝ → ℝ → ℝ := fun _ x ↦ if x ≤ 0 then Real.sqrt (-x) else -Real.sqrt x
    Continuous (uncurry g) ∧
    (∀ t x : ℝ, ‖g t x‖ ≤ 1 * (1 + ‖x‖)) ∧
    (∀ t : ℝ, IsDissipativeOn (g t) univ) ∧
    (∀ a b : ℝ, IsLocallyOneSidedLipschitzOn g a b) ∧
    (∀ r > (0 : ℝ), ∀ L : ℝ≥0, ¬ LipschitzOnWith L (g 0) (ball (0 : ℝ) r)) ∧
    (∀ a b ξ : ℝ, a ≤ b →
      linearGrowthFlow g a b ξ a = ξ ∧
      ∀ t ∈ Icc a b,
        HasDerivWithinAt (linearGrowthFlow g a b ξ) (g t (linearGrowthFlow g a b ξ t))
          (Icc a b) t) ∧
    (∀ (a b : ℝ) (ξs : ℕ → ℝ) (ξ : ℝ), a ≤ b → Tendsto ξs atTop (𝓝 ξ) →
      TendstoUniformlyOn (fun n ↦ linearGrowthFlow g a b (ξs n))
        (linearGrowthFlow g a b ξ) atTop (Icc a b)) := by
  let g : ℝ → ℝ → ℝ := fun _ x ↦ if x ≤ 0 then Real.sqrt (-x) else -Real.sqrt x
  have hg_cont : Continuous (uncurry g) := by
    have hleft : Continuous fun p : ℝ × ℝ ↦ Real.sqrt (-p.2) :=
      Real.continuous_sqrt.comp continuous_snd.neg
    have hright : Continuous fun p : ℝ × ℝ ↦ -Real.sqrt p.2 :=
      (Real.continuous_sqrt.comp continuous_snd).neg
    exact hleft.if_le hright continuous_snd continuous_const fun p hp ↦ by simp [hp]
  have hg_bound : ∀ t x : ℝ, ‖g t x‖ ≤ 1 * (1 + ‖x‖) := by
    intro _ x
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsqrt_le : ∀ r : ℝ, 0 ≤ r → Real.sqrt r ≤ 1 + r := fun r hr ↦ by
      nlinarith [Real.sq_sqrt hr, Real.sqrt_nonneg r]
    by_cases hx : x ≤ 0
    · simp only [g, hx, ↓reduceIte, abs_of_nonneg (Real.sqrt_nonneg (-x))]
      rw [abs_of_nonpos hx]
      exact hsqrt_le (-x) (neg_nonneg.mpr hx)
    · have hx_pos : 0 < x := lt_of_not_ge hx
      simp only [g, hx, ↓reduceIte, abs_neg, abs_of_nonneg (Real.sqrt_nonneg x)]
      rw [abs_of_nonneg hx_pos.le]
      exact hsqrt_le x hx_pos.le
  have hg_anti : Antitone (g 0) := by
    intro x y hxy
    by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0
    · simp only [g, hx, hy, ↓reduceIte]
      exact Real.sqrt_le_sqrt (neg_le_neg hxy)
    · have hy_pos : 0 < y := lt_of_not_ge hy
      simp only [g, hx, hy, ↓reduceIte]
      exact le_trans (neg_nonpos.mpr (Real.sqrt_nonneg y)) (Real.sqrt_nonneg (-x))
    · exfalso
      exact hx (hy.trans' hxy)
    · have hx_pos : 0 < x := lt_of_not_ge hx
      have hy_pos : 0 < y := lt_of_not_ge hy
      simp only [g, hx, hy, ↓reduceIte, neg_le_neg_iff]
      exact Real.sqrt_le_sqrt hxy
  have hg_diss : ∀ t : ℝ, IsDissipativeOn (g t) univ := by
    intro t
    rw [isDissipativeOn_iff]
    intro x _ y _
    rw [Real.inner_apply]
    rcases le_total x y with hxy | hyx
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hg_anti hxy)) (sub_nonpos.mpr hxy)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hg_anti hyx)) (sub_nonneg.mpr hyx)
  have hg_losl : ∀ a b : ℝ, IsLocallyOneSidedLipschitzOn g a b := by
    intro a b
    rw [isLocallyOneSidedLipschitzOn_iff]
    intro U _
    exact ⟨0, fun t _ ↦ (hg_diss t).mono_set (subset_univ _)⟩
  have hg_not_lip : ∀ r > (0 : ℝ), ∀ L : ℝ≥0, ¬ LipschitzOnWith L (g 0) (ball (0 : ℝ) r) := by
    intro r hr L hlip
    let x : ℝ := min (r / 2) (1 / ((L : ℝ) + 1) ^ 2)
    have hx_pos : 0 < x := lt_min (half_pos hr) (by positivity)
    have hx_ball : x ∈ ball (0 : ℝ) r := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hx_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have hdist := hlip.dist_le_mul x hx_ball 0 (mem_ball_self hr)
    have hgx : g 0 x = -Real.sqrt x := ite_eq_right_iff.mpr fun h ↦ absurd hx_pos (not_lt.mpr h)
    have hg0 : g 0 0 = 0 := by simp [g]
    rw [hgx, hg0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg x), abs_of_pos hx_pos] at hdist
    have hsq : Real.sqrt x ≤ 1 / ((L : ℝ) + 1) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      simpa only [div_pow, one_pow] using min_le_right (r / 2) (1 / ((L : ℝ) + 1) ^ 2)
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hL_lt : (L : ℝ) * Real.sqrt x < 1 := by
      calc
        (L : ℝ) * Real.sqrt x ≤ (L : ℝ) * (1 / ((L : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsq L.coe_nonneg
        _ = (L : ℝ) / ((L : ℝ) + 1) := by ring
        _ < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hmul : (L : ℝ) * x < Real.sqrt x := by
      calc
        (L : ℝ) * x = (L : ℝ) * (Real.sqrt x * Real.sqrt x) := by rw [Real.mul_self_sqrt hx_pos.le]
        _ = ((L : ℝ) * Real.sqrt x) * Real.sqrt x := by ring
        _ < 1 * Real.sqrt x := mul_lt_mul_of_pos_right hL_lt hsqrt_pos
        _ = Real.sqrt x := one_mul _
    linarith
  refine ⟨hg_cont, hg_bound, hg_diss, hg_losl, hg_not_lip, ?_, ?_⟩
  · intro a b ξ hab
    exact ⟨linearGrowthFlow_init g a b ξ,
      hasDerivWithinAt_linearGrowthFlow hab zero_le_one hg_cont.continuousOn
        (fun t _ x ↦ hg_bound t x) ξ⟩
  · intro a b ξs ξ hab hξ
    exact tendsto_linearGrowthFlow_of_tendsto hab zero_le_one hg_cont.continuousOn
      (fun t _ x ↦ hg_bound t x) (hg_losl a b) hξ

/-- **Finite-time blowup sharpness witness without linear growth**: on `ℝ`, the smooth vector
field `g(t, x) = 1 + x ^ 2` is locally one-sided Lipschitz on every interval `[a, b]`, fails the
linear-growth condition `‖g t x‖ ≤ K * (1 + ‖x‖)` for every `K ≥ 0`, and admits no global
`HasDerivWithinAt` solution on `[0, 2]` starting from `0` at `t = 0`. -/
theorem not_exists_global_sq_add_one_witness :
    let g : ℝ → ℝ → ℝ := fun _ x ↦ 1 + x ^ 2
    ContDiff ℝ ⊤ (uncurry g) ∧
    (∀ a b : ℝ, IsLocallyOneSidedLipschitzOn g a b) ∧
    (¬ ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, ‖g 0 x‖ ≤ K * (1 + ‖x‖)) ∧
    (¬ ∃ z : ℝ → ℝ, z 0 = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 2, HasDerivWithinAt z (g t (z t)) (Icc 0 2) t) := by
  let g : ℝ → ℝ → ℝ := fun _ x ↦ 1 + x ^ 2
  refine ⟨contDiff_const.add (contDiff_snd.pow 2), ?_, ?_, ?_⟩
  · intro a b
    rw [isLocallyOneSidedLipschitzOn_iff]
    intro U hU
    obtain ⟨R, hR⟩ := hU.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨2 * |R|, fun _ _ ↦ ?_⟩
    rw [isOneSidedLipschitzOn_iff]
    intro x hx y hy
    have hxR : |x| ≤ |R| := by
      have h := mem_closedBall_zero_iff.mp (hR hx)
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_abs_self R)
    have hyR : |y| ≤ |R| := by
      have h := mem_closedBall_zero_iff.mp (hR hy)
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_abs_self R)
    rw [Real.inner_apply]
    have hsum : x + y ≤ 2 * |R| := by linarith [le_abs_self x, le_abs_self y]
    have hfac : (g 0 x - g 0 y) * (x - y) = (x + y) * (x - y) ^ 2 := by
      dsimp [g]
      ring
    rw [hfac, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
  · rintro ⟨K, hK, hbound⟩
    have h1 := hbound (K + 2)
    have hpos : 0 ≤ 1 + (K + 2) ^ 2 := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos,
      abs_of_nonneg (by linarith)] at h1
    nlinarith
  · rintro ⟨z, hz0, hz_deriv⟩
    let f : ℝ → ℝ := fun t ↦ Real.arctan (z t) - t
    have hf_deriv : ∀ t ∈ Icc (0 : ℝ) 2, HasDerivWithinAt f 0 (Icc 0 2) t := by
      intro t ht
      have harctan : HasDerivAt Real.arctan (1 / (1 + (z t) ^ 2)) (z t) :=
        Real.hasDerivAt_arctan (z t)
      have hcomp := harctan.comp_hasDerivWithinAt t (hz_deriv t ht)
      have hpos : (1 : ℝ) + (z t) ^ 2 ≠ 0 := by positivity
      have h1 : (1 / (1 + (z t) ^ 2)) * g t (z t) = 1 := by
        dsimp [g]
        field_simp [hpos]
      rw [h1] at hcomp
      simpa only [f, Function.comp_def, id_eq, sub_self] using
        hcomp.fun_sub (hasDerivWithinAt_id t (Icc 0 2))
    have hsub : ‖f 2 - f 0‖ ≤ 0 * ‖(2 : ℝ) - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf_deriv (fun _ _ ↦ by simp)
        (convex_Icc 0 2) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hsub
    have hf0 : f 0 = 0 := by simp [f, hz0]
    have harctan2 : Real.arctan (z 2) = 2 := by linarith [hsub, hf0]
    have hlt : Real.arctan (z 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two (z 2)
    have hpi : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
    linarith

end Witnesses

end ODE
