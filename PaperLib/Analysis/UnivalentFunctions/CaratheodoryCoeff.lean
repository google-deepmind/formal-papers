module

public import PaperLib.Analysis.Complex.PositiveRealPart

import PaperLib.Analysis.UnivalentFunctions.Subordination
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Second-Order Carathéodory Coefficient Parameterization and Extremal Uniqueness

This module establishes the Libera–Złotkiewicz / Cho–Kowalczyk–Lecko–Śmiarowska second-order
coefficient parameterization for the normalized Carathéodory class $\mathcal{P}$ on
`Metric.ball (0 : ℂ) 1`, together with the rotational invariance of $\mathcal{P}$ and the exact
uniqueness characterization of its first- and second-order extremal functions.

## Main declarations

- `Complex.caratheodoryExtremalOne`, `Complex.caratheodoryExtremalTwo`: the first- and second-order
  extremal rational Carathéodory functions `p_1(t₁; z)` and `p_2(t₁, t₂; z)`, with definitional,
  evaluation, membership, and first- and second-order Taylor coefficient formulas.
- `Complex.IsNormalizedCaratheodory.comp_mul`,
  `Complex.IsNormalizedCaratheodory.deriv_comp_mul_zero`,
  `Complex.IsNormalizedCaratheodory.iteratedDeriv_two_comp_mul_zero_div_two`: rotational and
  radial scaling invariance of $\mathcal{P}$ and its action on the first two Taylor coefficients.
- `Complex.IsNormalizedCaratheodory.exists_coeff_one_two_repr`: second-order Carathéodory
  coefficient parameterization `p₁ = 2 t₁`, `p₂ = 2 t₁² + 2 (1 - ‖t₁‖²) t₂` with `‖t₁‖, ‖t₂‖ ≤ 1`.
- `Complex.IsNormalizedCaratheodory.eqOn_caratheodoryExtremalOne_of_deriv_zero`,
  `Complex.IsNormalizedCaratheodory.eqOn_caratheodoryExtremalTwo_of_coeff`: extremal uniqueness
  on `Metric.ball (0 : ℂ) 1` when `‖t₁‖ = 1` or when `‖t₁‖ < 1` and `‖t₂‖ = 1`.
- `Complex.not_exists_isNormalizedCaratheodory_coeff_two_zero`,
  `Complex.isNormalizedCaratheodory_caratheodoryExtremalOne_one`,
  `Complex.isNormalizedCaratheodory_caratheodoryExtremalTwo_zero_one`: sharpness obstruction and
  non-vacuity witnesses.

## References

* Raju Biswas, *On certain subclasses of analytic and harmonic mappings*, arXiv:2505.19160
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Rotational invariance of the normalized Carathéodory class -/

section RotationalInvariance

/-- The normalized Carathéodory class $\mathcal{P}$ is closed under precomposition with
multiplication by any scalar `u : ℂ` satisfying `‖u‖ ≤ 1`. -/
theorem IsNormalizedCaratheodory.comp_mul {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {u : ℂ} (hu : ‖u‖ ≤ 1) : IsNormalizedCaratheodory (fun z ↦ p (u * z)) := by
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖u‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg z)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  have hp' := isNormalizedCaratheodory_iff.mp hp
  have hcomp : IsCaratheodoryOnDisc (p ∘ fun z ↦ u * z) :=
    hp'.1.comp_mapsTo ((differentiableOn_const u).mul differentiableOn_id) hmaps
  exact isNormalizedCaratheodory_iff.mpr ⟨hcomp, by simp [hp'.2]⟩

/-- First Taylor coefficient of a scaled or rotated normalized Carathéodory function
`z ↦ p (u * z)` at `0`. -/
theorem IsNormalizedCaratheodory.deriv_comp_mul_zero {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    (u : ℂ) : deriv (fun z ↦ p (u * z)) 0 = u * deriv p 0 := by
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hpd : HasDerivAt p (deriv p 0) (u * 0) := by
    simpa only [mul_zero] using
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hlin : HasDerivAt (fun z : ℂ ↦ u * z) u 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
  have hcomp : HasDerivAt (fun z ↦ p (u * z)) (deriv p 0 * u) 0 := hpd.comp 0 hlin
  rw [hcomp.deriv, mul_comm]

/-- Second Taylor coefficient of a scaled or rotated normalized Carathéodory function
`z ↦ p (u * z)` at `0`. -/
theorem IsNormalizedCaratheodory.iteratedDeriv_two_comp_mul_zero_div_two {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) (u : ℂ) :
    iteratedDeriv 2 (fun z ↦ p (u * z)) 0 / 2 = u ^ 2 * (iteratedDeriv 2 p 0 / 2) := by
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), u * z ∈ ball (0 : ℂ) 1 := by
    have hcont : ContinuousAt (fun z : ℂ ↦ u * z) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    exact hcont.eventually (isOpen_ball.mem_nhds (by simp))
  have hderiv_ev : deriv (fun z ↦ p (u * z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ deriv p (u * z) * u := by
    filter_upwards [hmem] with z hz
    have hpd : HasDerivAt p (deriv p (u * z)) (u * z) :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id z).const_mul u
    exact (hpd.comp z hlin).deriv
  have hp2 : HasDerivAt (deriv p) (iteratedDeriv 2 p 0) (u * 0) := by
    rw [mul_zero, iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hp_diff.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hlin0 : HasDerivAt (fun z : ℂ ↦ u * z) u 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
  have h2 : HasDerivAt (fun z ↦ deriv p (u * z) * u) (iteratedDeriv 2 p 0 * u * u) 0 :=
    (hp2.comp 0 hlin0).mul_const u
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, h2.deriv]
  ring

end RotationalInvariance

/-! ### First- and second-order extremal Carathéodory functions -/

section Extremals

/-- First-order extremal Carathéodory function `p_1(t₁; z) = (1 + t₁ z) / (1 - t₁ z)` for
`t₁ : ℂ`. -/
noncomputable def caratheodoryExtremalOne (t₁ z : ℂ) : ℂ := (1 + t₁ * z) / (1 - t₁ * z)

/-- Definitional formula for `Complex.caratheodoryExtremalOne t₁` as a function `ℂ → ℂ`. -/
theorem caratheodoryExtremalOne_def (t₁ : ℂ) :
    caratheodoryExtremalOne t₁ = fun z ↦ (1 + t₁ * z) / (1 - t₁ * z) := by
  rfl

/-- Pointwise evaluation formula for `Complex.caratheodoryExtremalOne`. -/
@[simp, grind =]
theorem caratheodoryExtremalOne_apply (t₁ z : ℂ) :
    caratheodoryExtremalOne t₁ z = (1 + t₁ * z) / (1 - t₁ * z) := by
  rfl

/-- Every first-order extremal Carathéodory function takes the value `1` at `0`. -/
theorem caratheodoryExtremalOne_zero (t₁ : ℂ) : caratheodoryExtremalOne t₁ 0 = 1 := by
  simp

/-- For every `t₁ : ℂ` with `‖t₁‖ ≤ 1`, `caratheodoryExtremalOne t₁` belongs to the normalized
Carathéodory class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_caratheodoryExtremalOne {t₁ : ℂ} (ht₁ : ‖t₁‖ ≤ 1) :
    IsNormalizedCaratheodory (caratheodoryExtremalOne t₁) := by
  have hfun : caratheodoryExtremalOne t₁ = fun z ↦ cayleyCaratheodoryKernel (t₁ * z) := by
    ext z
    simp [caratheodoryExtremalOne_apply, cayleyCaratheodoryKernel_apply]
  rw [hfun]
  exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.comp_mul ht₁

/-- Second-order extremal Carathéodory function
`p_2(t₁, t₂; z) = (1 + (conj t₁ * t₂ + t₁) z + t₂ z²) / (1 + (conj t₁ * t₂ - t₁) z - t₂ z²)`
for `t₁, t₂ : ℂ`. -/
noncomputable def caratheodoryExtremalTwo (t₁ t₂ z : ℂ) : ℂ :=
  (1 + (starRingEnd ℂ t₁ * t₂ + t₁) * z + t₂ * z ^ 2) /
    (1 + (starRingEnd ℂ t₁ * t₂ - t₁) * z - t₂ * z ^ 2)

/-- Definitional formula for `Complex.caratheodoryExtremalTwo t₁ t₂` as a function `ℂ → ℂ`. -/
theorem caratheodoryExtremalTwo_def (t₁ t₂ : ℂ) :
    caratheodoryExtremalTwo t₁ t₂ = fun z ↦
      (1 + (starRingEnd ℂ t₁ * t₂ + t₁) * z + t₂ * z ^ 2) /
        (1 + (starRingEnd ℂ t₁ * t₂ - t₁) * z - t₂ * z ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `Complex.caratheodoryExtremalTwo`. -/
@[simp, grind =]
theorem caratheodoryExtremalTwo_apply (t₁ t₂ z : ℂ) :
    caratheodoryExtremalTwo t₁ t₂ z =
      (1 + (starRingEnd ℂ t₁ * t₂ + t₁) * z + t₂ * z ^ 2) /
        (1 + (starRingEnd ℂ t₁ * t₂ - t₁) * z - t₂ * z ^ 2) := by
  rfl

/-- Every second-order extremal Carathéodory function takes the value `1` at `0`. -/
theorem caratheodoryExtremalTwo_zero (t₁ t₂ : ℂ) : caratheodoryExtremalTwo t₁ t₂ 0 = 1 := by
  simp

private lemma one_add_div_one_sub_eq_caratheodoryExtremalTwo {t₁ t₂ z : ℂ}
    (hD : 1 + starRingEnd ℂ t₁ * t₂ * z ≠ 0) :
    let w := z * ((t₁ + t₂ * z) / (1 + starRingEnd ℂ t₁ * t₂ * z))
    (1 + w) / (1 - w) = caratheodoryExtremalTwo t₁ t₂ z := by
  intro w
  rw [caratheodoryExtremalTwo_apply]
  have hmul : z * ((t₁ + t₂ * z) / (1 + starRingEnd ℂ t₁ * t₂ * z)) *
      (1 + starRingEnd ℂ t₁ * t₂ * z) = z * (t₁ + t₂ * z) := by
    rw [mul_assoc, div_mul_cancel₀ _ hD]
  have h1 : 1 + w = (1 + (starRingEnd ℂ t₁ * t₂ + t₁) * z + t₂ * z ^ 2) /
      (1 + starRingEnd ℂ t₁ * t₂ * z) := by
    dsimp only [w]
    rw [eq_div_iff hD]
    linear_combination hmul
  have h2 : 1 - w = (1 + (starRingEnd ℂ t₁ * t₂ - t₁) * z - t₂ * z ^ 2) /
      (1 + starRingEnd ℂ t₁ * t₂ * z) := by
    dsimp only [w]
    rw [eq_div_iff hD]
    linear_combination -hmul
  rw [h1, h2, div_div_div_cancel_right₀ hD]

/-- For every `t₁, t₂ : ℂ` with `‖t₁‖ < 1` and `‖t₂‖ ≤ 1`, `caratheodoryExtremalTwo t₁ t₂` belongs
to the normalized Carathéodory class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_caratheodoryExtremalTwo {t₁ t₂ : ℂ} (ht₁ : ‖t₁‖ < 1)
    (ht₂ : ‖t₂‖ ≤ 1) : IsNormalizedCaratheodory (caratheodoryExtremalTwo t₁ t₂) := by
  let ψ : ℂ → ℂ := fun z ↦ (t₁ + t₂ * z) / (1 + starRingEnd ℂ t₁ * t₂ * z)
  let ω : ℂ → ℂ := fun z ↦ z * ψ z
  have hneg : ‖-t₁‖ < 1 := by simpa using ht₁
  have hlin_maps : MapsTo (fun z : ℂ ↦ t₂ * z) (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖t₂‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht₂ (norm_nonneg z)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  have hψ_eq : ψ = (fun w : ℂ ↦ (w - (-t₁)) / (1 - starRingEnd ℂ (-t₁) * w)) ∘
      fun z : ℂ ↦ t₂ * z := by
    ext z
    simp only [ψ, Function.comp_apply, sub_neg_eq_add, map_neg, neg_mul, add_comm t₁ (t₂ * z),
      mul_assoc]
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := by
    rw [hψ_eq]
    exact (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg).comp
      ((differentiableOn_const t₂).mul differentiableOn_id) hlin_maps
  have hψ_maps : MapsTo ψ (ball 0 1) (ball 0 1) := by
    rw [hψ_eq]
    exact (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg).comp hlin_maps
  refine isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨ω, differentiableOn_id.mul hψ_diff, by simp [ω], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [norm_mul]
    have hlt : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
    calc ‖z‖ * ‖ψ z‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hlt.le (norm_nonneg z)
      _ = ‖z‖ := mul_one _
  · have hD : 1 + starRingEnd ℂ t₁ * t₂ * z ≠ 0 := by
      have hprod : ‖starRingEnd ℂ t₁ * t₂ * z‖ < 1 := by
        rw [norm_mul, norm_mul, Complex.norm_conj]
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have h12 : ‖t₁‖ * ‖t₂‖ < 1 := by nlinarith [norm_nonneg t₁, norm_nonneg t₂]
        nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg t₁) (norm_nonneg t₂)]
      intro h0
      have heq : -(starRingEnd ℂ t₁ * t₂ * z) = 1 := by linear_combination -h0
      have hnorm : ‖starRingEnd ℂ t₁ * t₂ * z‖ = 1 := by
        simpa [norm_neg] using congrArg norm heq
      linarith
    exact (one_add_div_one_sub_eq_caratheodoryExtremalTwo hD).symm

private lemma hasDerivAt_caratheodoryExtremalTwo_and_second (t₁ t₂ : ℂ) :
    deriv (caratheodoryExtremalTwo t₁ t₂) 0 = 2 * t₁ ∧
      iteratedDeriv 2 (caratheodoryExtremalTwo t₁ t₂) 0 / 2 =
        2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
  let a : ℂ := starRingEnd ℂ t₁ * t₂ + t₁
  let b : ℂ := starRingEnd ℂ t₁ * t₂ - t₁
  let N : ℂ → ℂ := fun z ↦ 1 + a * z + t₂ * z ^ 2
  let D : ℂ → ℂ := fun z ↦ 1 + b * z - t₂ * z ^ 2
  let f : ℂ → ℂ := caratheodoryExtremalTwo t₁ t₂
  have hN_d : ∀ z : ℂ, HasDerivAt N (a + 2 * t₂ * z) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + a * w) a z := by
      simpa using ((hasDerivAt_id z).const_mul a).const_add 1
    have h2 : HasDerivAt (fun w : ℂ ↦ t₂ * w ^ 2) (2 * t₂ * z) z := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_pow 2 z).const_mul t₂)
    exact h1.add h2
  have hD_d : ∀ z : ℂ, HasDerivAt D (b - 2 * t₂ * z) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + b * w) b z := by
      simpa using ((hasDerivAt_id z).const_mul b).const_add 1
    have h2 : HasDerivAt (fun w : ℂ ↦ t₂ * w ^ 2) (2 * t₂ * z) z := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_pow 2 z).const_mul t₂)
    exact h1.sub h2
  let U : Set ℂ := {z : ℂ | D z ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne.preimage (continuous_iff_continuousAt.mpr fun z ↦ (hD_d z).continuousAt)
  have h0U : (0 : ℂ) ∈ U := by simp [U, D]
  have hf_eq : f = fun z ↦ N z / D z := by
    ext z
    simp [f, N, D, a, b, caratheodoryExtremalTwo_apply]
  have hf_diff : DifferentiableOn ℂ f U := by
    rw [hf_eq]
    exact DifferentiableOn.div (fun z _ ↦ (hN_d z).differentiableAt.differentiableWithinAt)
      (fun z _ ↦ (hD_d z).differentiableAt.differentiableWithinAt) fun _ hz ↦ hz
  have hprod_ev : (fun z ↦ f z * D z) =ᶠ[𝓝 (0 : ℂ)] N := by
    filter_upwards [hU_open.mem_nhds h0U] with z hz
    rw [hf_eq]
    exact div_mul_cancel₀ (N z) hz
  have hderiv_ev : (fun z ↦ deriv f z * D z + f z * (b - 2 * t₂ * z)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ a + 2 * t₂ * z := by
    filter_upwards [hU_open.mem_nhds h0U, hprod_ev.eventuallyEq_nhds] with z hz heq
    have hfd : HasDerivAt f (deriv f z) z :=
      (hf_diff.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt
    have hL := hfd.fun_mul (hD_d z)
    exact hL.deriv.symm.trans (heq.deriv_eq.trans (hN_d z).deriv)
  have hf0 : f 0 = 1 := caratheodoryExtremalTwo_zero t₁ t₂
  have hD0 : D 0 = 1 := by simp [D]
  have hc1 : deriv f 0 = 2 * t₁ := by
    have h0 := hderiv_ev.self_of_nhds
    simp only [hf0, hD0, mul_one, one_mul, mul_zero, sub_zero, add_zero] at h0
    dsimp only [a, b] at h0
    linear_combination h0
  refine ⟨hc1, ?_⟩
  have hfd0 : HasDerivAt f (deriv f 0) 0 :=
    (hf_diff.differentiableAt (hU_open.mem_nhds h0U)).hasDerivAt
  have hf2 : HasDerivAt (deriv f) (iteratedDeriv 2 f 0) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hf_diff.deriv hU_open).differentiableAt (hU_open.mem_nhds h0U)).hasDerivAt
  have hD'0 : HasDerivAt (fun z : ℂ ↦ b - 2 * t₂ * z) (-(2 * t₂)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * t₂)).const_sub b
  have hR0 : HasDerivAt (fun z : ℂ ↦ a + 2 * t₂ * z) (2 * t₂) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * t₂)).const_add a
  have hL0 := (hf2.fun_mul (hD_d 0)).fun_add (hfd0.fun_mul hD'0)
  have hEq := hL0.deriv.symm.trans (hderiv_ev.deriv_eq.trans hR0.deriv)
  simp only [hf0, hD0, mul_one, one_mul, mul_zero, sub_zero, hc1] at hEq
  have hconj : t₁ * starRingEnd ℂ t₁ = ((‖t₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, conj_mul', ofReal_pow]
  have hcast : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) = 1 - ((‖t₁‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ← hconj]
  dsimp only [b] at hEq
  linear_combination hEq / 2

/-- First Taylor coefficient at `0` of `Complex.caratheodoryExtremalTwo t₁ t₂` equals `2 * t₁`
for all `t₁, t₂ : ℂ`. -/
theorem deriv_caratheodoryExtremalTwo_zero (t₁ t₂ : ℂ) :
    deriv (caratheodoryExtremalTwo t₁ t₂) 0 = 2 * t₁ :=
  (hasDerivAt_caratheodoryExtremalTwo_and_second t₁ t₂).1

/-- Second Taylor coefficient at `0` of `Complex.caratheodoryExtremalTwo t₁ t₂` equals
`2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂` for all `t₁, t₂ : ℂ`. -/
theorem iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two (t₁ t₂ : ℂ) :
    iteratedDeriv 2 (caratheodoryExtremalTwo t₁ t₂) 0 / 2 =
      2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ :=
  (hasDerivAt_caratheodoryExtremalTwo_and_second t₁ t₂).2

/-- First Taylor coefficient at `0` of `Complex.caratheodoryExtremalOne t₁` equals `2 * t₁`
for all `t₁ : ℂ`. -/
theorem deriv_caratheodoryExtremalOne_zero (t₁ : ℂ) :
    deriv (caratheodoryExtremalOne t₁) 0 = 2 * t₁ := by
  have hfun : caratheodoryExtremalOne t₁ = caratheodoryExtremalTwo t₁ 0 := by
    ext z
    simp [caratheodoryExtremalOne_apply, caratheodoryExtremalTwo_apply, sub_eq_add_neg]
  rw [hfun, deriv_caratheodoryExtremalTwo_zero]

/-- Second Taylor coefficient at `0` of `Complex.caratheodoryExtremalOne t₁` equals `2 * t₁ ^ 2`
for all `t₁ : ℂ`. -/
theorem iteratedDeriv_two_caratheodoryExtremalOne_zero_div_two (t₁ : ℂ) :
    iteratedDeriv 2 (caratheodoryExtremalOne t₁) 0 / 2 = 2 * t₁ ^ 2 := by
  have hfun : caratheodoryExtremalOne t₁ = caratheodoryExtremalTwo t₁ 0 := by
    ext z
    simp [caratheodoryExtremalOne_apply, caratheodoryExtremalTwo_apply, sub_eq_add_neg]
  rw [hfun, iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two]
  ring

end Extremals

/-! ### Second-order coefficient parameterization and extremal uniqueness -/

section ParameterizationAndUniqueness

private lemma cayleySchwarzMap_deriv_and_iteratedDeriv_two {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    IsSchwarzMap (cayleySchwarzMap p) ∧
      deriv p 0 = 2 * deriv (cayleySchwarzMap p) 0 ∧
      iteratedDeriv 2 p 0 / 2 =
        2 * (deriv (cayleySchwarzMap p) 0) ^ 2 +
          2 * (iteratedDeriv 2 (cayleySchwarzMap p) 0 / 2) := by
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  let ω : ℂ → ℂ := cayleySchwarzMap p
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)),
      hω0⟩
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hrel : (fun z ↦ p z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    rw [hp_eq z hz, div_mul_cancel₀ _ h1ω]
  have hderiv_rel : (fun z ↦ deriv p z * (1 - ω z) - p z * deriv ω z) =ᶠ[𝓝 (0 : ℂ)] deriv ω := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos), hrel.eventuallyEq_nhds]
      with z hz heq
    have hpd : HasDerivAt p (deriv p z) z :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hωd : HasDerivAt ω (deriv ω z) z :=
      (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hL : HasDerivAt (fun w ↦ p w * (1 - ω w))
        (deriv p z * (1 - ω z) + p z * -deriv ω z) z := hpd.fun_mul (hωd.const_sub 1)
    have hR : HasDerivAt (fun w ↦ 1 + ω w) (deriv ω z) z := hωd.const_add 1
    have hEq := hL.deriv.symm.trans (heq.deriv_eq.trans hR.deriv)
    linear_combination hEq
  have hc1 : deriv p 0 = 2 * deriv ω 0 := by
    have h0 := hderiv_rel.self_of_nhds
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul] at h0
    linear_combination h0
  have hc2 : iteratedDeriv 2 p 0 / 2 = 2 * (deriv ω 0) ^ 2 + 2 * (iteratedDeriv 2 ω 0 / 2) := by
    have hpd0 : HasDerivAt p (deriv p 0) 0 :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hωd0 : HasDerivAt ω (deriv ω 0) 0 :=
      (hω.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hp2 : HasDerivAt (deriv p) (iteratedDeriv 2 p 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hp_diff.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hω2 : HasDerivAt (deriv ω) (iteratedDeriv 2 ω 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hω.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hL := (hp2.fun_mul (hωd0.const_sub 1)).fun_sub (hpd0.fun_mul hω2)
    have hEq := hL.deriv.symm.trans (hderiv_rel.deriv_eq.trans hω2.deriv)
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul, hc1] at hEq
    linear_combination hEq / 2
  exact ⟨hω, hc1, hc2⟩

private lemma isSchwarzMap_dslope_props {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    DifferentiableOn ℂ (dslope ω 0) (ball 0 1) ∧
      dslope ω 0 0 = deriv ω 0 ∧
      (∀ z : ℂ, ω z = z * dslope ω 0 z) ∧
      iteratedDeriv 2 ω 0 / 2 = deriv (dslope ω 0) 0 := by
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  have hψ0 : ψ 0 = deriv ω 0 := dslope_same ω 0
  have hω_eq : ∀ z : ℂ, ω z = z * ψ z := fun z ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    exact h.symm
  have hderiv_eq : deriv ω =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ψ z + z * deriv ψ z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hψz : HasDerivAt ψ (deriv ψ z) z :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hωz : HasDerivAt ω (1 * ψ z + z * deriv ψ z) z := by
      rw [show ω = fun w ↦ w * ψ w from funext hω_eq]
      exact (hasDerivAt_id' z).fun_mul hψz
    simpa [one_mul] using hωz.deriv
  have hψ_d0 : HasDerivAt ψ (deriv ψ 0) 0 :=
    (hψ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hψ'_d0 : HasDerivAt (deriv ψ) (deriv (deriv ψ) 0) 0 :=
    ((hψ_diff.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have h2_eq : iteratedDeriv 2 ω 0 / 2 = deriv ψ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq.deriv_eq]
    have hd := hψ_d0.fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul hψ'_d0)
    rw [hd.deriv]
    ring
  exact ⟨hψ_diff, hψ0, hω_eq, h2_eq⟩

private lemma isSchwarzMap_eqOn_mul_of_norm_deriv_zero_eq_one {ω : ℂ → ℂ}
    (hω : IsSchwarzMap ω) (hnorm : ‖deriv ω 0‖ = 1) :
    EqOn ω (fun z ↦ deriv ω 0 * z) (ball 0 1) := by
  obtain ⟨hψ_diff, hψ0, hω_eq, _⟩ := isSchwarzMap_dslope_props hω
  have hismax : IsMaxOn (norm ∘ dslope ω 0) (ball 0 1) 0 := fun z hz ↦ by
    simp only [Function.comp_apply, hψ0, hnorm]
    exact hω.norm_dslope_le_one hz
  have hconst : EqOn (dslope ω 0) (Function.const ℂ (dslope ω 0 0)) (ball 0 1) :=
    eq_const_of_exists_max hψ_diff (mem_ball_self one_pos) hismax
  intro z hz
  rw [hω_eq z, hconst hz, Function.const_apply, hψ0, mul_comm]

private lemma isSchwarzMap_moebius_dslope {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (ht₁ : ‖deriv ω 0‖ < 1) :
    MapsTo (dslope ω 0) (ball 0 1) (ball 0 1) ∧
      IsSchwarzMap (fun z ↦ (dslope ω 0 z - deriv ω 0) /
        (1 - starRingEnd ℂ (deriv ω 0) * dslope ω 0 z)) ∧
      deriv (fun z ↦ (dslope ω 0 z - deriv ω 0) /
        (1 - starRingEnd ℂ (deriv ω 0) * dslope ω 0 z)) 0 =
        (iteratedDeriv 2 ω 0 / 2) / ((1 - ‖deriv ω 0‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨hψ_diff, hψ0, _, h2_eq⟩ := isSchwarzMap_dslope_props hω
  let t₁ : ℂ := deriv ω 0
  let ψ : ℂ → ℂ := dslope ω 0
  let M : ℂ → ℂ := fun w ↦ (w - t₁) / (1 - starRingEnd ℂ t₁ * w)
  let g : ℂ → ℂ := M ∘ ψ
  have hψ_maps : MapsTo ψ (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hω.norm_dslope_le_one hz) fun hmax ↦ ?_
    have hismax : IsMaxOn (norm ∘ ψ) (ball 0 1) z := fun w hw ↦ by
      simp only [Function.comp_apply, hmax]
      exact hω.norm_dslope_le_one hw
    have hconst : EqOn ψ (Function.const ℂ (ψ z)) (ball 0 1) :=
      eq_const_of_exists_max hψ_diff hz hismax
    have h0 : ‖ψ 0‖ = 1 := by rw [hconst (mem_ball_self one_pos)]; exact hmax
    have h0' : ‖deriv ω 0‖ = 1 := by rwa [show ψ 0 = deriv ω 0 from hψ0] at h0
    linarith
  have hg : IsSchwarzMap g := isSchwarzMap_iff.mpr
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ht₁).comp hψ_diff hψ_maps,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ht₁).comp hψ_maps, by
        simp [g, M, ψ, t₁]⟩
  have h1t₁_pos : 0 < 1 - ‖t₁‖ ^ 2 := by nlinarith [norm_nonneg t₁]
  have h1t₁_eq : 1 - starRingEnd ℂ t₁ * t₁ = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [conj_mul', ofReal_sub, ofReal_one, ofReal_pow]
  have hden0 : 1 - starRingEnd ℂ t₁ * t₁ ≠ 0 := by
    rw [h1t₁_eq]
    exact ofReal_ne_zero.mpr h1t₁_pos.ne'
  have hMd : HasDerivAt M
      ((1 - starRingEnd ℂ t₁ * t₁) / (1 - starRingEnd ℂ t₁ * t₁) ^ 2) (ψ 0) := by
    rw [show ψ 0 = t₁ from hψ0]
    exact TauCeti.hasDerivAt_unitDiscMoebiusFormula t₁ t₁ hden0
  have hψd : HasDerivAt ψ (deriv ψ 0) 0 :=
    (hψ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hgd : HasDerivAt g (((1 - starRingEnd ℂ t₁ * t₁) / (1 - starRingEnd ℂ t₁ * t₁) ^ 2) *
      deriv ψ 0) 0 := hMd.comp 0 hψd
  have hg_deriv : deriv g 0 = (iteratedDeriv 2 ω 0 / 2) / ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [hgd.deriv, show deriv ψ 0 = iteratedDeriv 2 ω 0 / 2 from h2_eq.symm, ← h1t₁_eq]
    field_simp [hden0]
  exact ⟨hψ_maps, hg, hg_deriv⟩

/-- **Second-order Carathéodory coefficient parameterization.** For every normalized Carathéodory
function `p`, there exist `t₁, t₂ : ℂ` with `‖t₁‖ ≤ 1` and `‖t₂‖ ≤ 1` such that
`deriv p 0 = 2 * t₁` and
`iteratedDeriv 2 p 0 / 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂`. -/
theorem IsNormalizedCaratheodory.exists_coeff_one_two_repr {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    ∃ t₁ t₂ : ℂ, ‖t₁‖ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧ deriv p 0 = 2 * t₁ ∧
      iteratedDeriv 2 p 0 / 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
  obtain ⟨hω, hc1, hc2⟩ := cayleySchwarzMap_deriv_and_iteratedDeriv_two hp
  set ω : ℂ → ℂ := cayleySchwarzMap p
  set t₁ : ℂ := deriv ω 0
  have ht₁_le : ‖t₁‖ ≤ 1 := by
    simpa [t₁, dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)
  rcases ht₁_le.eq_or_lt with ht₁_eq | ht₁_lt
  · refine ⟨t₁, 0, ht₁_le, by norm_num, hc1, ?_⟩
    have heq : EqOn ω (fun z ↦ t₁ * z) (ball 0 1) :=
      isSchwarzMap_eqOn_mul_of_norm_deriv_zero_eq_one hω ht₁_eq
    have hω2 : iteratedDeriv 2 ω 0 = 0 := by
      have hev : ω =ᶠ[𝓝 (0 : ℂ)] fun z ↦ t₁ * z :=
        heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
      have hd : deriv (fun z : ℂ ↦ t₁ * z) = fun _ ↦ t₁ := by
        ext z
        simp
      rw [hd, deriv_const]
    rw [hc2, hω2]
    ring
  · obtain ⟨_, hg, hg_deriv⟩ := isSchwarzMap_moebius_dslope hω ht₁_lt
    let t₂ : ℂ := (iteratedDeriv 2 ω 0 / 2) / ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ)
    have ht₂_le : ‖t₂‖ ≤ 1 := by
      rw [show t₂ = deriv (fun z ↦ (dslope ω 0 z - t₁) /
        (1 - starRingEnd ℂ t₁ * dslope ω 0 z)) 0 from hg_deriv.symm]
      simpa [dslope_same] using hg.norm_dslope_le_one (mem_ball_self one_pos)
    have h1t₁_ne : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (by nlinarith [norm_nonneg t₁])
    refine ⟨t₁, t₂, ht₁_le, ht₂_le, hc1, ?_⟩
    rw [hc2]
    dsimp only [t₂]
    field_simp [h1t₁_ne]

/-- **First-order extremal uniqueness for $\mathcal{P}$.** If `p` is a normalized Carathéodory
function with `deriv p 0 = 2 * t₁` for some `t₁ : ℂ` with `‖t₁‖ = 1`, then `p` agrees on
`Metric.ball (0 : ℂ) 1` with `caratheodoryExtremalOne t₁`. -/
theorem IsNormalizedCaratheodory.eqOn_caratheodoryExtremalOne_of_deriv_zero {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {t₁ : ℂ} (ht₁ : ‖t₁‖ = 1) (hp₁ : deriv p 0 = 2 * t₁) :
    EqOn p (caratheodoryExtremalOne t₁) (ball 0 1) := by
  obtain ⟨hω, hc1, _⟩ := cayleySchwarzMap_deriv_and_iteratedDeriv_two hp
  have hdω : deriv (cayleySchwarzMap p) 0 = t₁ := by
    linear_combination -(hp₁.symm.trans hc1) / 2
  have hω_eq : EqOn (cayleySchwarzMap p) (fun z ↦ t₁ * z) (ball 0 1) := by
    simpa [hdω] using isSchwarzMap_eqOn_mul_of_norm_deriv_zero_eq_one hω (by rwa [hdω])
  have hp_rep := hp.cayleySchwarzMap_spec.2.2.2
  intro z hz
  rw [hp_rep z hz, hω_eq hz, caratheodoryExtremalOne_apply]

/-- **Second-order extremal uniqueness for $\mathcal{P}$.** If `p` is a normalized Carathéodory
function with `deriv p 0 = 2 * t₁` and
`iteratedDeriv 2 p 0 / 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂` for some `t₁, t₂ : ℂ`
with `‖t₁‖ < 1` and `‖t₂‖ = 1`, then `p` agrees on `Metric.ball (0 : ℂ) 1` with
`caratheodoryExtremalTwo t₁ t₂`. -/
theorem IsNormalizedCaratheodory.eqOn_caratheodoryExtremalTwo_of_coeff {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {t₁ t₂ : ℂ} (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ = 1)
    (hp₁ : deriv p 0 = 2 * t₁)
    (hp₂ : iteratedDeriv 2 p 0 / 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂) :
    EqOn p (caratheodoryExtremalTwo t₁ t₂) (ball 0 1) := by
  obtain ⟨hω, hc1, hc2⟩ := cayleySchwarzMap_deriv_and_iteratedDeriv_two hp
  set ω : ℂ → ℂ := cayleySchwarzMap p
  have hdω : deriv ω 0 = t₁ := by
    linear_combination -(hp₁.symm.trans hc1) / 2
  have h1t₁_ne : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by nlinarith [norm_nonneg t₁])
  have hω2 : iteratedDeriv 2 ω 0 / 2 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
    have heq : 2 * (iteratedDeriv 2 ω 0 / 2) = 2 * (((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂) := by
      have h := hp₂.symm.trans hc2
      rw [hdω] at h
      linear_combination -h
    linear_combination heq / 2
  obtain ⟨hψ_maps, hg, hg_deriv⟩ := isSchwarzMap_moebius_dslope hω (by rwa [hdω])
  let g : ℂ → ℂ := fun z ↦ (dslope ω 0 z - t₁) / (1 - starRingEnd ℂ t₁ * dslope ω 0 z)
  have hg' : IsSchwarzMap g := by
    rw [hdω] at hg
    exact hg
  have hdg : deriv g 0 = t₂ := by
    rw [hdω] at hg_deriv
    change deriv g 0 = (iteratedDeriv 2 ω 0 / 2) / ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) at hg_deriv
    rw [hg_deriv, hω2, mul_div_cancel_left₀ _ h1t₁_ne]
  have hg_eq : EqOn g (fun z ↦ t₂ * z) (ball 0 1) := by
    simpa [hdg] using isSchwarzMap_eqOn_mul_of_norm_deriv_zero_eq_one hg' (by rwa [hdg])
  have hω_dslope := (isSchwarzMap_dslope_props hω).2.2.1
  have hp_rep := hp.cayleySchwarzMap_spec.2.2.2
  intro z hz
  have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ht₁ (hψ_maps hz)
  have hψ_z : dslope ω 0 z = (t₁ + t₂ * z) / (1 + starRingEnd ℂ t₁ * t₂ * z) := by
    have hgz : (dslope ω 0 z - t₁) / (1 - starRingEnd ℂ t₁ * dslope ω 0 z) = t₂ * z := hg_eq hz
    dsimp only at hinv
    rw [hgz] at hinv
    simpa only [sub_neg_eq_add, map_neg, neg_mul, add_comm (t₂ * z) t₁, mul_assoc] using hinv.symm
  have hD : 1 + starRingEnd ℂ t₁ * t₂ * z ≠ 0 := by
    have hprod : ‖starRingEnd ℂ t₁ * t₂ * z‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_conj, ht₂, mul_one]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg t₁, norm_nonneg z]
    intro h0
    have heq : -(starRingEnd ℂ t₁ * t₂ * z) = 1 := by linear_combination -h0
    have hnorm : ‖starRingEnd ℂ t₁ * t₂ * z‖ = 1 := by
      simpa [norm_neg] using congrArg norm heq
    linarith
  rw [hp_rep z hz, show cayleySchwarzMap p z = ω z from rfl, hω_dslope z, hψ_z]
  exact one_add_div_one_sub_eq_caratheodoryExtremalTwo hD

end ParameterizationAndUniqueness

/-! ### Sharpness obstruction and non-vacuity witnesses -/

section Witnesses

/-- Sharpness obstruction: no normalized Carathéodory function satisfies `deriv p 0 = 2` and
`iteratedDeriv 2 p 0 / 2 = 0` simultaneously. -/
theorem not_exists_isNormalizedCaratheodory_coeff_two_zero :
    ¬ ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧ deriv p 0 = 2 ∧ iteratedDeriv 2 p 0 / 2 = 0 := by
  rintro ⟨p, hp, hp₁, hp₂⟩
  obtain ⟨t₁, t₂, _, _, hc1, hc2⟩ := hp.exists_coeff_one_two_repr
  have ht₁ : t₁ = 1 := by linear_combination -(hp₁.symm.trans hc1) / 2
  rw [ht₁] at hc2
  simp only [one_pow, norm_one, sub_self, ofReal_zero, mul_zero, zero_mul, add_zero, mul_one] at hc2
  have h02 : (0 : ℂ) = 2 := hp₂.symm.trans hc2
  norm_num at h02

/-- Positive non-vacuity witness: `caratheodoryExtremalOne 1` belongs to the normalized
Carathéodory class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_caratheodoryExtremalOne_one :
    IsNormalizedCaratheodory (caratheodoryExtremalOne 1) :=
  isNormalizedCaratheodory_caratheodoryExtremalOne (by simp)

/-- Positive non-vacuity witness: `caratheodoryExtremalTwo 0 1` belongs to the normalized
Carathéodory class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_caratheodoryExtremalTwo_zero_one :
    IsNormalizedCaratheodory (caratheodoryExtremalTwo 0 1) :=
  isNormalizedCaratheodory_caratheodoryExtremalTwo (by simp) (by simp)

end Witnesses

end Complex
