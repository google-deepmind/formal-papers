/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Convex

import Mathlib.Algebra.Order.Chebyshev

/-!
# Minimizing-Movement Interpolants and Quantitative Discrete EVI Cauchy Bounds

Under uniform metric convexity of the quadratically penalized Moreau–Yosida functionals
(Ambrosio–Gigli–Savaré, Assumption 4.0.1), implicit Euler resolvent chains satisfy exact
energy-canceling Kobayashi double-step recursions and quantitative two-chain Cauchy comparison
estimates (`O(τ^{1/4})` under finite initial energy and `O(τ^{1/2})` under linear drift) without
compactness of sublevel sets.

## Main declarations

* `TauCeti.movementInterpolant`: piecewise constant minimizing-movement interpolant
  `t ↦ U ⌈t / τ⌉₊`.
* `TauCeti.HasUniformPenalizedResolvent`: uniform penalized convexity and resolvent nonemptiness
  hypothesis on `closure {z | φ z ≠ ⊤}` for `τ ∈ (0, τ_star)`.
* `TauCeti.GeodesicallyConvex.hasUniformPenalizedResolvent`: specialization from geodesic
  `λ`-convexity on `CAT(0)` spaces.
* `TauCeti.mul_dist_sq_add_le_of_mem_moreauYosidaResolvent` and
  `TauCeti.IsProper.mul_dist_sq_add_le_of_mem_moreauYosidaResolvent`: Kobayashi exact
  energy-canceling double-step recursion.
* `TauCeti.dist_sq_le_two_mul_sqrt_of_forall_mem_moreauYosidaResolvent`,
  `TauCeti.dist_movementInterpolant_sq_le_of_forall_mem_moreauYosidaResolvent`, and
  `TauCeti.dist_sq_le_mul_of_dist_le_mul_of_forall_mem_moreauYosidaResolvent`: quantitative
  discrete and uniform `[0, T]` two-chain Cauchy comparison bounds.
-/

public section

noncomputable section

open Set
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Piecewise constant minimizing-movement interpolants -/

section MovementInterpolant

variable {X : Type*}

/-- The *piecewise constant minimizing-movement interpolant* `t ↦ U ⌈t / τ⌉₊` of `U : ℕ → X`. -/
def movementInterpolant (τ : ℝ≥0) (U : ℕ → X) (t : ℝ) : X :=
  U ⌈t / (τ : ℝ)⌉₊

/-- Defining formula for `movementInterpolant`. -/
theorem movementInterpolant_def (τ : ℝ≥0) (U : ℕ → X) (t : ℝ) :
    movementInterpolant τ U t = U ⌈t / (τ : ℝ)⌉₊ := (rfl)

/-- At zero step size `τ = 0`, `movementInterpolant 0 U t` evaluates to `U 0`. -/
@[simp, grind =]
theorem movementInterpolant_zero_left (U : ℕ → X) (t : ℝ) :
    movementInterpolant 0 U t = U 0 := by simp [movementInterpolant_def]

/-- For `t ≤ 0`, `movementInterpolant τ U t` equals `U 0`. -/
@[grind =]
theorem movementInterpolant_of_nonpos {τ : ℝ≥0} (U : ℕ → X) {t : ℝ} (ht : t ≤ 0) :
    movementInterpolant τ U t = U 0 := by
  rw [movementInterpolant_def]; congr 1
  exact Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg ht τ.val_nonneg)

/-- At `t = 0`, `movementInterpolant τ U 0` equals `U 0`. -/
@[simp, grind =]
theorem movementInterpolant_zero (τ : ℝ≥0) (U : ℕ → X) :
    movementInterpolant τ U 0 = U 0 := movementInterpolant_of_nonpos U le_rfl

/-- On `(n * τ, (n + 1) * τ]` (`0 < τ`), `movementInterpolant τ U` equals `U (n + 1)`. -/
theorem movementInterpolant_of_mem_Ioc {τ : ℝ≥0} (hτ : 0 < τ) (U : ℕ → X) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc ((n : ℝ) * τ) (((n : ℝ) + 1) * τ)) :
    movementInterpolant τ U t = U (n + 1) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  rw [movementInterpolant_def]; congr 1
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero n), Nat.succ_sub_one, Nat.cast_succ]
  exact ⟨(lt_div_iff₀ hτ').2 ht.1, (div_le_iff₀ hτ').2 ht.2⟩

/-- At grid points `n * τ` (`0 < τ`), `movementInterpolant τ U (n * τ) = U n`. -/
@[grind =]
theorem movementInterpolant_nat_mul {τ : ℝ≥0} (hτ : 0 < τ) (U : ℕ → X) (n : ℕ) :
    movementInterpolant τ U ((n : ℝ) * τ) = U n := by
  rw [movementInterpolant_def, mul_div_cancel_right₀ _ (NNReal.coe_pos.2 hτ).ne', Nat.ceil_natCast]

end MovementInterpolant

/-! ### Uniform penalized convexity and resolvent generation hypothesis -/

section UniformPenalizedResolvent

variable {X : Type*} [PseudoMetricSpace X]

/-- Uniform resolvent generation hypothesis with convexity parameter `lam` up to step threshold
`τ_star > 0`: `φ` is proper, lower semicontinuous, and for every `τ ∈ (0, τ_star)` satisfies
`PenalizedConvex lam τ φ` with nonempty resolvents on `closure {z | φ z ≠ ⊤}`. -/
def HasUniformPenalizedResolvent (lam : ℝ) (τ_star : ℝ≥0) (φ : X → EReal) : Prop :=
  0 < τ_star ∧ IsProper φ ∧ LowerSemicontinuous φ ∧
    ∀ τ : ℝ≥0, 0 < τ → τ < τ_star →
      PenalizedConvex lam τ φ ∧ ∀ x ∈ closure {z | φ z ≠ ⊤}, (moreauYosidaResolvent φ τ x).Nonempty

/-- Defining equivalence for `HasUniformPenalizedResolvent`. -/
theorem hasUniformPenalizedResolvent_def (lam : ℝ) (τ_star : ℝ≥0) (φ : X → EReal) :
    HasUniformPenalizedResolvent lam τ_star φ ↔
      0 < τ_star ∧ IsProper φ ∧ LowerSemicontinuous φ ∧
        ∀ τ : ℝ≥0, 0 < τ → τ < τ_star →
          PenalizedConvex lam τ φ ∧
            ∀ x ∈ closure {z | φ z ≠ ⊤}, (moreauYosidaResolvent φ τ x).Nonempty := (Iff.rfl)

/-- Simplification equivalence for `HasUniformPenalizedResolvent`. -/
@[simp, grind =]
theorem hasUniformPenalizedResolvent_iff {lam : ℝ} {τ_star : ℝ≥0} {φ : X → EReal} :
    HasUniformPenalizedResolvent lam τ_star φ ↔
      0 < τ_star ∧ IsProper φ ∧ LowerSemicontinuous φ ∧
        ∀ τ : ℝ≥0, 0 < τ → τ < τ_star →
          PenalizedConvex lam τ φ ∧
            ∀ x ∈ closure {z | φ z ≠ ⊤}, (moreauYosidaResolvent φ τ x).Nonempty := (Iff.rfl)

/-- Positivity of `τ_star` under `HasUniformPenalizedResolvent`. -/
theorem HasUniformPenalizedResolvent.pos {lam : ℝ} {τ_star : ℝ≥0} {φ : X → EReal}
    (h : HasUniformPenalizedResolvent lam τ_star φ) : 0 < τ_star := h.1

/-- Properness of `φ` under `HasUniformPenalizedResolvent`. -/
theorem HasUniformPenalizedResolvent.isProper {lam : ℝ} {τ_star : ℝ≥0} {φ : X → EReal}
    (h : HasUniformPenalizedResolvent lam τ_star φ) : IsProper φ := h.2.1

/-- Lower semicontinuity of `φ` under `HasUniformPenalizedResolvent`. -/
theorem HasUniformPenalizedResolvent.lowerSemicontinuous {lam : ℝ} {τ_star : ℝ≥0} {φ : X → EReal}
    (h : HasUniformPenalizedResolvent lam τ_star φ) : LowerSemicontinuous φ := h.2.2.1

/-- Penalized convexity of `φ` for `τ ∈ (0, τ_star)` under `HasUniformPenalizedResolvent`. -/
theorem HasUniformPenalizedResolvent.penalizedConvex {lam : ℝ} {τ_star τ : ℝ≥0} {φ : X → EReal}
    (h : HasUniformPenalizedResolvent lam τ_star φ) (hτ₀ : 0 < τ) (hτ : τ < τ_star) :
    PenalizedConvex lam τ φ := (h.2.2.2 τ hτ₀ hτ).1

/-- Nonemptiness of `moreauYosidaResolvent φ τ x` on `closure {z | φ z ≠ ⊤}`
for `τ ∈ (0, τ_star)`. -/
theorem HasUniformPenalizedResolvent.moreauYosidaResolvent_nonempty {lam : ℝ} {τ_star τ : ℝ≥0}
    {φ : X → EReal} (h : HasUniformPenalizedResolvent lam τ_star φ) (hτ₀ : 0 < τ)
    (hτ : τ < τ_star) {x : X} (hx : x ∈ closure {z | φ z ≠ ⊤}) :
    (moreauYosidaResolvent φ τ x).Nonempty := (h.2.2.2 τ hτ₀ hτ).2 x hx

/-- Nonemptiness of `moreauYosidaResolvent φ τ x` whenever `φ x ≠ ⊤` and `τ ∈ (0, τ_star)`. -/
theorem HasUniformPenalizedResolvent.moreauYosidaResolvent_nonempty_of_ne_top {lam : ℝ}
    {τ_star τ : ℝ≥0} {φ : X → EReal} (h : HasUniformPenalizedResolvent lam τ_star φ)
    (hτ₀ : 0 < τ) (hτ : τ < τ_star) {x : X} (hx : φ x ≠ ⊤) :
    (moreauYosidaResolvent φ τ x).Nonempty :=
  h.moreauYosidaResolvent_nonempty hτ₀ hτ (subset_closure hx)

/-- Monotonicity of `HasUniformPenalizedResolvent` in `lam`. -/
theorem HasUniformPenalizedResolvent.mono_lam {lam lam' : ℝ} {τ_star : ℝ≥0} {φ : X → EReal}
    (h : HasUniformPenalizedResolvent lam τ_star φ) (hlam : lam' ≤ lam) :
    HasUniformPenalizedResolvent lam' τ_star φ :=
  ⟨h.pos, h.isProper, h.lowerSemicontinuous, fun _ hτ₀ hτ ↦
    ⟨(h.penalizedConvex hτ₀ hτ).mono hlam, fun _ hx ↦ h.moreauYosidaResolvent_nonempty hτ₀ hτ hx⟩⟩

/-- Monotonicity of `HasUniformPenalizedResolvent` when shrinking `τ_star`. -/
theorem HasUniformPenalizedResolvent.mono_step {lam : ℝ} {τ_star τ' : ℝ≥0} {φ : X → EReal}
    (h : HasUniformPenalizedResolvent lam τ_star φ) (hτ'₀ : 0 < τ') (hτ' : τ' ≤ τ_star) :
    HasUniformPenalizedResolvent lam τ' φ :=
  ⟨hτ'₀, h.isProper, h.lowerSemicontinuous, fun _ hτ₀ hτ ↦
    ⟨h.penalizedConvex hτ₀ (hτ.trans_le hτ'),
      fun _ hx ↦ h.moreauYosidaResolvent_nonempty hτ₀ (hτ.trans_le hτ') hx⟩⟩

/-- Every resolvent step of a proper functional for `0 < τ` has energy `≠ ⊤`. -/
theorem IsProper.apply_ne_top_of_mem_moreauYosidaResolvent {φ : X → EReal} {τ : ℝ≥0} {x y : X}
    (hφ : IsProper φ) (hτ : 0 < τ) (hy : y ∈ moreauYosidaResolvent φ τ x) : φ y ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  intro htop
  have hle := apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hy z₀
  rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hle
  exact not_top_lt (hle.trans_lt (EReal.add_lt_top hz₀ (EReal.coe_ne_top _)))

/-- Under `HasUniformPenalizedResolvent`, every `x₀ ∈ closure {z | φ z ≠ ⊤}` starts an infinite
resolvent chain for each `τ ∈ (0, τ_star)`. -/
theorem HasUniformPenalizedResolvent.exists_forall_mem_moreauYosidaResolvent {lam : ℝ}
    {τ_star τ : ℝ≥0} {φ : X → EReal} (h : HasUniformPenalizedResolvent lam τ_star φ)
    (hτ₀ : 0 < τ) (hτ : τ < τ_star) {x₀ : X} (hx₀ : x₀ ∈ closure {z | φ z ≠ ⊤}) :
    ∃ U : ℕ → X, U 0 = x₀ ∧ ∀ n, U (n + 1) ∈ moreauYosidaResolvent φ τ (U n) := by
  have hstep : ∀ z, ∃ w, z ∈ closure {z | φ z ≠ ⊤} → w ∈ moreauYosidaResolvent φ τ z := fun z ↦ by
    classical
    by_cases hz : z ∈ closure {z | φ z ≠ ⊤}
    · exact let ⟨w, hw⟩ := h.moreauYosidaResolvent_nonempty hτ₀ hτ hz; ⟨w, fun _ ↦ hw⟩
    · exact ⟨z, fun hz' ↦ (hz hz').elim⟩
  choose f hf using hstep
  have hmem : ∀ n, f^[n] x₀ ∈ closure {z | φ z ≠ ⊤} := Nat.rec hx₀ fun n ih ↦ by
    rw [Function.iterate_succ_apply']
    exact subset_closure (h.isProper.apply_ne_top_of_mem_moreauYosidaResolvent hτ₀ (hf _ ih))
  exact ⟨fun n ↦ f^[n] x₀, rfl, fun n ↦ by
    simpa only [Function.iterate_succ_apply'] using hf _ (hmem n)⟩

/-- On a `CAT(0)` space, geodesic `lam`-convexity plus resolvent nonemptiness yields
`HasUniformPenalizedResolvent`. -/
theorem GeodesicallyConvex.hasUniformPenalizedResolvent [IsCATZeroSpace X] {lam : ℝ}
    {τ_star : ℝ≥0} {φ : X → EReal} (hconv : GeodesicallyConvex lam φ) (hτ_star : 0 < τ_star)
    (hφ : IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hres : ∀ τ ∈ Ioo 0 τ_star, ∀ x ∈ closure {z | φ z ≠ ⊤},
      (moreauYosidaResolvent φ τ x).Nonempty) :
    HasUniformPenalizedResolvent lam τ_star φ :=
  ⟨hτ_star, hφ, hlsc, fun τ hτ₀ hτ ↦ ⟨hconv.penalizedConvex, hres τ ⟨hτ₀, hτ⟩⟩⟩

end UniformPenalizedResolvent

/-! ### Kobayashi double-step recursion and quantitative Cauchy comparison -/

section DiscreteEVICauchy

variable {X : Type*} [PseudoMetricSpace X]

/-- **Kobayashi exact energy-canceling double-step recursion.** Adding the discrete variational
inequalities for `x₁ ∈ J_τ(x₀)` and `y₁ ∈ J_σ(y₀)` cancels `φ x₁` and `φ y₁` identically. -/
theorem mul_dist_sq_add_le_of_mem_moreauYosidaResolvent {lam : ℝ} {τ σ : ℝ≥0} {φ : X → EReal}
    {x₀ x₁ y₀ y₁ : X} (hτ_conv : PenalizedConvex lam τ φ) (hσ_conv : PenalizedConvex lam σ φ)
    (hτ : 0 < τ) (hσ : 0 < σ) (hx₁ : x₁ ∈ moreauYosidaResolvent φ τ x₀)
    (hy₁ : y₁ ∈ moreauYosidaResolvent φ σ y₀) (hx₁_top : φ x₁ ≠ ⊤) (hx₁_bot : φ x₁ ≠ ⊥)
    (hy₁_top : φ y₁ ≠ ⊤) (hy₁_bot : φ y₁ ≠ ⊥) :
    ((τ : ℝ) + σ + 2 * lam * τ * σ) * dist x₁ y₁ ^ 2 +
        σ * dist x₀ x₁ ^ 2 + τ * dist y₀ y₁ ^ 2 ≤
      σ * dist x₀ y₁ ^ 2 + τ * dist x₁ y₀ ^ 2 := by
  have hvi₁ := hτ_conv.apply_add_le_of_mem_moreauYosidaResolvent hτ hx₁ hy₁_top
  have hvi₂ := hσ_conv.apply_add_le_of_mem_moreauYosidaResolvent hσ hy₁ hx₁_top
  lift φ x₁ to ℝ using ⟨hx₁_top, hx₁_bot⟩ with a₁
  lift φ y₁ to ℝ using ⟨hy₁_top, hy₁_bot⟩ with b₁
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hvi₁ hvi₂
  rw [dist_comm y₁ x₁, dist_comm y₀ x₁] at hvi₂
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hm₁ : 2 * (τ : ℝ) * a₁ + (dist x₀ x₁ ^ 2 + dist x₁ y₁ ^ 2 + τ * lam * dist x₁ y₁ ^ 2) ≤
      2 * τ * b₁ + dist x₀ y₁ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hvi₁ (by positivity : (0 : ℝ) ≤ 2 * τ)
    field_simp at this; linarith
  have hm₂ : 2 * (σ : ℝ) * b₁ + (dist y₀ y₁ ^ 2 + dist x₁ y₁ ^ 2 + σ * lam * dist x₁ y₁ ^ 2) ≤
      2 * σ * a₁ + dist x₁ y₀ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hvi₂ (by positivity : (0 : ℝ) ≤ 2 * σ)
    field_simp at this; linarith
  nlinarith [mul_le_mul_of_nonneg_left hm₁ hσ'.le, mul_le_mul_of_nonneg_left hm₂ hτ'.le]

/-- **Kobayashi double-step recursion for proper functionals.** -/
theorem IsProper.mul_dist_sq_add_le_of_mem_moreauYosidaResolvent {lam : ℝ} {τ σ : ℝ≥0}
    {φ : X → EReal} {x₀ x₁ y₀ y₁ : X} (hφ : IsProper φ) (hτ_conv : PenalizedConvex lam τ φ)
    (hσ_conv : PenalizedConvex lam σ φ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hx₁ : x₁ ∈ moreauYosidaResolvent φ τ x₀) (hy₁ : y₁ ∈ moreauYosidaResolvent φ σ y₀) :
    ((τ : ℝ) + σ + 2 * lam * τ * σ) * dist x₁ y₁ ^ 2 +
        σ * dist x₀ x₁ ^ 2 + τ * dist y₀ y₁ ^ 2 ≤
      σ * dist x₀ y₁ ^ 2 + τ * dist x₁ y₀ ^ 2 :=
  TauCeti.mul_dist_sq_add_le_of_mem_moreauYosidaResolvent hτ_conv hσ_conv hτ hσ hx₁ hy₁
    (hφ.apply_ne_top_of_mem_moreauYosidaResolvent hτ hx₁) (hφ.ne_bot x₁)
    (hφ.apply_ne_top_of_mem_moreauYosidaResolvent hσ hy₁) (hφ.ne_bot y₁)

private lemma discrete_harmonic_step (τ σ : ℝ) (i j : ℕ) :
    σ * (((i : ℝ) * τ - ((j + 1 : ℕ) : ℝ) * σ) ^ 2 + (i : ℝ) * τ ^ 2 + ((j + 1 : ℕ) : ℝ) * σ ^ 2) +
      τ * ((((i + 1 : ℕ) : ℝ) * τ - (j : ℝ) * σ) ^ 2 +
        ((i + 1 : ℕ) : ℝ) * τ ^ 2 + (j : ℝ) * σ ^ 2) =
    (τ + σ) * ((((i + 1 : ℕ) : ℝ) * τ - ((j + 1 : ℕ) : ℝ) * σ) ^ 2 +
      ((i + 1 : ℕ) : ℝ) * τ ^ 2 + ((j + 1 : ℕ) : ℝ) * σ ^ 2) := by push_cast; ring

private lemma dist_sq_le_barrier_of_forall_mem_moreauYosidaResolvent {lam : ℝ} {τ σ : ℝ≥0}
    {φ : X → EReal} {U V : ℕ → X} (hφ : IsProper φ) (hτ_conv : PenalizedConvex lam τ φ)
    (hσ_conv : PenalizedConvex lam σ φ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hτ_lam : max (-lam) 0 * τ ≤ 1 / 4) (hσ_lam : max (-lam) 0 * σ ≤ 1 / 4)
    (hU : ∀ k, U (k + 1) ∈ moreauYosidaResolvent φ τ (U k))
    (hV : ∀ k, V (k + 1) ∈ moreauYosidaResolvent φ σ (V k))
    {B : ℕ → ℕ → ℝ} {n m : ℕ}
    (hB_step : ∀ i j, σ * B i (j + 1) + τ * B (i + 1) j ≤ ((τ : ℝ) + σ) * B (i + 1) (j + 1))
    (hB_i : ∀ i ≤ n, dist (U i) (V 0) ^ 2 ≤ (1 + 4 * max (-lam) 0 * τ) ^ i * B i 0)
    (hB_j : ∀ j ≤ m, dist (U 0) (V j) ^ 2 ≤ (1 + 4 * max (-lam) 0 * σ) ^ j * B 0 j) :
    dist (U n) (V m) ^ 2 ≤
      (1 + 4 * max (-lam) 0 * τ) ^ n * (1 + 4 * max (-lam) 0 * σ) ^ m * B n m := by
  set μ := max (-lam) 0
  set rτ := 1 + 4 * μ * (τ : ℝ)
  set rσ := 1 + 4 * μ * (σ : ℝ)
  have hμ : 0 ≤ μ := le_max_right _ _
  have hlam_ge : -μ ≤ lam := neg_le.1 (le_max_left _ _)
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  set D := (τ : ℝ) + σ - 2 * μ * τ * σ
  have hD_pos : 0 < D := by nlinarith
  have hrτD : (τ : ℝ) + σ ≤ rτ * D := by
    have : rτ * D - ((τ : ℝ) + σ) = 4 * μ * (τ : ℝ) ^ 2 + 2 * μ * τ * σ * (1 - 4 * μ * τ) := by
      simp only [rτ, D]; ring
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * μ) hτ'.le) hσ'.le)
      (by linarith : 0 ≤ 1 - 4 * μ * τ), sq_nonneg (τ : ℝ)]
  have hrσD : (τ : ℝ) + σ ≤ rσ * D := by
    have : rσ * D - ((τ : ℝ) + σ) = 4 * μ * (σ : ℝ) ^ 2 + 2 * μ * τ * σ * (1 - 4 * μ * σ) := by
      simp only [rσ, D]; ring
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * μ) hτ'.le) hσ'.le)
      (by linarith : 0 ≤ 1 - 4 * μ * σ), sq_nonneg (σ : ℝ)]
  suffices ∀ s i j, i + j = s → i ≤ n → j ≤ m →
      dist (U i) (V j) ^ 2 ≤ rτ ^ i * rσ ^ j * B i j from this (n + m) n m rfl le_rfl le_rfl
  intro s
  induction s with
  | zero =>
    intro i j hij hi _
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 hij
    simpa using hB_i 0 hi
  | succ s ih =>
    intro i j hij hi hj
    rcases i with _ | i
    · simpa using hB_j j hj
    rcases j with _ | j
    · simpa using hB_i (i + 1) hi
    have ih₁ := ih i (j + 1) (by omega) (Nat.le_of_succ_le hi) hj
    have ih₂ := ih (i + 1) j (by omega) hi (Nat.le_of_succ_le hj)
    have hkob := hφ.mul_dist_sq_add_le_of_mem_moreauYosidaResolvent hτ_conv hσ_conv hτ hσ
      (hU i) (hV j)
    have hD_le : D * dist (U (i + 1)) (V (j + 1)) ^ 2 ≤
        σ * dist (U i) (V (j + 1)) ^ 2 + τ * dist (U (i + 1)) (V j) ^ 2 := by
      have hcoef : D ≤ (τ : ℝ) + σ + 2 * lam * τ * σ := by
        simp only [D]
        linarith [mul_le_mul_of_nonneg_right hlam_ge (by positivity : (0 : ℝ) ≤ 2 * τ * σ)]
      nlinarith [sq_nonneg (dist (U (i + 1)) (V (j + 1))),
        sq_nonneg (dist (U i) (U (i + 1))), sq_nonneg (dist (V j) (V (j + 1)))]
    have hstep_unscaled : ((τ : ℝ) + σ) * dist (U (i + 1)) (V (j + 1)) ^ 2 ≤
        σ * rτ * dist (U i) (V (j + 1)) ^ 2 + τ * rσ * dist (U (i + 1)) (V j) ^ 2 := by
      have hm' : ((τ : ℝ) + σ) * (D * dist (U (i + 1)) (V (j + 1)) ^ 2) ≤
          D * (σ * rτ * dist (U i) (V (j + 1)) ^ 2 + τ * rσ * dist (U (i + 1)) (V j) ^ 2) := by
        calc ((τ : ℝ) + σ) * (D * dist (U (i + 1)) (V (j + 1)) ^ 2)
            ≤ ((τ : ℝ) + σ) * (σ * dist (U i) (V (j + 1)) ^ 2 +
                τ * dist (U (i + 1)) (V j) ^ 2) :=
              mul_le_mul_of_nonneg_left hD_le (by positivity)
          _ = σ * ((τ : ℝ) + σ) * dist (U i) (V (j + 1)) ^ 2 +
                τ * ((τ : ℝ) + σ) * dist (U (i + 1)) (V j) ^ 2 := by ring
          _ ≤ σ * (rτ * D) * dist (U i) (V (j + 1)) ^ 2 +
                τ * (rσ * D) * dist (U (i + 1)) (V j) ^ 2 := by gcongr
          _ = D * (σ * rτ * dist (U i) (V (j + 1)) ^ 2 +
                τ * rσ * dist (U (i + 1)) (V j) ^ 2) := by ring
      exact le_of_mul_le_mul_left (by linarith) hD_pos
    have hcomb : ((τ : ℝ) + σ) * dist (U (i + 1)) (V (j + 1)) ^ 2 ≤
        ((τ : ℝ) + σ) * (rτ ^ (i + 1) * rσ ^ (j + 1) * B (i + 1) (j + 1)) := by
      calc ((τ : ℝ) + σ) * dist (U (i + 1)) (V (j + 1)) ^ 2
          ≤ σ * rτ * (rτ ^ i * rσ ^ (j + 1) * B i (j + 1)) +
              τ * rσ * (rτ ^ (i + 1) * rσ ^ j * B (i + 1) j) :=
            hstep_unscaled.trans (add_le_add
              (mul_le_mul_of_nonneg_left ih₁ (by positivity))
              (mul_le_mul_of_nonneg_left ih₂ (by positivity)))
        _ = rτ ^ (i + 1) * rσ ^ (j + 1) * (σ * B i (j + 1) + τ * B (i + 1) j) := by
            simp only [pow_succ]; ring
        _ ≤ rτ ^ (i + 1) * rσ ^ (j + 1) * (((τ : ℝ) + σ) * B (i + 1) (j + 1)) :=
            mul_le_mul_of_nonneg_left (hB_step i j) (by positivity)
        _ = ((τ : ℝ) + σ) * (rτ ^ (i + 1) * rσ ^ (j + 1) * B (i + 1) (j + 1)) := by ring
    exact le_of_mul_le_mul_left hcomb (by positivity)

private lemma dist_start_sq_le_two_mul_energy_drop {τ : ℝ≥0} {φ : X → EReal} {U : ℕ → X} {x₀ : X}
    {A : ℝ} {n : ℕ} (hφ : IsProper φ) (hτ : 0 < τ) (hx₀ : φ x₀ ≠ ⊤) (hU0 : U 0 = x₀)
    (hU : ∀ k, U (k + 1) ∈ moreauYosidaResolvent φ τ (U k))
    (hAn : (φ x₀).toReal - (φ (U n)).toReal ≤ A) :
    0 ≤ A ∧ ∀ i ≤ n, dist x₀ (U i) ^ 2 ≤ 2 * A * ((i : ℝ) * τ) := by
  have hant := antitone_comp_of_forall_mem_moreauYosidaResolvent hU
  have hUi_le (i : ℕ) : φ (U i) ≤ φ x₀ := hU0 ▸ hant (Nat.zero_le i)
  have hUi_top (i : ℕ) : φ (U i) ≠ ⊤ := ne_top_of_le_ne_top hx₀ (hUi_le i)
  have hA_nonneg : 0 ≤ A := by
    have hle := EReal.toReal_le_toReal (hUi_le n) (hφ.ne_bot (U n)) hx₀
    linarith
  refine ⟨hA_nonneg, fun i hi ↦ ?_⟩
  have hdrop_i : (φ x₀).toReal - (φ (U i)).toReal ≤ A := by
    have hle : (φ (U n)).toReal ≤ (φ (U i)).toReal :=
      EReal.toReal_le_toReal (hant hi) (hφ.ne_bot (U n)) (hUi_top i)
    linarith
  have hms := apply_add_sum_le_of_forall_mem_moreauYosidaResolvent hU i
  rw [hU0] at hms
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hterm : ∀ k ∈ Finset.range i,
      edist (U k) (U (k + 1)) ^ 2 / (2 * (τ : ℝ≥0∞)) ≠ ⊤ := fun k _ ↦
    ENNReal.div_ne_top (ENNReal.pow_ne_top (edist_ne_top _ _)) (by positivity)
  have hP : ∑ k ∈ Finset.range i, edist (U k) (U (k + 1)) ^ 2 / (2 * (τ : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 hterm
  rw [← EReal.coe_toReal (hUi_top i) (hφ.ne_bot (U i)), ← EReal.coe_toReal hx₀ (hφ.ne_bot x₀),
    ← EReal.coe_ennreal_toReal hP, ← EReal.coe_add, EReal.coe_le_coe_iff,
    ENNReal.toReal_sum hterm] at hms
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_mul, ← dist_edist,
    ENNReal.toReal_ofNat, ENNReal.coe_toReal] at hms
  have hsum_le : ∑ k ∈ Finset.range i, dist (U k) (U (k + 1)) ^ 2 ≤
      2 * (τ : ℝ) * ((φ x₀).toReal - (φ (U i)).toReal) := by
    rw [← Finset.sum_div] at hms
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * τ)).1 (le_sub_iff_add_le'.2 hms)
    linarith
  have hcs : dist x₀ (U i) ^ 2 ≤ (i : ℝ) * ∑ k ∈ Finset.range i, dist (U k) (U (k + 1)) ^ 2 := by
    have htri : dist x₀ (U i) ≤ ∑ k ∈ Finset.range i, dist (U k) (U (k + 1)) := by
      simpa [hU0] using dist_le_range_sum_dist U i
    calc dist x₀ (U i) ^ 2
        ≤ (∑ k ∈ Finset.range i, dist (U k) (U (k + 1))) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg htri 2
      _ ≤ ↑(Finset.range i).card * ∑ k ∈ Finset.range i, dist (U k) (U (k + 1)) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (i : ℝ) * ∑ k ∈ Finset.range i, dist (U k) (U (k + 1)) ^ 2 := by simp
  calc dist x₀ (U i) ^ 2
      ≤ (i : ℝ) * (2 * (τ : ℝ) * ((φ x₀).toReal - (φ (U i)).toReal)) :=
        hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg i))
    _ ≤ (i : ℝ) * (2 * (τ : ℝ) * A) := by gcongr
    _ = 2 * A * ((i : ℝ) * τ) := by ring

private lemma two_mul_step_le_barrier {A ε s c : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hs : s ^ 2 ≤ c) :
    2 * A * s ≤ A * (ε + ε⁻¹ * c) := by
  have h1 : 2 * s ≤ ε + ε⁻¹ * s ^ 2 := by
    have : ε + ε⁻¹ * s ^ 2 - 2 * s = ε⁻¹ * (ε - s) ^ 2 := by field_simp; ring
    nlinarith [mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg (ε - s))]
  have h2 := h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hε.le)))
  nlinarith

/-- **Quantitative finite-energy two-chain Cauchy comparison.** -/
theorem dist_sq_le_two_mul_sqrt_of_forall_mem_moreauYosidaResolvent {lam : ℝ} {τ σ : ℝ≥0}
    {φ : X → EReal} {U V : ℕ → X} {x₀ : X} {A : ℝ} {n m : ℕ} (hφ : IsProper φ)
    (hτ_conv : PenalizedConvex lam τ φ) (hσ_conv : PenalizedConvex lam σ φ)
    (hτ : 0 < τ) (hσ : 0 < σ) (hτ_lam : |lam| * τ ≤ 1 / 4) (hσ_lam : |lam| * σ ≤ 1 / 4)
    (hx₀ : φ x₀ ≠ ⊤) (hU0 : U 0 = x₀) (hV0 : V 0 = x₀)
    (hU : ∀ k, U (k + 1) ∈ moreauYosidaResolvent φ τ (U k))
    (hV : ∀ k, V (k + 1) ∈ moreauYosidaResolvent φ σ (V k))
    (hAn : (φ x₀).toReal - (φ (U n)).toReal ≤ A)
    (hAm : (φ x₀).toReal - (φ (V m)).toReal ≤ A) :
    dist (U n) (V m) ^ 2 ≤
      2 * A * (1 + 4 * max (-lam) 0 * τ) ^ n * (1 + 4 * max (-lam) 0 * σ) ^ m *
        Real.sqrt (((n : ℝ) * τ - (m : ℝ) * σ) ^ 2 + (n : ℝ) * τ ^ 2 + (m : ℝ) * σ ^ 2) := by
  obtain ⟨hA, hU_ax⟩ := dist_start_sq_le_two_mul_energy_drop hφ hτ hx₀ hU0 hU hAn
  obtain ⟨-, hV_ax⟩ := dist_start_sq_le_two_mul_energy_drop hφ hσ hx₀ hV0 hV hAm
  have hμ_le : max (-lam) 0 ≤ |lam| := max_le (neg_le_abs lam) (abs_nonneg lam)
  have hτ_μ : max (-lam) 0 * τ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hμ_le τ.val_nonneg).trans hτ_lam
  have hσ_μ : max (-lam) 0 * σ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hμ_le σ.val_nonneg).trans hσ_lam
  set f : ℕ → ℕ → ℝ := fun i j ↦
    ((i : ℝ) * τ - (j : ℝ) * σ) ^ 2 + (i : ℝ) * τ ^ 2 + (j : ℝ) * σ ^ 2
  rcases Nat.eq_zero_or_pos (n + m) with hnm | hnm
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 hnm; simp [hU0, hV0]
  have hf_pos : 0 < f n m := by
    have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
    have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : (0 : ℝ) < (m : ℝ) * σ ^ 2 := mul_pos (Nat.cast_pos.2 (by omega)) (sq_pos_of_pos hσ')
      dsimp [f]; nlinarith [sq_nonneg ((0 : ℝ) * τ - (m : ℝ) * σ)]
    · have : (0 : ℝ) < (n : ℝ) * τ ^ 2 := mul_pos (Nat.cast_pos.2 hn) (sq_pos_of_pos hτ')
      dsimp [f]; nlinarith [sq_nonneg ((n : ℝ) * τ - (m : ℝ) * σ),
        mul_nonneg (Nat.cast_nonneg m) (sq_nonneg (σ : ℝ))]
  set ε := Real.sqrt (f n m)
  have hε : 0 < ε := Real.sqrt_pos.2 hf_pos
  set B : ℕ → ℕ → ℝ := fun i j ↦ A * (ε + ε⁻¹ * f i j)
  have hbar := dist_sq_le_barrier_of_forall_mem_moreauYosidaResolvent hφ hτ_conv hσ_conv hτ hσ
    hτ_μ hσ_μ hU hV (B := B)
    (fun i j ↦ le_of_eq (by
      have hid := discrete_harmonic_step τ σ i j; dsimp [B, f]; linear_combination A * ε⁻¹ * hid))
    (fun i hi ↦ by
      rw [hV0, dist_comm]
      have hf0 : ((i : ℝ) * τ) ^ 2 ≤ f i 0 := by
        dsimp [f]; simp only [Nat.cast_zero, zero_mul, sub_zero]
        nlinarith [mul_nonneg (Nat.cast_nonneg i) (sq_nonneg (τ : ℝ))]
      have hBi := two_mul_step_le_barrier hA hε hf0
      exact (hU_ax i hi).trans (hBi.trans (le_mul_of_one_le_left
        ((by positivity : 0 ≤ 2 * A * ((i : ℝ) * τ)).trans hBi)
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))))
    (fun j hj ↦ by
      rw [hU0]
      have hf0 : ((j : ℝ) * σ) ^ 2 ≤ f 0 j := by
        dsimp [f]; simp only [Nat.cast_zero, zero_mul, zero_sub, neg_sq]
        nlinarith [mul_nonneg (Nat.cast_nonneg j) (sq_nonneg (σ : ℝ))]
      have hBj := two_mul_step_le_barrier hA hε hf0
      exact (hV_ax j hj).trans (hBj.trans (le_mul_of_one_le_left
        ((by positivity : 0 ≤ 2 * A * ((j : ℝ) * σ)).trans hBj)
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))))
  have hBnm : B n m = 2 * A * ε := by
    dsimp [B]; rw [← Real.sq_sqrt hf_pos.le]; field_simp; ring
  rw [hBnm] at hbar; linarith

/-- **Uniform `[0, T]` Cauchy comparison for minimizing-movement interpolants.** -/
theorem dist_movementInterpolant_sq_le_of_forall_mem_moreauYosidaResolvent {lam : ℝ} {τ σ : ℝ≥0}
    {φ : X → EReal} {U V : ℕ → X} {x₀ : X} {A T t : ℝ} (hφ : IsProper φ)
    (hτ_conv : PenalizedConvex lam τ φ) (hσ_conv : PenalizedConvex lam σ φ)
    (hτ : 0 < τ) (hσ : 0 < σ) (hτ_lam : |lam| * τ ≤ 1 / 4) (hσ_lam : |lam| * σ ≤ 1 / 4)
    (hx₀ : φ x₀ ≠ ⊤) (hU0 : U 0 = x₀) (hV0 : V 0 = x₀)
    (hU : ∀ k, U (k + 1) ∈ moreauYosidaResolvent φ τ (U k))
    (hV : ∀ k, V (k + 1) ∈ moreauYosidaResolvent φ σ (V k))
    (hAU : (φ x₀).toReal - (φ (U ⌈T / τ⌉₊)).toReal ≤ A)
    (hAV : (φ x₀).toReal - (φ (V ⌈T / σ⌉₊)).toReal ≤ A) (ht : t ∈ Icc 0 T) :
    dist (movementInterpolant τ U t) (movementInterpolant σ V t) ^ 2 ≤
      2 * A * Real.exp (8 * max (-lam) 0 * (T + τ + σ)) *
        Real.sqrt (((τ : ℝ) + σ) ^ 2 + (T + τ + σ) * (τ + σ)) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  set n := ⌈t / τ⌉₊; set m := ⌈t / σ⌉₊
  have hnT : n ≤ ⌈T / τ⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right ht.2 hτ'.le)
  have hmT : m ≤ ⌈T / σ⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right ht.2 hσ'.le)
  have hU_top : φ (U n) ≠ ⊤ := ne_top_of_le_ne_top hx₀
    (hU0 ▸ antitone_comp_of_forall_mem_moreauYosidaResolvent hU (Nat.zero_le n))
  have hV_top : φ (V m) ≠ ⊤ := ne_top_of_le_ne_top hx₀
    (hV0 ▸ antitone_comp_of_forall_mem_moreauYosidaResolvent hV (Nat.zero_le m))
  have hAn : (φ x₀).toReal - (φ (U n)).toReal ≤ A := by
    have hle : (φ (U ⌈T / τ⌉₊)).toReal ≤ (φ (U n)).toReal := EReal.toReal_le_toReal
      (antitone_comp_of_forall_mem_moreauYosidaResolvent hU hnT) (hφ.ne_bot _) hU_top
    linarith
  have hAm : (φ x₀).toReal - (φ (V m)).toReal ≤ A := by
    have hle : (φ (V ⌈T / σ⌉₊)).toReal ≤ (φ (V m)).toReal := EReal.toReal_le_toReal
      (antitone_comp_of_forall_mem_moreauYosidaResolvent hV hmT) (hφ.ne_bot _) hV_top
    linarith
  obtain ⟨hA_nonneg, -⟩ := dist_start_sq_le_two_mul_energy_drop hφ hτ hx₀ hU0 hU hAn
  have hdisc := dist_sq_le_two_mul_sqrt_of_forall_mem_moreauYosidaResolvent hφ hτ_conv hσ_conv
    hτ hσ hτ_lam hσ_lam hx₀ hU0 hV0 hU hV hAn hAm
  rw [movementInterpolant_def, movementInterpolant_def]
  refine hdisc.trans ?_
  set μ := max (-lam) 0
  have hμ : 0 ≤ μ := le_max_right _ _
  have hn_low : t ≤ (n : ℝ) * τ := (div_le_iff₀ hτ').1 (Nat.le_ceil _)
  have hn_high : (n : ℝ) * τ ≤ t + τ := by
    have := (Nat.ceil_lt_add_one (div_nonneg ht.1 hτ'.le)).le
    rwa [div_add_one hτ'.ne', le_div_iff₀ hτ'] at this
  have hm_low : t ≤ (m : ℝ) * σ := (div_le_iff₀ hσ').1 (Nat.le_ceil _)
  have hm_high : (m : ℝ) * σ ≤ t + σ := by
    have := (Nat.ceil_lt_add_one (div_nonneg ht.1 hσ'.le)).le
    rwa [div_add_one hσ'.ne', le_div_iff₀ hσ'] at this
  have hexp₁ : (1 + 4 * μ * (τ : ℝ)) ^ n ≤ Real.exp (4 * μ * (T + τ + σ)) := by
    have h1 : 1 + 4 * μ * (τ : ℝ) ≤ Real.exp (4 * μ * τ) := by
      linarith [Real.add_one_le_exp (4 * μ * (τ : ℝ))]
    calc (1 + 4 * μ * (τ : ℝ)) ^ n
        ≤ Real.exp (4 * μ * τ) ^ n := pow_le_pow_left₀ (by positivity) h1 n
      _ = Real.exp ((n : ℝ) * (4 * μ * τ)) := (Real.exp_natCast_mul n _).symm
      _ ≤ Real.exp (4 * μ * (T + τ + σ)) := Real.exp_le_exp.2 (by nlinarith [ht.2])
  have hexp₂ : (1 + 4 * μ * (σ : ℝ)) ^ m ≤ Real.exp (4 * μ * (T + τ + σ)) := by
    have h1 : 1 + 4 * μ * (σ : ℝ) ≤ Real.exp (4 * μ * σ) := by
      linarith [Real.add_one_le_exp (4 * μ * (σ : ℝ))]
    calc (1 + 4 * μ * (σ : ℝ)) ^ m
        ≤ Real.exp (4 * μ * σ) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp ((m : ℝ) * (4 * μ * σ)) := (Real.exp_natCast_mul m _).symm
      _ ≤ Real.exp (4 * μ * (T + τ + σ)) := Real.exp_le_exp.2 (by nlinarith [ht.2])
  have hexp : (1 + 4 * μ * (τ : ℝ)) ^ n * (1 + 4 * μ * (σ : ℝ)) ^ m ≤
      Real.exp (8 * μ * (T + τ + σ)) :=
    (mul_le_mul hexp₁ hexp₂ (by positivity) (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  have hdiff_sq : ((n : ℝ) * τ - (m : ℝ) * σ) ^ 2 ≤ ((τ : ℝ) + σ) ^ 2 := by
    have h1 : -((τ : ℝ) + σ) ≤ (n : ℝ) * τ - (m : ℝ) * σ := by linarith
    have h2 : (n : ℝ) * τ - (m : ℝ) * σ ≤ (τ : ℝ) + σ := by linarith
    nlinarith
  have hlin_sum : (n : ℝ) * τ ^ 2 + (m : ℝ) * σ ^ 2 ≤ (T + τ + σ) * (τ + σ) := by
    have h₁ : (n : ℝ) * (τ : ℝ) ^ 2 ≤ (T + τ + σ) * τ := by
      have : (n : ℝ) * τ ≤ T + τ + σ := by linarith [ht.2]
      nlinarith
    have h₂ : (m : ℝ) * (σ : ℝ) ^ 2 ≤ (T + τ + σ) * σ := by
      have : (m : ℝ) * σ ≤ T + τ + σ := by linarith [ht.2]
      nlinarith
    linarith
  calc 2 * A * (1 + 4 * μ * (τ : ℝ)) ^ n * (1 + 4 * μ * (σ : ℝ)) ^ m *
          Real.sqrt (((n : ℝ) * τ - (m : ℝ) * σ) ^ 2 + (n : ℝ) * τ ^ 2 + (m : ℝ) * σ ^ 2)
      = 2 * A * ((1 + 4 * μ * (τ : ℝ)) ^ n * (1 + 4 * μ * (σ : ℝ)) ^ m) *
          Real.sqrt (((n : ℝ) * τ - (m : ℝ) * σ) ^ 2 + (n : ℝ) * τ ^ 2 + (m : ℝ) * σ ^ 2) := by
        ring
    _ ≤ 2 * A * Real.exp (8 * μ * (T + τ + σ)) *
          Real.sqrt (((τ : ℝ) + σ) ^ 2 + (T + τ + σ) * (τ + σ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
          (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (by positivity)

/-- **Quantitative finite-slope (linear-drift) two-chain Cauchy comparison.** -/
theorem dist_sq_le_mul_of_dist_le_mul_of_forall_mem_moreauYosidaResolvent {lam : ℝ} {τ σ : ℝ≥0}
    {φ : X → EReal} {U V : ℕ → X} {x₀ : X} {L : ℝ} {n m : ℕ} (hφ : IsProper φ)
    (hτ_conv : PenalizedConvex lam τ φ) (hσ_conv : PenalizedConvex lam σ φ)
    (hτ : 0 < τ) (hσ : 0 < σ) (hτ_lam : |lam| * τ ≤ 1 / 4) (hσ_lam : |lam| * σ ≤ 1 / 4)
    (hU0 : U 0 = x₀) (hV0 : V 0 = x₀)
    (hU : ∀ k, U (k + 1) ∈ moreauYosidaResolvent φ τ (U k))
    (hV : ∀ k, V (k + 1) ∈ moreauYosidaResolvent φ σ (V k))
    (hUL : ∀ k ≤ n, dist x₀ (U k) ≤ L * (k * τ))
    (hVL : ∀ k ≤ m, dist x₀ (V k) ≤ L * (k * σ)) :
    dist (U n) (V m) ^ 2 ≤
      L ^ 2 * (1 + 4 * max (-lam) 0 * τ) ^ n * (1 + 4 * max (-lam) 0 * σ) ^ m *
        (((n : ℝ) * τ - (m : ℝ) * σ) ^ 2 + (n : ℝ) * τ ^ 2 + (m : ℝ) * σ ^ 2) := by
  have hμ_le : max (-lam) 0 ≤ |lam| := max_le (neg_le_abs lam) (abs_nonneg lam)
  have hτ_μ : max (-lam) 0 * τ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hμ_le τ.val_nonneg).trans hτ_lam
  have hσ_μ : max (-lam) 0 * σ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hμ_le σ.val_nonneg).trans hσ_lam
  set f : ℕ → ℕ → ℝ := fun i j ↦
    ((i : ℝ) * τ - (j : ℝ) * σ) ^ 2 + (i : ℝ) * τ ^ 2 + (j : ℝ) * σ ^ 2
  have hbar := dist_sq_le_barrier_of_forall_mem_moreauYosidaResolvent hφ hτ_conv hσ_conv hτ hσ
    hτ_μ hσ_μ hU hV (B := fun i j ↦ L ^ 2 * f i j)
    (fun i j ↦ le_of_eq (by
      have hid := discrete_harmonic_step τ σ i j; dsimp [f]; linear_combination L ^ 2 * hid))
    (fun i hi ↦ by
      rw [hV0, dist_comm]
      have hsq := pow_le_pow_left₀ dist_nonneg (hUL i hi) 2
      have hf0 : (L * ((i : ℝ) * τ)) ^ 2 ≤ L ^ 2 * f i 0 := by
        dsimp [f]; simp only [Nat.cast_zero, zero_mul, sub_zero]
        nlinarith [mul_nonneg (sq_nonneg L) (mul_nonneg (Nat.cast_nonneg i) (sq_nonneg (τ : ℝ)))]
      exact hsq.trans (hf0.trans (le_mul_of_one_le_left ((sq_nonneg _).trans hf0)
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))))
    (fun j hj ↦ by
      rw [hU0]
      have hsq := pow_le_pow_left₀ dist_nonneg (hVL j hj) 2
      have hf0 : (L * ((j : ℝ) * σ)) ^ 2 ≤ L ^ 2 * f 0 j := by
        dsimp [f]; simp only [Nat.cast_zero, zero_mul, zero_sub, neg_sq]
        nlinarith [mul_nonneg (sq_nonneg L) (mul_nonneg (Nat.cast_nonneg j) (sq_nonneg (σ : ℝ)))]
      exact hsq.trans (hf0.trans (le_mul_of_one_le_left ((sq_nonneg _).trans hf0)
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))))
  linarith

end DiscreteEVICauchy

end TauCeti

end

end
