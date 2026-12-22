/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.PeriodicPoincare
public import PaperLib.Optimization.Control.KalmanYakubovichPopov

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Incremental Circle Criterion, Contraction, Entrainment, and ISS for Lur'e Systems

This module develops incremental exponential stability, quadratic Lyapunov decay, unforced
equilibrium convergence, periodic entrainment, and input-to-state stability (ISS) for disturbed
continuous-time Lur'e feedback systems on `n → ℝ` (`[Fintype n] [DecidableEq n]`) via the
Kalman–Yakubovich–Popov (KYP) LMI (`PaperLib.Optimization.Control.KalmanYakubovichPopov`):

1. **Slope-restricted scalar nonlinearities**: `Dynamics.SlopeRestricted` (`0 ≤ (h y₁ - h y₂) /
   (y₁ - y₂) ≤ k` for `y₁ ≠ y₂`, `Dynamics.slopeRestricted_iff_div`), sector dissipation
   `Dynamics.SlopeRestricted.sub_mul_nonneg`, global Lipschitz continuity
   `Dynamics.SlopeRestricted.lipschitzWith`, and linear gain inclusion
   `Dynamics.slopeRestricted_const_mul`.
2. **Disturbed Lur'e dynamics and global well-posedness**: `Dynamics.lureField`, global spatial
   Lipschitz bound `Dynamics.lipschitzWith_lureField`, compact-interval well-posedness
   `Dynamics.existsUnique_sol_on_Icc_lure`, and autonomous global flow
   `Dynamics.existsUnique_globalSolution_lure`.
3. **Incremental quadratic Lyapunov decay and incremental/origin ISS**:
   `Dynamics.lure_quadratic_lyapunov_decay_deriv`, `Dynamics.lure_quadratic_lyapunov_decay`,
   `Dynamics.lure_perturbed_iss`, `Dynamics.lure_same_input_contraction`, and
   `Dynamics.lure_origin_iss`.
4. **Equilibrium convergence, periodic entrainment, unified circle criterion, and witnesses**:
   `Dynamics.lure_unforced_equilibrium`, `Dynamics.lure_periodic_entrainment`,
   `Dynamics.lure_circle_criterion`, and `Dynamics.lure_finTwo_witnesses`.

## Main declarations

* `Dynamics.SlopeRestricted`, `Dynamics.slopeRestricted_def`, `Dynamics.slopeRestricted_iff_div`,
  `Dynamics.SlopeRestricted.sub_mul_nonneg`, `Dynamics.SlopeRestricted.lipschitzWith`,
  `Dynamics.SlopeRestricted.continuous`, `Dynamics.slopeRestricted_const_mul`.
* `Dynamics.lureField`, `Dynamics.lureField_apply`, `Dynamics.lureField_sub_eq`,
  `Dynamics.lureLipschitzConst`, `Dynamics.lipschitzWith_lureField`,
  `Dynamics.existsUnique_sol_on_Icc_lure`, `Dynamics.existsUnique_globalSolution_lure`.
* `Dynamics.lure_quadratic_lyapunov_decay_deriv`, `Dynamics.lure_quadratic_lyapunov_decay`,
  `Dynamics.lure_perturbed_iss`, `Dynamics.lure_same_input_contraction`,
  `Dynamics.lure_origin_iss`.
* `Dynamics.lure_unforced_equilibrium`, `Dynamics.lure_periodic_entrainment`,
  `Dynamics.lure_circle_criterion`, `Dynamics.lure_finTwo_witnesses`.

## References

* Nikita Savin, Elena Ambrosovskaya, Dmitry Romaev, Anton Proskurnikov, *Assessing Linear
  Control Strategies for Zero-Speed Fin Roll Damping*, arXiv:2507.05867 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Metric Set Topology PaperLib.Dynamics
open scoped NNReal

namespace Dynamics

/-! ### 1. Slope-Restricted Scalar Nonlinearities -/

section SlopeRestricted

/-- A scalar nonlinearity `h : ℝ → ℝ` satisfies the **slope restriction** on `[0, k]` if for all
`y₂ ≤ y₁`, `0 ≤ h y₁ - h y₂` and `h y₁ - h y₂ ≤ k * (y₁ - y₂)`. -/
def SlopeRestricted (k : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ y₁ y₂ : ℝ, y₂ ≤ y₁ → 0 ≤ h y₁ - h y₂ ∧ h y₁ - h y₂ ≤ k * (y₁ - y₂)

/-- Definitional expansion of `Dynamics.SlopeRestricted`. -/
theorem slopeRestricted_def (k : ℝ) (h : ℝ → ℝ) :
    SlopeRestricted k h =
      ∀ y₁ y₂ : ℝ, y₂ ≤ y₁ → 0 ≤ h y₁ - h y₂ ∧ h y₁ - h y₂ ≤ k * (y₁ - y₂) := rfl

/-- Equivalent difference-quotient characterization `0 ≤ (h ω₁ - h ω₂) / (ω₁ - ω₂) ≤ k` for
`ω₁ ≠ ω₂`. -/
theorem slopeRestricted_iff_div (k : ℝ) (h : ℝ → ℝ) :
    SlopeRestricted k h ↔
      ∀ ω₁ ω₂ : ℝ, ω₁ ≠ ω₂ →
        0 ≤ (h ω₁ - h ω₂) / (ω₁ - ω₂) ∧ (h ω₁ - h ω₂) / (ω₁ - ω₂) ≤ k := by
  constructor
  · intro hh ω₁ ω₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : 0 < ω₂ - ω₁ := sub_pos.mpr hlt
      obtain ⟨h0, h1⟩ := hh ω₂ ω₁ hlt.le
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
      exact ⟨div_nonneg h0 hsub.le, (div_le_iff₀ hsub).mpr h1⟩
    · have hsub : 0 < ω₁ - ω₂ := sub_pos.mpr hgt
      obtain ⟨h0, h1⟩ := hh ω₁ ω₂ hgt.le
      exact ⟨div_nonneg h0 hsub.le, (div_le_iff₀ hsub).mpr h1⟩
  · intro hdiv y₁ y₂ hy
    rcases eq_or_lt_of_le hy with rfl | hlt
    · simp
    · have hsub : 0 < y₁ - y₂ := sub_pos.mpr hlt
      obtain ⟨h0, h1⟩ := hdiv y₁ y₂ hlt.ne'
      exact ⟨(div_nonneg_iff.mp h0).elim (fun a ↦ a.1) (fun a ↦ absurd a.2 hsub.not_ge),
        (div_le_iff₀ hsub).mp h1⟩

/-- Every slope-restricted function is monotone non-decreasing. -/
theorem SlopeRestricted.monotone {k : ℝ} {h : ℝ → ℝ} (hh : SlopeRestricted k h) : Monotone h :=
  fun a b hab ↦ sub_nonneg.mp (hh b a hab).1

/-- Sector dissipation inequality for increments: when `0 < k` and `SlopeRestricted k h`,
`0 ≤ (h y₁ - h y₂) * ((y₁ - y₂) - k⁻¹ * (h y₁ - h y₂))` for all `y₁, y₂ : ℝ`. -/
theorem SlopeRestricted.sub_mul_nonneg {k : ℝ} {h : ℝ → ℝ} (hh : SlopeRestricted k h)
    (hk : 0 < k) (y₁ y₂ : ℝ) :
    0 ≤ (h y₁ - h y₂) * ((y₁ - y₂) - k⁻¹ * (h y₁ - h y₂)) := by
  rcases le_total y₂ y₁ with hy | hy
  · obtain ⟨h0, h1⟩ := hh y₁ y₂ hy
    have hinv : k⁻¹ * (h y₁ - h y₂) ≤ y₁ - y₂ := by
      calc k⁻¹ * (h y₁ - h y₂)
          ≤ k⁻¹ * (k * (y₁ - y₂)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hk.le)
        _ = y₁ - y₂ := by rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
    exact mul_nonneg h0 (sub_nonneg.mpr hinv)
  · obtain ⟨h0, h1⟩ := hh y₂ y₁ hy
    have hinv : k⁻¹ * (h y₂ - h y₁) ≤ y₂ - y₁ := by
      calc k⁻¹ * (h y₂ - h y₁)
          ≤ k⁻¹ * (k * (y₂ - y₁)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hk.le)
        _ = y₂ - y₁ := by rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
    have heq : (h y₁ - h y₂) * ((y₁ - y₂) - k⁻¹ * (h y₁ - h y₂)) =
        (h y₂ - h y₁) * ((y₂ - y₁) - k⁻¹ * (h y₂ - h y₁)) := by ring
    rw [heq]
    exact mul_nonneg h0 (sub_nonneg.mpr hinv)

/-- Every slope-restricted function with `0 ≤ k` is globally `k`-Lipschitz. -/
theorem SlopeRestricted.lipschitzWith {k : ℝ} {h : ℝ → ℝ} (hh : SlopeRestricted k h)
    (hk : 0 ≤ k) : LipschitzWith k.toNNReal h := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal k hk]
  rcases le_total y₂ y₁ with hy | hy
  · obtain ⟨h0, h1⟩ := hh y₁ y₂ hy
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hy)]
    exact h1
  · obtain ⟨h0, h1⟩ := hh y₂ y₁ hy
    rw [abs_sub_comm y₁ y₂, abs_sub_comm (h y₁) (h y₂),
      abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hy)]
    exact h1

/-- Every slope-restricted function with `0 ≤ k` is continuous. -/
theorem SlopeRestricted.continuous {k : ℝ} {h : ℝ → ℝ} (hh : SlopeRestricted k h) (hk : 0 ≤ k) :
    Continuous h :=
  (hh.lipschitzWith hk).continuous

/-- Any linear map `y ↦ c * y` with `0 ≤ c ≤ k` is slope-restricted on `[0, k]`. -/
theorem slopeRestricted_const_mul {c k : ℝ} (hc₀ : 0 ≤ c) (hck : c ≤ k) :
    SlopeRestricted k (fun y ↦ c * y) := by
  intro y₁ y₂ hy
  have hsub : 0 ≤ y₁ - y₂ := sub_nonneg.mpr hy
  rw [← mul_sub]
  exact ⟨mul_nonneg hc₀ hsub, mul_le_mul_of_nonneg_right hck hsub⟩

end SlopeRestricted

/-! ### 2. Disturbed Lur'e Systems and Global Well-Posedness -/

section LureWellPosedness

variable {n : Type*} [Fintype n]

/-- Vector field `x ↦ A *ᵥ x + h (dotProduct C x) • B + d t` of a disturbed SISO Lur'e
feedback system on `n → ℝ`. -/
def lureField (A : Matrix n n ℝ) (B C : n → ℝ) (h : ℝ → ℝ) (d : ℝ → (n → ℝ))
    (t : ℝ) (x : n → ℝ) : n → ℝ :=
  A *ᵥ x + h (dotProduct C x) • B + d t

/-- Definitional expansion of `Dynamics.lureField`. -/
@[simp, grind =]
theorem lureField_apply (A : Matrix n n ℝ) (B C : n → ℝ) (h : ℝ → ℝ) (d : ℝ → (n → ℝ))
    (t : ℝ) (x : n → ℝ) :
    lureField A B C h d t x = A *ᵥ x + h (dotProduct C x) • B + d t := rfl

/-- Difference of two evaluations of `Dynamics.lureField`. -/
theorem lureField_sub_eq (A : Matrix n n ℝ) (B C : n → ℝ) (h : ℝ → ℝ)
    (d₁ d₂ : ℝ → (n → ℝ)) (t : ℝ) (x₁ x₂ : n → ℝ) :
    lureField A B C h d₁ t x₁ - lureField A B C h d₂ t x₂ =
      A *ᵥ (x₁ - x₂) + (h (dotProduct C x₁) - h (dotProduct C x₂)) • B + (d₁ t - d₂ t) := by
  simp only [lureField_apply, mulVec_sub, sub_smul]
  abel

/-- Explicit spatial Lipschitz constant `∑ i, ∑ j, |A i j| + k * (∑ j, |C j|) * ‖B‖` for
`Dynamics.lureField`. -/
noncomputable def lureLipschitzConst (A : Matrix n n ℝ) (B C : n → ℝ) (k : ℝ) : ℝ≥0 :=
  (∑ i : n, ∑ j : n, |A i j| + k * (∑ j : n, |C j|) * ‖B‖).toNNReal

private lemma lureLipschitzConst_nonneg (A : Matrix n n ℝ) (B C : n → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    0 ≤ ∑ i : n, ∑ j : n, |A i j| + k * (∑ j : n, |C j|) * ‖B‖ := by
  positivity

private lemma norm_mulVec_le_sum_abs (A : Matrix n n ℝ) (z : n → ℝ) :
    ‖A *ᵥ z‖ ≤ (∑ i : n, ∑ j : n, |A i j|) * ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  calc ‖(A *ᵥ z) i‖
      = |∑ j : n, A i j * z j| := rfl
    _ ≤ ∑ j : n, |A i j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : n, |A i j| * ‖z‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)
    _ = (∑ j : n, |A i j|) * ‖z‖ := by rw [← Finset.sum_mul]
    _ ≤ (∑ r : n, ∑ j : n, |A r j|) * ‖z‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun r : n ↦ ∑ j : n, |A r j|)
          (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
          (Finset.mem_univ i)) (norm_nonneg z)

private lemma abs_dotProduct_le_sum_abs (C z : n → ℝ) :
    |dotProduct C z| ≤ (∑ j : n, |C j|) * ‖z‖ := by
  calc |∑ j : n, C j * z j|
      ≤ ∑ j : n, |C j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : n, |C j| * ‖z‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)
    _ = (∑ j : n, |C j|) * ‖z‖ := by rw [← Finset.sum_mul]

/-- Global spatial Lipschitz continuity of `Dynamics.lureField` when `0 ≤ k` and
`SlopeRestricted k h`. -/
theorem lipschitzWith_lureField (A : Matrix n n ℝ) (B C : n → ℝ) {k : ℝ} (hk : 0 ≤ k)
    {h : ℝ → ℝ} (hh : SlopeRestricted k h) (d : ℝ → (n → ℝ)) (t : ℝ) :
    LipschitzWith (lureLipschitzConst A B C k) (lureField A B C h d t) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, lureField_sub_eq, sub_self, add_zero, lureLipschitzConst,
    Real.coe_toNNReal _ (lureLipschitzConst_nonneg A B C hk)]
  have hC : |dotProduct C x - dotProduct C y| ≤ (∑ j : n, |C j|) * ‖x - y‖ := by
    rw [← dotProduct_sub]
    exact abs_dotProduct_le_sum_abs C (x - y)
  have hh_lip := (hh.lipschitzWith hk).dist_le_mul (dotProduct C x) (dotProduct C y)
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal k hk] at hh_lip
  have hB : ‖(h (dotProduct C x) - h (dotProduct C y)) • B‖ ≤
      k * (∑ j : n, |C j|) * ‖B‖ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |h (dotProduct C x) - h (dotProduct C y)| * ‖B‖
        ≤ (k * |dotProduct C x - dotProduct C y|) * ‖B‖ :=
          mul_le_mul_of_nonneg_right hh_lip (norm_nonneg B)
      _ ≤ (k * ((∑ j : n, |C j|) * ‖x - y‖)) * ‖B‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hk) (norm_nonneg B)
      _ = k * (∑ j : n, |C j|) * ‖B‖ * ‖x - y‖ := by ring
  calc ‖A *ᵥ (x - y) + (h (dotProduct C x) - h (dotProduct C y)) • B‖
      ≤ ‖A *ᵥ (x - y)‖ + ‖(h (dotProduct C x) - h (dotProduct C y)) • B‖ := norm_add_le _ _
    _ ≤ (∑ i : n, ∑ j : n, |A i j|) * ‖x - y‖ + k * (∑ j : n, |C j|) * ‖B‖ * ‖x - y‖ :=
        add_le_add (norm_mulVec_le_sum_abs A (x - y)) hB
    _ = (∑ i : n, ∑ j : n, |A i j| + k * (∑ j : n, |C j|) * ‖B‖) * ‖x - y‖ := by ring

/-- Global existence and uniqueness on any compact interval `Icc a b` (`a ≤ b`) for a disturbed
Lur'e system with continuous disturbance `d` and slope-restricted nonlinearity `h`. -/
theorem existsUnique_sol_on_Icc_lure (A : Matrix n n ℝ) (B C : n → ℝ) {k : ℝ} (hk : 0 ≤ k)
    {h : ℝ → ℝ} (hh : SlopeRestricted k h) {d : ℝ → (n → ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hd : ContinuousOn d (Icc a b)) (x₀ : n → ℝ) :
    ∃ x : ℝ → (n → ℝ),
      ContinuousOn x (Icc a b) ∧ x a = x₀ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt x (lureField A B C h d t (x t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt x (lureField A B C h d t (x t)) t) ∧
      ∀ y : ℝ → (n → ℝ), ContinuousOn y (Icc a b) → y a = x₀ →
        (∀ t ∈ Ioo a b, HasDerivAt y (lureField A B C h d t (y t)) t) → EqOn y x (Icc a b) := by
  obtain ⟨x, hx_c, hx_a, hx_Icc, hx_Ioo, _, hx_uniq⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz (v := lureField A B C h d) hab
      (fun x ↦ continuousOn_const.add hd)
      (fun t _ ↦ lipschitzWith_lureField A B C hk hh d t) x₀
  exact ⟨x, hx_c, hx_a, hx_Icc, hx_Ioo, hx_uniq⟩

/-- Whole-line global flow `Φ : ℝ → (n → ℝ) → (n → ℝ)` for an autonomous Lur'e system with
constant input `d₀` (in particular `d₀ = 0`). -/
theorem existsUnique_globalSolution_lure (A : Matrix n n ℝ) (B C : n → ℝ) {k : ℝ} (hk : 0 ≤ k)
    {h : ℝ → ℝ} (hh : SlopeRestricted k h) (d₀ : n → ℝ) :
    ∃ Φ : ℝ → (n → ℝ) → (n → ℝ),
      (∀ x₀, Φ 0 x₀ = x₀) ∧
      (∀ x₀ t, HasDerivAt (fun s ↦ Φ s x₀)
        (lureField A B C h (fun _ ↦ d₀) t (Φ t x₀)) t) ∧
      (∀ x₀ t s, Φ (t + s) x₀ = Φ s (Φ t x₀)) ∧
      (∀ x₀ (y : ℝ → (n → ℝ)),
        (∀ t, HasDerivAt y (lureField A B C h (fun _ ↦ d₀) t (y t)) t) →
        y 0 = x₀ → ∀ t, y t = Φ t x₀) := by
  let v : (n → ℝ) → (n → ℝ) := lureField A B C h (fun _ ↦ d₀) 0
  have hv : LipschitzWith (lureLipschitzConst A B C k) v :=
    lipschitzWith_lureField A B C hk hh (fun _ ↦ d₀) 0
  refine ⟨fun t x₀ ↦ ODE.globalSolution v hv x₀ t,
    fun x₀ ↦ ODE.globalSolution_zero v hv x₀,
    fun x₀ t ↦ ?_,
    fun x₀ t s ↦ ODE.globalSolution_add v hv x₀ t s,
    fun x₀ y hy hy0 t ↦ ?_⟩
  · simpa [v, lureField_apply] using ODE.hasDerivAt_globalSolution v hv x₀ t
  · have hy_eq : y = ODE.globalSolution v hv (y 0) :=
      ODE.eq_globalSolution v hv (fun s ↦ by simpa [v, lureField_apply] using hy s)
    rw [hy0] at hy_eq
    exact congrFun hy_eq t

end LureWellPosedness

/-! ### 3. Incremental Quadratic Lyapunov Decay and Incremental / Origin ISS -/

section IncrementalDecayAndISS

variable {n : Type*} [Fintype n]

private lemma quadratic_bounds_pi {P : Matrix n n ℝ} (hP_pos : P.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : n → ℝ, c₁ * ‖x‖ ^ 2 ≤ dotProduct x (P *ᵥ x) ∧
        dotProduct x (P *ᵥ x) ≤ c₂ * ‖x‖ ^ 2 := by
  classical
  by_cases hn : IsEmpty n
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  · rw [not_isEmpty_iff] at hn
    obtain ⟨a, b, ha_pos, _, hab⟩ := TauCeti.exists_uniform_quadratic_bounds
      (fun _ : Unit ↦ P) continuous_const (fun _ ↦ hP_pos)
    let e : (n → ℝ) → EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm
    have he_norm_sq : ∀ x : n → ℝ, ‖e x‖ ^ 2 = ∑ i : n, ‖x i‖ ^ 2 := fun x ↦ by
      simpa [e] using EuclideanSpace.real_norm_sq_eq (e x)
    have hx_le_e : ∀ x : n → ℝ, ‖x‖ ^ 2 ≤ ‖e x‖ ^ 2 := fun x ↦ by
      have h1 : ‖x‖ ≤ ‖e x‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg (e x))).mpr fun i ↦ by
          simpa [e] using PiLp.norm_apply_le (e x) i
      exact pow_le_pow_left₀ (norm_nonneg x) h1 2
    have he_le_card : ∀ x : n → ℝ, ‖e x‖ ^ 2 ≤ Fintype.card n * ‖x‖ ^ 2 := fun x ↦ by
      rw [he_norm_sq]
      calc (∑ i : n, ‖x i‖ ^ 2)
          ≤ ∑ _ : n, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
        _ = Fintype.card n * ‖x‖ ^ 2 := by simp
    have hb_pos : 0 < b := by
      let x₀ : n → ℝ := fun _ ↦ 1
      have h0 := hab () (e x₀)
      have hnorm : ‖e x₀‖ ^ 2 = (Fintype.card n : ℝ) := by
        rw [he_norm_sq]
        simp [x₀]
      rw [hnorm] at h0
      have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
      nlinarith [h0.1, h0.2]
    refine ⟨a, Fintype.card n * b, ha_pos, mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hb_pos,
      fun x ↦ ?_⟩
    have hquad := hab () (e x)
    have hquad_eq : Matrix.toQuadraticForm' P (e x) = dotProduct x (P *ᵥ x) := by
      simp only [e, Matrix.toQuadraticForm'_apply]
      rfl
    rw [hquad_eq] at hquad
    refine ⟨(mul_le_mul_of_nonneg_left (hx_le_e x) ha_pos.le).trans hquad.1, ?_⟩
    have hmul : b * ‖e x‖ ^ 2 ≤ b * (Fintype.card n * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (he_le_card x) hb_pos.le
    linarith [hquad.2]

/-- Centered quadratic Lyapunov storage function `(x - x₀)ᵀ P (x - x₀)`. -/
def quadraticStorage {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (x₀ x : ι → ℝ) : ℝ :=
  dotProduct (x - x₀) (P *ᵥ (x - x₀))

private lemma quadraticStorage_apply {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (x₀ x : ι → ℝ) :
    quadraticStorage P x₀ x = dotProduct (x - x₀) (P *ᵥ (x - x₀)) := rfl

private lemma contDiff_quadraticStorage {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (quadraticStorage P x₀) := by
  change ContDiff ℝ (⊤ : ℕ∞) fun x : ι → ℝ ↦ ∑ i, (x i - x₀ i) * ∑ j, P i j * (x j - x₀ j)
  have hc : ∀ i : ι, ContDiff ℝ (⊤ : ℕ∞) fun x : ι → ℝ ↦ x i - x₀ i :=
    fun i ↦ (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).sub contDiff_const
  exact ContDiff.sum fun i _ ↦ (hc i).mul (ContDiff.sum fun j _ ↦ contDiff_const.mul (hc j))

private lemma hasDerivAt_diff_quadraticStorage {P : Matrix n n ℝ} (hP : P.IsSymm)
    {x₁ x₂ : ℝ → (n → ℝ)} {v₁ v₂ : n → ℝ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ v₁ t) (hx₂ : HasDerivAt x₂ v₂ t) :
    HasDerivAt (fun s ↦ quadraticStorage P 0 (x₁ s - x₂ s))
      (2 * dotProduct (x₁ t - x₂ t) (P *ᵥ (v₁ - v₂))) t := by
  have hz : ∀ i, HasDerivAt (fun s ↦ (x₁ s - x₂ s) i) ((v₁ - v₂) i) t :=
    fun i ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      t (hx₁.sub hx₂))
  have hsum : HasDerivAt (fun s ↦ ∑ i, (x₁ s - x₂ s) i * ∑ j, P i j * (x₁ s - x₂ s) j)
      (∑ i, ((v₁ - v₂) i * ∑ j, P i j * (x₁ t - x₂ t) j +
        (x₁ t - x₂ t) i * ∑ j, P i j * (v₁ - v₂) j)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hz i).mul
      (HasDerivAt.fun_sum fun j _ ↦ (hz j).const_mul (P i j))
  have hsym : ∑ i, (v₁ - v₂) i * ∑ j, P i j * (x₁ t - x₂ t) j =
      ∑ i, (x₁ t - x₂ t) i * ∑ j, P i j * (v₁ - v₂) j := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hP.apply j i]; ring
  have heq : (fun s ↦ ∑ i, (x₁ s - x₂ s) i * ∑ j, P i j * (x₁ s - x₂ s) j) =
      fun s ↦ quadraticStorage P 0 (x₁ s - x₂ s) := by
    ext s; simp [quadraticStorage, dotProduct, Matrix.mulVec]
  rw [heq] at hsum
  exact hsum.congr_deriv (by
    simp only [Finset.sum_add_distrib, hsym, two_mul, dotProduct, Matrix.mulVec])

variable [DecidableEq n]

private lemma le_of_deriv_nonpos_on_Icc {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s)
    (hg_nonpos : ∀ s ∈ Ioo a b, g' s ≤ 0) : g b ≤ g a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hg_cont hg_deriv
    have hnonpos : (g b - g a) / (b - a) ≤ 0 := hslope ▸ hg_nonpos c hc
    have hsub_pos : 0 < b - a := sub_pos.mpr hlt
    have hnum : g b - g a ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact absurd (div_pos hpos hsub_pos) hnonpos.not_gt
    linarith

/-- **Differential Lyapunov decay inequality** (`d/dt V(x₁ - x₂) ≤ -ε V(x₁ - x₂)`): given a
perturbed KYP certificate `(P, ε)` and two solutions `x₁, x₂` driven by the same disturbance `d`,
the quadratic difference storage `V(t) = (x₁ t - x₂ t)ᵀ P (x₁ t - x₂ t)` has derivative bounded
above by `-ε * V(t)`. -/
theorem lure_quadratic_lyapunov_decay_deriv {A P : Matrix n n ℝ} {B C : n → ℝ} {k ε : ℝ}
    (hP : P.IsSymm)
    (hkyp : (-(kypMatrix (A + (ε / 2) • (1 : Matrix n n ℝ)) B C 0 P
      (2 * k⁻¹) (-1) 0)).PosDef)
    (hk : 0 < k) {h : ℝ → ℝ} (hh : SlopeRestricted k h)
    {d : ℝ → (n → ℝ)} {x₁ x₂ : ℝ → (n → ℝ)} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (lureField A B C h d t (x₁ t)) t)
    (hx₂ : HasDerivAt x₂ (lureField A B C h d t (x₂ t)) t) :
    ∃ V' : ℝ,
      HasDerivAt (fun s ↦ quadraticStorage P 0 (x₁ s - x₂ s)) V' t ∧
      V' ≤ -ε * quadraticStorage P 0 (x₁ t - x₂ t) := by
  set z : n → ℝ := x₁ t - x₂ t
  set Δh : ℝ := h (dotProduct C (x₁ t)) - h (dotProduct C (x₂ t))
  have hderiv := hasDerivAt_diff_quadraticStorage hP hx₁ hx₂
  have hv_eq : lureField A B C h d t (x₁ t) - lureField A B C h d t (x₂ t) =
      A *ᵥ z + Δh • B := by
    rw [lureField_sub_eq, sub_self, add_zero]
  rw [hv_eq] at hderiv
  refine ⟨2 * dotProduct z (P *ᵥ (A *ᵥ z + Δh • B)), hderiv, ?_⟩
  have hkyp_ineq := Matrix.dotProduct_kyp_le_neg_mul hP hkyp z Δh
  have hsec : 0 ≤ Δh * (dotProduct C z - k⁻¹ * Δh) := by
    simpa only [z, Δh, dotProduct_sub] using
      hh.sub_mul_nonneg hk (dotProduct C (x₁ t)) (dotProduct C (x₂ t))
  rw [quadraticStorage_apply, sub_zero]
  nlinarith

/-- **Exponential quadratic Lyapunov decay** (`V(t) ≤ exp (-ε * (t - t₀)) * V(t₀)`) for any two
solutions `x₁, x₂` driven by the same disturbance `d` on `Icc t₀ t₁`. -/
theorem lure_quadratic_lyapunov_decay {A P : Matrix n n ℝ} {B C : n → ℝ} {k ε : ℝ}
    (hP : P.IsSymm)
    (hkyp : (-(kypMatrix (A + (ε / 2) • (1 : Matrix n n ℝ)) B C 0 P
      (2 * k⁻¹) (-1) 0)).PosDef)
    (hk : 0 < k) {h : ℝ → ℝ} (hh : SlopeRestricted k h)
    {d : ℝ → (n → ℝ)} {x₁ x₂ : ℝ → (n → ℝ)} {t₀ t₁ : ℝ}
    (hx₁_cont : ContinuousOn x₁ (Icc t₀ t₁)) (hx₂_cont : ContinuousOn x₂ (Icc t₀ t₁))
    (hx₁ : ∀ t ∈ Ioo t₀ t₁, HasDerivAt x₁ (lureField A B C h d t (x₁ t)) t)
    (hx₂ : ∀ t ∈ Ioo t₀ t₁, HasDerivAt x₂ (lureField A B C h d t (x₂ t)) t) :
    ∀ t ∈ Icc t₀ t₁,
      quadraticStorage P 0 (x₁ t - x₂ t) ≤
        Real.exp (-ε * (t - t₀)) * quadraticStorage P 0 (x₁ t₀ - x₂ t₀) := by
  intro t ht
  set V : ℝ → ℝ := fun s ↦ quadraticStorage P 0 (x₁ s - x₂ s)
  set g : ℝ → ℝ := fun s ↦ Real.exp (ε * s) * V s
  set g' : ℝ → ℝ := fun s ↦ Real.exp (ε * s) *
    (ε * V s + 2 * dotProduct (x₁ s - x₂ s)
      (P *ᵥ (A *ᵥ (x₁ s - x₂ s) +
        (h (dotProduct C (x₁ s)) - h (dotProduct C (x₂ s))) • B)))
  have hg_cont : ContinuousOn g (Icc t₀ t) := by
    have hsub : ContinuousOn (fun s ↦ x₁ s - x₂ s) (Icc t₀ t) :=
      (hx₁_cont.mono (Icc_subset_Icc_right ht.2)).sub
        (hx₂_cont.mono (Icc_subset_Icc_right ht.2))
    have hV : ContinuousOn V (Icc t₀ t) :=
      (contDiff_quadraticStorage P 0).continuous.comp_continuousOn hsub
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hV
  have hg_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt g (g' s) s := by
    intro s hs
    have hs' : s ∈ Ioo t₀ t₁ := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hV' := hasDerivAt_diff_quadraticStorage hP (hx₁ s hs') (hx₂ s hs')
    have hv_eq : lureField A B C h d s (x₁ s) - lureField A B C h d s (x₂ s) =
        A *ᵥ (x₁ s - x₂ s) + (h (dotProduct C (x₁ s)) - h (dotProduct C (x₂ s))) • B := by
      rw [lureField_sub_eq, sub_self, add_zero]
    rw [hv_eq] at hV'
    have hexp : HasDerivAt (fun r ↦ Real.exp (ε * r)) (Real.exp (ε * s) * ε) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul ε).exp
    exact (hexp.mul hV').congr_deriv (by dsimp only [V, g']; ring)
  have hle_mvt : g t ≤ g t₀ := le_of_deriv_nonpos_on_Icc ht.1 hg_cont hg_deriv fun s hs ↦ by
    have hs' : s ∈ Ioo t₀ t₁ := ⟨hs.1, hs.2.trans_le ht.2⟩
    obtain ⟨V', hV', hV'_le⟩ :=
      lure_quadratic_lyapunov_decay_deriv hP hkyp hk hh (hx₁ s hs') (hx₂ s hs')
    have hV'_eq : 2 * dotProduct (x₁ s - x₂ s) (P *ᵥ (A *ᵥ (x₁ s - x₂ s) +
        (h (dotProduct C (x₁ s)) - h (dotProduct C (x₂ s))) • B)) = V' := by
      exact (hasDerivAt_diff_quadraticStorage hP (hx₁ s hs') (hx₂ s hs')).congr_deriv
        (by rw [lureField_sub_eq, sub_self, add_zero]) |>.unique hV'
    dsimp only [g']
    rw [hV'_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hexp_neg : 0 < Real.exp (-(ε * t)) := Real.exp_pos _
  calc V t
      = Real.exp (-(ε * t)) * g t := by
        dsimp only [g]
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(ε * t)) * g t₀ := mul_le_mul_of_nonneg_left hle_mvt hexp_neg.le
    _ = Real.exp (-ε * (t - t₀)) * V t₀ := by
        dsimp only [g]
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf

private lemma sqrt_add_le_sqrt_add_sqrt (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [Real.mul_self_sqrt hu, Real.mul_self_sqrt hv,
      Real.sqrt_nonneg u, Real.sqrt_nonneg v]⟩

private lemma perturbed_quadratic_iss {A P : Matrix n n ℝ} {B C : n → ℝ} {k ε : ℝ}
    (hP_symm : P.IsSymm) (hP_pos : P.PosDef)
    (hkyp : (-(kypMatrix (A + (ε / 2) • (1 : Matrix n n ℝ)) B C 0 P
      (2 * k⁻¹) (-1) 0)).PosDef)
    (hk : 0 < k) (hε : 0 < ε) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (h : ℝ → ℝ) (d₁ d₂ : ℝ → (n → ℝ)) (x₁ x₂ : ℝ → (n → ℝ)) (t₀ t₁ M : ℝ),
        SlopeRestricted k h → 0 ≤ M → t₀ ≤ t₁ →
        ContinuousOn x₁ (Icc t₀ t₁) → ContinuousOn x₂ (Icc t₀ t₁) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₁ (lureField A B C h d₁ t (x₁ t)) t) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₂ (lureField A B C h d₂ t (x₂ t)) t) →
        (∀ t ∈ Ioo t₀ t₁, ‖d₁ t - d₂ t‖ ≤ M) →
        ∀ t ∈ Icc t₀ t₁,
          ‖x₁ t - x₂ t‖ ≤ C₁ * Real.exp (-(ε / 4) * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖ + C₂ * M := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hquad⟩ := quadratic_bounds_pi hP_pos
  set M_P : ℝ := (Fintype.card n : ℝ) * ∑ i : n, ∑ j : n, |P i j|
  set η : ℝ := (ε * c₁) / 2
  have hη_pos : 0 < η := by positivity
  set K_P : ℝ := M_P ^ 2 / η
  have hKP_nn : 0 ≤ K_P := by positivity
  set C₁ : ℝ := Real.sqrt (c₂ / c₁)
  set C₂ : ℝ := Real.sqrt (2 * K_P / (ε * c₁)) + 1
  refine ⟨C₁, C₂, Real.sqrt_pos.mpr (div_pos hc₂ hc₁), by positivity, ?_⟩
  intro h d₁ d₂ x₁ x₂ t₀ t₁ M hh hM _ hx₁_cont hx₂_cont hx₁ hx₂ hd t ht
  set V : ℝ → ℝ := fun s ↦ quadraticStorage P 0 (x₁ s - x₂ s)
  set V' : ℝ → ℝ := fun s ↦ 2 * dotProduct (x₁ s - x₂ s)
    (P *ᵥ (A *ᵥ (x₁ s - x₂ s) +
      (h (dotProduct C (x₁ s)) - h (dotProduct C (x₂ s))) • B + (d₁ s - d₂ s)))
  set K_M : ℝ := 2 * K_P * M ^ 2 / ε
  have hKM_nn : 0 ≤ K_M := by positivity
  set G : ℝ → ℝ := fun s ↦ Real.exp ((ε / 2) * s) * V s - K_M * Real.exp ((ε / 2) * s)
  have hV_step : ∀ s ∈ Ioo t₀ t₁,
      HasDerivAt V (V' s) s ∧ V' s ≤ -(ε / 2) * V s + K_P * M ^ 2 := by
    intro s hs
    set z : n → ℝ := x₁ s - x₂ s
    set Δh : ℝ := h (dotProduct C (x₁ s)) - h (dotProduct C (x₂ s))
    have hderiv := hasDerivAt_diff_quadraticStorage hP_symm (hx₁ s hs) (hx₂ s hs)
    have hv_eq : lureField A B C h d₁ s (x₁ s) - lureField A B C h d₂ s (x₂ s) =
        A *ᵥ z + Δh • B + (d₁ s - d₂ s) := lureField_sub_eq A B C h d₁ d₂ s (x₁ s) (x₂ s)
    rw [hv_eq] at hderiv
    refine ⟨hderiv, ?_⟩
    have hsplit : V' s =
        2 * dotProduct z (P *ᵥ (A *ᵥ z + Δh • B)) + 2 * dotProduct z (P *ᵥ (d₁ s - d₂ s)) := by
      dsimp only [V', z, Δh]
      simp only [Matrix.mulVec_add, dotProduct_add]
      ring
    have hkyp_ineq := Matrix.dotProduct_kyp_le_neg_mul hP_symm hkyp z Δh
    have hsec : 0 ≤ Δh * (dotProduct C z - k⁻¹ * Δh) := by
      simpa only [z, Δh, dotProduct_sub] using
        hh.sub_mul_nonneg hk (dotProduct C (x₁ s)) (dotProduct C (x₂ s))
    have hlin_le : 2 * dotProduct z (P *ᵥ (A *ᵥ z + Δh • B)) ≤ -ε * V s := by
      dsimp only [V, z]
      rw [quadraticStorage_apply, sub_zero]
      nlinarith
    have hdist_le : |dotProduct z (P *ᵥ (d₁ s - d₂ s))| ≤ M_P * ‖z‖ * M := by
      calc |dotProduct z (P *ᵥ (d₁ s - d₂ s))|
          ≤ ∑ i : n, |z i * (P *ᵥ (d₁ s - d₂ s)) i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : n, ‖z‖ * ‖P *ᵥ (d₁ s - d₂ s)‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (norm_le_pi_norm z i) (norm_le_pi_norm (P *ᵥ (d₁ s - d₂ s)) i)
              (abs_nonneg _) (norm_nonneg z)
        _ = (Fintype.card n : ℝ) * ‖z‖ * ‖P *ᵥ (d₁ s - d₂ s)‖ := by simp; ring
        _ ≤ (Fintype.card n : ℝ) * ‖z‖ * ((∑ i : n, ∑ j : n, |P i j|) * ‖d₁ s - d₂ s‖) :=
            mul_le_mul_of_nonneg_left (norm_mulVec_le_sum_abs P (d₁ s - d₂ s)) (by positivity)
        _ = M_P * ‖z‖ * ‖d₁ s - d₂ s‖ := by dsimp only [M_P]; ring
        _ ≤ M_P * ‖z‖ * M := mul_le_mul_of_nonneg_left (hd s hs) (by positivity)
    have hyoung : 2 * M_P * ‖z‖ * M ≤ η * ‖z‖ ^ 2 + K_P * M ^ 2 := by
      have hsq : 0 ≤ (η * ‖z‖ - M_P * M) ^ 2 / η := div_nonneg (sq_nonneg _) hη_pos.le
      have heq : η * ‖z‖ ^ 2 + K_P * M ^ 2 - 2 * M_P * ‖z‖ * M =
          (η * ‖z‖ - M_P * M) ^ 2 / η := by
        dsimp only [K_P]
        field_simp [hη_pos.ne']
        ring
      linarith
    have hquad_z : η * ‖z‖ ^ 2 ≤ (ε / 2) * V s := by
      dsimp only [V]
      rw [quadraticStorage_apply, sub_zero]
      calc η * ‖z‖ ^ 2
          = (ε / 2) * (c₁ * ‖z‖ ^ 2) := by dsimp only [η]; ring
        _ ≤ (ε / 2) * dotProduct z (P *ᵥ z) :=
            mul_le_mul_of_nonneg_left (hquad z).1 (by positivity)
    have hdist_abs := (abs_le.mp hdist_le).2
    linarith
  have hg_cont : ContinuousOn G (Icc t₀ t) := by
    have hsub : ContinuousOn (fun s ↦ x₁ s - x₂ s) (Icc t₀ t) :=
      (hx₁_cont.mono (Icc_subset_Icc_right ht.2)).sub
        (hx₂_cont.mono (Icc_subset_Icc_right ht.2))
    have hV : ContinuousOn V (Icc t₀ t) :=
      (contDiff_quadraticStorage P 0).continuous.comp_continuousOn hsub
    have hexp : ContinuousOn (fun s ↦ Real.exp ((ε / 2) * s)) (Icc t₀ t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact (hexp.mul hV).sub (continuousOn_const.mul hexp)
  have hle_mvt : G t ≤ G t₀ := by
    set G' : ℝ → ℝ := fun s ↦ Real.exp ((ε / 2) * s) * ((ε / 2) * V s + V' s - K_P * M ^ 2)
    refine le_of_deriv_nonpos_on_Icc (g' := G') ht.1 hg_cont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hexp : HasDerivAt (fun r ↦ Real.exp ((ε / 2) * r))
          (Real.exp ((ε / 2) * s) * (ε / 2)) s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (ε / 2)).exp
      have hV' := (hV_step s ⟨hs.1, hs.2.trans_le ht.2⟩).1
      refine ((hexp.mul hV').sub (hexp.const_mul K_M)).congr_deriv ?_
      dsimp only [G', V, K_M]
      field_simp [hε.ne']
    · have hle' := (hV_step s ⟨hs.1, hs.2.trans_le ht.2⟩).2
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hV_bound : V t ≤ Real.exp (-(ε / 2) * (t - t₀)) * V t₀ + K_M := by
    have hexp_neg : 0 < Real.exp (-((ε / 2) * t)) := Real.exp_pos _
    have h1 := mul_le_mul_of_nonneg_left hle_mvt hexp_neg.le
    have hL : Real.exp (-((ε / 2) * t)) * G t = V t - K_M := by
      dsimp only [G]
      have hid : Real.exp (-((ε / 2) * t)) * Real.exp ((ε / 2) * t) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linear_combination V t * hid - K_M * hid
    have hR : Real.exp (-((ε / 2) * t)) * G t₀ =
        Real.exp (-(ε / 2) * (t - t₀)) * V t₀ - K_M * Real.exp (-(ε / 2) * (t - t₀)) := by
      dsimp only [G]
      have hid : Real.exp (-((ε / 2) * t)) * Real.exp ((ε / 2) * t₀) =
          Real.exp (-(ε / 2) * (t - t₀)) := by
        rw [← Real.exp_add]
        ring_nf
      linear_combination V t₀ * hid - K_M * hid
    rw [hL, hR] at h1
    have hnn_exp : 0 ≤ K_M * Real.exp (-(ε / 2) * (t - t₀)) := by positivity
    linarith
  have hnorm_sq : ‖x₁ t - x₂ t‖ ^ 2 ≤
      (c₂ / c₁) * Real.exp (-(ε / 2) * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖ ^ 2 +
        (2 * K_P / (ε * c₁)) * M ^ 2 := by
    have hV_eq : ∀ s, V s = dotProduct (x₁ s - x₂ s) (P *ᵥ (x₁ s - x₂ s)) :=
      fun s ↦ by simp [V, quadraticStorage_apply]
    have hVt₀ : Real.exp (-(ε / 2) * (t - t₀)) * V t₀ ≤
        Real.exp (-(ε / 2) * (t - t₀)) * (c₂ * ‖x₁ t₀ - x₂ t₀‖ ^ 2) := by
      rw [hV_eq t₀]
      exact mul_le_mul_of_nonneg_left (hquad (x₁ t₀ - x₂ t₀)).2 (Real.exp_pos _).le
    have hc₁_le : c₁ * ‖x₁ t - x₂ t‖ ^ 2 ≤
        Real.exp (-(ε / 2) * (t - t₀)) * (c₂ * ‖x₁ t₀ - x₂ t₀‖ ^ 2) + K_M := by
      have hqt := (hquad (x₁ t - x₂ t)).1
      rw [← hV_eq t] at hqt
      linarith
    have h1 : ‖x₁ t - x₂ t‖ ^ 2 ≤
        (Real.exp (-(ε / 2) * (t - t₀)) * (c₂ * ‖x₁ t₀ - x₂ t₀‖ ^ 2) + K_M) / c₁ :=
      (le_div_iff₀' hc₁).mpr hc₁_le
    refine h1.trans_eq ?_
    dsimp only [K_M]
    field_simp [hc₁.ne']
  have hterm1_nn : 0 ≤ (c₂ / c₁) * Real.exp (-(ε / 2) * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖ ^ 2 := by
    positivity
  have hterm2_nn : 0 ≤ (2 * K_P / (ε * c₁)) * M ^ 2 := by positivity
  have hsqrt1 : Real.sqrt ((c₂ / c₁) * Real.exp (-(ε / 2) * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖ ^ 2) =
      C₁ * Real.exp (-(ε / 4) * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖ := by
    have heq : (c₂ / c₁) * Real.exp (-(ε / 2) * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖ ^ 2 =
        (C₁ * Real.exp (-(ε / 4) * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖) ^ 2 := by
      dsimp only [C₁]
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hc₂.le hc₁.le), ← Real.exp_natCast_mul]
      ring_nf
    rw [heq, Real.sqrt_sq (by positivity)]
  have hsqrt2 : Real.sqrt ((2 * K_P / (ε * c₁)) * M ^ 2) ≤ C₂ * M := by
    have heq : (2 * K_P / (ε * c₁)) * M ^ 2 = (Real.sqrt (2 * K_P / (ε * c₁)) * M) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [heq, Real.sqrt_sq (by positivity)]
    dsimp only [C₂]
    nlinarith
  have hstep1 : ‖x₁ t - x₂ t‖ ≤
      Real.sqrt ((c₂ / c₁) * Real.exp (-(ε / 2) * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖ ^ 2 +
        (2 * K_P / (ε * c₁)) * M ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (x₁ t - x₂ t))]
    exact Real.sqrt_le_sqrt hnorm_sq
  have hstep2 := sqrt_add_le_sqrt_add_sqrt _ _ hterm1_nn hterm2_nn
  exact hstep1.trans (hstep2.trans (add_le_add hsqrt1.le hsqrt2))

/-- **Incremental input-to-state stability (ISS) of Lur'e systems**: when `A` is Hurwitz-stable,
`0 < k`, and `Re W(jω) < k⁻¹` for all `ω : ℝ`, there exist constants `C₁, C₂, ε > 0` depending only
on `(A, B, C, k)` such that for every `[0, k]`-slope-restricted nonlinearity `h` and any two
solutions `x₁, x₂` driven by disturbances `d₁, d₂` with `‖d₁ t - d₂ t‖ ≤ M`,
`‖x₁ t - x₂ t‖ ≤ C₁ * exp (-ε * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖ + C₂ * M`. -/
theorem lure_perturbed_iss {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B C : n → ℝ)
    {k : ℝ} (hk : 0 < k) (hfreq : ∀ ω : ℝ, (Matrix.sisoFreqResp A B C ω).re < k⁻¹) :
    ∃ C₁ C₂ ε : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < ε ∧
      ∀ (h : ℝ → ℝ) (d₁ d₂ : ℝ → (n → ℝ)) (x₁ x₂ : ℝ → (n → ℝ)) (t₀ t₁ M : ℝ),
        SlopeRestricted k h → 0 ≤ M → t₀ ≤ t₁ →
        ContinuousOn x₁ (Icc t₀ t₁) → ContinuousOn x₂ (Icc t₀ t₁) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₁ (lureField A B C h d₁ t (x₁ t)) t) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₂ (lureField A B C h d₂ t (x₂ t)) t) →
        (∀ t ∈ Ioo t₀ t₁, ‖d₁ t - d₂ t‖ ≤ M) →
        ∀ t ∈ Icc t₀ t₁,
          ‖x₁ t - x₂ t‖ ≤ C₁ * Real.exp (-ε * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖ + C₂ * M := by
  obtain ⟨P, ε₀, hP_symm, hP_pos, hε₀, hkyp⟩ :=
    Matrix.exists_posDef_kyp_of_hurwitz_freq_lt A hA B C hk hfreq
  obtain ⟨C₁, C₂, hC₁, hC₂, hiss⟩ :=
    perturbed_quadratic_iss hP_symm hP_pos hkyp hk hε₀
  exact ⟨C₁, C₂, ε₀ / 4, hC₁, hC₂, by positivity, hiss⟩

/-- **Same-input exponential contraction**: under the circle criterion, any two trajectories
`x₁, x₂` driven by the same disturbance `d` satisfy
`‖x₁ t - x₂ t‖ ≤ C₁ * exp (-ε * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖`. -/
theorem lure_same_input_contraction {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B C : n → ℝ)
    {k : ℝ} (hk : 0 < k) (hfreq : ∀ ω : ℝ, (Matrix.sisoFreqResp A B C ω).re < k⁻¹) :
    ∃ C₁ ε : ℝ, 0 < C₁ ∧ 0 < ε ∧
      ∀ (h : ℝ → ℝ) (d : ℝ → (n → ℝ)) (x₁ x₂ : ℝ → (n → ℝ)) (t₀ t₁ : ℝ),
        SlopeRestricted k h → t₀ ≤ t₁ →
        ContinuousOn x₁ (Icc t₀ t₁) → ContinuousOn x₂ (Icc t₀ t₁) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₁ (lureField A B C h d t (x₁ t)) t) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₂ (lureField A B C h d t (x₂ t)) t) →
        ∀ t ∈ Icc t₀ t₁,
          ‖x₁ t - x₂ t‖ ≤ C₁ * Real.exp (-ε * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖ := by
  obtain ⟨C₁, _, ε, hC₁, _, hε, hiss⟩ := lure_perturbed_iss hA B C hk hfreq
  refine ⟨C₁, ε, hC₁, hε, fun h d x₁ x₂ t₀ t₁ hh ht₀₁ hx₁c hx₂c hx₁ hx₂ t ht ↦ ?_⟩
  have hbound := hiss h d d x₁ x₂ t₀ t₁ 0 hh le_rfl ht₀₁ hx₁c hx₂c hx₁ hx₂
    (fun s _ ↦ by simp) t ht
  simpa only [mul_zero, add_zero] using hbound

/-- **Origin ISS for zero-preserving nonlinearities**: when `h 0 = 0`, any trajectory `x` driven
by a disturbance `d` with `‖d t‖ ≤ M` satisfies
`‖x t‖ ≤ C₁ * exp (-ε * (t - t₀)) * ‖x t₀‖ + C₂ * M`. -/
theorem lure_origin_iss {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B C : n → ℝ)
    {k : ℝ} (hk : 0 < k) (hfreq : ∀ ω : ℝ, (Matrix.sisoFreqResp A B C ω).re < k⁻¹) :
    ∃ C₁ C₂ ε : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < ε ∧
      ∀ (h : ℝ → ℝ) (d : ℝ → (n → ℝ)) (x : ℝ → (n → ℝ)) (t₀ t₁ M : ℝ),
        SlopeRestricted k h → h 0 = 0 → 0 ≤ M → t₀ ≤ t₁ →
        ContinuousOn x (Icc t₀ t₁) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x (lureField A B C h d t (x t)) t) →
        (∀ t ∈ Ioo t₀ t₁, ‖d t‖ ≤ M) →
        ∀ t ∈ Icc t₀ t₁,
          ‖x t‖ ≤ C₁ * Real.exp (-ε * (t - t₀)) * ‖x t₀‖ + C₂ * M := by
  obtain ⟨C₁, C₂, ε, hC₁, hC₂, hε, hiss⟩ := lure_perturbed_iss hA B C hk hfreq
  refine ⟨C₁, C₂, ε, hC₁, hC₂, hε, fun h d x t₀ t₁ M hh hh0 hM ht₀₁ hxc hx hd t ht ↦ ?_⟩
  have hzero_field : ∀ s : ℝ, lureField A B C h 0 s (0 : n → ℝ) = 0 := fun s ↦ by
    simp [lureField_apply, hh0]
  have hbound := hiss h d 0 x (fun _ ↦ 0) t₀ t₁ M hh hM ht₀₁ hxc continuousOn_const hx
    (fun s _ ↦ (hasDerivAt_const s (0 : n → ℝ)).congr_deriv (hzero_field s).symm)
    (fun s hs ↦ by simpa using hd s hs) t ht
  simpa using hbound

end IncrementalDecayAndISS

/-! ### 4. Equilibrium Convergence, Periodic Entrainment, Unified Circle Criterion, and Witnesses -/

section EquilibriumAndEntrainment

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exists_nat_mul_exp_le_half {C₁ ε T : ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε) (hT : 0 < T) :
    ∃ m : ℕ, 0 < m ∧ C₁ * Real.exp (-ε * ((m : ℝ) * T)) ≤ (1 / 2 : ℝ) := by
  have hεT : 0 < ε * T := mul_pos hε hT
  obtain ⟨m, hm⟩ := exists_nat_gt ((max (Real.log (2 * C₁ + 1)) 0 + 1) / (ε * T))
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : (m : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos hm0
    rw [hm_zero] at hm
    have hnonneg : 0 ≤ (max (Real.log (2 * C₁ + 1)) 0 + 1) / (ε * T) := by positivity
    linarith
  refine ⟨m, hm_pos, ?_⟩
  have hlog_lt : Real.log (2 * C₁ + 1) < ε * ((m : ℝ) * T) := by
    have h1 : max (Real.log (2 * C₁ + 1)) 0 + 1 < (m : ℝ) * (ε * T) :=
      (div_lt_iff₀ hεT).mp hm
    have h2 : Real.log (2 * C₁ + 1) ≤ max (Real.log (2 * C₁ + 1)) 0 := le_max_left _ _
    linarith
  have hexp_ge : 2 * C₁ ≤ Real.exp (ε * ((m : ℝ) * T)) := by
    have h2c : (0 : ℝ) < 2 * C₁ + 1 := by linarith
    have hexp_lt : 2 * C₁ + 1 < Real.exp (ε * ((m : ℝ) * T)) := by
      calc 2 * C₁ + 1
          = Real.exp (Real.log (2 * C₁ + 1)) := (Real.exp_log h2c).symm
        _ < Real.exp (ε * ((m : ℝ) * T)) := Real.exp_lt_exp.mpr hlog_lt
    linarith
  have hexp_pos : 0 < Real.exp (-ε * ((m : ℝ) * T)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hexp_ge hexp_pos.le
  have hid : Real.exp (ε * ((m : ℝ) * T)) * Real.exp (-ε * ((m : ℝ) * T)) = 1 := by
    rw [← Real.exp_add]
    simp
  linarith

/-- **Unique equilibrium and global exponential convergence for unforced Lur'e systems**:
under the circle criterion (`A` Hurwitz, `0 < k`, `Re W(jω) < k⁻¹`) and `SlopeRestricted k h`,
the unforced system `x' = A *ᵥ x + h (C ⬝ᵥ x) • B` admits a unique equilibrium `xStar`, every
global solution converges exponentially to `xStar` (with uniform rate independent of `h`), and
`xStar = 0` whenever `h 0 = 0`. -/
theorem lure_unforced_equilibrium {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B C : n → ℝ) {k : ℝ} (hk : 0 < k)
    (hfreq : ∀ ω : ℝ, (Matrix.sisoFreqResp A B C ω).re < k⁻¹)
    {h : ℝ → ℝ} (hh : SlopeRestricted k h) :
    ∃! xStar : n → ℝ, lureField A B C h 0 0 xStar = 0 ∧
      (∃ C₁ ε : ℝ, 0 < C₁ ∧ 0 < ε ∧
        ∀ (x : ℝ → (n → ℝ)),
          (∀ t, HasDerivAt x (lureField A B C h 0 t (x t)) t) →
          ∀ t : ℝ, 0 ≤ t → ‖x t - xStar‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0 - xStar‖) ∧
      (h 0 = 0 → xStar = 0) := by
  obtain ⟨C₁, ε, hC₁, hε, hcon⟩ := lure_same_input_contraction hA B C hk hfreq
  obtain ⟨m, hm_pos, hm_half⟩ := exists_nat_mul_exp_le_half hC₁ hε zero_lt_one
  set T : ℝ := (m : ℝ) * 1
  have hT_pos : 0 < T := by positivity
  obtain ⟨Φ, hΦ0, hΦd, hΦadd, -⟩ := existsUnique_globalSolution_lure A B C hk.le hh 0
  have hΦ_con : ∀ x₀ y₀ : n → ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖Φ t x₀ - Φ t y₀‖ ≤ C₁ * Real.exp (-ε * t) * ‖x₀ - y₀‖ := by
    intro x₀ y₀ t ht
    have hbound := hcon h 0 (fun s ↦ Φ s x₀) (fun s ↦ Φ s y₀) 0 t hh ht
      (fun s _ ↦ (hΦd x₀ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hΦd y₀ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hΦd x₀ s) (fun s _ ↦ hΦd y₀ s) t ⟨ht, le_rfl⟩
    simpa only [sub_zero, hΦ0] using hbound
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) (Φ T) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x₀ y₀ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact (hΦ_con x₀ y₀ T hT_pos.le).trans
      (mul_le_mul_of_nonneg_right hm_half (norm_nonneg _))
  obtain ⟨xStar, hxStar_fix, -, -⟩ := hcontract.exists_fixedPoint 0 (edist_ne_top _ _)
  have hxStar_uniq : ∀ y : n → ℝ, Φ T y = y → y = xStar := by
    intro y hy
    have h1 := (hΦ_con y xStar T hT_pos.le).trans
      (mul_le_mul_of_nonneg_right hm_half (norm_nonneg _))
    rw [hy, hxStar_fix] at h1
    have hnorm0 : ‖y - xStar‖ = 0 := by linarith [norm_nonneg (y - xStar)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hxStar_inv : ∀ t : ℝ, 0 ≤ t → Φ t xStar = xStar := by
    intro t ht
    apply hxStar_uniq (Φ t xStar)
    calc Φ T (Φ t xStar)
        = Φ (t + T) xStar := (hΦadd xStar t T).symm
      _ = Φ (T + t) xStar := by rw [add_comm]
      _ = Φ t (Φ T xStar) := hΦadd xStar T t
      _ = Φ t xStar := by rw [hxStar_fix]
  have hxStar_eq : lureField A B C h 0 0 xStar = 0 := by
    have heqOn : Set.EqOn (fun s ↦ Φ s xStar) (fun _ ↦ xStar) (Ioo 0 2) :=
      fun s hs ↦ hxStar_inv s hs.1.le
    have h1_mem : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨zero_lt_one, one_lt_two⟩
    have hd_const : HasDerivAt (fun _ : ℝ ↦ xStar) (lureField A B C h 0 1 (Φ 1 xStar)) 1 :=
      (hΦd xStar 1).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds h1_mem.1 h1_mem.2)
          fun s hs ↦ (heqOn hs).symm)
    have hzero := hd_const.unique (hasDerivAt_const (1 : ℝ) xStar)
    have hΦ1 : Φ 1 xStar = xStar := hxStar_inv 1 zero_le_one
    simpa [hΦ1, lureField_apply] using hzero
  refine ⟨xStar, ⟨hxStar_eq, ⟨C₁, ε, hC₁, hε, fun x hx t ht ↦ ?_⟩, fun hh0 ↦ ?_⟩, ?_⟩
  · have hconst : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ xStar)
        (lureField A B C h 0 s xStar) s := fun s ↦ by
      have hs : lureField A B C h 0 s xStar = 0 := by
        simpa [lureField_apply] using hxStar_eq
      rw [hs]
      exact hasDerivAt_const s xStar
    have hbound := hcon h 0 x (fun _ ↦ xStar) 0 t hh ht
      (fun s _ ↦ (hx s).continuousAt.continuousWithinAt) continuousOn_const
      (fun s _ ↦ hx s) (fun s _ ↦ hconst s) t ⟨ht, le_rfl⟩
    simpa only [sub_zero] using hbound
  · have h0_eq : lureField A B C h 0 0 (0 : n → ℝ) = 0 := by
      simp [lureField_apply, hh0]
    have h0_const : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : n → ℝ))
        (lureField A B C h 0 s 0) s := fun s ↦ by
      have hs : lureField A B C h 0 s (0 : n → ℝ) = 0 := by
        simpa [lureField_apply] using h0_eq
      rw [hs]
      exact hasDerivAt_const s 0
    have hx_const : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ xStar)
        (lureField A B C h 0 s xStar) s := fun s ↦ by
      have hs : lureField A B C h 0 s xStar = 0 := by
        simpa [lureField_apply] using hxStar_eq
      rw [hs]
      exact hasDerivAt_const s xStar
    have hle := hcon h 0 (fun _ ↦ xStar) (fun _ ↦ 0) 0 T hh hT_pos.le
      continuousOn_const continuousOn_const (fun s _ ↦ hx_const s) (fun s _ ↦ h0_const s)
      T ⟨hT_pos.le, le_rfl⟩
    simp only [sub_zero] at hle
    have hle_half : ‖xStar‖ ≤ (1 / 2 : ℝ) * ‖xStar‖ :=
      hle.trans (mul_le_mul_of_nonneg_right hm_half (norm_nonneg _))
    have hnorm0 : ‖xStar‖ = 0 := by linarith [norm_nonneg xStar]
    exact norm_eq_zero.mp hnorm0
  · rintro y ⟨hy_eq, -, -⟩
    have hy_const : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ y)
        (lureField A B C h 0 s y) s := fun s ↦ by
      have hs : lureField A B C h 0 s y = 0 := by
        simpa [lureField_apply] using hy_eq
      rw [hs]
      exact hasDerivAt_const s y
    have hx_const : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ xStar)
        (lureField A B C h 0 s xStar) s := fun s ↦ by
      have hs : lureField A B C h 0 s xStar = 0 := by
        simpa [lureField_apply] using hxStar_eq
      rw [hs]
      exact hasDerivAt_const s xStar
    have hle := hcon h 0 (fun _ ↦ y) (fun _ ↦ xStar) 0 T hh hT_pos.le
      continuousOn_const continuousOn_const (fun s _ ↦ hy_const s) (fun s _ ↦ hx_const s)
      T ⟨hT_pos.le, le_rfl⟩
    simp only [sub_zero] at hle
    have hle_half : ‖y - xStar‖ ≤ (1 / 2 : ℝ) * ‖y - xStar‖ :=
      hle.trans (mul_le_mul_of_nonneg_right hm_half (norm_nonneg _))
    have hnorm0 : ‖y - xStar‖ = 0 := by linarith [norm_nonneg (y - xStar)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Periodic entrainment (Yakubovich's theorem) for periodically forced Lur'e systems**:
under the circle criterion (`A` Hurwitz, `0 < k`, `Re W(jω) < k⁻¹`), if `SlopeRestricted k h` and
`d : ℝ → (n → ℝ)` is continuous and `T`-periodic (`0 < T`), then the disturbed Lur'e system admits a
unique global `T`-periodic solution `xPer`, and every global solution converges exponentially to
`xPer`. -/
theorem lure_periodic_entrainment {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B C : n → ℝ) {k : ℝ} (hk : 0 < k)
    (hfreq : ∀ ω : ℝ, (Matrix.sisoFreqResp A B C ω).re < k⁻¹)
    {h : ℝ → ℝ} (hh : SlopeRestricted k h) {d : ℝ → (n → ℝ)} {T : ℝ} (hT : 0 < T)
    (hd_cont : Continuous d) (hd_per : Function.Periodic d T) :
    ∃! xPer : ℝ → (n → ℝ),
      ODE.IsNonautPeriodicODESol T (lureField A B C h d) xPer ∧
      (∃ C₁ ε : ℝ, 0 < C₁ ∧ 0 < ε ∧
        ∀ (x : ℝ → (n → ℝ)),
          (∀ t, HasDerivAt x (lureField A B C h d t (x t)) t) →
          ∀ t : ℝ, 0 ≤ t → ‖x t - xPer t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0 - xPer 0‖) := by
  obtain ⟨C₁, ε, hC₁, hε, hcon⟩ := lure_same_input_contraction hA B C hk hfreq
  obtain ⟨m, hm_pos, hm_half⟩ := exists_nat_mul_exp_le_half hC₁ hε hT
  set f : ℝ → (n → ℝ) → (n → ℝ) := lureField A B C h d
  have hf_per : ∀ t y, f (t + T) y = f t y := fun t y ↦ by
    simp only [f, lureField_apply, hd_per t]
  have hf_per_nat : ∀ (j : ℕ) (t : ℝ) (y : n → ℝ), f (t + (j : ℝ) * T) y = f t y :=
    fun j t y ↦ by simp only [f, lureField_apply, hd_per.nat_mul j t]
  set Tm : ℝ := (m : ℝ) * T
  have hTm_pos : 0 < Tm := by positivity
  have hf_cont_all : ∀ a b : ℝ, ∀ z : n → ℝ, ContinuousOn (fun t ↦ f t z) (Icc a b) :=
    fun a b z ↦ (continuousOn_const.add hd_cont.continuousOn)
  have hf_lip_all : ∀ a b : ℝ, ∀ t ∈ Icc a b,
      LipschitzWith (lureLipschitzConst A B C k) (f t) :=
    fun a b t _ ↦ lipschitzWith_lureField A B C hk.le hh d t
  set Pm : (n → ℝ) → (n → ℝ) := ODE.poincareReturnMap f 0 Tm
  have hPm_con : ∀ x₀ y₀ : n → ℝ, ‖Pm x₀ - Pm y₀‖ ≤ (1 / 2 : ℝ) * ‖x₀ - y₀‖ := by
    intro x₀ y₀
    obtain ⟨x, hx_c, hx0, hx_sol, hx_end, -⟩ :=
      ODE.poincareReturnMap_spec hTm_pos.le (hf_cont_all 0 (0 + Tm)) (hf_lip_all 0 (0 + Tm)) x₀
    obtain ⟨y, hy_c, hy0, hy_sol, hy_end, -⟩ :=
      ODE.poincareReturnMap_spec hTm_pos.le (hf_cont_all 0 (0 + Tm)) (hf_lip_all 0 (0 + Tm)) y₀
    rw [zero_add] at hx_c hx_sol hx_end hy_c hy_sol hy_end
    have hbound := hcon h d x y 0 Tm hh hTm_pos.le hx_c hy_c
      (fun s hs ↦ hx_sol.hasDerivAt_of_mem_interior (by rwa [interior_Icc]))
      (fun s hs ↦ hy_sol.hasDerivAt_of_mem_interior (by rwa [interior_Icc]))
      Tm ⟨hTm_pos.le, le_rfl⟩
    rw [hx_end, hy_end, hx0, hy0, sub_zero] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right hm_half (norm_nonneg _))
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) Pm := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x₀ y₀ ↦ ?_⟩
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      hPm_con x₀ y₀
  obtain ⟨x₀, hx₀_fix, -, -⟩ := hcontract.exists_fixedPoint 0 (edist_ne_top _ _)
  have hx₀_uniq : ∀ y : n → ℝ, Pm y = y → y = x₀ := by
    intro y hy
    have h1 := hPm_con y x₀
    rw [hy, hx₀_fix] at h1
    have hnorm0 : ‖y - x₀‖ = 0 := by linarith [norm_nonneg (y - x₀)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  set Tm1 : ℝ := ((m + 1 : ℕ) : ℝ) * T
  have hTm1_eq : Tm1 = Tm + T := by dsimp only [Tm1, Tm]; push_cast; ring
  have hTm_le_Tm1 : Tm ≤ Tm1 := by linarith
  have hT_le_Tm1 : T ≤ Tm1 := by
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_pos
    nlinarith
  obtain ⟨x, hx_c, hx0, hx_sol_Icc, hx_deriv_Ioo, -⟩ :=
    existsUnique_sol_on_Icc_lure A B C hk.le hh (by positivity : (0 : ℝ) ≤ Tm1)
      hd_cont.continuousOn x₀
  have hx_Tm : x Tm = x₀ := by
    have hret := ODE.poincareReturnMap_eq_of_sol hTm_pos.le
      (hf_cont_all 0 (0 + Tm)) (hf_lip_all 0 (0 + Tm))
      (hx_c.mono (by rw [zero_add]; exact Icc_subset_Icc_right hTm_le_Tm1))
      (fun s hs ↦ hx_deriv_Ioo s ⟨hs.1, by rw [zero_add] at hs; exact hs.2.trans_le hTm_le_Tm1⟩)
    rw [zero_add, hx0] at hret
    exact hret.symm.trans hx₀_fix
  have hx_Tm1_eq_T : x Tm1 = x T := by
    set w : ℝ → (n → ℝ) := fun s ↦ x (s + Tm)
    have hw_c : ContinuousOn w (Icc 0 (0 + T)) :=
      hx_c.comp (continuous_id.add continuous_const).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1], by rw [zero_add] at hs; linarith [hs.2, hTm1_eq]⟩
    have hw0 : w 0 = x₀ := by simp [w, hx_Tm]
    have hw_deriv : ∀ s ∈ Ioo 0 (0 + T), HasDerivAt w (f s (w s)) s := by
      intro s hs
      rw [zero_add] at hs
      have hs' : s + Tm ∈ Ioo 0 Tm1 := ⟨by linarith [hs.1], by linarith [hs.2, hTm1_eq]⟩
      have hd_shift : HasDerivAt (fun r : ℝ ↦ r + Tm) 1 s := (hasDerivAt_id' s).add_const Tm
      have hcomp : HasDerivAt w ((1 : ℝ) • f (s + Tm) (w s)) s :=
        (hx_deriv_Ioo (s + Tm) hs').scomp s hd_shift
      rwa [one_smul, hf_per_nat m s (w s)] at hcomp
    have hx_c0T : ContinuousOn x (Icc 0 (0 + T)) :=
      hx_c.mono (by rw [zero_add]; exact Icc_subset_Icc_right hT_le_Tm1)
    have hx_deriv0T : ∀ s ∈ Ioo 0 (0 + T), HasDerivAt x (f s (x s)) s :=
      fun s hs ↦ hx_deriv_Ioo s ⟨hs.1, by rw [zero_add] at hs; exact hs.2.trans_le hT_le_Tm1⟩
    have hret_w := ODE.poincareReturnMap_eq_of_sol hT.le
      (hf_cont_all 0 (0 + T)) (hf_lip_all 0 (0 + T)) hw_c hw_deriv
    have hret_x := ODE.poincareReturnMap_eq_of_sol hT.le
      (hf_cont_all 0 (0 + T)) (hf_lip_all 0 (0 + T)) hx_c0T hx_deriv0T
    rw [hw0] at hret_w
    rw [hx0] at hret_x
    have heqT : w (0 + T) = x (0 + T) := hret_w.symm.trans hret_x
    simpa [w, add_comm T Tm, ← hTm1_eq] using heqT
  have hx_T_eq_x0 : x T = x₀ := by
    apply hx₀_uniq (x T)
    set z : ℝ → (n → ℝ) := fun s ↦ x (s + T)
    have hz_c : ContinuousOn z (Icc 0 (0 + Tm)) :=
      hx_c.comp (continuous_id.add continuous_const).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1], by rw [zero_add] at hs; linarith [hs.2, hTm1_eq]⟩
    have hz_deriv : ∀ s ∈ Ioo 0 (0 + Tm), HasDerivAt z (f s (z s)) s := by
      intro s hs
      rw [zero_add] at hs
      have hs' : s + T ∈ Ioo 0 Tm1 := ⟨by linarith [hs.1], by linarith [hs.2, hTm1_eq]⟩
      have hd_shift : HasDerivAt (fun r : ℝ ↦ r + T) 1 s := (hasDerivAt_id' s).add_const T
      have hcomp : HasDerivAt z ((1 : ℝ) • f (s + T) (z s)) s :=
        (hx_deriv_Ioo (s + T) hs').scomp s hd_shift
      rwa [one_smul, hf_per s (z s)] at hcomp
    have hret := ODE.poincareReturnMap_eq_of_sol hTm_pos.le
      (hf_cont_all 0 (0 + Tm)) (hf_lip_all 0 (0 + Tm)) hz_c hz_deriv
    have hz0 : z 0 = x T := by simp [z]
    have hzTm : z (0 + Tm) = x Tm1 := by simp [z, hTm1_eq]
    rw [hz0, hzTm, hx_Tm1_eq_T] at hret
    exact hret
  have hx_sol_0T : ODE.IsNonautODESolOn f x (Icc 0 (0 + T)) := by
    rw [zero_add]
    exact fun s hs ↦ (hx_sol_Icc s (Icc_subset_Icc_right hT_le_Tm1 hs)).mono
      (Icc_subset_Icc_right hT_le_Tm1)
  have hx_end_0T : x (0 + T) = x 0 := by rw [zero_add, hx_T_eq_x0, hx0]
  obtain ⟨xPer, hxPer_sol, -⟩ := ODE.exists_isNonautPeriodicODESol_of_eq_endpoint hT hf_per
    (fun _ _ ↦ mem_univ _) hx_sol_0T hx_end_0T
  refine ⟨xPer, ⟨hxPer_sol, ⟨C₁, ε, hC₁, hε, fun y hy t ht ↦ ?_⟩⟩, ?_⟩
  · have hbound := hcon h d y xPer 0 t hh ht
      (fun s _ ↦ (hy s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hxPer_sol.2 s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hy s) (fun s _ ↦ hxPer_sol.2 s) t ⟨ht, le_rfl⟩
    simpa only [sub_zero] using hbound
  · rintro y ⟨hy_per, -⟩
    have hy0_eq : y 0 = xPer 0 := by
      have hy_per_m := hy_per.1.nat_mul m 0
      have hx_per_m := hxPer_sol.1.nat_mul m 0
      rw [zero_add] at hy_per_m hx_per_m
      have hbound := hcon h d y xPer 0 Tm hh hTm_pos.le
        (fun s _ ↦ (hy_per.2 s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hxPer_sol.2 s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hy_per.2 s) (fun s _ ↦ hxPer_sol.2 s) Tm ⟨hTm_pos.le, le_rfl⟩
      rw [sub_zero, hy_per_m, hx_per_m] at hbound
      have hle_half : ‖y 0 - xPer 0‖ ≤ (1 / 2 : ℝ) * ‖y 0 - xPer 0‖ :=
        hbound.trans (mul_le_mul_of_nonneg_right hm_half (norm_nonneg _))
      have hnorm0 : ‖y 0 - xPer 0‖ = 0 := by linarith [norm_nonneg (y 0 - xPer 0)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    apply funext
    intro t
    obtain ⟨k_shift, hk_shift⟩ := exists_nat_ge (-t / T)
    have hnonneg : 0 ≤ t + (k_shift : ℝ) * T := by
      have h1 : -t ≤ (k_shift : ℝ) * T := (div_le_iff₀ hT).mp hk_shift
      linarith
    have hbound := hcon h d y xPer 0 (t + (k_shift : ℝ) * T) hh hnonneg
      (fun s _ ↦ (hy_per.2 s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hxPer_sol.2 s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hy_per.2 s) (fun s _ ↦ hxPer_sol.2 s)
      (t + (k_shift : ℝ) * T) ⟨hnonneg, le_rfl⟩
    rw [hy0_eq, sub_self, norm_zero, mul_zero] at hbound
    have hnorm0 : ‖y (t + (k_shift : ℝ) * T) - xPer (t + (k_shift : ℝ) * T)‖ = 0 :=
      le_antisymm hbound (norm_nonneg _)
    have heq_shift : y (t + (k_shift : ℝ) * T) = xPer (t + (k_shift : ℝ) * T) :=
      sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    simpa only [hy_per.1.nat_mul k_shift t, hxPer_sol.1.nat_mul k_shift t] using heq_shift

/-- **Unified Circle Criterion for SISO Lur'e Feedback Systems**:
when `A : Matrix n n ℝ` is Hurwitz-stable, `0 < k`, and `Re (C (jω I - A)⁻¹ B) < k⁻¹` for all
`ω : ℝ`, there exist `P = Pᵀ > 0` and `ε, C₁, C₂ > 0` depending only on `(A, B, C, k)` (and
independent of the nonlinearity `h` and external disturbance `d`) such that for every
`[0, k]`-slope-restricted nonlinearity `h`:
1. Quadratic storage `V(Δx) = Δxᵀ P Δx` satisfies `d/dt V(x₁ - x₂) ≤ -(4 * ε) V(x₁ - x₂)` and
   `V(x₁ t - x₂ t) ≤ exp (-(4 * ε) * (t - t₀)) * V(x₁ t₀ - x₂ t₀)` along same-input trajectories;
2. Incremental ISS holds with exponent `ε` and gains `(C₁, C₂)`;
3. Origin ISS holds whenever `h 0 = 0`;
4. For `d = 0`, a unique globally exponentially stable equilibrium `xStar` exists (`xStar = 0` when
   `h 0 = 0`);
5. For any continuous `T`-periodic disturbance `d` (`0 < T`), a unique globally exponentially
   attractive `T`-periodic solution `xPer` exists. -/
theorem lure_circle_criterion {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B C : n → ℝ) {k : ℝ} (hk : 0 < k)
    (hfreq : ∀ ω : ℝ, (Matrix.sisoFreqResp A B C ω).re < k⁻¹) :
    ∃ (P : Matrix n n ℝ) (ε C₁ C₂ : ℝ),
      P.IsSymm ∧ P.PosDef ∧ 0 < ε ∧ 0 < C₁ ∧ 0 < C₂ ∧
      (∀ (h : ℝ → ℝ) (d : ℝ → (n → ℝ)) (x₁ x₂ : ℝ → (n → ℝ)) (t₀ t₁ : ℝ),
        SlopeRestricted k h → t₀ ≤ t₁ →
        ContinuousOn x₁ (Icc t₀ t₁) → ContinuousOn x₂ (Icc t₀ t₁) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₁ (lureField A B C h d t (x₁ t)) t) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₂ (lureField A B C h d t (x₂ t)) t) →
        ∀ t ∈ Icc t₀ t₁,
          quadraticStorage P 0 (x₁ t - x₂ t) ≤
            Real.exp (-(4 * ε) * (t - t₀)) * quadraticStorage P 0 (x₁ t₀ - x₂ t₀)) ∧
      (∀ (h : ℝ → ℝ) (d₁ d₂ : ℝ → (n → ℝ)) (x₁ x₂ : ℝ → (n → ℝ)) (t₀ t₁ M : ℝ),
        SlopeRestricted k h → 0 ≤ M → t₀ ≤ t₁ →
        ContinuousOn x₁ (Icc t₀ t₁) → ContinuousOn x₂ (Icc t₀ t₁) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₁ (lureField A B C h d₁ t (x₁ t)) t) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x₂ (lureField A B C h d₂ t (x₂ t)) t) →
        (∀ t ∈ Ioo t₀ t₁, ‖d₁ t - d₂ t‖ ≤ M) →
        ∀ t ∈ Icc t₀ t₁,
          ‖x₁ t - x₂ t‖ ≤ C₁ * Real.exp (-ε * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖ + C₂ * M) ∧
      (∀ (h : ℝ → ℝ) (d : ℝ → (n → ℝ)) (x : ℝ → (n → ℝ)) (t₀ t₁ M : ℝ),
        SlopeRestricted k h → h 0 = 0 → 0 ≤ M → t₀ ≤ t₁ →
        ContinuousOn x (Icc t₀ t₁) →
        (∀ t ∈ Ioo t₀ t₁, HasDerivAt x (lureField A B C h d t (x t)) t) →
        (∀ t ∈ Ioo t₀ t₁, ‖d t‖ ≤ M) →
        ∀ t ∈ Icc t₀ t₁,
          ‖x t‖ ≤ C₁ * Real.exp (-ε * (t - t₀)) * ‖x t₀‖ + C₂ * M) ∧
      (∀ h : ℝ → ℝ, SlopeRestricted k h →
        ∃! xStar : n → ℝ, lureField A B C h 0 0 xStar = 0 ∧
          (∀ x : ℝ → (n → ℝ),
            (∀ t, HasDerivAt x (lureField A B C h 0 t (x t)) t) →
            ∀ t : ℝ, 0 ≤ t → ‖x t - xStar‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0 - xStar‖) ∧
          (h 0 = 0 → xStar = 0)) ∧
      (∀ (h : ℝ → ℝ) (d : ℝ → (n → ℝ)) (T : ℝ),
        SlopeRestricted k h → 0 < T → Continuous d → Function.Periodic d T →
        ∃! xPer : ℝ → (n → ℝ),
          ODE.IsNonautPeriodicODESol T (lureField A B C h d) xPer ∧
          ∀ x : ℝ → (n → ℝ),
            (∀ t, HasDerivAt x (lureField A B C h d t (x t)) t) →
            ∀ t : ℝ, 0 ≤ t → ‖x t - xPer t‖ ≤ C₁ * Real.exp (-ε * t) * ‖x 0 - xPer 0‖) := by
  obtain ⟨P, ε₀, hP_symm, hP_pos, hε₀, hkyp⟩ :=
    Matrix.exists_posDef_kyp_of_hurwitz_freq_lt A hA B C hk hfreq
  obtain ⟨C₁, C₂, hC₁, hC₂, hiss⟩ :=
    perturbed_quadratic_iss hP_symm hP_pos hkyp hk hε₀
  refine ⟨P, ε₀ / 4, C₁, C₂, hP_symm, hP_pos, by positivity, hC₁, hC₂, ?_, hiss, ?_, ?_, ?_⟩
  · intro h d x₁ x₂ t₀ t₁ hh ht₀₁ hx₁c hx₂c hx₁ hx₂ t ht
    rw [show (4 : ℝ) * (ε₀ / 4) = ε₀ by ring]
    exact lure_quadratic_lyapunov_decay hP_symm hkyp hk hh hx₁c hx₂c hx₁ hx₂ t ht
  · intro h d x t₀ t₁ M hh hh0 hM ht₀₁ hxc hx hd t ht
    have hzero_field : ∀ s : ℝ, lureField A B C h 0 s (0 : n → ℝ) = 0 := fun s ↦ by
      simp [lureField_apply, hh0]
    have hbound := hiss h d 0 x (fun _ ↦ 0) t₀ t₁ M hh hM ht₀₁ hxc continuousOn_const hx
      (fun s _ ↦ (hasDerivAt_const s (0 : n → ℝ)).congr_deriv (hzero_field s).symm)
      (fun s hs ↦ by simpa using hd s hs) t ht
    simpa using hbound
  · intro h hh
    obtain ⟨xStar, ⟨hxStar_eq, -, hh0_eq⟩, hxStar_uniq⟩ :=
      lure_unforced_equilibrium hA B C hk hfreq hh
    refine ⟨xStar, ⟨hxStar_eq, fun x hx t ht ↦ ?_, hh0_eq⟩,
      fun y ⟨hy_eq, _, hy0⟩ ↦ hxStar_uniq y ⟨hy_eq, ⟨C₁, ε₀ / 4, hC₁, by positivity,
        fun x hx s hs ↦ ?_⟩, hy0⟩⟩
    · have hconst : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ xStar)
          (lureField A B C h 0 s xStar) s := fun s ↦ by
        have hs : lureField A B C h 0 s xStar = 0 := by
          simpa [lureField_apply] using hxStar_eq
        rw [hs]
        exact hasDerivAt_const s xStar
      have hbound := hiss h 0 0 x (fun _ ↦ xStar) 0 t 0 hh le_rfl ht
        (fun s _ ↦ (hx s).continuousAt.continuousWithinAt) continuousOn_const
        (fun s _ ↦ hx s) (fun s _ ↦ hconst s) (fun s _ ↦ by simp) t ⟨ht, le_rfl⟩
      simpa only [sub_zero, mul_zero, add_zero] using hbound
    · have hconst : ∀ r : ℝ, HasDerivAt (fun _ : ℝ ↦ y)
          (lureField A B C h 0 r y) r := fun r ↦ by
        have hr : lureField A B C h 0 r y = 0 := by
          simpa [lureField_apply] using hy_eq
        rw [hr]
        exact hasDerivAt_const r y
      have hbound := hiss h 0 0 x (fun _ ↦ y) 0 s 0 hh le_rfl hs
        (fun r _ ↦ (hx r).continuousAt.continuousWithinAt) continuousOn_const
        (fun r _ ↦ hx r) (fun r _ ↦ hconst r) (fun r _ ↦ by simp) s ⟨hs, le_rfl⟩
      simpa only [sub_zero, mul_zero, add_zero] using hbound
  · intro h d T hh hT hd_cont hd_per
    obtain ⟨xPer, ⟨hxPer_sol, -⟩, hxPer_uniq⟩ :=
      lure_periodic_entrainment hA B C hk hfreq hh hT hd_cont hd_per
    refine ⟨xPer, ⟨hxPer_sol, fun x hx t ht ↦ ?_⟩, fun y ⟨hy_sol, _⟩ ↦
      hxPer_uniq y ⟨hy_sol, ⟨C₁, ε₀ / 4, hC₁, by positivity, fun x hx s hs ↦ ?_⟩⟩⟩
    · have hbound := hiss h d d x xPer 0 t 0 hh le_rfl ht
        (fun s _ ↦ (hx s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hxPer_sol.2 s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hx s) (fun s _ ↦ hxPer_sol.2 s) (fun s _ ↦ by simp) t ⟨ht, le_rfl⟩
      simpa only [sub_zero, mul_zero, add_zero] using hbound
    · have hbound := hiss h d d x y 0 s 0 hh le_rfl hs
        (fun r _ ↦ (hx r).continuousAt.continuousWithinAt)
        (fun r _ ↦ (hy_sol.2 r).continuousAt.continuousWithinAt)
        (fun r _ ↦ hx r) (fun r _ ↦ hy_sol.2 r) (fun r _ ↦ by simp) s ⟨hs, le_rfl⟩
      simpa only [sub_zero, mul_zero, add_zero] using hbound

/-- **Positive circle-criterion witness and Nyquist-boundary sharpness witness on `Fin 2`**:
on the damped oscillator `(A, B, C)` from `Matrix.kyp_finTwo_witnesses`:
1. For every subcritical slope `0 < k < 1`, `lure_circle_criterion` guarantees uniform quadratic
   Lyapunov decay, incremental/origin ISS, unique zero equilibrium, and periodic entrainment;
2. At the critical slope `k = 1`, the linear feedback `h y = y` satisfies `SlopeRestricted 1 h`
   yet admits infinitely many unforced equilibria `t ↦ ![c, 0]`, refuting equilibrium uniqueness
   and incremental convergence to `0`. -/
theorem lure_finTwo_witnesses :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B C : Fin 2 → ℝ),
      A.IsHurwitzStable ∧
      (∀ k : ℝ, 0 < k → k < 1 →
        ∀ h : ℝ → ℝ, SlopeRestricted k h → h 0 = 0 →
          ∃ xStar : Fin 2 → ℝ, xStar = 0 ∧
            ∀ x : ℝ → (Fin 2 → ℝ),
              (∀ t, HasDerivAt x (lureField A B C h 0 t (x t)) t) →
              Filter.Tendsto x Filter.atTop (𝓝 0)) ∧
      (SlopeRestricted 1 (id : ℝ → ℝ) ∧
        ∃ x₁ x₂ : ℝ → (Fin 2 → ℝ),
          (∀ t, HasDerivAt x₁ (lureField A B C id 0 t (x₁ t)) t) ∧
          (∀ t, HasDerivAt x₂ (lureField A B C id 0 t (x₂ t)) t) ∧
          ∀ t : ℝ, ‖x₁ t - x₂ t‖ = 1) := by
  obtain ⟨A, B, C, hA, hfreq_le, _, _, _, ⟨e₀, he₀_norm, he₀_mul, hCe₀⟩⟩ :=
    Matrix.kyp_finTwo_witnesses
  refine ⟨A, B, C, hA, ?_, ?_⟩
  · intro k hk0 hk1 h hh hh0
    obtain ⟨_, ε, C₁, _, _, _, hε, hC₁, _, _, _, _, heq, -⟩ :=
      lure_circle_criterion hA B C hk0
        (fun ω ↦ (hfreq_le ω).trans_lt ((one_lt_inv₀ hk0).mpr hk1))
    obtain ⟨xStar, ⟨_, hconv, hxStar0⟩, -⟩ := heq h hh
    have hx0 : xStar = 0 := hxStar0 hh0
    refine ⟨0, rfl, fun x hx ↦ ?_⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun _ _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by
        simpa only [hx0, sub_zero] using hconv x hx t ht) ?_
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-ε * t)) Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(ε * t))) Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hε)
      simpa only [neg_mul] using h1
    simpa only [mul_zero, zero_mul] using (hexp.const_mul C₁).mul_const ‖x 0‖
  · have hid : (fun y : ℝ ↦ (1 : ℝ) * y) = id := funext one_mul
    refine ⟨hid ▸ slopeRestricted_const_mul zero_le_one le_rfl,
      fun _ ↦ 0, fun _ ↦ e₀, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ by
        simpa only [zero_sub, norm_neg] using he₀_norm⟩
    · have h0 : lureField A B C id 0 t (0 : Fin 2 → ℝ) = 0 := by
        simp [lureField_apply]
      rw [h0]
      exact hasDerivAt_const t (0 : Fin 2 → ℝ)
    · have he : lureField A B C id 0 t e₀ = 0 := by
        simp [lureField_apply, hCe₀, he₀_mul]
      rw [he]
      exact hasDerivAt_const t e₀

end EquilibriumAndEntrainment

end Dynamics

