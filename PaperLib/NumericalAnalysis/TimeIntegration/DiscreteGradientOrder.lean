module

public import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGradientSolver
public import PaperLib.NumericalAnalysis.TimeIntegration.SymmetricStepOrder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate Increment Discrete Gradients: Second-Order Jets and Global Convergence

Totalized set-indexed coordinate increment discrete gradient (CIDG) one-step maps with
unconditional energy conservation, quadratic expansions of Itoh–Abe discrete gradients on closed
balls, smooth (`C^2` operator, `C^3` Hamiltonian) local solvability, time-symmetry, first-order
local truncation bounds for CIDG-I/II, second-order (`O(|h|^3)` local, `O(h^2)` global) convergence
for symmetric composite CIDG-C, and a 2D symplectic harmonic oscillator witness.

## Main declarations

- **Totalized step maps & closed-ball bridge**: `NumericalAnalysis.cidgForwardStepOn`,
  `NumericalAnalysis.cidgAdjointStepOn`, `NumericalAnalysis.cidgSymmStepOn`, `*_eq_of_unique`,
  `*_zero`, `*_energy_eq`, `cidgSymmStepOn_iterate_energy_eq`, `*_closedBall_eq`,
  `cidgSymmStepOn_closedBall_isCoordIncStepSymm`, `cidgSymmStepOn_closedBall_neg_self`.
- **Second-order discrete gradient expansion**: `NumericalAnalysis.coordIncWeightForward`,
  `NumericalAnalysis.coordIncWeightAdjoint`, `NumericalAnalysis.coordIncSecondTerm`,
  `NumericalAnalysis.coordIncSecondTermAdjoint`,
  `NumericalAnalysis.exists_norm_coordIncDiscreteGrad_sub_secondTerm_le`.
- **Smooth order, global convergence & witness**:
  `NumericalAnalysis.contDiffOn_noncanonicalHamiltonianVec`,
  `NumericalAnalysis.exists_cidgStepOn_closedBall_jet`,
  `NumericalAnalysis.exists_cidgStepOn_local_truncation_le`,
  `NumericalAnalysis.exists_cidgSymmStepOn_global_error_le`,
  `NumericalAnalysis.exists_cidgSymmStepOn_harmonicOscillator2D_witness`.

## References

* Yexin Li, Ping Jiang, Haochen Li, *A novel directly energy-preserving method for charged
  particle dynamics*, arXiv:2403.17322 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

open PaperLib

namespace NumericalAnalysis

/-! ### Totalized Set-Indexed CIDG One-Step Maps -/

section TotalizedSteps

variable {m : ℕ}

section DefsAndZero

variable (S : Set (Fin m → ℝ)) (K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
  (H : (Fin m → ℝ) → ℝ)

/-- Totalized forward CIDG-I step map on `S`, falling back to `z` outside unique solvability. -/
noncomputable def cidgForwardStepOn (h : ℝ) (z : Fin m → ℝ) : Fin m → ℝ := by
  classical
  exact if hex : ∃ w ∈ S, IsCoordIncStepForward K H h z w ∧
      ∀ u ∈ S, IsCoordIncStepForward K H h z u → u = w then hex.choose else z

lemma cidgForwardStepOn_def (h : ℝ) (z : Fin m → ℝ) :
    cidgForwardStepOn S K H h z = by
      classical
      exact if hex : ∃ w ∈ S, IsCoordIncStepForward K H h z w ∧
          ∀ u ∈ S, IsCoordIncStepForward K H h z u → u = w then hex.choose else z := by
  unfold cidgForwardStepOn; rfl

/-- Totalized adjoint CIDG-II step map on `S`, falling back to `z` outside unique solvability. -/
noncomputable def cidgAdjointStepOn (h : ℝ) (z : Fin m → ℝ) : Fin m → ℝ := by
  classical
  exact if hex : ∃ w ∈ S, IsCoordIncStepAdjoint K H h z w ∧
      ∀ u ∈ S, IsCoordIncStepAdjoint K H h z u → u = w then hex.choose else z

lemma cidgAdjointStepOn_def (h : ℝ) (z : Fin m → ℝ) :
    cidgAdjointStepOn S K H h z = by
      classical
      exact if hex : ∃ w ∈ S, IsCoordIncStepAdjoint K H h z w ∧
          ∀ u ∈ S, IsCoordIncStepAdjoint K H h z u → u = w then hex.choose else z := by
  unfold cidgAdjointStepOn; rfl

/-- Totalized symmetric composite CIDG-C step map on `S`: half-step adjoint then forward. -/
noncomputable def cidgSymmStepOn (h : ℝ) (z : Fin m → ℝ) : Fin m → ℝ :=
  cidgForwardStepOn S K H (h / 2) (cidgAdjointStepOn S K H (h / 2) z)

lemma cidgSymmStepOn_def :
    cidgSymmStepOn S K H = fun h z ↦
      cidgForwardStepOn S K H (h / 2) (cidgAdjointStepOn S K H (h / 2) z) := by
  unfold cidgSymmStepOn; rfl

lemma cidgSymmStepOn_apply (h : ℝ) (z : Fin m → ℝ) :
    cidgSymmStepOn S K H h z =
      cidgForwardStepOn S K H (h / 2) (cidgAdjointStepOn S K H (h / 2) z) := by
  unfold cidgSymmStepOn; rfl

/-- At step size `0`, `cidgForwardStepOn` reduces unconditionally to the identity. -/
@[simp, grind =] theorem cidgForwardStepOn_zero (z : Fin m → ℝ) :
    cidgForwardStepOn S K H 0 z = z := by
  rw [cidgForwardStepOn_def]; split_ifs with hex
  · exact (isCoordIncStepForward_zero_iff K H).mp hex.choose_spec.2.1
  · rfl

/-- At step size `0`, `cidgAdjointStepOn` reduces unconditionally to the identity. -/
@[simp, grind =] theorem cidgAdjointStepOn_zero (z : Fin m → ℝ) :
    cidgAdjointStepOn S K H 0 z = z := by
  rw [cidgAdjointStepOn_def]; split_ifs with hex
  · exact (isCoordIncStepAdjoint_zero_iff K H).mp hex.choose_spec.2.1
  · rfl

/-- At step size `0`, `cidgSymmStepOn` reduces unconditionally to the identity. -/
@[simp, grind =] theorem cidgSymmStepOn_zero (z : Fin m → ℝ) :
    cidgSymmStepOn S K H 0 z = z := by
  rw [cidgSymmStepOn_apply, zero_div, cidgAdjointStepOn_zero, cidgForwardStepOn_zero]

end DefsAndZero

/-- Unique `IsCoordIncStepForward` solutions in `S` evaluate `cidgForwardStepOn` to `w`. -/
theorem cidgForwardStepOn_eq_of_unique {S : Set (Fin m → ℝ)}
    {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {H : (Fin m → ℝ) → ℝ} {h : ℝ} {z w : Fin m → ℝ}
    (hw : w ∈ S) (hst : IsCoordIncStepForward K H h z w)
    (hu : ∀ u ∈ S, IsCoordIncStepForward K H h z u → u = w) :
    cidgForwardStepOn S K H h z = w := by
  have hex : ∃ w' ∈ S, IsCoordIncStepForward K H h z w' ∧
      ∀ u ∈ S, IsCoordIncStepForward K H h z u → u = w' := ⟨w, hw, hst, hu⟩
  rw [cidgForwardStepOn_def]; simp only [hex, ↓reduceDIte]
  exact hu hex.choose hex.choose_spec.1 hex.choose_spec.2.1

/-- Unique `IsCoordIncStepAdjoint` solutions in `S` evaluate `cidgAdjointStepOn` to `w`. -/
theorem cidgAdjointStepOn_eq_of_unique {S : Set (Fin m → ℝ)}
    {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {H : (Fin m → ℝ) → ℝ} {h : ℝ} {z w : Fin m → ℝ}
    (hw : w ∈ S) (hst : IsCoordIncStepAdjoint K H h z w)
    (hu : ∀ u ∈ S, IsCoordIncStepAdjoint K H h z u → u = w) :
    cidgAdjointStepOn S K H h z = w := by
  have hex : ∃ w' ∈ S, IsCoordIncStepAdjoint K H h z w' ∧
      ∀ u ∈ S, IsCoordIncStepAdjoint K H h z u → u = w' := ⟨w, hw, hst, hu⟩
  rw [cidgAdjointStepOn_def]; simp only [hex, ↓reduceDIte]
  exact hu hex.choose hex.choose_spec.1 hex.choose_spec.2.1

section Energy

variable (S : Set (Fin m → ℝ)) {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
  (H : (Fin m → ℝ) → ℝ) (hK : Dynamics.IsSkewSymmetricOperatorField K)

include hK

/-- Unconditional single-step energy conservation for `cidgForwardStepOn` under skew `K`. -/
theorem cidgForwardStepOn_energy_eq (h : ℝ) (z : Fin m → ℝ) :
    H (cidgForwardStepOn S K H h z) = H z := by
  rw [cidgForwardStepOn_def]; split_ifs with hex
  · exact hex.choose_spec.2.1.energy_eq hK
  · rfl

/-- Unconditional single-step energy conservation for `cidgAdjointStepOn` under skew `K`. -/
theorem cidgAdjointStepOn_energy_eq (h : ℝ) (z : Fin m → ℝ) :
    H (cidgAdjointStepOn S K H h z) = H z := by
  rw [cidgAdjointStepOn_def]; split_ifs with hex
  · exact hex.choose_spec.2.1.energy_eq hK
  · rfl

/-- Unconditional single-step energy conservation for `cidgSymmStepOn` under skew `K`. -/
theorem cidgSymmStepOn_energy_eq (h : ℝ) (z : Fin m → ℝ) :
    H (cidgSymmStepOn S K H h z) = H z := by
  rw [cidgSymmStepOn_apply, cidgForwardStepOn_energy_eq S H hK, cidgAdjointStepOn_energy_eq S H hK]

/-- Unconditional multi-step energy conservation for iterates of `cidgSymmStepOn` under skew `K`. -/
theorem cidgSymmStepOn_iterate_energy_eq (h : ℝ) (k : ℕ) (z : Fin m → ℝ) :
    H ((cidgSymmStepOn S K H h)^[k] z) = H z := by
  induction k with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', cidgSymmStepOn_energy_eq S H hK, ih]

end Energy

section ClosedBallBridge

variable {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {H : (Fin m → ℝ) → ℝ}
  {Ω : Set (Fin m → ℝ)} {c : Fin m → ℝ} {r M_G L_G M_K L_K θ : ℝ}
  (hr : 0 < r) (hΩ : IsOpen Ω) (hs : Metric.closedBall c r ⊆ Ω) (hH : DifferentiableOn ℝ H Ω)
  (hc : ∀ i : Fin m, ContinuousOn (Dynamics.partialDeriv i H) (Metric.closedBall c r))
  (hMG : ∀ x ∈ Metric.closedBall c r, ‖Dynamics.grad H x‖ ≤ M_G)
  (hLG : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
    ‖Dynamics.grad H x - Dynamics.grad H y‖ ≤ L_G * ‖x - y‖)
  (hMK : ∀ x ∈ Metric.closedBall c r, ∀ v : Fin m → ℝ, ‖(K x).mulVec v‖ ≤ M_K * ‖v‖)
  (hLK : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r, ∀ v : Fin m → ℝ,
    ‖(K x - K y).mulVec v‖ ≤ L_K * ‖x - y‖ * ‖v‖)
  (hK0 : 0 ≤ M_K) (hL0 : 0 ≤ L_K) (hG0 : 0 ≤ M_G) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)

include hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ

/-- On `Metric.closedBall c r`, `cidgForwardStepOn` coincides with `cidgForwardBallStep`. -/
theorem cidgForwardStepOn_closedBall_eq (h : ℝ) (hh : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    cidgForwardStepOn (Metric.closedBall c r) K H h z =
      cidgForwardBallStep hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh z hz :=
  cidgForwardStepOn_eq_of_unique
    (cidgForwardBallStep_mem_closedBall hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh z hz)
    (cidgForwardBallStep_isCoordIncStepForward
      hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh z hz)
    (fun _ hu hst ↦ eq_cidgForwardBallStep_of_isCoordIncStepForward
      hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh z hz hu hst)

/-- On `Metric.closedBall c r`, `cidgAdjointStepOn` coincides with `cidgAdjointBallStep`. -/
theorem cidgAdjointStepOn_closedBall_eq (h : ℝ) (hh : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    cidgAdjointStepOn (Metric.closedBall c r) K H h z =
      cidgAdjointBallStep hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh z hz :=
  cidgAdjointStepOn_eq_of_unique
    (cidgAdjointBallStep_mem_closedBall hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh z hz)
    (cidgAdjointBallStep_isCoordIncStepAdjoint
      hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh z hz)
    (fun _ hu hst ↦ eq_cidgAdjointBallStep_of_isCoordIncStepAdjoint
      hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh z hz hu hst)

/-- On `Metric.closedBall c r`, `cidgSymmStepOn` coincides with `cidgSymmBallStep`. -/
theorem cidgSymmStepOn_closedBall_eq (h : ℝ) (hh : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    cidgSymmStepOn (Metric.closedBall c r) K H h z =
      cidgSymmBallStep hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh z hz := by
  have hh₂ := half_contr_of_contr hθ.1 hh; have hz₂ := half_ball_of_ball hK0 hG0 hz
  let w := cidgAdjointBallStep hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ (h / 2) hh₂ z hz₂
  have hw : dist w c + |h / 2| * M_K * M_G ≤ r := by
    have hd := dist_cidgAdjointBallStep_sub_le
      hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ (h / 2) hh₂ z hz₂
    rw [abs_div, abs_two] at hd ⊢; linarith [dist_triangle w z c]
  rw [cidgSymmStepOn_apply,
    cidgAdjointStepOn_closedBall_eq hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ _ hh₂ z hz₂,
    cidgForwardStepOn_closedBall_eq hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ _ hh₂ w hw]
  exact eq_cidgSymmBallStep_of_isCoordIncStepSymm
    hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh z hz
    (cidgAdjointBallStep_mem_closedBall hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ _ hh₂ z hz₂)
    (cidgForwardBallStep_mem_closedBall hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ _ hh₂ w hw)
    (cidgAdjointBallStep_isCoordIncStepAdjoint
      hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ _ hh₂ z hz₂)
    (cidgForwardBallStep_isCoordIncStepForward
      hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ _ hh₂ w hw)

/-- `cidgSymmStepOn (Metric.closedBall c r)` satisfies `IsCoordIncStepSymm` under contraction. -/
theorem cidgSymmStepOn_closedBall_isCoordIncStepSymm (h : ℝ)
    (hh : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + |h| * M_K * M_G ≤ r) :
    IsCoordIncStepSymm K H h z (cidgSymmStepOn (Metric.closedBall c r) K H h z) := by
  rw [cidgSymmStepOn_closedBall_eq hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh z hz]
  exact cidgSymmBallStep_isCoordIncStepSymm hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh z hz

/-- Exact local time-symmetry of `cidgSymmStepOn (Metric.closedBall c r)`. -/
theorem cidgSymmStepOn_closedBall_neg_self (h : ℝ) (hh : |h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ)
    (z : Fin m → ℝ) (hz : dist z c + 2 * (|h| * M_K * M_G) ≤ r) :
    cidgSymmStepOn (Metric.closedBall c r) K H (-h)
      (cidgSymmStepOn (Metric.closedBall c r) K H h z) = z := by
  have hz1 : dist z c + |h| * M_K * M_G ≤ r := by
    linarith [mul_nonneg (mul_nonneg (abs_nonneg h) hK0) hG0]
  have hhn : |-h| * (L_K / 2 * M_G + M_K * L_G) ≤ θ := by simpa only [abs_neg] using hh
  let z' := cidgSymmBallStep hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh z hz1
  have hz' : dist z' c + |-h| * M_K * M_G ≤ r := by
    have hd := dist_cidgSymmBallStep_sub_le hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh z hz1
    rw [abs_neg]; linarith [dist_triangle z' z c]
  rw [cidgSymmStepOn_closedBall_eq hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh z hz1,
    cidgSymmStepOn_closedBall_eq hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ (-h) hhn z' hz']
  exact cidgSymmBallStep_neg_self hr hΩ hs hH hc hMG hLG hMK hLK hK0 hL0 hG0 hθ h hh hhn z hz1 hz'

end ClosedBallBridge

end TotalizedSteps

/-! ### Second-Order Coordinate Discrete Gradient Expansion on Closed Balls -/

section DiscreteGradTaylor

variable {m : ℕ}

/-- Forward coordinate increment directional weight at coordinate `i`. -/
noncomputable def coordIncWeightForward (i : Fin m) (δ : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ if j < i then δ j else if j = i then (1 / 2 : ℝ) * δ j else 0

lemma coordIncWeightForward_def (i : Fin m) (δ : Fin m → ℝ) :
    coordIncWeightForward i δ =
      fun j ↦ if j < i then δ j else if j = i then (1 / 2 : ℝ) * δ j else 0 := by
  unfold coordIncWeightForward; rfl

@[simp, grind =] lemma coordIncWeightForward_apply (i : Fin m) (δ : Fin m → ℝ) (j : Fin m) :
    coordIncWeightForward i δ j =
      if j < i then δ j else if j = i then (1 / 2 : ℝ) * δ j else 0 := by
  unfold coordIncWeightForward; rfl

/-- Adjoint coordinate increment directional weight at coordinate `i`. -/
noncomputable def coordIncWeightAdjoint (i : Fin m) (δ : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ if i < j then δ j else if j = i then (1 / 2 : ℝ) * δ j else 0

lemma coordIncWeightAdjoint_def (i : Fin m) (δ : Fin m → ℝ) :
    coordIncWeightAdjoint i δ =
      fun j ↦ if i < j then δ j else if j = i then (1 / 2 : ℝ) * δ j else 0 := by
  unfold coordIncWeightAdjoint; rfl

@[simp, grind =] lemma coordIncWeightAdjoint_apply (i : Fin m) (δ : Fin m → ℝ) (j : Fin m) :
    coordIncWeightAdjoint i δ j =
      if i < j then δ j else if j = i then (1 / 2 : ℝ) * δ j else 0 := by
  unfold coordIncWeightAdjoint; rfl

/-- Forward first-order directional correction `i ↦ D(∂_i H)(z)(coordIncWeightForward i δ)`. -/
noncomputable def coordIncSecondTerm (H : (Fin m → ℝ) → ℝ) (z δ : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ fderiv ℝ (Dynamics.partialDeriv i H) z (coordIncWeightForward i δ)

lemma coordIncSecondTerm_def (H : (Fin m → ℝ) → ℝ) (z δ : Fin m → ℝ) :
    coordIncSecondTerm H z δ =
      fun i ↦ fderiv ℝ (Dynamics.partialDeriv i H) z (coordIncWeightForward i δ) := by
  unfold coordIncSecondTerm; rfl

@[simp, grind =] lemma coordIncSecondTerm_apply (H : (Fin m → ℝ) → ℝ) (z δ : Fin m → ℝ)
    (i : Fin m) :
    coordIncSecondTerm H z δ i =
      fderiv ℝ (Dynamics.partialDeriv i H) z (coordIncWeightForward i δ) := by
  unfold coordIncSecondTerm; rfl

/-- Adjoint first-order directional correction `i ↦ D(∂_i H)(z)(coordIncWeightAdjoint i δ)`. -/
noncomputable def coordIncSecondTermAdjoint (H : (Fin m → ℝ) → ℝ) (z δ : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ fderiv ℝ (Dynamics.partialDeriv i H) z (coordIncWeightAdjoint i δ)

lemma coordIncSecondTermAdjoint_def (H : (Fin m → ℝ) → ℝ) (z δ : Fin m → ℝ) :
    coordIncSecondTermAdjoint H z δ =
      fun i ↦ fderiv ℝ (Dynamics.partialDeriv i H) z (coordIncWeightAdjoint i δ) := by
  unfold coordIncSecondTermAdjoint; rfl

@[simp, grind =] lemma coordIncSecondTermAdjoint_apply (H : (Fin m → ℝ) → ℝ) (z δ : Fin m → ℝ)
    (i : Fin m) :
    coordIncSecondTermAdjoint H z δ i =
      fderiv ℝ (Dynamics.partialDeriv i H) z (coordIncWeightAdjoint i δ) := by
  unfold coordIncSecondTermAdjoint; rfl

private lemma exists_c1_bounds_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (Fin m → ℝ)} {c : Fin m → ℝ} {r : ℝ} {φ : (Fin m → ℝ) → E}
    (hr : 0 < r) (hΩ : IsOpen Ω) (hsub : Metric.closedBall c r ⊆ Ω) (hφ : ContDiffOn ℝ 1 φ Ω) :
    ∃ M ≥ 0, ∃ L ≥ 0, (∀ x ∈ Metric.closedBall c r, ‖φ x‖ ≤ M) ∧
      (∀ x ∈ Metric.closedBall c r, ‖fderiv ℝ φ x‖ ≤ L) ∧
      (∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r, ‖φ x - φ y‖ ≤ L * ‖x - y‖) := by
  have hc : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self hr.le
  obtain ⟨M, hM⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
    (hφ.continuousOn.mono hsub)
  obtain ⟨L, hL⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
    ((hφ.fderiv_of_isOpen hΩ (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.mono hsub)
  have hd : ∀ x ∈ Metric.closedBall c r, DifferentiableAt ℝ φ x := fun x hx ↦
    (hφ.contDiffAt (hΩ.mem_nhds (hsub hx))).differentiableAt one_ne_zero
  exact ⟨M, (norm_nonneg _).trans (hM c hc), L, (norm_nonneg _).trans (hL c hc), hM, hL,
    fun x hx y hy ↦ Convex.norm_image_sub_le_of_norm_fderiv_le hd hL (convex_closedBall c r) hy hx⟩

private lemma exists_quadratic_taylor_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set (Fin m → ℝ)} {c : Fin m → ℝ} {r : ℝ} {φ : (Fin m → ℝ) → E}
    (hr : 0 < r) (hΩ : IsOpen Ω) (hsub : Metric.closedBall c r ⊆ Ω) (hφ : ContDiffOn ℝ 2 φ Ω) :
    ∃ C ≥ 0, ∀ w ∈ Metric.closedBall c r, ∀ z ∈ Metric.closedBall c r,
      ‖φ w - (φ z + fderiv ℝ φ z (w - z))‖ ≤ C * ‖w - z‖ ^ 2 := by
  obtain ⟨_, _, C, hC0, _, _, hL₂⟩ :=
    exists_c1_bounds_closedBall hr hΩ hsub (hφ.fderiv_of_isOpen hΩ (by norm_num))
  refine ⟨C, hC0, fun w hw z hz ↦ ?_⟩
  let U := Metric.closedBall c r ∩ Metric.closedBall z ‖w - z‖
  let ψ : (Fin m → ℝ) → E := fun x ↦ φ x - fderiv ℝ φ z x
  have hfd : ∀ x ∈ U, HasFDerivAt ψ (fderiv ℝ φ x - fderiv ℝ φ z) x := fun x hx ↦
    ((hφ.contDiffAt (hΩ.mem_nhds (hsub hx.1))).differentiableAt (by norm_num)).hasFDerivAt.sub
      (fderiv ℝ φ z).hasFDerivAt
  have hb : ∀ x ∈ U, ‖fderiv ℝ ψ x‖ ≤ C * ‖w - z‖ := fun x hx ↦ by
    rw [(hfd x hx).fderiv]
    exact (hL₂ x hx.1 z hz).trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2) hC0)
  have hm := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x hx ↦ (hfd x hx).differentiableAt) hb
    ((convex_closedBall c r).inter (convex_closedBall z ‖w - z‖))
    ⟨hz, Metric.mem_closedBall_self (norm_nonneg _)⟩
    ⟨hw, by simp [Metric.mem_closedBall, dist_eq_norm]⟩
  have hid : ψ w - ψ z = φ w - (φ z + fderiv ℝ φ z (w - z)) := by simp only [ψ, map_sub]; abel
  exact (hid ▸ hm).trans_eq (by ring)

private lemma contDiffOn_partialDeriv_of_three {Ω : Set (Fin m → ℝ)} {H : (Fin m → ℝ) → ℝ}
    (hΩ : IsOpen Ω) (hH : ContDiffOn ℝ 3 H Ω) (i : Fin m) :
    ContDiffOn ℝ 2 (Dynamics.partialDeriv i H) Ω := by
  rw [Dynamics.partialDeriv_def]
  exact (hH.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const

private lemma continuous_coordIncSegment (u' u : Fin m → ℝ) (i : Fin m) :
    Continuous (fun t : ℝ ↦ coordIncSegment u' u i t) :=
  continuous_pi fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [coordIncSegment_apply, ↓reduceIte]; fun_prop
    · simp only [coordIncSegment_apply, hji, ↓reduceIte]; exact continuous_const

private lemma intervalIntegral_linear_segment (L : (Fin m → ℝ) →L[ℝ] ℝ)
    (u' u z : Fin m → ℝ) (i : Fin m) :
    (∫ t in (0 : ℝ)..1, L (coordIncSegment u' u i t - z)) =
      L ((coordIncPrefix u' u i - z) + (1 / 2 : ℝ) • ((u' i - u i) • Pi.single i (1 : ℝ))) := by
  let a := coordIncPrefix u' u i - z; let b := (u' i - u i) • Pi.single i (1 : ℝ)
  have hfun : (fun t : ℝ ↦ L (coordIncSegment u' u i t - z)) = fun t ↦ L a + t * L b :=
    funext fun t ↦ by rw [show coordIncSegment u' u i t - z = a + t • b by
      rw [coordIncSegment_eq_add_smul, smul_smul]; dsimp only [a, b]; abel,
      map_add, map_smul, smul_eq_mul]
  rw [hfun, intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_id.mul_const (L b)),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
  simp only [a, b, map_add, map_smul, smul_eq_mul]; ring

/-- **Second-Order Expansion of `coordIncDiscreteGrad` on Closed Balls**:
for `C^3` `H` on open `Ω ⊇ Metric.closedBall c r` (`0 < r`), `coordIncDiscreteGrad` matches
`Dynamics.grad H z` plus its directional derivative term up to `C_H * ‖z' - z‖ ^ 2`. -/
theorem exists_norm_coordIncDiscreteGrad_sub_secondTerm_le
    {Ω : Set (Fin m → ℝ)} {c : Fin m → ℝ} {r : ℝ} {H : (Fin m → ℝ) → ℝ}
    (hr : 0 < r) (hΩ : IsOpen Ω) (hsub : Metric.closedBall c r ⊆ Ω) (hH : ContDiffOn ℝ 3 H Ω) :
    ∃ C_H ≥ 0, ∀ z' ∈ Metric.closedBall c r, ∀ z ∈ Metric.closedBall c r,
      ‖coordIncDiscreteGrad H z' z - Dynamics.grad H z - coordIncSecondTerm H z (z' - z)‖ ≤
        C_H * ‖z' - z‖ ^ 2 ∧
      ‖coordIncDiscreteGrad H z z' - Dynamics.grad H z -
          coordIncSecondTermAdjoint H z (z' - z)‖ ≤ C_H * ‖z' - z‖ ^ 2 := by
  classical
  have hHd : DifferentiableOn ℝ H Ω := hH.differentiableOn (by norm_num)
  have hpd := contDiffOn_partialDeriv_of_three hΩ hH
  have hex := fun i : Fin m ↦ exists_quadratic_taylor_closedBall hr hΩ hsub (hpd i)
  let C_H : ℝ := ∑ i : Fin m, (hex i).choose
  have hCH0 : 0 ≤ C_H := Finset.sum_nonneg fun i _ ↦ (hex i).choose_spec.1
  have hcore : ∀ {u' u z : Fin m → ℝ}, u' ∈ Metric.closedBall c r → u ∈ Metric.closedBall c r →
      z ∈ Metric.closedBall c r → ∀ i : Fin m,
      ‖coordIncDiscreteGrad H u' u i - Dynamics.partialDeriv i H z -
          fderiv ℝ (Dynamics.partialDeriv i H) z
            ((coordIncPrefix u' u i - z) + (1 / 2 : ℝ) • ((u' i - u i) • Pi.single i 1))‖ ≤
        C_H * max ‖u' - z‖ ‖u - z‖ ^ 2 := fun {u' u z} hu' hu hz i ↦ by
    have hsi : IntervalIntegrable
        (fun t ↦ Dynamics.partialDeriv i H (coordIncSegment u' u i t)) MeasureTheory.volume 0 1 :=
      (((hpd i).continuousOn.mono hsub).comp (continuous_coordIncSegment u' u i).continuousOn
        fun t ht ↦ coordIncSegment_mem_closedBall hu' hu i ht).intervalIntegrable_of_Icc zero_le_one
    have hli : IntervalIntegrable
        (fun t ↦ fderiv ℝ (Dynamics.partialDeriv i H) z (coordIncSegment u' u i t - z))
        MeasureTheory.volume 0 1 :=
      (((fderiv ℝ (Dynamics.partialDeriv i H) z).continuous.comp
        ((continuous_coordIncSegment u' u i).sub continuous_const))).intervalIntegrable 0 1
    rw [coordIncDiscreteGrad_eq_intervalIntegral hΩ hsub hHd
        ((hpd i).continuousOn.mono hsub) hu' hu,
      ← intervalIntegral_linear_segment (fderiv ℝ (Dynamics.partialDeriv i H) z) u' u z i,
      ← show (∫ _ in (0 : ℝ)..1, Dynamics.partialDeriv i H z) = Dynamics.partialDeriv i H z by simp,
      sub_sub, ← intervalIntegral.integral_add intervalIntegrable_const hli,
      ← intervalIntegral.integral_sub hsi (intervalIntegrable_const.add hli)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C_H * max ‖u' - z‖ ‖u - z‖ ^ 2) fun t ht ↦ ?_).trans_eq (by norm_num)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htI := Set.Ioc_subset_Icc_self ht
    have hwn : ‖coordIncSegment u' u i t - z‖ ≤ max ‖u' - z‖ ‖u - z‖ := by
      simpa only [coordIncSegment_self] using norm_coordIncSegment_sub_le u' u z z i htI
    exact ((hex i).choose_spec.2 _ (coordIncSegment_mem_closedBall hu' hu i htI) z hz).trans
      (mul_le_mul (Finset.single_le_sum (fun j _ ↦ (hex j).choose_spec.1) (Finset.mem_univ i))
        (pow_le_pow_left₀ (norm_nonneg _) hwn 2) (sq_nonneg _) hCH0)
  refine ⟨C_H, hCH0, fun z' hz' z hz ↦ ?_⟩
  have hb : 0 ≤ C_H * ‖z' - z‖ ^ 2 := mul_nonneg hCH0 (sq_nonneg _)
  refine ⟨(pi_norm_le_iff_of_nonneg hb).2 fun i ↦ ?_, (pi_norm_le_iff_of_nonneg hb).2 fun i ↦ ?_⟩
  · have hwf : (coordIncPrefix z' z i - z) + (1 / 2 : ℝ) • ((z' i - z i) • Pi.single i 1) =
        coordIncWeightForward i (z' - z) := by
      ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, coordIncPrefix_apply,
        coordIncWeightForward_apply, Pi.single_apply, smul_eq_mul]
      by_cases hji : j < i
      · simp [hji, ne_of_lt hji]
      · by_cases heq : j = i <;> simp [hji, heq]
    simpa only [Pi.sub_apply, Dynamics.grad_apply, coordIncSecondTerm_apply, hwf, sub_self,
      norm_zero, max_eq_left (norm_nonneg _)] using hcore hz' hz hz i
  · have hwa : (coordIncPrefix z z' i - z) + (1 / 2 : ℝ) • ((z i - z' i) • Pi.single i 1) =
        coordIncWeightAdjoint i (z' - z) := by
      ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, coordIncPrefix_apply,
        coordIncWeightAdjoint_apply, Pi.single_apply, smul_eq_mul]
      by_cases hij : i < j
      · simp [hij, not_lt.mpr hij.le, ne_of_gt hij]
      · by_cases heq : j = i
        · subst heq; simp; ring
        · simp [hij, heq, lt_of_le_of_ne (not_lt.mp hij) heq]
    simpa only [Pi.sub_apply, Dynamics.grad_apply, coordIncSecondTermAdjoint_apply, hwa, sub_self,
      norm_zero, max_eq_right (norm_nonneg _)] using hcore hz hz' hz i

end DiscreteGradTaylor

/-! ### Smooth Local Solvability, Truncation Order, and Global Convergence -/

section SmoothOrderAndConvergence

variable {m : ℕ}

/-- Entrywise `C^2` `K` and `C^3` `H` on open `Ω` make `noncanonicalHamiltonianVec K H` `C^2`. -/
theorem contDiffOn_noncanonicalHamiltonianVec {Ω : Set (Fin m → ℝ)}
    {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {H : (Fin m → ℝ) → ℝ}
    (hΩ : IsOpen Ω) (hK : ∀ i j : Fin m, ContDiffOn ℝ 2 (fun z ↦ K z i j) Ω)
    (hH : ContDiffOn ℝ 3 H Ω) :
    ContDiffOn ℝ 2 (Dynamics.noncanonicalHamiltonianVec K H) Ω := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  rw [show (fun z ↦ Dynamics.noncanonicalHamiltonianVec K H z i) =
      fun z ↦ ∑ j : Fin m, K z i j * Dynamics.partialDeriv j H z from funext fun z ↦ by
        simp [Dynamics.noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct]]
  exact ContDiffOn.sum fun j _ ↦ (hK i j).mul (contDiffOn_partialDeriv_of_three hΩ hH j)

private noncomputable def entryFDerivMatrix (K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (z δ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ K x i j) z δ

private lemma norm_mulVec_le_of_entry_le {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → Fin m → ℝ}
    {c : ℝ} {v : Fin m → ℝ} (hc : 0 ≤ c) (hb : ∀ i j, 0 ≤ b i j) (h : ∀ i j, |A i j| ≤ b i j * c) :
    ‖A.mulVec v‖ ≤ (∑ i, ∑ j, b i j) * c * ‖v‖ := by
  have hB0 : 0 ≤ ∑ i, ∑ j, b i j := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hb _ _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  have hrow := Finset.single_le_sum (f := fun i' ↦ ∑ j, b i' j)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hb _ _) (Finset.mem_univ i)
  calc |∑ j, A i j * v j| ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (b i j * c) * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul (h i j) (Real.norm_eq_abs _ ▸ norm_le_pi_norm v j)
          (abs_nonneg _) (mul_nonneg (hb i j) hc)
    _ = (∑ j, b i j) * c * ‖v‖ := by simp only [Finset.sum_mul]
    _ ≤ (∑ i', ∑ j, b i' j) * c * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrow hc) (norm_nonneg v)

private lemma exists_matrix_jet_bounds_closedBall {Ω : Set (Fin m → ℝ)} {c : Fin m → ℝ} {r : ℝ}
    {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} (hr : 0 < r) (hΩ : IsOpen Ω)
    (hsub : Metric.closedBall c r ⊆ Ω) (hK : ∀ i j : Fin m, ContDiffOn ℝ 2 (fun z ↦ K z i j) Ω) :
    let B := Metric.closedBall c r
    ∃ M_K ≥ 0, ∃ L_K ≥ 0, ∃ C_K ≥ 0,
      (∀ x ∈ B, ∀ v, ‖(K x).mulVec v‖ ≤ M_K * ‖v‖) ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ v, ‖(K x - K y).mulVec v‖ ≤ L_K * ‖x - y‖ * ‖v‖) ∧
      (∀ x ∈ B, ∀ δ v, ‖(entryFDerivMatrix K x δ).mulVec v‖ ≤ L_K * ‖δ‖ * ‖v‖) ∧
      (∀ w ∈ B, ∀ z ∈ B, ∀ v,
        ‖(K w - K z - entryFDerivMatrix K z (w - z)).mulVec v‖ ≤ C_K * ‖w - z‖ ^ 2 * ‖v‖) := by
  classical
  have hc1 := fun i j ↦ exists_c1_bounds_closedBall hr hΩ hsub ((hK i j).of_le (by norm_num))
  have hc2 := fun i j ↦ exists_quadratic_taylor_closedBall hr hΩ hsub (hK i j)
  let M := fun i j ↦ (hc1 i j).choose; let L := fun i j ↦ (hc1 i j).choose_spec.2.choose
  let C := fun i j ↦ (hc2 i j).choose
  have hM0 : ∀ i j, 0 ≤ M i j := fun i j ↦ (hc1 i j).choose_spec.1
  have hL0 : ∀ i j, 0 ≤ L i j := fun i j ↦ (hc1 i j).choose_spec.2.choose_spec.1
  have hC0 : ∀ i j, 0 ≤ C i j := fun i j ↦ (hc2 i j).choose_spec.1
  refine ⟨∑ i, ∑ j, M i j, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hM0 _ _,
    ∑ i, ∑ j, L i j, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hL0 _ _,
    ∑ i, ∑ j, C i j, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hC0 _ _,
    fun x hx v ↦ ?_, fun x hx y hy v ↦ ?_, fun x hx δ v ↦ ?_, fun w hw z hz v ↦ ?_⟩
  · simpa only [mul_one] using norm_mulVec_le_of_entry_le (c := 1) zero_le_one hM0 fun i j ↦ by
      dsimp only [M]; simpa [Real.norm_eq_abs] using (hc1 i j).choose_spec.2.choose_spec.2.1 x hx
  · refine norm_mulVec_le_of_entry_le (c := ‖x - y‖) (norm_nonneg _) hL0 fun i j ↦ ?_
    dsimp only [L]; simpa [Matrix.sub_apply, Real.norm_eq_abs] using
      (hc1 i j).choose_spec.2.choose_spec.2.2.2 x hx y hy
  · refine norm_mulVec_le_of_entry_le (c := ‖δ‖) (norm_nonneg _) hL0 fun i j ↦ ?_
    dsimp only [L]; simp only [entryFDerivMatrix, Matrix.of_apply, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ δ).trans
      (mul_le_mul_of_nonneg_right ((hc1 i j).choose_spec.2.choose_spec.2.2.1 x hx) (norm_nonneg δ))
  · refine norm_mulVec_le_of_entry_le (c := ‖w - z‖ ^ 2) (sq_nonneg _) hC0 fun i j ↦ ?_
    dsimp only [C]
    simpa only [Matrix.sub_apply, entryFDerivMatrix, Matrix.of_apply, sub_sub, ← Real.norm_eq_abs]
      using (hc2 i j).choose_spec.2 w hw z hz

private noncomputable def cidgForwardJet2 (K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (H : (Fin m → ℝ) → ℝ) (z : Fin m → ℝ) : Fin m → ℝ :=
  let f := Dynamics.noncanonicalHamiltonianVec K H
  ((1 / 2 : ℝ) • entryFDerivMatrix K z (f z)).mulVec (Dynamics.grad H z) +
    (K z).mulVec (coordIncSecondTerm H z (f z))

private noncomputable def cidgAdjointJet2 (K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (H : (Fin m → ℝ) → ℝ) (z : Fin m → ℝ) : Fin m → ℝ :=
  let f := Dynamics.noncanonicalHamiltonianVec K H
  ((1 / 2 : ℝ) • entryFDerivMatrix K z (f z)).mulVec (Dynamics.grad H z) +
    (K z).mulVec (coordIncSecondTermAdjoint H z (f z))

private noncomputable def cidgSymmJet2 (K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (H : (Fin m → ℝ) → ℝ) (z : Fin m → ℝ) : Fin m → ℝ :=
  (1 / 4 : ℝ) • (cidgAdjointJet2 K H z +
    odeSecondCoeff (Dynamics.noncanonicalHamiltonianVec K H) z + cidgForwardJet2 K H z)

private lemma contDiffOn_cidgJets {Ω : Set (Fin m → ℝ)}
    {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {H : (Fin m → ℝ) → ℝ} (hΩ : IsOpen Ω)
    (hK : ∀ i j : Fin m, ContDiffOn ℝ 2 (fun z ↦ K z i j) Ω) (hH : ContDiffOn ℝ 3 H Ω) :
    ContDiffOn ℝ 1 (cidgForwardJet2 K H) Ω ∧ ContDiffOn ℝ 1 (cidgSymmJet2 K H) Ω := by
  let f := Dynamics.noncanonicalHamiltonianVec K H
  have hf2 := contDiffOn_noncanonicalHamiltonianVec hΩ hK hH
  have hf1 : ContDiffOn ℝ 1 f Ω := hf2.of_le (by norm_num)
  have hdK : ContDiffOn ℝ 1
      (fun z ↦ ((1 / 2 : ℝ) • entryFDerivMatrix K z (f z)).mulVec (Dynamics.grad H z)) Ω :=
    contDiffOn_pi.mpr fun i ↦ by
      rw [show (fun z ↦ (((1 / 2 : ℝ) • entryFDerivMatrix K z (f z)).mulVec (Dynamics.grad H z)) i)
          = fun z ↦ ∑ j, ((1 / 2 : ℝ) * fderiv ℝ (fun x ↦ K x i j) z (f z)) *
            Dynamics.partialDeriv j H z from funext fun z ↦ by
              simp [entryFDerivMatrix, Matrix.mulVec, dotProduct]]
      exact ContDiffOn.sum fun j _ ↦
        (contDiffOn_const.mul (((hK i j).fderiv_of_isOpen hΩ (by norm_num)).clm_apply hf1)).mul
          ((contDiffOn_partialDeriv_of_three hΩ hH j).of_le (by norm_num))
  have hterm : ∀ (p : Fin m → Fin m → Prop) [∀ j l, Decidable (p j l)],
      ContDiffOn ℝ 1 (fun z ↦ (K z).mulVec (fun j ↦ fderiv ℝ (Dynamics.partialDeriv j H) z
        (fun l ↦ if p j l then f z l else if l = j then (1 / 2 : ℝ) * f z l else 0))) Ω :=
    fun p _ ↦ contDiffOn_pi.mpr fun i ↦ by
      rw [show (fun z ↦ ((K z).mulVec (fun j ↦ fderiv ℝ (Dynamics.partialDeriv j H) z
          (fun l ↦ if p j l then f z l else if l = j then (1 / 2 : ℝ) * f z l else 0))) i) =
          fun z ↦ ∑ j, K z i j * fderiv ℝ (Dynamics.partialDeriv j H) z
            (fun l ↦ if p j l then f z l else if l = j then (1 / 2 : ℝ) * f z l else 0) from
        funext fun z ↦ by simp [Matrix.mulVec, dotProduct]]
      refine ContDiffOn.sum fun j _ ↦ ((hK i j).of_le (by norm_num)).mul
        (((contDiffOn_partialDeriv_of_three hΩ hH j).fderiv_of_isOpen hΩ
          (by norm_num)).clm_apply (contDiffOn_pi.mpr fun l ↦ ?_))
      split_ifs
      · exact contDiffOn_pi.mp hf1 l
      · exact contDiffOn_const.mul (contDiffOn_pi.mp hf1 l)
      · exact contDiffOn_const
  have hfwd : ContDiffOn ℝ 1 (cidgForwardJet2 K H) Ω := hdK.add (hterm (fun j l ↦ l < j))
  exact ⟨hfwd, (((hdK.add (hterm (fun j l ↦ j < l))).add
    (contDiffOn_odeSecondCoeff hΩ hf2)).add hfwd).const_smul (1 / 4 : ℝ)⟩

private lemma coordIncSecondTerms_props {Ω : Set (Fin m → ℝ)} {c : Fin m → ℝ} {r L_G : ℝ}
    {H : (Fin m → ℝ) → ℝ} (hΩ : IsOpen Ω) (hsub : Metric.closedBall c r ⊆ Ω)
    (hH : ContDiffOn ℝ 3 H Ω) (hLG0 : 0 ≤ L_G)
    (hFG : ∀ x ∈ Metric.closedBall c r, ‖fderiv ℝ (Dynamics.grad H) x‖ ≤ L_G) :
    (∀ z (a : ℝ) δ₁ δ₂, coordIncSecondTerm H z (a • δ₁ + δ₂) =
        a • coordIncSecondTerm H z δ₁ + coordIncSecondTerm H z δ₂ ∧
      coordIncSecondTermAdjoint H z (a • δ₁ + δ₂) =
        a • coordIncSecondTermAdjoint H z δ₁ + coordIncSecondTermAdjoint H z δ₂) ∧
    (∀ z ∈ Metric.closedBall c r, ∀ δ,
      ‖coordIncSecondTerm H z δ‖ ≤ L_G * ‖δ‖ ∧ ‖coordIncSecondTermAdjoint H z δ‖ ≤ L_G * ‖δ‖) := by
  have hgc : ContDiffOn ℝ 2 (Dynamics.grad H) Ω :=
    contDiffOn_pi.mpr (contDiffOn_partialDeriv_of_three hΩ hH)
  have hpd_le : ∀ z ∈ Metric.closedBall c r, ∀ i w,
      ‖fderiv ℝ (Dynamics.partialDeriv i H) z w‖ ≤ L_G * ‖w‖ := fun z hz i w ↦ by
    have hd := (hgc.contDiffAt (hΩ.mem_nhds (hsub hz))).differentiableAt (by norm_num)
    have hp : HasFDerivAt (fun x ↦ Dynamics.grad H x i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ (Dynamics.grad H) z)) z :=
      (hasFDerivAt_apply (𝕜 := ℝ) i (Dynamics.grad H z)).comp z hd.hasFDerivAt
    rw [show Dynamics.partialDeriv i H = fun x ↦ Dynamics.grad H x i from rfl, hp.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    exact (norm_le_pi_norm (fderiv ℝ (Dynamics.grad H) z w) i).trans
      ((ContinuousLinearMap.le_opNorm _ w).trans
        (mul_le_mul_of_nonneg_right (hFG z hz) (norm_nonneg w)))
  have hwt : ∀ (p : Fin m → Fin m → Prop) [∀ i j, Decidable (p i j)] (i : Fin m),
      (∀ (a : ℝ) (δ₁ δ₂ : Fin m → ℝ),
        (fun j ↦ if p i j then (a • δ₁ + δ₂) j else if j = i then (1 / 2 : ℝ) * (a • δ₁ + δ₂) j
          else 0) =
        a • (fun j ↦ if p i j then δ₁ j else if j = i then (1 / 2 : ℝ) * δ₁ j else 0) +
          (fun j ↦ if p i j then δ₂ j else if j = i then (1 / 2 : ℝ) * δ₂ j else 0)) ∧
      (∀ δ : Fin m → ℝ,
        ‖fun j ↦ if p i j then δ j else if j = i then (1 / 2 : ℝ) * δ j else 0‖ ≤ ‖δ‖) :=
    fun p _ i ↦ ⟨fun a δ₁ δ₂ ↦ by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring,
    fun δ ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg δ)).2 fun j ↦ by
      have hδj : |δ j| ≤ ‖δ‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm δ j
      rw [Real.norm_eq_abs]; split_ifs
      · exact hδj
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith [abs_nonneg (δ j)]
      · simp⟩
  refine ⟨fun z a δ₁ δ₂ ↦ ⟨?_, ?_⟩, fun z hz δ ↦ ⟨?_, ?_⟩⟩
  · ext i; rw [coordIncSecondTerm_apply, coordIncWeightForward_def,
      (hwt (fun i j ↦ j < i) i).1 a δ₁ δ₂, map_add, map_smul]; rfl
  · ext i; rw [coordIncSecondTermAdjoint_apply, coordIncWeightAdjoint_def,
      (hwt (fun i j ↦ i < j) i).1 a δ₁ δ₂, map_add, map_smul]; rfl
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hLG0 (norm_nonneg δ))).2 fun i ↦ ?_
    rw [coordIncSecondTerm_apply, coordIncWeightForward_def]
    exact (hpd_le z hz i _).trans (mul_le_mul_of_nonneg_left ((hwt (fun i j ↦ j < i) i).2 δ) hLG0)
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hLG0 (norm_nonneg δ))).2 fun i ↦ ?_
    rw [coordIncSecondTermAdjoint_apply, coordIncWeightAdjoint_def]
    exact (hpd_le z hz i _).trans (mul_le_mul_of_nonneg_left ((hwt (fun i j ↦ i < j) i).2 δ) hLG0)

private lemma singleStep_inc_lip {c : Fin m → ℝ} {r M_G L_G M_K L_K s : ℝ}
    {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {G : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ}
    (hMK0 : 0 ≤ M_K) (hLK0 : 0 ≤ L_K) (hMG0 : 0 ≤ M_G) (hLG0 : 0 ≤ L_G)
    (hMK : ∀ x ∈ Metric.closedBall c r, ∀ v, ‖(K x).mulVec v‖ ≤ M_K * ‖v‖)
    (hLK : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r, ∀ v,
      ‖(K x - K y).mulVec v‖ ≤ L_K * ‖x - y‖ * ‖v‖)
    (hGb : ∀ u' ∈ Metric.closedBall c r, ∀ u ∈ Metric.closedBall c r, ‖G u' u‖ ≤ M_G)
    (hGl : ∀ u₁' ∈ Metric.closedBall c r, ∀ u₁ ∈ Metric.closedBall c r,
      ∀ u₂' ∈ Metric.closedBall c r, ∀ u₂ ∈ Metric.closedBall c r,
      ‖G u₁' u₁ - G u₂' u₂‖ ≤ L_G * max ‖u₁' - u₂'‖ ‖u₁ - u₂‖)
    (hs : |s| * (L_K / 2 * M_G + M_K * L_G) ≤ 1 / 2) {u' u v' v : Fin m → ℝ}
    (hu' : u' ∈ Metric.closedBall c r) (hu : u ∈ Metric.closedBall c r)
    (hv' : v' ∈ Metric.closedBall c r) (hv : v ∈ Metric.closedBall c r)
    (heq_u : u' - u = s • (K ((1 / 2 : ℝ) • (u' + u))).mulVec (G u' u))
    (heq_v : v' - v = s • (K ((1 / 2 : ℝ) • (v' + v))).mulVec (G v' v)) :
    ‖(u' - u) - (v' - v)‖ ≤ |s| * (2 * (L_K * M_G + M_K * L_G)) * ‖u - v‖ := by
  let Δ := (u' - u) - (v' - v); let m_u := (1 / 2 : ℝ) • (u' + u)
  let m_v := (1 / 2 : ℝ) • (v' + v)
  have hmid : ∀ {a b}, a ∈ Metric.closedBall c r → b ∈ Metric.closedBall c r →
      (1 / 2 : ℝ) • (a + b) ∈ Metric.closedBall c r := fun ha hb ↦ by
    simpa only [smul_add] using
      (convex_closedBall c r) ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by ring)
  have hmx : max ‖u' - v'‖ ‖u - v‖ ≤ ‖u - v‖ + ‖Δ‖ :=
    max_le ((show u' - v' = (u - v) + Δ by dsimp only [Δ]; abel) ▸ norm_add_le _ _)
      (le_add_of_nonneg_right (norm_nonneg Δ))
  have hmd : ‖m_u - m_v‖ ≤ ‖u - v‖ + (1 / 2 : ℝ) * ‖Δ‖ := by
    rw [show m_u - m_v = (u - v) + (1 / 2 : ℝ) • Δ by dsimp only [m_u, m_v, Δ]; module]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]))
  have h1 : ‖(K m_u - K m_v).mulVec (G u' u)‖ ≤ L_K * M_G * ‖u - v‖ + L_K / 2 * M_G * ‖Δ‖ := by
    have hK := (hLK m_u (hmid hu' hu) m_v (hmid hv' hv) (G u' u)).trans
      (mul_le_mul_of_nonneg_left (hGb u' hu' u hu) (mul_nonneg hLK0 (norm_nonneg _)))
    linarith [hK.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmd hLK0) hMG0)]
  have h2 : ‖(K m_v).mulVec (G u' u - G v' v)‖ ≤ M_K * L_G * ‖u - v‖ + M_K * L_G * ‖Δ‖ := by
    have hG : ‖(K m_v).mulVec (G u' u - G v' v)‖ ≤ M_K * L_G * max ‖u' - v'‖ ‖u - v‖ :=
      ((hMK m_v (hmid hv' hv) _).trans
        (mul_le_mul_of_nonneg_left (hGl u' hu' u hu v' hv' v hv) hMK0)).trans_eq (by ring)
    linarith [hG.trans (mul_le_mul_of_nonneg_left hmx (mul_nonneg hMK0 hLG0))]
  have hΔ : ‖Δ‖ ≤ |s| * (L_K * M_G + M_K * L_G) * ‖u - v‖ +
      |s| * (L_K / 2 * M_G + M_K * L_G) * ‖Δ‖ := by
    have heq : Δ = s • ((K m_u - K m_v).mulVec (G u' u) + (K m_v).mulVec (G u' u - G v' v)) := by
      dsimp only [Δ, m_u, m_v]
      rw [heq_u, heq_v, ← smul_sub, Matrix.sub_mulVec, Matrix.mulVec_sub]; congr 1; abel
    have hnorm : ‖Δ‖ = |s| * ‖(K m_u - K m_v).mulVec (G u' u) +
        (K m_v).mulVec (G u' u - G v' v)‖ := by rw [heq, norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left ((norm_add_le ((K m_u - K m_v).mulVec (G u' u))
      ((K m_v).mulVec (G u' u - G v' v))).trans (add_le_add h1 h2)) (abs_nonneg s)]
  dsimp only [Δ] at hΔ ⊢
  linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg ((u' - u) - (v' - v)))]

private lemma singleStep_quad_jet {c : Fin m → ℝ} {r M_G L_G M_K L_K C_K C_H s : ℝ}
    {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {H : (Fin m → ℝ) → ℝ}
    {G T₂ : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ} (hMK0 : 0 ≤ M_K) (hLK0 : 0 ≤ L_K)
    (hCK0 : 0 ≤ C_K) (hMG0 : 0 ≤ M_G) (hLG0 : 0 ≤ L_G) (hCH0 : 0 ≤ C_H)
    (hMK : ∀ x ∈ Metric.closedBall c r, ∀ v, ‖(K x).mulVec v‖ ≤ M_K * ‖v‖)
    (hLK : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r, ∀ v,
      ‖(K x - K y).mulVec v‖ ≤ L_K * ‖x - y‖ * ‖v‖)
    (hdK : ∀ x ∈ Metric.closedBall c r, ∀ δ v,
      ‖(entryFDerivMatrix K x δ).mulVec v‖ ≤ L_K * ‖δ‖ * ‖v‖)
    (htayK : ∀ w ∈ Metric.closedBall c r, ∀ z ∈ Metric.closedBall c r, ∀ v,
      ‖(K w - K z - entryFDerivMatrix K z (w - z)).mulVec v‖ ≤ C_K * ‖w - z‖ ^ 2 * ‖v‖)
    (hGd : ∀ z, G z z = Dynamics.grad H z)
    (hGb : ∀ u' ∈ Metric.closedBall c r, ∀ u ∈ Metric.closedBall c r, ‖G u' u‖ ≤ M_G)
    (hGl : ∀ u' ∈ Metric.closedBall c r, ∀ z ∈ Metric.closedBall c r,
      ‖G u' z - G z z‖ ≤ L_G * ‖u' - z‖)
    (hGt : ∀ z' ∈ Metric.closedBall c r, ∀ z ∈ Metric.closedBall c r,
      ‖G z' z - Dynamics.grad H z - T₂ z (z' - z)‖ ≤ C_H * ‖z' - z‖ ^ 2)
    (hTlin : ∀ z (a : ℝ) δ₁ δ₂, T₂ z (a • δ₁ + δ₂) = a • T₂ z δ₁ + T₂ z δ₂)
    (hTb : ∀ z ∈ Metric.closedBall c r, ∀ δ, ‖T₂ z δ‖ ≤ L_G * ‖δ‖) {z' z : Fin m → ℝ}
    (hz' : z' ∈ Metric.closedBall c r) (hz : z ∈ Metric.closedBall c r)
    (heq : z' - z = s • (K ((1 / 2 : ℝ) • (z' + z))).mulVec (G z' z)) :
    let f := Dynamics.noncanonicalHamiltonianVec K H
    let a₂ := ((1 / 2 : ℝ) • entryFDerivMatrix K z (f z)).mulVec (Dynamics.grad H z) +
      (K z).mulVec (T₂ z (f z))
    let B := M_K * M_G; let A := L_K / 2 * M_G + M_K * L_G
    ‖z' - (z + s • f z)‖ ≤ A * B * s ^ 2 ∧
    ‖z' - (z + s • f z + s ^ 2 • a₂)‖ ≤
      ((L_K / 2 * A * B + C_K / 4 * B ^ 2) * M_G +
        M_K * (C_H * B ^ 2 + L_G * A * B) + L_K / 2 * L_G * B ^ 2) * |s| ^ 3 := by
  intro f a₂ B A
  let δ := z' - z; let mid := (1 / 2 : ℝ) • (z' + z); let r₁ := z' - (z + s • f z)
  have hmid : mid ∈ Metric.closedBall c r := by
    simpa only [mid, smul_add] using
      (convex_closedBall c r) hz' hz (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by ring)
  have hδ : ‖δ‖ ≤ B * |s| := by
    dsimp only [δ, B]; rw [heq, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((hMK mid hmid _).trans
      (mul_le_mul_of_nonneg_left (hGb z' hz' z hz) hMK0)) (abs_nonneg s)).trans_eq (by ring)
  have hms : mid - z = (1 / 2 : ℝ) • δ := by dsimp only [mid, δ]; module
  have hmn : ‖mid - z‖ = (1 / 2 : ℝ) * ‖δ‖ := by
    rw [hms, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hr₁ : ‖r₁‖ ≤ A * B * s ^ 2 := by
    have h1 : ‖(K mid - K z).mulVec (G z' z)‖ ≤ L_K / 2 * M_G * ‖δ‖ := by
      have hK := (hLK mid hmid z hz (G z' z)).trans
        (mul_le_mul_of_nonneg_left (hGb z' hz' z hz) (mul_nonneg hLK0 (norm_nonneg _)))
      rw [hmn] at hK; linarith
    have h2 : ‖(K z).mulVec (G z' z - G z z)‖ ≤ M_K * L_G * ‖δ‖ :=
      ((hMK z hz _).trans (mul_le_mul_of_nonneg_left (hGl z' hz' z hz) hMK0)).trans_eq
        (by dsimp only [δ]; ring)
    have hr_eq : r₁ = s • ((K mid - K z).mulVec (G z' z) + (K z).mulVec (G z' z - G z z)) := by
      dsimp only [r₁, f]; rw [show z' - (z + s • Dynamics.noncanonicalHamiltonianVec K H z) =
          (z' - z) - s • (K z).mulVec (Dynamics.grad H z) by
            rw [Dynamics.noncanonicalHamiltonianVec_def]; abel,
        heq, ← hGd z, ← smul_sub, Matrix.sub_mulVec, Matrix.mulVec_sub]; congr 1; abel
    have hsum : ‖(K mid - K z).mulVec (G z' z) + (K z).mulVec (G z' z - G z z)‖ ≤ A * ‖δ‖ := by
      dsimp only [A]
      linarith [norm_add_le ((K mid - K z).mulVec (G z' z)) ((K z).mulVec (G z' z - G z z))]
    rw [hr_eq, norm_smul, Real.norm_eq_abs]
    have hA0 : 0 ≤ A := by dsimp only [A]; positivity
    calc |s| * ‖(K mid - K z).mulVec (G z' z) + (K z).mulVec (G z' z - G z z)‖
        ≤ |s| * (A * ‖δ‖) := mul_le_mul_of_nonneg_left hsum (abs_nonneg s)
      _ ≤ |s| * (A * (B * |s|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ hA0) (abs_nonneg s)
      _ = A * B * s ^ 2 := by rw [show |s| * (A * (B * |s|)) = A * B * |s| ^ 2 by ring, sq_abs]
  refine ⟨hr₁, ?_⟩
  let D₁ : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • entryFDerivMatrix K z (f z)
  have hδ2 : ‖δ‖ ^ 2 ≤ B ^ 2 * s ^ 2 := by
    simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (norm_nonneg δ) hδ 2
  have ht1 : ‖(K mid - K z - s • D₁).mulVec (G z' z)‖ ≤
      (L_K / 2 * A * B + C_K / 4 * B ^ 2) * M_G * s ^ 2 := by
    have hRK : K mid - K z - s • D₁ = (K mid - K z - entryFDerivMatrix K z (mid - z)) +
        entryFDerivMatrix K z ((1 / 2 : ℝ) • r₁) := by
      have hm : entryFDerivMatrix K z (mid - z) =
          s • D₁ + entryFDerivMatrix K z ((1 / 2 : ℝ) • r₁) := by
        ext i j; simp only [entryFDerivMatrix, Matrix.of_apply, D₁, Matrix.add_apply,
          Matrix.smul_apply, hms, show δ = s • f z + r₁ by dsimp only [δ, r₁]; abel, smul_add,
          map_add, map_smul, smul_eq_mul]; ring
      rw [hm]; abel
    have ha1 : ‖(K mid - K z - entryFDerivMatrix K z (mid - z)).mulVec (G z' z)‖ ≤
        C_K / 4 * B ^ 2 * M_G * s ^ 2 := by
      have hk := (htayK mid hmid z hz (G z' z)).trans
        (mul_le_mul_of_nonneg_left (hGb z' hz' z hz) (mul_nonneg hCK0 (sq_nonneg _)))
      rw [hmn] at hk
      have hsq : ((1 / 2 : ℝ) * ‖δ‖) ^ 2 ≤ (1 / 4 : ℝ) * (B ^ 2 * s ^ 2) := by linarith
      linarith [hk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hCK0) hMG0)]
    have ha2 : ‖(entryFDerivMatrix K z ((1 / 2 : ℝ) • r₁)).mulVec (G z' z)‖ ≤
        L_K / 2 * A * B * M_G * s ^ 2 := by
      have hk := (hdK z hz ((1 / 2 : ℝ) • r₁) (G z' z)).trans
        (mul_le_mul_of_nonneg_left (hGb z' hz' z hz) (mul_nonneg hLK0 (norm_nonneg _)))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hk
      linarith [hk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hr₁ (by positivity)) hLK0) hMG0)]
    rw [hRK, Matrix.add_mulVec]; linarith [norm_add_le
      ((K mid - K z - entryFDerivMatrix K z (mid - z)).mulVec (G z' z))
      ((entryFDerivMatrix K z ((1 / 2 : ℝ) • r₁)).mulVec (G z' z))]
  have ht2 : ‖(K z).mulVec (G z' z - Dynamics.grad H z - s • T₂ z (f z))‖ ≤
      M_K * (C_H * B ^ 2 + L_G * A * B) * s ^ 2 := by
    have hRG : G z' z - Dynamics.grad H z - s • T₂ z (f z) =
        (G z' z - Dynamics.grad H z - T₂ z δ) + T₂ z r₁ := by
      rw [show T₂ z δ = s • T₂ z (f z) + T₂ z r₁ by
        rw [show δ = s • f z + r₁ by dsimp only [δ, r₁]; abel, hTlin]]; abel
    have hb1 : ‖G z' z - Dynamics.grad H z - T₂ z δ‖ ≤ C_H * B ^ 2 * s ^ 2 :=
      (hGt z' hz' z hz).trans ((mul_le_mul_of_nonneg_left hδ2 hCH0).trans_eq (by ring))
    have hb2 : ‖T₂ z r₁‖ ≤ L_G * A * B * s ^ 2 :=
      (hTb z hz r₁).trans ((mul_le_mul_of_nonneg_left hr₁ hLG0).trans_eq (by ring))
    have hrg : ‖G z' z - Dynamics.grad H z - s • T₂ z (f z)‖ ≤
        (C_H * B ^ 2 + L_G * A * B) * s ^ 2 := by
      rw [hRG]; linarith [norm_add_le (G z' z - Dynamics.grad H z - T₂ z δ) (T₂ z r₁)]
    exact ((hMK z hz _).trans (mul_le_mul_of_nonneg_left hrg hMK0)).trans_eq (by ring)
  have ht3 : ‖s • D₁.mulVec (G z' z - Dynamics.grad H z)‖ ≤ L_K / 2 * L_G * B ^ 2 * s ^ 2 := by
    have hfz : ‖f z‖ ≤ B := by
      dsimp only [f, B]; rw [Dynamics.noncanonicalHamiltonianVec_def]
      exact (hMK z hz _).trans
        (mul_le_mul_of_nonneg_left (by simpa [hGd] using hGb z hz z hz) hMK0)
    have hgg : ‖G z' z - Dynamics.grad H z‖ ≤ L_G * (B * |s|) := by
      rw [← hGd z]; exact (hGl z' hz' z hz).trans (mul_le_mul_of_nonneg_left hδ hLG0)
    have hd1 : ‖D₁.mulVec (G z' z - Dynamics.grad H z)‖ ≤
        (1 / 2 : ℝ) * (L_K * B * (L_G * B * |s|)) := by
      dsimp only [D₁]; rw [Matrix.smul_mulVec, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (((hdK z hz (f z) _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hfz hLK0) hgg (norm_nonneg _)
          (mul_nonneg hLK0 (by dsimp only [B]; positivity)))).trans_eq (by ring)) (by positivity)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hd1 (abs_nonneg s)).trans_eq (by
      rw [show |s| * ((1 / 2 : ℝ) * (L_K * B * (L_G * B * |s|))) =
        L_K / 2 * L_G * B ^ 2 * |s| ^ 2 by ring, sq_abs])
  have hmain : (K mid).mulVec (G z' z) - f z - s • a₂ =
      (K mid - K z - s • D₁).mulVec (G z' z) +
        (K z).mulVec (G z' z - Dynamics.grad H z - s • T₂ z (f z)) +
        s • D₁.mulVec (G z' z - Dynamics.grad H z) := by
    dsimp only [f, a₂, D₁]; rw [Dynamics.noncanonicalHamiltonianVec_def (J := K) H z]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
      smul_add, smul_sub]; abel
  have hsum : ‖(K mid).mulVec (G z' z) - f z - s • a₂‖ ≤
      ((L_K / 2 * A * B + C_K / 4 * B ^ 2) * M_G +
        M_K * (C_H * B ^ 2 + L_G * A * B) + L_K / 2 * L_G * B ^ 2) * s ^ 2 := by
    rw [hmain]
    linarith [norm_add_le ((K mid - K z - s • D₁).mulVec (G z' z) +
        (K z).mulVec (G z' z - Dynamics.grad H z - s • T₂ z (f z)))
        (s • D₁.mulVec (G z' z - Dynamics.grad H z)),
      norm_add_le ((K mid - K z - s • D₁).mulVec (G z' z))
        ((K z).mulVec (G z' z - Dynamics.grad H z - s • T₂ z (f z)))]
  rw [show z' - (z + s • f z + s ^ 2 • a₂) = s • ((K mid).mulVec (G z' z) - f z - s • a₂) by
      rw [show z' - (z + s • f z + s ^ 2 • a₂) = (z' - z) - s • f z - s • (s • a₂) by
        rw [smul_smul, ← sq]; abel, heq, ← smul_sub, ← smul_sub],
    norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg s)).trans_eq (by rw [← sq_abs s]; ring)

private lemma exists_cidgStepOn_closedBall_three_quarter {Ω : Set (Fin m → ℝ)} {c : Fin m → ℝ}
    {r : ℝ} {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {H : (Fin m → ℝ) → ℝ}
    (hr : 0 < r) (hΩ : IsOpen Ω) (hsub : Metric.closedBall c r ⊆ Ω)
    (hK : ∀ i j : Fin m, ContDiffOn ℝ 2 (fun z ↦ K z i j) Ω) (hH : ContDiffOn ℝ 3 H Ω) :
    let S := Metric.closedBall c r; let B₃ := Metric.closedBall c (3 * r / 4)
    let f := Dynamics.noncanonicalHamiltonianVec K H
    ∃ h₀ > 0, ∃ Λ ≥ 0, ∃ C_lin ≥ 0, ∃ C_jet ≥ 0, ContinuousOn (cidgSymmJet2 K H) Ω ∧
      ∀ h : ℝ, |h| ≤ h₀ →
        (∀ z ∈ B₃,
          (cidgForwardStepOn S K H h z ∈ S ∧
            IsCoordIncStepForward K H h z (cidgForwardStepOn S K H h z) ∧
            (∀ u ∈ S, IsCoordIncStepForward K H h z u → u = cidgForwardStepOn S K H h z) ∧
            ‖cidgForwardStepOn S K H h z - (z + h • f z)‖ ≤ C_lin * h ^ 2) ∧
          (cidgAdjointStepOn S K H h z ∈ S ∧
            IsCoordIncStepAdjoint K H h z (cidgAdjointStepOn S K H h z) ∧
            (∀ u ∈ S, IsCoordIncStepAdjoint K H h z u → u = cidgAdjointStepOn S K H h z) ∧
            ‖cidgAdjointStepOn S K H h z - (z + h • f z)‖ ≤ C_lin * h ^ 2) ∧
          (IsCoordIncStepSymm K H h z (cidgSymmStepOn S K H h z) ∧
            cidgSymmStepOn S K H (-h) (cidgSymmStepOn S K H h z) = z ∧
            dist (cidgSymmStepOn S K H h z) z ≤ r / 8 ∧
            ‖cidgSymmStepOn S K H h z - (z + h • f z + h ^ 2 • cidgSymmJet2 K H z)‖ ≤
              C_jet * |h| ^ 3)) ∧
        (∀ u ∈ B₃, ∀ v ∈ B₃,
          ‖(cidgSymmStepOn S K H h u - u) - (cidgSymmStepOn S K H h v - v)‖ ≤ |h| * Λ * ‖u - v‖ ∧
          ‖cidgSymmStepOn S K H h u - cidgSymmStepOn S K H h v‖ ≤ (1 + |h| * Λ) * ‖u - v‖) := by
  intro S B₃ f
  have hHd : DifferentiableOn ℝ H Ω := hH.differentiableOn (by norm_num)
  have hcpd : ∀ i, ContinuousOn (Dynamics.partialDeriv i H) S :=
    fun i ↦ (contDiffOn_partialDeriv_of_three hΩ hH i).continuousOn.mono hsub
  obtain ⟨M_G, hMG0, L_G, hLG0, hMG, hFG, hLG⟩ := exists_c1_bounds_closedBall hr hΩ hsub
    ((contDiffOn_pi.mpr (contDiffOn_partialDeriv_of_three hΩ hH)).of_le (by norm_num))
  obtain ⟨M_K, hMK0, L_K, hLK0, C_K, hCK0, hMK, hLK, hdK, htayK⟩ :=
    exists_matrix_jet_bounds_closedBall hr hΩ hsub hK
  obtain ⟨C_H, hCH0, htayH⟩ := exists_norm_coordIncDiscreteGrad_sub_secondTerm_le hr hΩ hsub hH
  obtain ⟨hTlin, hTb⟩ := coordIncSecondTerms_props hΩ hsub hH hLG0 hFG
  obtain ⟨hfwd_c1, hsymm_c1⟩ := contDiffOn_cidgJets hΩ hK hH
  obtain ⟨_, _, L_aI, hLaI0, _, _, hLaI⟩ := exists_c1_bounds_closedBall hr hΩ hsub hfwd_c1
  have hf_c2 := contDiffOn_noncanonicalHamiltonianVec hΩ hK hH
  obtain ⟨_, _, L_f, hLf0, _, hFf, _⟩ :=
    exists_c1_bounds_closedBall hr hΩ hsub (hf_c2.of_le (by norm_num))
  obtain ⟨C_f, hCf0, htay_f⟩ := exists_quadratic_taylor_closedBall hr hΩ hsub hf_c2
  let A := L_K / 2 * M_G + M_K * L_G; let B := M_K * M_G
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B := mul_nonneg hMK0 hMG0
  let h₀ := min 1 (min (1 / (2 * (A + 1))) (r / (8 * (B + 1))))
  have hh₀ : 0 < h₀ := by dsimp only [h₀]; positivity
  let Λ₁ := 2 * (L_K * M_G + M_K * L_G); have hΛ₁0 : 0 ≤ Λ₁ := by dsimp only [Λ₁]; positivity
  let Λ := Λ₁ + h₀ * Λ₁ ^ 2 / 4; let C_lin := A * B
  let C_s := (L_K / 2 * A * B + C_K / 4 * B ^ 2) * M_G +
    M_K * (C_H * B ^ 2 + L_G * A * B) + L_K / 2 * L_G * B ^ 2
  have hCs0 : 0 ≤ C_s := by dsimp only [C_s]; positivity
  let C_jet := (2 * C_s + C_f * B ^ 2 + L_f * C_lin + L_aI * B) / 8
  have hθ : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hGb : ∀ u' ∈ S, ∀ u ∈ S, ‖coordIncDiscreteGrad H u' u‖ ≤ M_G :=
    fun _ hu' _ hu ↦ norm_coordIncDiscreteGrad_le hΩ hsub hHd hcpd hMG hu' hu
  have hGl : ∀ u₁' ∈ S, ∀ u₁ ∈ S, ∀ u₂' ∈ S, ∀ u₂ ∈ S,
      ‖coordIncDiscreteGrad H u₁' u₁ - coordIncDiscreteGrad H u₂' u₂‖ ≤
        L_G * max ‖u₁' - u₂'‖ ‖u₁ - u₂‖ :=
    fun _ hu₁' _ hu₁ _ hu₂' _ hu₂ ↦
      norm_coordIncDiscreteGrad_sub_le hΩ hsub hHd hcpd hLG hu₁' hu₁ hu₂' hu₂
  have hfwd_c : ∀ s z, |s| * A ≤ 1 / 2 → dist z c + |s| * M_K * M_G ≤ r →
      cidgForwardStepOn S K H s z ∈ S ∧ IsCoordIncStepForward K H s z (cidgForwardStepOn S K H s z)
      ∧ (∀ u ∈ S, IsCoordIncStepForward K H s z u → u = cidgForwardStepOn S K H s z) ∧
      dist (cidgForwardStepOn S K H s z) z ≤ |s| * M_K * M_G := fun s z hs hz ↦ by
    rw [cidgForwardStepOn_closedBall_eq hr hΩ hsub hHd hcpd hMG hLG hMK hLK hMK0 hLK0 hMG0 hθ
      s hs z hz]
    exact ⟨cidgForwardBallStep_mem_closedBall hr hΩ hsub hHd hcpd hMG hLG hMK hLK hMK0 hLK0 hMG0 hθ
        s hs z hz,
      cidgForwardBallStep_isCoordIncStepForward hr hΩ hsub hHd hcpd hMG hLG hMK hLK hMK0 hLK0 hMG0
        hθ s hs z hz,
      fun u hu hst ↦ eq_cidgForwardBallStep_of_isCoordIncStepForward hr hΩ hsub hHd hcpd hMG hLG
        hMK hLK hMK0 hLK0 hMG0 hθ s hs z hz hu hst,
      dist_cidgForwardBallStep_sub_le hr hΩ hsub hHd hcpd hMG hLG hMK hLK hMK0 hLK0 hMG0 hθ
        s hs z hz⟩
  have hadj_c : ∀ s z, |s| * A ≤ 1 / 2 → dist z c + |s| * M_K * M_G ≤ r →
      cidgAdjointStepOn S K H s z ∈ S ∧ IsCoordIncStepAdjoint K H s z (cidgAdjointStepOn S K H s z)
      ∧ (∀ u ∈ S, IsCoordIncStepAdjoint K H s z u → u = cidgAdjointStepOn S K H s z) ∧
      dist (cidgAdjointStepOn S K H s z) z ≤ |s| * M_K * M_G := fun s z hs hz ↦ by
    rw [cidgAdjointStepOn_closedBall_eq hr hΩ hsub hHd hcpd hMG hLG hMK hLK hMK0 hLK0 hMG0 hθ
      s hs z hz]
    exact ⟨cidgAdjointBallStep_mem_closedBall hr hΩ hsub hHd hcpd hMG hLG hMK hLK hMK0 hLK0 hMG0 hθ
        s hs z hz,
      cidgAdjointBallStep_isCoordIncStepAdjoint hr hΩ hsub hHd hcpd hMG hLG hMK hLK hMK0 hLK0 hMG0
        hθ s hs z hz,
      fun u hu hst ↦ eq_cidgAdjointBallStep_of_isCoordIncStepAdjoint hr hΩ hsub hHd hcpd hMG hLG
        hMK hLK hMK0 hLK0 hMG0 hθ s hs z hz hu hst,
      dist_cidgAdjointBallStep_sub_le hr hΩ hsub hHd hcpd hMG hLG hMK hLK hMK0 hLK0 hMG0 hθ
        s hs z hz⟩
  have hjetF : ∀ s z' z, z' ∈ S → z ∈ S → IsCoordIncStepForward K H s z z' →
      ‖z' - (z + s • f z)‖ ≤ C_lin * s ^ 2 ∧
      ‖z' - (z + s • f z + s ^ 2 • cidgForwardJet2 K H z)‖ ≤ C_s * |s| ^ 3 :=
    fun s z' z hz' hz hst ↦ singleStep_quad_jet hMK0 hLK0 hCK0 hMG0 hLG0 hCH0 hMK hLK hdK htayK
      (coordIncDiscreteGrad_self H) hGb (fun a ha b hb ↦ by simpa using hGl a ha b hb b hb b hb)
      (fun a ha b hb ↦ (htayH a ha b hb).1) (fun u a d1 d2 ↦ (hTlin u a d1 d2).1)
      (fun u hu d ↦ (hTb u hu d).1) hz' hz ((isCoordIncStepForward_iff K H).mp hst)
  have hjetA : ∀ s z' z, z' ∈ S → z ∈ S → IsCoordIncStepAdjoint K H s z z' →
      ‖z' - (z + s • f z)‖ ≤ C_lin * s ^ 2 ∧
      ‖z' - (z + s • f z + s ^ 2 • cidgAdjointJet2 K H z)‖ ≤ C_s * |s| ^ 3 :=
    fun s z' z hz' hz hst ↦ singleStep_quad_jet (G := fun u' u ↦ coordIncDiscreteGrad H u u')
      (T₂ := coordIncSecondTermAdjoint H) hMK0 hLK0 hCK0 hMG0 hLG0 hCH0 hMK hLK hdK htayK
      (coordIncDiscreteGrad_self H) (fun a ha b hb ↦ hGb b hb a ha)
      (fun a ha b hb ↦ by simpa using hGl b hb a ha b hb b hb)
      (fun a ha b hb ↦ (htayH a ha b hb).2) (fun u a d1 d2 ↦ (hTlin u a d1 d2).2)
      (fun u hu d ↦ (hTb u hu d).2) hz' hz ((isCoordIncStepAdjoint_iff K H).mp hst)
  refine ⟨h₀, hh₀, Λ, by positivity, C_lin, mul_nonneg hA0 hB0, C_jet, by positivity,
    hsymm_c1.continuousOn, fun h hh ↦ ?_⟩
  have hh_contr : |h| * A ≤ 1 / 2 := by
    have h1 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hp : 0 < A + 1 := by positivity
    calc |h| * A ≤ |h| * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg h)
      _ ≤ (1 / (2 * (A + 1))) * (A + 1) := mul_le_mul_of_nonneg_right h1 hp.le
      _ = 1 / 2 := by field_simp [hp.ne']
  have hh_disp : |h| * B ≤ r / 8 := by
    have h1 := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hp : 0 < B + 1 := by positivity
    calc |h| * B ≤ |h| * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg h)
      _ ≤ (r / (8 * (B + 1))) * (B + 1) := mul_le_mul_of_nonneg_right h1 hp.le
      _ = r / 8 := by field_simp [hp.ne']
  have hbm : ∀ {z}, z ∈ B₃ → dist z c + 2 * (|h| * M_K * M_G) ≤ r := fun hz ↦ by
    have := Metric.mem_closedBall.mp hz; linarith [show |h| * M_K * M_G = |h| * B by ring]
  have hb1 : ∀ {z}, z ∈ B₃ → dist z c + |h| * M_K * M_G ≤ r :=
    fun hz ↦ by linarith [hbm hz, mul_nonneg (mul_nonneg (abs_nonneg h) hMK0) hMG0]
  let s := h / 2; have hs_contr : |s| * A ≤ 1 / 2 := half_contr_of_contr (by norm_num) hh_contr
  have hhs : |s| = |h| / 2 := by dsimp only [s]; rw [abs_div, abs_two]
  have hhm : ∀ {z}, z ∈ B₃ → dist (cidgAdjointStepOn S K H s z) c + |s| * M_K * M_G ≤ r :=
    fun {z} hz ↦ by
      have h1 := (hadj_c s z hs_contr (half_ball_of_ball hMK0 hMG0 (hb1 hz))).2.2.2
      have hzc := Metric.mem_closedBall.mp hz
      rw [hhs] at h1 ⊢; linarith [dist_triangle (cidgAdjointStepOn S K H s z) z c,
        show |h| * M_K * M_G = |h| * B by ring]
  refine ⟨fun z hz ↦ ?_, fun u hu v hv ↦ ?_⟩
  · have hz1 := hb1 hz; have hzS : z ∈ S := Metric.closedBall_subset_closedBall (by linarith) hz
    obtain ⟨hf1, hf2, hf3, _⟩ := hfwd_c h z hh_contr hz1
    obtain ⟨ha1, ha2, ha3, _⟩ := hadj_c h z hh_contr hz1
    have hsd : dist (cidgSymmStepOn S K H h z) z ≤ r / 8 := by
      rw [cidgSymmStepOn_closedBall_eq hr hΩ hsub hHd hcpd hMG hLG hMK hLK hMK0 hLK0 hMG0 hθ
        h hh_contr z hz1]
      exact (dist_cidgSymmBallStep_sub_le hr hΩ hsub hHd hcpd hMG hLG hMK hLK hMK0 hLK0 hMG0 hθ
        h hh_contr z hz1).trans (by simpa only [B, mul_assoc] using hh_disp)
    let w := cidgAdjointStepOn S K H s z; let z' := cidgForwardStepOn S K H s w
    obtain ⟨hwm, hws, _, hwd⟩ := hadj_c s z hs_contr (half_ball_of_ball hMK0 hMG0 hz1)
    obtain ⟨hz'm, hz's, _, _⟩ := hfwd_c s w hs_contr (hhm hz)
    have hwdn : ‖w - z‖ ≤ B * |s| := by rw [← dist_eq_norm]; exact hwd.trans_eq (by ring)
    have hjw := hjetA s w z hwm hzS hws; have hjz' := hjetF s z' w hz'm hwm hz's
    have hcomp : ‖cidgSymmStepOn S K H h z - (z + h • f z + h ^ 2 • cidgSymmJet2 K H z)‖ ≤
        C_jet * |h| ^ 3 := by
      have hsp : z' - (z + h • f z + h ^ 2 • cidgSymmJet2 K H z) =
          (z' - (w + s • f w + s ^ 2 • cidgForwardJet2 K H w)) +
          (w - (z + s • f z + s ^ 2 • cidgAdjointJet2 K H z)) +
          s • ((f w - (f z + fderiv ℝ f z (w - z))) + fderiv ℝ f z (w - (z + s • f z))) +
          s ^ 2 • (cidgForwardJet2 K H w - cidgForwardJet2 K H z) := by
        dsimp only [s, cidgSymmJet2]; rw [odeSecondCoeff_apply,
          show w - z = s • f z + (w - (z + s • f z)) by abel, map_add, map_smul]; module
      have hfw : ‖s • ((f w - (f z + fderiv ℝ f z (w - z))) +
          fderiv ℝ f z (w - (z + s • f z)))‖ ≤ (C_f * B ^ 2 + L_f * C_lin) * |s| ^ 3 := by
        have hws2 : ‖w - z‖ ^ 2 ≤ B ^ 2 * s ^ 2 := by
          simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hwdn 2
        have ht1 : ‖f w - (f z + fderiv ℝ f z (w - z))‖ ≤ C_f * B ^ 2 * s ^ 2 :=
          (htay_f w hwm z hzS).trans ((mul_le_mul_of_nonneg_left hws2 hCf0).trans_eq (by ring))
        have ht2 : ‖fderiv ℝ f z (w - (z + s • f z))‖ ≤ L_f * C_lin * s ^ 2 :=
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hFf z hzS) hjw.1 (norm_nonneg _) hLf0)).trans_eq (by ring)
        have h12 : ‖(f w - (f z + fderiv ℝ f z (w - z))) + fderiv ℝ f z (w - (z + s • f z))‖ ≤
            (C_f * B ^ 2 + L_f * C_lin) * s ^ 2 := by
          linarith [norm_add_le (f w - (f z + fderiv ℝ f z (w - z)))
            (fderiv ℝ f z (w - (z + s • f z)))]
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left h12 (abs_nonneg s)).trans_eq (by rw [← sq_abs s]; ring)
      have haI : ‖s ^ 2 • (cidgForwardJet2 K H w - cidgForwardJet2 K H z)‖ ≤
          L_aI * B * |s| ^ 3 := by
        rw [norm_smul, Real.norm_eq_abs, abs_pow, sq_abs]
        exact (mul_le_mul_of_nonneg_left ((hLaI w hwm z hzS).trans
          (mul_le_mul_of_nonneg_left hwdn hLaI0)) (sq_nonneg s)).trans_eq
          (by rw [← sq_abs s]; ring)
      have hsc : |s| ^ 3 = |h| ^ 3 / 8 := by rw [hhs, div_pow]; norm_num
      change ‖z' - (z + h • f z + h ^ 2 • cidgSymmJet2 K H z)‖ ≤ _; rw [hsp]
      exact (((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans
        (add_le_add (add_le_add (add_le_add hjz'.2 hjw.2) hfw) haI)).trans_eq
        (by dsimp only [C_jet]; rw [hsc]; ring)
    exact ⟨⟨hf1, hf2, hf3, (hjetF h _ z hf1 hzS hf2).1⟩,
      ⟨ha1, ha2, ha3, (hjetA h _ z ha1 hzS ha2).1⟩,
      cidgSymmStepOn_closedBall_isCoordIncStepSymm hr hΩ hsub hHd hcpd hMG hLG hMK hLK hMK0 hLK0
        hMG0 hθ h hh_contr z hz1,
      cidgSymmStepOn_closedBall_neg_self hr hΩ hsub hHd hcpd hMG hLG hMK hLK hMK0 hLK0 hMG0 hθ
        h hh_contr z (hbm hz), hsd, hcomp⟩
  · let w_u := cidgAdjointStepOn S K H s u; let w_v := cidgAdjointStepOn S K H s v
    obtain ⟨hwum, hwus, _, _⟩ := hadj_c s u hs_contr (half_ball_of_ball hMK0 hMG0 (hb1 hu))
    obtain ⟨hwvm, hwvs, _, _⟩ := hadj_c s v hs_contr (half_ball_of_ball hMK0 hMG0 (hb1 hv))
    let u' := cidgForwardStepOn S K H s w_u; let v' := cidgForwardStepOn S K H s w_v
    obtain ⟨hu'm, hu's, _, _⟩ := hfwd_c s w_u hs_contr (hhm hu)
    obtain ⟨hv'm, hv's, _, _⟩ := hfwd_c s w_v hs_contr (hhm hv)
    have hl1 := singleStep_inc_lip (G := fun a' a ↦ coordIncDiscreteGrad H a a')
      hMK0 hLK0 hMG0 hLG0 hMK hLK (fun a' ha' a ha ↦ hGb a ha a' ha')
      (fun a₁' ha₁' a₁ ha₁ a₂' ha₂' a₂ ha₂ ↦ by
        rw [max_comm]; exact hGl a₁ ha₁ a₁' ha₁' a₂ ha₂ a₂' ha₂')
      hs_contr hwum (Metric.closedBall_subset_closedBall (by linarith) hu) hwvm
      (Metric.closedBall_subset_closedBall (by linarith) hv)
      ((isCoordIncStepAdjoint_iff K H).mp hwus) ((isCoordIncStepAdjoint_iff K H).mp hwvs)
    have hl2 := singleStep_inc_lip hMK0 hLK0 hMG0 hLG0 hMK hLK hGb hGl hs_contr hu'm hwum hv'm hwvm
      ((isCoordIncStepForward_iff K H).mp hu's) ((isCoordIncStepForward_iff K H).mp hv's)
    have hwuv : ‖w_u - w_v‖ ≤ (1 + h₀ * Λ₁ / 2) * ‖u - v‖ := by
      have hsle : |s| ≤ h₀ / 2 := by rw [hhs]; linarith
      have h1 := (show w_u - w_v = (u - v) + ((w_u - u) - (w_v - v)) by abel) ▸ norm_add_le _ _
      linarith [hl1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsle hΛ₁0) (norm_nonneg _))]
    have hinc : ‖(cidgSymmStepOn S K H h u - u) - (cidgSymmStepOn S K H h v - v)‖ ≤
        |h| * Λ * ‖u - v‖ := by
      rw [show (cidgSymmStepOn S K H h u - u) - (cidgSymmStepOn S K H h v - v) =
          ((u' - w_u) - (v' - w_v)) + ((w_u - u) - (w_v - v)) by
            change (u' - u) - (v' - v) = _; abel]
      exact ((norm_add_le _ _).trans (add_le_add
        (hl2.trans (mul_le_mul_of_nonneg_left hwuv (mul_nonneg (abs_nonneg s) hΛ₁0)))
        hl1)).trans_eq (by dsimp only [Λ]; rw [hhs]; ring)
    refine ⟨hinc, ?_⟩
    have hm : cidgSymmStepOn S K H h u - cidgSymmStepOn S K H h v =
        (u - v) + ((cidgSymmStepOn S K H h u - u) - (cidgSymmStepOn S K H h v - v)) := by abel
    exact ((hm ▸ norm_add_le _ _).trans (add_le_add le_rfl hinc)).trans_eq (by ring)

/-- **Smooth Local Ball Well-Posedness, Symmetry, Lipschitz Stability, and Quadratic Jet**. -/
theorem exists_cidgStepOn_closedBall_jet {Ω : Set (Fin m → ℝ)} {c : Fin m → ℝ} {r : ℝ}
    {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {H : (Fin m → ℝ) → ℝ}
    (hr : 0 < r) (hΩ : IsOpen Ω) (hsub : Metric.closedBall c r ⊆ Ω)
    (hK : ∀ i j : Fin m, ContDiffOn ℝ 2 (fun z ↦ K z i j) Ω) (hH : ContDiffOn ℝ 3 H Ω) :
    ∃ h₀ > 0, ∃ Λ ≥ 0, ∃ a_C : (Fin m → ℝ) → Fin m → ℝ, ContinuousOn a_C Ω ∧
      ∃ C_jet ≥ 0, ∀ h : ℝ, |h| ≤ h₀ →
        (∀ z ∈ Metric.closedBall c (r / 2),
          cidgForwardStepOn (Metric.closedBall c r) K H h z ∈ Metric.closedBall c r ∧
          IsCoordIncStepForward K H h z (cidgForwardStepOn (Metric.closedBall c r) K H h z) ∧
          (∀ u ∈ Metric.closedBall c r, IsCoordIncStepForward K H h z u →
            u = cidgForwardStepOn (Metric.closedBall c r) K H h z) ∧
          cidgAdjointStepOn (Metric.closedBall c r) K H h z ∈ Metric.closedBall c r ∧
          IsCoordIncStepAdjoint K H h z (cidgAdjointStepOn (Metric.closedBall c r) K H h z) ∧
          (∀ u ∈ Metric.closedBall c r, IsCoordIncStepAdjoint K H h z u →
            u = cidgAdjointStepOn (Metric.closedBall c r) K H h z) ∧
          IsCoordIncStepSymm K H h z (cidgSymmStepOn (Metric.closedBall c r) K H h z) ∧
          cidgSymmStepOn (Metric.closedBall c r) K H (-h)
            (cidgSymmStepOn (Metric.closedBall c r) K H h z) = z ∧
          ‖cidgSymmStepOn (Metric.closedBall c r) K H h z -
              (z + h • Dynamics.noncanonicalHamiltonianVec K H z + h ^ 2 • a_C z)‖ ≤
            C_jet * |h| ^ 3) ∧
        (∀ u ∈ Metric.closedBall c (r / 2), ∀ v ∈ Metric.closedBall c (r / 2),
          ‖(cidgSymmStepOn (Metric.closedBall c r) K H h u - u) -
              (cidgSymmStepOn (Metric.closedBall c r) K H h v - v)‖ ≤ |h| * Λ * ‖u - v‖ ∧
          ‖cidgSymmStepOn (Metric.closedBall c r) K H h u -
              cidgSymmStepOn (Metric.closedBall c r) K H h v‖ ≤ (1 + |h| * Λ) * ‖u - v‖) := by
  obtain ⟨h₀, hh₀, Λ, hΛ, _, _, C_jet, hCjet, ha, hp⟩ :=
    exists_cidgStepOn_closedBall_three_quarter hr hΩ hsub hK hH
  have hs : Metric.closedBall c (r / 2) ⊆ Metric.closedBall c (3 * r / 4) :=
    Metric.closedBall_subset_closedBall (by linarith)
  refine ⟨h₀, hh₀, Λ, hΛ, cidgSymmJet2 K H, ha, C_jet, hCjet, fun h hh ↦ ⟨fun z hz ↦ ?_,
    fun u hu v hv ↦ (hp h hh).2 u (hs hu) v (hs hv)⟩⟩
  obtain ⟨⟨hf1, hf2, hf3, _⟩, ⟨ha1, ha2, ha3, _⟩, ⟨hs1, hs2, _, hj⟩⟩ := (hp h hh).1 z (hs hz)
  exact ⟨hf1, hf2, hf3, ha1, ha2, ha3, hs1, hs2, hj⟩

/-- Local truncation error bounds for CIDG-I and CIDG-II (order 1) and CIDG-C (order 2). -/
theorem exists_cidgStepOn_local_truncation_le {Ω : Set (Fin m → ℝ)} {y : Fin m → ℝ} {r δ : ℝ}
    {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {H : (Fin m → ℝ) → ℝ} {γ : ℝ → Fin m → ℝ}
    (hΩ : IsOpen Ω) (hK : ∀ i j : Fin m, ContDiffOn ℝ 2 (fun z ↦ K z i j) Ω)
    (hH : ContDiffOn ℝ 3 H Ω) (hy : y ∈ Ω) (hr : 0 < r) (hsub : Metric.closedBall y r ⊆ Ω)
    (hδ : 0 < δ) (hy0 : γ 0 = y) (hγ : ∀ t ∈ Icc (-δ) δ,
      γ t ∈ Ω ∧ HasDerivAt γ (Dynamics.noncanonicalHamiltonianVec K H (γ t)) t) :
    ∃ h₁ > 0, h₁ ≤ δ ∧ ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ h : ℝ, |h| ≤ h₁ →
      ‖cidgForwardStepOn (Metric.closedBall y r) K H h y - γ h‖ ≤ C₁ * h ^ 2 ∧
      ‖cidgAdjointStepOn (Metric.closedBall y r) K H h y - γ h‖ ≤ C₁ * h ^ 2 ∧
      ‖cidgSymmStepOn (Metric.closedBall y r) K H h y - γ h‖ ≤ C₂ * |h| ^ 3 := by
  let f := Dynamics.noncanonicalHamiltonianVec K H
  have hf_c2 := contDiffOn_noncanonicalHamiltonianVec hΩ hK hH
  obtain ⟨h₀, hh₀, Λ, hΛ, C_lin, hClin0, C_jet, hCjet0, ha, hp⟩ :=
    exists_cidgStepOn_closedBall_three_quarter hr hΩ hsub hK hH
  have hγc : ContinuousOn γ (Icc (-δ) δ) := fun t ht ↦ (hγ t ht).2.continuousAt.continuousWithinAt
  obtain ⟨M_f, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_c2.continuousOn.comp hγc fun t ht ↦ (hγ t ht).1)
  have hMf0 : 0 ≤ M_f := (norm_nonneg _).trans (hMf 0 ⟨by linarith, hδ.le⟩)
  let h₁ := min δ (min h₀ ((r / 2) / (M_f + 1)))
  have hh₁ : 0 < h₁ := by dsimp only [h₁]; positivity
  have hh₁δ : h₁ ≤ δ := min_le_left _ _
  have hh₁0 : h₁ ≤ h₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hIsub : Icc (-h₁) h₁ ⊆ Icc (-δ) δ := Icc_subset_Icc (by linarith) hh₁δ
  have hγ₁ : ∀ t ∈ Icc (-h₁) h₁, γ t ∈ Ω ∧ HasDerivAt γ (f (γ t)) t := fun t ht ↦ hγ t (hIsub ht)
  have hab : -h₁ < h₁ := by linarith
  have h01 : (0 : ℝ) ∈ Icc (-h₁) h₁ := ⟨by linarith, hh₁.le⟩
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiffOn_odeSecondCoeff hΩ hf_c2).continuousOn.comp (hγc.mono hIsub)
      fun t ht ↦ (hγ₁ t ht).1)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 h01)
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiffOn_odeSolution_three hΩ hf_c2 hγ₁).continuousOn_iteratedDerivWithin
      le_rfl (uniqueDiffOn_Icc hab))
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 h01)
  have hyb : y ∈ Metric.closedBall y (3 * r / 4) := Metric.mem_closedBall_self (by linarith)
  have hγb : ∀ h, |h| ≤ h₁ → γ h ∈ Metric.closedBall y (3 * r / 4) := fun h hh ↦ by
    have hd := norm_ode_sub_le hh₁ (fun t ht ↦ (hγ₁ t ht).2) (fun t ht ↦ hMf t (hIsub ht)) hh
    have hp0 : 0 < M_f + 1 := by positivity
    have hle : M_f * |h| ≤ r / 2 := calc
      M_f * |h| ≤ (M_f + 1) * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
      _ ≤ (M_f + 1) * ((r / 2) / (M_f + 1)) :=
        mul_le_mul_of_nonneg_left (hh.trans ((min_le_right _ _).trans (min_le_right _ _))) hp0.le
      _ = r / 2 := by field_simp [hp0.ne']
    rw [Metric.mem_closedBall, dist_eq_norm, ← hy0]; linarith
  have hsymm : ∀ h, |h| ≤ h₁ →
      ‖cidgSymmStepOn (Metric.closedBall y r) K H h y - γ h‖ ≤ (C_jet + M₃ / 6) * |h| ^ 3 :=
    norm_sub_ode_le_cubic_of_symmetric hΩ hf_c2 (ha.continuousAt (hΩ.mem_nhds hy))
      hh₁ hCjet0 hy0 hγ₁ hM₃ (fun h hh ↦ ((hp h (hh.trans hh₁0)).1 y hyb).2.2.2.1)
      ⟨Λ, hΛ, fun h hh ↦ by
        have hh0 := hh.trans hh₁0
        have hΦb : cidgSymmStepOn (Metric.closedBall y r) K H h y ∈
            Metric.closedBall y (3 * r / 4) := by
          rw [Metric.mem_closedBall]; linarith [((hp h hh0).1 y hyb).2.2.2.2.1]
        simpa only [abs_neg] using
          ((hp (-h) (by simpa only [abs_neg] using hh0)).2 _ hΦb (γ h) (hγb h hh)).1⟩
      (fun h hh ↦ by
        have hh0 := hh.trans hh₁0; refine ⟨((hp h hh0).1 y hyb).2.2.2.2.2, ?_⟩
        simpa only [abs_neg] using
          ((hp (-h) (by simpa only [abs_neg] using hh0)).1 (γ h) (hγb h hh)).2.2.2.2.2)
  refine ⟨h₁, hh₁, hh₁δ, C_lin + M₂ / 2, by positivity, C_jet + M₃ / 6, by positivity,
    fun h hh ↦ ?_⟩
  have hode := hy0 ▸ norm_ode_sub_taylor_one_le hΩ (hf_c2.of_le (by norm_num)) hh₁ hγ₁ hM₂ hh
  have hlin : ∀ w, ‖w - (y + h • f y)‖ ≤ C_lin * h ^ 2 → ‖w - γ h‖ ≤ (C_lin + M₂ / 2) * h ^ 2 :=
    fun w hw ↦ by
      rw [show w - γ h = (w - (y + h • f y)) - (γ h - (y + h • f y)) by abel]
      exact (norm_sub_le _ _).trans ((add_le_add hw hode).trans_eq (by ring))
  exact ⟨hlin _ ((hp h (hh.trans hh₁0)).1 y hyb).1.2.2.2,
    hlin _ ((hp h (hh.trans hh₁0)).1 y hyb).2.1.2.2.2, hsymm h hh⟩

/-- **Global Second-Order Convergence and Exact Energy Conservation for Symmetric CIDG-C**. -/
theorem exists_cidgSymmStepOn_global_error_le {Ω : Set (Fin m → ℝ)} {c : Fin m → ℝ}
    {r r_in δ T : ℝ} {K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {H : (Fin m → ℝ) → ℝ}
    {γ : ℝ → Fin m → ℝ} (hΩ : IsOpen Ω) (hsub : Metric.closedBall c r ⊆ Ω)
    (hK : ∀ i j : Fin m, ContDiffOn ℝ 2 (fun z ↦ K z i j) Ω) (hH : ContDiffOn ℝ 3 H Ω)
    (hr_in0 : 0 ≤ r_in) (hr_in : r_in < r / 2) (hδ : 0 < δ) (hT : 0 ≤ T)
    (hγ : ∀ t ∈ Icc (-δ) (T + δ),
      γ t ∈ Metric.closedBall c r_in ∧
        HasDerivAt γ (Dynamics.noncanonicalHamiltonianVec K H (γ t)) t) :
    ∃ h_max > 0, ∃ C_glob ≥ 0, ∀ h ∈ Ioc 0 h_max, ∀ n : ℕ, (n : ℝ) * h ≤ T → ∀ k ≤ n,
      (cidgSymmStepOn (Metric.closedBall c r) K H h)^[k] (γ 0) ∈ Metric.closedBall c (r / 2) ∧
      ‖(cidgSymmStepOn (Metric.closedBall c r) K H h)^[k] (γ 0) - γ (k * h)‖ ≤ C_glob * h ^ 2 ∧
      (Dynamics.IsSkewSymmetricOperatorField K →
        H ((cidgSymmStepOn (Metric.closedBall c r) K H h)^[k] (γ 0)) = H (γ 0)) := by
  have hr : 0 < r := by linarith
  let f := Dynamics.noncanonicalHamiltonianVec K H
  let Φ := cidgSymmStepOn (Metric.closedBall c r) K H
  have hf_c2 := contDiffOn_noncanonicalHamiltonianVec hΩ hK hH
  obtain ⟨h₀, hh₀, Λ, hΛ, _, _, C_jet, hCjet0, ha, hp⟩ :=
    exists_cidgStepOn_closedBall_three_quarter hr hΩ hsub hK hH
  obtain ⟨M₃, hM₃⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
    ((((contDiffOn_odeSecondCoeff hΩ hf_c2).fderiv_of_isOpen hΩ
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.clm_apply
      hf_c2.continuousOn).mono hsub)
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ c (Metric.mem_closedBall_self hr.le))
  let h₁ := min δ h₀; have hh₁ : 0 < h₁ := lt_min hδ hh₀
  let C_loc := C_jet + M₃ / 6; have hCloc0 : 0 ≤ C_loc := by positivity
  let C_glob := C_loc * gronwallEnvelope Λ T
  have hCglob0 : 0 ≤ C_glob := mul_nonneg hCloc0 (gronwallEnvelope_nonneg hΛ hT)
  let μ := r / 2 - r_in; have hμ : 0 < μ := sub_pos.mpr hr_in
  let h_max := min 1 (min h₁ (μ / (C_glob + 1)))
  have hhmax : 0 < h_max := by dsimp only [h_max]; positivity
  have hsub_in : Metric.closedBall c r_in ⊆ Metric.closedBall c (3 * r / 4) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hsub_r : Metric.closedBall c r_in ⊆ Metric.closedBall c r :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hloc : ∀ t ∈ Icc 0 T, ∀ h, |h| ≤ h₁ → ‖Φ h (γ t) - γ (t + h)‖ ≤ C_loc * |h| ^ 3 :=
    fun t ht h hh ↦ by
      let γ_t := fun s ↦ γ (t + s)
      have hts : ∀ s ∈ Icc (-h₁) h₁, t + s ∈ Icc (-δ) (T + δ) := fun s hs ↦
        ⟨by linarith [ht.1, hs.1, min_le_left δ h₀], by linarith [ht.2, hs.2, min_le_left δ h₀]⟩
      have hγt : ∀ s ∈ Icc (-h₁) h₁, γ_t s ∈ Ω ∧ HasDerivAt γ_t (f (γ_t s)) s := fun s hs ↦
        ⟨hsub (hsub_r (hγ _ (hts s hs)).1), by
          simpa only [γ_t, Function.comp_def, one_smul] using
            (hγ _ (hts s hs)).2.scomp s ((hasDerivAt_id s).const_add t)⟩
      have hM₃t : ∀ s ∈ Icc (-h₁) h₁, ‖iteratedDerivWithin 3 γ_t (Icc (-h₁) h₁) s‖ ≤ M₃ :=
        fun s hs ↦ (iteratedDerivWithin_three_odeSolution hΩ hf_c2 (by linarith) hγt hs).symm ▸
          hM₃ _ (hsub_r (hγ _ (hts s hs)).1)
      have htI : t ∈ Icc (-δ) (T + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hyt := hsub_in (hγ t htI).1
      exact norm_sub_ode_le_cubic_of_symmetric (γ := γ_t) hΩ hf_c2
        (ha.continuousAt (hΩ.mem_nhds (hsub (hsub_r (hγ t htI).1)))) hh₁ hCjet0 (by simp [γ_t])
        hγt hM₃t (fun s hs ↦ ((hp s (hs.trans (min_le_right δ h₀))).1 (γ t) hyt).2.2.2.1)
        ⟨Λ, hΛ, fun s hs ↦ by
          have hs0 := hs.trans (min_le_right δ h₀)
          have hΦb : Φ s (γ t) ∈ Metric.closedBall c (3 * r / 4) := by
            have hd := ((hp s hs0).1 (γ t) hyt).2.2.2.2.1
            have htc := Metric.mem_closedBall.mp (hγ t htI).1
            rw [Metric.mem_closedBall]; linarith [dist_triangle (Φ s (γ t)) (γ t) c]
          simpa only [abs_neg] using ((hp (-s) (by simpa only [abs_neg] using hs0)).2 _ hΦb _
            (hsub_in (hγ _ (hts s (abs_le.mp hs))).1)).1⟩
        (fun s hs ↦ by
          have hs0 := hs.trans (min_le_right δ h₀)
          refine ⟨((hp s hs0).1 (γ t) hyt).2.2.2.2.2, ?_⟩
          simpa only [abs_neg] using ((hp (-s) (by simpa only [abs_neg] using hs0)).1 _
            (hsub_in (hγ _ (hts s (abs_le.mp hs))).1)).2.2.2.2.2) h hh
  refine ⟨h_max, hhmax, C_glob, hCglob0, fun h hh n hnT k hk ↦ ?_⟩
  have hh1 : h ≤ 1 := hh.2.trans (min_le_left _ _)
  have hhh1 : h ≤ h₁ := hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhh0 : |h| ≤ h₀ := by rw [abs_of_pos hh.1]; exact hhh1.trans (min_le_right δ h₀)
  have hhμ : h ≤ μ / (C_glob + 1) := hh.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmargin : Real.exp (Λ * T) * ‖γ 0 - γ 0‖ + C_loc * h ^ 2 * gronwallEnvelope Λ T ≤
      r / 2 - r_in := by
    rw [sub_self, norm_zero, mul_zero, zero_add]
    have hsq : h ^ 2 ≤ h := by nlinarith [hh.1, hh1]
    have hpos : 0 < C_glob + 1 := by positivity
    calc C_loc * h ^ 2 * gronwallEnvelope Λ T = C_glob * h ^ 2 := by dsimp only [C_glob]; ring
      _ ≤ (C_glob + 1) * h := by nlinarith
      _ ≤ (C_glob + 1) * (μ / (C_glob + 1)) := mul_le_mul_of_nonneg_left hhμ hpos.le
      _ = r / 2 - r_in := by dsimp only [μ]; field_simp [hpos.ne']
  have hhs : Metric.closedBall c (r / 2) ⊆ Metric.closedBall c (3 * r / 4) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hiter := norm_iterate_closedBall_sub_le (Φ := Φ) (γ := γ) (c := c) (y₀ := γ 0)
    (r := r / 2) (r_in := r_in) (p := 2) (n := n) (by linarith) hr_in.le hh.1 hΛ hCloc0 hnT
    (fun t ht ↦ (hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1)
    (fun u hu v hv ↦ by
      simpa only [abs_of_pos hh.1] using
        ((hp h hhh0).2 u (hhs hu) v (hhs (Metric.closedBall_subset_closedBall hr_in.le hv))).2)
    (fun t ht ↦ by
      simpa only [abs_of_pos hh.1, abs_pow] using
        hloc t ⟨ht.1, by linarith [ht.2, hh.1]⟩ h (by rwa [abs_of_pos hh.1]))
    hmargin k hk
  have hkT : (k : ℝ) * h ≤ T :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.1.le).trans hnT
  refine ⟨hiter.1, hiter.2.trans ?_, fun hsk ↦ cidgSymmStepOn_iterate_energy_eq _ H hsk h k (γ 0)⟩
  rw [sub_self, norm_zero, mul_zero, zero_add]
  exact (mul_le_mul_of_nonneg_left (gronwallEnvelope_mono_right hΛ hkT)
    (mul_nonneg hCloc0 (sq_nonneg h))).trans_eq (by dsimp only [C_glob]; ring)

end SmoothOrderAndConvergence

/-! ### Nontrivial 2D Symplectic Harmonic Oscillator Witness -/

section Witnesses

/-- Intended-domain 2D symplectic harmonic oscillator witness (`K ≡ J₂`,
`H(w) = (w₀^2 + w₁^2) / 2`, `γ(t) = (cos t, sin t)` on `Metric.closedBall 0 4`, `T = 1`). -/
theorem exists_cidgSymmStepOn_harmonicOscillator2D_witness :
    let K : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Dynamics.stdSymplecticMatrix2D
    let H : (Fin 2 → ℝ) → ℝ := fun w ↦ (w 0 ^ 2 + w 1 ^ 2) / 2
    let γ : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.cos t, Real.sin t]
    γ 0 ≠ γ 1 ∧
      ∃ h_max > 0, ∃ C_glob ≥ 0, ∀ h ∈ Ioc 0 h_max, ∀ n : ℕ, (n : ℝ) * h ≤ 1 → ∀ k ≤ n,
        (cidgSymmStepOn (Metric.closedBall 0 4) K H h)^[k] (γ 0) ∈ Metric.closedBall 0 2 ∧
        ‖(cidgSymmStepOn (Metric.closedBall 0 4) K H h)^[k] (γ 0) - γ (k * h)‖ ≤
          C_glob * h ^ 2 ∧
        H ((cidgSymmStepOn (Metric.closedBall 0 4) K H h)^[k] (γ 0)) = H (γ 0) := by
  intro K H γ
  have hne : γ 0 ≠ γ 1 := fun heq ↦ by
    have h1 := congrFun heq 1; simp only [γ, Matrix.cons_val_one, Matrix.cons_val_zero,
      Real.sin_zero] at h1
    linarith [Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])]
  have hH_c3 : ContDiffOn ℝ 3 H univ :=
    ((((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2)).div_const 2).contDiffOn
  have hgradH : ∀ w : Fin 2 → ℝ, Dynamics.grad H w = w := fun w ↦ by
    have h0 := (hasFDerivAt_apply (𝕜 := ℝ) 0 w).differentiableAt
    have h1 := (hasFDerivAt_apply (𝕜 := ℝ) 1 w).differentiableAt
    ext i; rw [Dynamics.grad_apply, show H = fun y ↦ (1 / 2 : ℝ) * (y 0 * y 0 + y 1 * y 1) from
        funext fun y ↦ by dsimp only [H]; ring,
      Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_add i (h0.fun_mul h0) (h1.fun_mul h1),
      Dynamics.partialDeriv_mul i h0 h0, Dynamics.partialDeriv_mul i h1 h1]
    fin_cases i <;> simp only [Fin.reduceFinMk]
    · rw [Dynamics.partialDeriv_coord_self 0 w,
        Dynamics.partialDeriv_coord_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1) w]; ring
    · rw [Dynamics.partialDeriv_coord_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0) w,
        Dynamics.partialDeriv_coord_self 1 w]; ring
  have hγ_ode : ∀ t ∈ Icc (-1 : ℝ) (1 + 1),
      γ t ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1 ∧
        HasDerivAt γ (Dynamics.noncanonicalHamiltonianVec K H (γ t)) t := fun t _ ↦ by
    refine ⟨?_, hasDerivAt_pi.mpr fun i ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
        fin_cases i <;> simp [γ, Real.abs_cos_le_one, Real.abs_sin_le_one]
    · rw [Dynamics.noncanonicalHamiltonianVec_apply, hgradH]
      fin_cases i <;> simp only [Fin.reduceFinMk]
      · simpa [γ, K, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Dynamics.stdSymplecticMatrix2D_apply] using Real.hasDerivAt_cos t
      · simpa [γ, K, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Dynamics.stdSymplecticMatrix2D_apply] using Real.hasDerivAt_sin t
  obtain ⟨h_max, hhmax, C_glob, hCglob, hconv⟩ :=
    exists_cidgSymmStepOn_global_error_le (K := K) isOpen_univ (subset_univ _)
      (fun _ _ ↦ contDiffOn_const) hH_c3 zero_le_one (by norm_num : (1 : ℝ) < 4 / 2)
      zero_lt_one zero_le_one hγ_ode
  refine ⟨hne, h_max, hhmax, C_glob, hCglob, fun h hh n hn k hk ↦ ?_⟩
  obtain ⟨hball, herr, henergy⟩ := hconv h hh n hn k hk
  exact ⟨by simpa only [show (4 : ℝ) / 2 = 2 by norm_num] using hball, herr,
    henergy (fun _ ↦ Dynamics.stdSymplecticMatrix2D_transpose)⟩

end Witnesses

end NumericalAnalysis
