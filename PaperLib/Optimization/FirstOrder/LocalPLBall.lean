/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Optimization.FirstOrder.DescentRecurrence
import PaperLib.Optimization.FirstOrder.PolyakStepsize
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Field.GeomSum
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.ODE.Gronwall

/-!
# Local Polyak–Łojasiewicz Convergence for Gradient Flow and Gradient Descent

Local Polyak–Łojasiewicz (PŁ) convergence theory on closed Euclidean balls around an initialization
for smooth non-negative objectives `F : E → ℝ` on proper real inner product spaces (following
Chatterjee's local PŁ trapping method and its discrete-time gradient descent counterpart):

1. **Smoothness of gradients on open domains**: `Optimization.contDiffOn_gradient` extracts
   `ContDiffOn ℝ m (∇ F) U` from `ContDiffOn ℝ (m + 1) F U` on an open subset `U ⊆ E`.
2. **Continuous-time local PŁ convergence (Chatterjee's method)**:
   - `Optimization.localPolyakLojasiewicz_gradientFlow_of_trajectory`: along any solution `φ` of
     `φ' = -∇ F ∘ φ` on `[0, ∞)` remaining in `closedBall x₀ r` where `F ≥ 0` and
     `α * F x ≤ ‖∇ F x‖ ^ 2`, we have `F (φ t) ≤ F x₀ * Real.exp (-α * t)`, convergence to a
     limit `xStar ∈ closedBall x₀ r` with `F xStar = 0`, and
     `‖φ t - xStar‖ ≤ r * Real.exp (-α * t / 2)` when `4 * F x₀ ≤ r ^ 2 * α`.
   - `Optimization.localPolyakLojasiewicz_gradientFlow_of_conserved`: general invariant-predicate
     formulation where `P : E → Prop` holds along finite-horizon trajectories in `ball x₀ (2 * r)`
     starting at `x₀` and the local PŁ bound `α * F x ≤ ‖∇ F x‖ ^ 2` holds on
     `closedBall x₀ r ∩ {x | P x}`.
   - `Optimization.localPolyakLojasiewicz_gradientFlow`: global existence, uniqueness, ball
     trapping, exponential objective decay, and exponential trajectory convergence for `C²`
     objectives on `Metric.ball x₀ (2 * r)` when `4 * F x₀ ≤ r ^ 2 * α` (including the stationary
     boundary case `F x₀ = 0`).
   - `Optimization.localPolyakLojasiewicz_gradientFlow_sInf`: infimum-ratio formulation matching
     the canonical local PŁ ratio `sInf { ‖∇ F x‖ ^ 2 / F x | x ∈ closedBall x₀ r ∧ F x ≠ 0 }`.
   - `Optimization.localPolyakLojasiewicz_gradientFlow_on_invariant`: closed-subspace invariant
     refinement where `∇ F x ∈ V` on `ball x₀ (2 * r)` and the local PŁ lower bound holds on
     `closedBall x₀ r ∩ (x₀ +ᵥ V)`.
3. **Discrete-time local PŁ convergence for gradient descent**:
   - `Optimization.localPolyakLojasiewicz_gradientDescent_of_lipschitz`: under local smoothness
     `‖∇ F x - ∇ F y‖ ≤ L * ‖x - y‖` on `closedBall x₀ (2 * r)` and `16 * F x₀ ≤ r ^ 2 * α`, for
     every stepsize `0 < η` satisfying `η ≤ 1 / L`, `η * G ≤ r`, and `η * α ≤ 2`, the iterates
     `x_{k+1} = x_k - η • ∇ F x_k` remain in `closedBall x₀ r`, decay geometrically
     `F (x_k) ≤ (1 - η * α / 2) ^ k * F x₀`, and converge to `xStar ∈ closedBall x₀ r` with
     `F xStar = 0`.
   - `Optimization.localPolyakLojasiewicz_gradientDescent`: `C²`-neighborhood existence of `η₀ > 0`
     yielding the same conclusions for all `η ∈ Set.Ioo 0 η₀`.
4. **Non-vacuity and sharpness witnesses**: quadratic decay witnesses for gradient flow and
   gradient descent together with an explicit non-convex escape counterexample showing that the
   radius condition `4 * F x₀ ≤ r ^ 2 * α` cannot be dropped.

## Main declarations

- `Optimization.contDiffOn_gradient`
- `Optimization.localPolyakLojasiewicz_gradientFlow_of_trajectory`
- `Optimization.localPolyakLojasiewicz_gradientFlow_of_conserved`
- `Optimization.localPolyakLojasiewicz_gradientFlow`
- `Optimization.localPolyakLojasiewicz_gradientFlow_sInf`
- `Optimization.localPolyakLojasiewicz_gradientFlow_on_invariant`
- `Optimization.localPolyakLojasiewicz_gradientDescent_of_lipschitz`
- `Optimization.localPolyakLojasiewicz_gradientDescent`
- `Optimization.localPolyakLojasiewicz_gradientFlow_witness`
- `Optimization.not_localPolyakLojasiewicz_without_radius_witness`
- `Optimization.localPolyakLojasiewicz_gradientDescent_witness`

## References

* Dhiraj Patel, Anton Savostianov, Michael T. Schaub, *Convergence of gradient based training
  for linear Graph Neural Networks*, arXiv:2501.14440 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Real Set Topology
open scoped ContDiff Gradient NNReal RealInnerProductSpace

namespace Optimization

section SmoothGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a real Hilbert space, if `F : E → ℝ` is `C^{m+1}` on an open set `U`, then its gradient
`∇ F : E → E` is `C^m` on `U`. -/
theorem contDiffOn_gradient [CompleteSpace E] {m n : ℕ∞ω} {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF : ContDiffOn ℝ n F U) (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (∇ F) U := by
  have hfderiv : ContDiffOn ℝ m (fderiv ℝ F) U := hF.fderiv_of_isOpen hU hmn
  have hcomp : ContDiffOn ℝ m (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ F x)) U :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn hfderiv
  exact hcomp.congr fun x _ ↦ rfl

end SmoothGradient

section GradientFlowHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma deriv_comp_gradient {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF : ContDiffOn ℝ 2 F U) {φ : ℝ → E} {t : ℝ} {s : Set ℝ}
    (htU : φ t ∈ U) (hφ : HasDerivWithinAt φ (-∇ F (φ t)) s t) :
    HasDerivWithinAt (fun τ ↦ F (φ τ)) (-‖∇ F (φ t)‖ ^ 2) s t := by
  have hdiffF : DifferentiableAt ℝ F (φ t) :=
    (hF.differentiableOn (by decide)).differentiableAt (hU.mem_nhds htU)
  have hcomp := hdiffF.hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt t hφ
  refine hcomp.congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]

private lemma exists_zero_or_all_pos_on_Icc {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hnn : ∀ t ∈ Icc a b, 0 ≤ g t) (hga : 0 < g a) :
    (∀ t ∈ Icc a b, 0 < g t) ∨ ∃ t₀ ∈ Ioc a b, g t₀ = 0 ∧ ∀ s ∈ Ico a t₀, 0 < g s := by
  by_cases hall : ∀ t ∈ Icc a b, 0 < g t
  · exact Or.inl hall
  · right
    push Not at hall
    rcases hall with ⟨t₁, ht₁, hgt₁⟩
    let Z : Set ℝ := {t ∈ Icc a b | g t ≤ 0}
    have hZ_closed : IsClosed Z := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let t₀ := sInf Z
    have hmem : t₀ ∈ Z := hZ_closed.csInf_mem ⟨t₁, ht₁, hgt₁⟩ ⟨a, fun _ h ↦ h.1.1⟩
    have hat₀ : a < t₀ := lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2])
    have hpos_before : ∀ s ∈ Ico a t₀, 0 < g s := fun s hs ↦ by
      by_contra hnot
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
    exact ⟨t₀, ⟨hat₀, hmem.1.2⟩, le_antisymm hmem.2 (hnn t₀ hmem.1), hpos_before⟩

private lemma norm_sub_le_sqrt_sub_sqrt_of_pos {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF : ContDiffOn ℝ 2 F U) {α : ℝ} (hα : 0 < α) {φ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hmemU : ∀ t ∈ Icc a b, φ t ∈ U)
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt φ (-∇ F (φ t)) (Ici t) t)
    (hcont : ContinuousOn φ (Icc a b))
    (hpl : ∀ t ∈ Icc a b, α * F (φ t) ≤ ‖∇ F (φ t)‖ ^ 2)
    (hpos : ∀ t ∈ Icc a b, 0 < F (φ t)) :
    ‖φ b - φ a‖ ≤ (2 / Real.sqrt α) * (Real.sqrt (F (φ a)) - Real.sqrt (F (φ b))) := by
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  let d : ℝ → ℝ := fun t ↦ ‖φ t - φ a‖
  let B : ℝ → ℝ := fun t ↦ (2 / Real.sqrt α) * (Real.sqrt (F (φ a)) - Real.sqrt (F (φ t)))
  have hd_cont : ContinuousOn d (Icc a b) := (hcont.sub continuousOn_const).norm
  have hF_cont : ContinuousOn (fun t ↦ F (φ t)) (Icc a b) :=
    (hF.continuousOn).comp hcont (fun t ht ↦ hmemU t ht)
  have hB_cont : ContinuousOn B (Icc a b) :=
    continuousOn_const.mul (continuousOn_const.sub hF_cont.sqrt)
  have hd_slope : ∀ t ∈ Ico a b, ∀ r : ℝ,
      ‖∇ F (φ t)‖ < r → ∃ᶠ z in 𝓝[>] t, slope d t z < r := by
    intro t ht r hr
    have hdt : HasDerivWithinAt (fun τ ↦ φ τ - φ a) (-∇ F (φ t)) (Ici t) t :=
      (hderiv t ht).sub_const (φ a)
    have hnorm := hdt.liminf_right_slope_norm_le (x := t) (r := r) (by simpa using hr)
    refine hnorm.mp (Eventually.of_forall fun z hz ↦ ?_)
    simpa [d, slope] using hz
  have hB_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt B (‖∇ F (φ t)‖ ^ 2 /
      (Real.sqrt α * Real.sqrt (F (φ t)))) (Ici t) t := by
    intro t ht
    have ht_icc : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hF_d : HasDerivWithinAt (fun τ ↦ F (φ τ)) (-‖∇ F (φ t)‖ ^ 2) (Ici t) t :=
      deriv_comp_gradient hU hF (hmemU t ht_icc) (hderiv t ht)
    have hsq_d : HasDerivWithinAt (fun τ ↦ Real.sqrt (F (φ τ)))
        ((-‖∇ F (φ t)‖ ^ 2) / (2 * Real.sqrt (F (φ t)))) (Ici t) t := by
      have hs := (hasDerivAt_sqrt (hpos t ht_icc).ne').comp_hasDerivWithinAt t hF_d
      refine hs.congr_deriv ?_
      ring
    have hB_d := (hsq_d.const_sub (Real.sqrt (F (φ a)))).const_mul (2 / Real.sqrt α)
    refine hB_d.congr_deriv ?_
    have hsq_pos : Real.sqrt (F (φ t)) ≠ 0 := (Real.sqrt_pos.mpr (hpos t ht_icc)).ne'
    field_simp [hsα.ne', hsq_pos]
  have hbound : ∀ t ∈ Ico a b, ∀ r : ℝ,
      ‖∇ F (φ t)‖ ^ 2 / (Real.sqrt α * Real.sqrt (F (φ t))) < r →
      ∃ᶠ z in 𝓝[>] t, slope d t z < r := by
    intro t ht r hr
    have ht_icc : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hgrad_le : ‖∇ F (φ t)‖ ≤ ‖∇ F (φ t)‖ ^ 2 / (Real.sqrt α * Real.sqrt (F (φ t))) := by
      have hsq : Real.sqrt α * Real.sqrt (F (φ t)) ≤ ‖∇ F (φ t)‖ := by
        rw [← Real.sqrt_mul hα.le]
        exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by simpa [sq] using hpl t ht_icc⟩
      have hden_pos : 0 < Real.sqrt α * Real.sqrt (F (φ t)) :=
        mul_pos hsα (Real.sqrt_pos.mpr (hpos t ht_icc))
      rw [le_div_iff₀ hden_pos, sq]
      exact mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
    exact hd_slope t ht r (lt_of_le_of_lt hgrad_le hr)
  have ha_le : d a ≤ B a := by simp [d, B]
  simpa [d, B] using image_le_of_liminf_slope_right_le_deriv_boundary hd_cont ha_le hB_cont
    hB_deriv hbound (right_mem_Icc.mpr hab)

private lemma norm_sub_le_sqrt_sub_sqrt_of_pos_at_left {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF : ContDiffOn ℝ 2 F U) {α : ℝ} (hα : 0 < α) {φ : ℝ → E} {a t₀ : ℝ} (hat₀ : a < t₀)
    (hmemU : ∀ t ∈ Icc a t₀, φ t ∈ U)
    (hderiv : ∀ t ∈ Ico a t₀, HasDerivWithinAt φ (-∇ F (φ t)) (Ici t) t)
    (hcont : ContinuousOn φ (Icc a t₀))
    (hpl : ∀ t ∈ Icc a t₀, α * F (φ t) ≤ ‖∇ F (φ t)‖ ^ 2)
    (hpos : ∀ t ∈ Ico a t₀, 0 < F (φ t)) :
    ‖φ t₀ - φ a‖ ≤ (2 / Real.sqrt α) * Real.sqrt (F (φ a)) := by
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hle_c : ∀ c ∈ Ioo a t₀,
      ‖φ c - φ a‖ ≤ (2 / Real.sqrt α) * Real.sqrt (F (φ a)) := fun c hc ↦ by
    have hsub : Icc a c ⊆ Icc a t₀ := Icc_subset_Icc_right hc.2.le
    have hbound := norm_sub_le_sqrt_sub_sqrt_of_pos hU hF hα hc.1.le
      (fun t ht ↦ hmemU t (hsub ht))
      (fun t ht ↦ hderiv t ⟨ht.1, lt_trans ht.2 hc.2⟩)
      (hcont.mono hsub)
      (fun t ht ↦ hpl t (hsub ht))
      (fun t ht ↦ hpos t ⟨ht.1, lt_of_le_of_lt ht.2 hc.2⟩)
    have hsq_nn : 0 ≤ Real.sqrt (F (φ c)) := Real.sqrt_nonneg _
    have hle_diff : Real.sqrt (F (φ a)) - Real.sqrt (F (φ c)) ≤ Real.sqrt (F (φ a)) := by
      linarith
    exact hbound.trans (mul_le_mul_of_nonneg_left hle_diff (by positivity))
  have htend : Tendsto (fun c ↦ ‖φ c - φ a‖) (𝓝[<] t₀) (𝓝 ‖φ t₀ - φ a‖) := by
    have hcont_t₀ : ContinuousWithinAt (fun c ↦ ‖φ c - φ a‖) (Icc a t₀) t₀ :=
      ((hcont t₀ (right_mem_Icc.mpr hat₀.le)).sub continuousWithinAt_const).norm
    exact hcont_t₀.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hat₀)
      fun _ h ↦ ⟨h.1.le, h.2.le⟩))
  exact le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsLT hat₀) hle_c)

private lemma gradient_eq_zero_of_isMin_on_open {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    {x : E} (hxU : x ∈ U) (hdiff : DifferentiableAt ℝ F x) (hmin : ∀ y ∈ U, F x ≤ F y) :
    ∇ F x = 0 := by
  have hloc : IsLocalMin F x :=
    Eventually.mono (hU.mem_nhds hxU) fun y hy ↦ hmin y hy
  have hf0 := hloc.hasFDerivAt_eq_zero hdiff.hasFDerivAt
  rwa [TauCeti.gradient_eq_zero_iff]

private lemma const_of_nonneg_deriv_nonpos_on_Icc {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF : ContDiffOn ℝ 2 F U) {φ : ℝ → E} {a b : ℝ}
    (hmemU : ∀ t ∈ Icc a b, φ t ∈ U)
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt φ (-∇ F (φ t)) (Ici t) t)
    (hcont : ContinuousOn φ (Icc a b))
    (hF_nn : ∀ x ∈ U, 0 ≤ F x) (hFa : F (φ a) ≤ 0) :
    (∀ t ∈ Icc a b, F (φ t) = 0) ∧ (∀ t ∈ Icc a b, φ t = φ a) := by
  have hF_cont : ContinuousOn (fun t ↦ F (φ t)) (Icc a b) :=
    (hF.continuousOn).comp hcont (fun t ht ↦ hmemU t ht)
  have hF_deriv : ∀ t ∈ Ico a b,
      HasDerivWithinAt (fun τ ↦ F (φ τ)) (-‖∇ F (φ t)‖ ^ 2) (Ici t) t := fun t ht ↦
    deriv_comp_gradient hU hF (hmemU t (Ico_subset_Icc_self ht)) (hderiv t ht)
  have hF_zero : ∀ t ∈ Icc a b, F (φ t) = 0 := fun t ht ↦ by
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hF_cont hF_deriv
      (fun s _ ↦ by rw [neg_zero, zero_mul, neg_nonpos]; exact sq_nonneg _) ht
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
    exact le_antisymm (hle.trans hFa) (hF_nn (φ t) (hmemU t ht))
  have hgrad_zero : ∀ t ∈ Ico a b, ∇ F (φ t) = 0 := fun t ht ↦ by
    have ht_icc := Ico_subset_Icc_self ht
    have hdiff : DifferentiableAt ℝ F (φ t) :=
      (hF.differentiableOn (by decide)).differentiableAt (hU.mem_nhds (hmemU t ht_icc))
    exact gradient_eq_zero_of_isMin_on_open hU (hmemU t ht_icc) hdiff fun y hy ↦ by
      rw [hF_zero t ht_icc]; exact hF_nn y hy
  have hnorm_zero : ∀ t ∈ Icc a b, ‖φ t - φ a‖ = 0 := fun t ht ↦ by
    let d : ℝ → ℝ := fun τ ↦ ‖φ τ - φ a‖
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hd_cont : ContinuousOn d (Icc a t) :=
      ((hcont.mono hsub).sub continuousOn_const).norm
    have hB_deriv : ∀ s ∈ Ico a t, HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ici s) s :=
      fun _ _ ↦ hasDerivWithinAt_const _ _ _
    have hbound : ∀ s ∈ Ico a t, ∀ r : ℝ, (0 : ℝ) < r → ∃ᶠ z in 𝓝[>] s, slope d s z < r := by
      intro s hs r hr
      have hs_ico : s ∈ Ico a b := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hdt : HasDerivWithinAt (fun τ ↦ φ τ - φ a) (-∇ F (φ s)) (Ici s) s :=
        (hderiv s hs_ico).sub_const (φ a)
      rw [hgrad_zero s hs_ico, neg_zero] at hdt
      have hnorm := hdt.liminf_right_slope_norm_le (x := s) (r := r) (by simpa using hr)
      refine hnorm.mp (Eventually.of_forall fun z hz ↦ ?_)
      simpa [d, slope] using hz
    have hle := image_le_of_liminf_slope_right_le_deriv_boundary hd_cont (by simp [d])
      continuousOn_const hB_deriv hbound (right_mem_Icc.mpr ht.1)
    exact le_antisymm hle (norm_nonneg _)
  refine ⟨hF_zero, fun t ht ↦ sub_eq_zero.mp (norm_eq_zero.mp (hnorm_zero t ht))⟩

private lemma norm_sub_le_sqrt_sub_sqrt_of_nonneg_Icc {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF : ContDiffOn ℝ 2 F U) {α : ℝ} (hα : 0 < α) {φ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hmemU : ∀ t ∈ Icc a b, φ t ∈ U)
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt φ (-∇ F (φ t)) (Ici t) t)
    (hcont : ContinuousOn φ (Icc a b))
    (hF_nn : ∀ x ∈ U, 0 ≤ F x)
    (hpl : ∀ t ∈ Icc a b, α * F (φ t) ≤ ‖∇ F (φ t)‖ ^ 2) :
    ‖φ b - φ a‖ ≤ (2 / Real.sqrt α) * (Real.sqrt (F (φ a)) - Real.sqrt (F (φ b))) := by
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rcases (hF_nn (φ a) (hmemU a ⟨le_rfl, hab⟩)).eq_or_lt with hFa0 | hFa_pos
  · obtain ⟨hFz, hφeq⟩ := const_of_nonneg_deriv_nonpos_on_Icc hU hF hmemU hderiv hcont
      hF_nn hFa0.symm.le
    rw [hFz b ⟨hab, le_rfl⟩, hFz a ⟨le_rfl, hab⟩, hφeq b ⟨hab, le_rfl⟩,
      sub_self, norm_zero, sub_self, mul_zero]
  · have hF_cont : ContinuousOn (fun t ↦ F (φ t)) (Icc a b) :=
      (hF.continuousOn).comp hcont (fun t ht ↦ hmemU t ht)
    rcases exists_zero_or_all_pos_on_Icc hF_cont (fun t ht ↦ hF_nn (φ t) (hmemU t ht)) hFa_pos
      with hall_pos | ⟨t₀, ht₀, hFt₀, hpos_before⟩
    · exact norm_sub_le_sqrt_sub_sqrt_of_pos hU hF hα hab hmemU hderiv hcont hpl hall_pos
    · have hsub₁ : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
      have hpart₁ : ‖φ t₀ - φ a‖ ≤ (2 / Real.sqrt α) * Real.sqrt (F (φ a)) :=
        norm_sub_le_sqrt_sub_sqrt_of_pos_at_left hU hF hα ht₀.1
          (fun t ht ↦ hmemU t (hsub₁ ht))
          (fun t ht ↦ hderiv t ⟨ht.1, ht.2.trans_le ht₀.2⟩)
          (hcont.mono hsub₁)
          (fun t ht ↦ hpl t (hsub₁ ht))
          hpos_before
      have hsub₂ : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1.le
      obtain ⟨hFz₂, hφeq₂⟩ := const_of_nonneg_deriv_nonpos_on_Icc hU hF
        (fun t ht ↦ hmemU t (hsub₂ ht))
        (fun t ht ↦ hderiv t ⟨ht₀.1.le.trans ht.1, ht.2⟩)
        (hcont.mono hsub₂)
        hF_nn hFt₀.le
      rw [hFz₂ b ⟨ht₀.2, le_rfl⟩, hφeq₂ b ⟨ht₀.2, le_rfl⟩, Real.sqrt_zero, sub_zero]
      exact hpart₁

end GradientFlowHelpers

section GradientFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma localPolyakLojasiewicz_gradientFlow_of_trajectory_pred {F : E → ℝ} {U : Set E}
    (hU : IsOpen U) {x₀ : E} {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (hKU : closedBall x₀ r ⊆ U)
    (hF_smooth : ContDiffOn ℝ 2 F U) (hF_nn : ∀ x ∈ U, 0 ≤ F x) (P : E → Prop)
    (hpl : ∀ x ∈ closedBall x₀ r, P x → α * F x ≤ ‖∇ F x‖ ^ 2) {φ : ℝ → E} (hφ₀ : φ 0 = x₀)
    (hφ_ball : ∀ t ∈ Ici (0 : ℝ), φ t ∈ closedBall x₀ r)
    (hφ_P : ∀ t ∈ Ici (0 : ℝ), P (φ t))
    (hφ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (-∇ F (φ t)) (Ici 0) t) :
    (∀ t ≥ (0 : ℝ), F (φ t) ≤ F x₀ * Real.exp (-α * t)) ∧
    ∃ xStar ∈ closedBall x₀ r, F xStar = 0 ∧ Tendsto φ atTop (𝓝 xStar) ∧
      (4 * F x₀ ≤ r ^ 2 * α → ∀ t ≥ (0 : ℝ), ‖φ t - xStar‖ ≤ r * Real.exp (-α * t / 2)) := by
  have hφ_cont : ContinuousOn φ (Ici 0) := fun t ht ↦ (hφ_deriv t ht).continuousWithinAt
  have hF_cont : ContinuousOn (fun t ↦ F (φ t)) (Ici 0) :=
    (hF_smooth.continuousOn).comp hφ_cont (fun t ht ↦ hKU (hφ_ball t ht))
  have hF_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ F (φ τ)) (-‖∇ F (φ s)‖ ^ 2) (Ici s) s := fun s hs ↦
    deriv_comp_gradient hU hF_smooth (hKU (hφ_ball s hs))
      ((hφ_deriv s hs).mono (Ici_subset_Ici.mpr hs))
  have hF_decay : ∀ t ≥ (0 : ℝ), F (φ t) ≤ F x₀ * Real.exp (-α * t) := by
    intro t ht
    have hbound := TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := α) hF_cont hF_deriv
      (fun s hs ↦ by linarith [hpl (φ s) (hφ_ball s hs) (hφ_P s hs)]) ht
    simpa [hφ₀, sub_zero] using hbound
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hseg : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      ‖φ t - φ s‖ ≤ (2 / Real.sqrt α) * Real.sqrt (F x₀) * Real.exp (-α * s / 2) := by
    intro s t hs hst
    have hsub : Icc s t ⊆ Ici (0 : ℝ) := fun τ hτ ↦ hs.trans hτ.1
    have hbound := norm_sub_le_sqrt_sub_sqrt_of_nonneg_Icc hU hF_smooth hα hst
      (fun τ hτ ↦ hKU (hφ_ball τ (hsub hτ)))
      (fun τ hτ ↦
        (hφ_deriv τ (hsub (Ico_subset_Icc_self hτ))).mono (Ici_subset_Ici.mpr (hs.trans hτ.1)))
      (hφ_cont.mono hsub) hF_nn
      (fun τ hτ ↦ hpl (φ τ) (hφ_ball τ (hsub hτ)) (hφ_P τ (hsub hτ)))
    have hFs_nn : 0 ≤ F (φ s) := hF_nn (φ s) (hKU (hφ_ball s hs))
    have hFx₀_nn : 0 ≤ F x₀ := hF_nn x₀ (hKU (mem_closedBall_self hr.le))
    have hsq_decay : Real.sqrt (F (φ s)) ≤ Real.sqrt (F x₀) * Real.exp (-α * s / 2) := by
      have hexp_sq : (Real.exp (-α * s / 2)) ^ 2 = Real.exp (-α * s) := by
        rw [← exp_natCast_mul]; congr 1; ring
      refine le_of_sq_le_sq ?_ (by positivity)
      calc Real.sqrt (F (φ s)) ^ 2 = F (φ s) := Real.sq_sqrt hFs_nn
        _ ≤ F x₀ * Real.exp (-α * s) := hF_decay s hs
        _ = (Real.sqrt (F x₀) * Real.exp (-α * s / 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hFx₀_nn, hexp_sq]
    have h1 : ‖φ t - φ s‖ ≤ (2 / Real.sqrt α) * Real.sqrt (F (φ s)) := by
      have hle_diff : Real.sqrt (F (φ s)) - Real.sqrt (F (φ t)) ≤ Real.sqrt (F (φ s)) := by
        linarith [Real.sqrt_nonneg (F (φ t))]
      exact hbound.trans (mul_le_mul_of_nonneg_left hle_diff (by positivity))
    calc ‖φ t - φ s‖ ≤ (2 / Real.sqrt α) * Real.sqrt (F (φ s)) := h1
      _ ≤ (2 / Real.sqrt α) * (Real.sqrt (F x₀) * Real.exp (-α * s / 2)) :=
          mul_le_mul_of_nonneg_left hsq_decay (by positivity)
      _ = (2 / Real.sqrt α) * Real.sqrt (F x₀) * Real.exp (-α * s / 2) := by ring
  have hcauchy : Cauchy (map φ atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    let C : ℝ := (2 / Real.sqrt α) * Real.sqrt (F x₀)
    have hC_nn : 0 ≤ C := by positivity
    have htend0 : Tendsto (fun s : ℝ ↦ C * Real.exp (-α * s / 2)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun s : ℝ ↦ (-α / 2) * s) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-α * s / 2)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, show ∀ s : ℝ, (-α / 2) * s = -α * s / 2 from fun s ↦ by ring]
          using Real.tendsto_exp_atBot.comp hlin
      simpa only [mul_zero] using tendsto_const_nhds.mul hexp
    obtain ⟨S₀, hS₀⟩ := (Metric.tendsto_atTop.mp htend0) (ε / 2) (half_pos hε)
    let S : ℝ := max S₀ 0
    refine ⟨φ '' Ici S, mem_map.mpr (Eventually.mono (eventually_ge_atTop S) fun u hu ↦
      ⟨u, hu, rfl⟩), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hS_bd : C * Real.exp (-α * S / 2) < ε / 2 := by
      have habs := hS₀ S (le_max_left S₀ 0)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (Real.exp_pos _).le)] at habs
      exact habs
    have hdist_le : ∀ u ≥ S, dist (φ u) (φ S) < ε / 2 := fun u hu ↦ by
      rw [dist_eq_norm]
      exact (hseg (le_max_right S₀ 0) hu).trans_lt hS_bd
    calc dist (φ s) (φ t) ≤ dist (φ s) (φ S) + dist (φ S) (φ t) := dist_triangle _ _ _
      _ = dist (φ s) (φ S) + dist (φ t) (φ S) := by rw [dist_comm (φ S) (φ t)]
      _ < ε / 2 + ε / 2 := add_lt_add (hdist_le s hs) (hdist_le t ht)
      _ = ε := add_halves ε
  obtain ⟨xStar, hxStar_tend⟩ := CompleteSpace.complete hcauchy
  have hxStar_mem : xStar ∈ closedBall x₀ r :=
    isClosed_closedBall.mem_of_tendsto hxStar_tend
      (eventually_atTop.2 ⟨0, fun t ht ↦ hφ_ball t ht⟩)
  have hxStar_zero : F xStar = 0 := by
    have hF_xStar_cont : ContinuousAt F xStar := (hF_smooth.continuousOn).continuousAt
      (hU.mem_nhds (hKU hxStar_mem))
    have hF_tend : Tendsto (fun t ↦ F (φ t)) atTop (𝓝 (F xStar)) :=
      hF_xStar_cont.tendsto.comp hxStar_tend
    have hF_upper : Tendsto (fun t ↦ F x₀ * Real.exp (-α * t)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ (-α) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
    have hle0 : F xStar ≤ 0 := le_of_tendsto_of_tendsto hF_tend hF_upper
      (eventually_atTop.2 ⟨0, fun t ht ↦ hF_decay t ht⟩)
    exact le_antisymm hle0 (hF_nn xStar (hKU hxStar_mem))
  refine ⟨hF_decay, xStar, hxStar_mem, hxStar_zero, hxStar_tend, fun hrad t ht ↦ ?_⟩
  have hFx₀_nn : 0 ≤ F x₀ := hF_nn x₀ (hKU (mem_closedBall_self hr.le))
  have hC_le_r : (2 / Real.sqrt α) * Real.sqrt (F x₀) ≤ r := by
    refine le_of_sq_le_sq ?_ hr.le
    rw [mul_pow, div_pow, Real.sq_sqrt hα.le, Real.sq_sqrt hFx₀_nn]
    norm_num
    rw [div_mul_eq_mul_div, div_le_iff₀ hα]
    linarith
  have htend_norm : Tendsto (fun u ↦ ‖φ u - φ t‖) atTop (𝓝 ‖xStar - φ t‖) :=
    (Filter.Tendsto.sub hxStar_tend tendsto_const_nhds).norm
  have hdist_r : ‖xStar - φ t‖ ≤ r * Real.exp (-α * t / 2) := by
    refine le_of_tendsto htend_norm (eventually_atTop.2 ⟨t, fun u hu ↦ ?_⟩)
    calc ‖φ u - φ t‖ ≤ (2 / Real.sqrt α) * Real.sqrt (F x₀) * Real.exp (-α * t / 2) := hseg ht hu
      _ ≤ r * Real.exp (-α * t / 2) := mul_le_mul_of_nonneg_right hC_le_r (Real.exp_pos _).le
  simpa only [norm_sub_rev] using hdist_r

/-- **Trajectory form of local Polyak–Łojasiewicz convergence for gradient flow**: if `F` is `C²`
on an open neighborhood `U` of `closedBall x₀ r` with `F ≥ 0` on `U`, and a gradient flow
trajectory `φ` on `[0, ∞)` stays in `closedBall x₀ r` where `α * F x ≤ ‖∇ F x‖ ^ 2`, then
`F (φ t) ≤ F x₀ * Real.exp (-α * t)`, `φ t` converges to some `xStar ∈ closedBall x₀ r` with
`F xStar = 0`, and if `4 * F x₀ ≤ r ^ 2 * α` then `‖φ t - xStar‖ ≤ r * Real.exp (-α * t / 2)` for
all `t ≥ 0`. -/
theorem localPolyakLojasiewicz_gradientFlow_of_trajectory {F : E → ℝ} {U : Set E} (hU : IsOpen U)
    {x₀ : E} {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (hKU : closedBall x₀ r ⊆ U)
    (hF_smooth : ContDiffOn ℝ 2 F U) (hF_nn : ∀ x ∈ U, 0 ≤ F x)
    (hpl : ∀ x ∈ closedBall x₀ r, α * F x ≤ ‖∇ F x‖ ^ 2) {φ : ℝ → E} (hφ₀ : φ 0 = x₀)
    (hφ_ball : ∀ t ∈ Ici (0 : ℝ), φ t ∈ closedBall x₀ r)
    (hφ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (-∇ F (φ t)) (Ici 0) t) :
    (∀ t ≥ (0 : ℝ), F (φ t) ≤ F x₀ * Real.exp (-α * t)) ∧
    ∃ xStar ∈ closedBall x₀ r, F xStar = 0 ∧ Tendsto φ atTop (𝓝 xStar) ∧
      (4 * F x₀ ≤ r ^ 2 * α → ∀ t ≥ (0 : ℝ), ‖φ t - xStar‖ ≤ r * Real.exp (-α * t / 2)) :=
  localPolyakLojasiewicz_gradientFlow_of_trajectory_pred hU hr hα hKU hF_smooth hF_nn
    (fun _ ↦ True) (fun x hx _ ↦ hpl x hx) hφ₀ hφ_ball (fun _ _ ↦ trivial) hφ_deriv

private lemma ball_two_trapping_of_local_pl_pred {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF_smooth : ContDiffOn ℝ 2 F U) {x₀ : E} {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hball_sub : ball x₀ (2 * r) ⊆ U) (hF_nn : ∀ x ∈ U, 0 ≤ F x) (P : E → Prop)
    (hpl : ∀ x ∈ closedBall x₀ r, P x → α * F x ≤ ‖∇ F x‖ ^ 2)
    (hrad : 4 * F x₀ ≤ r ^ 2 * α)
    {T : ℝ} {γ : ℝ → E} (hγ0 : γ 0 = x₀)
    (hγ : ∀ t ∈ Ico 0 T, γ t ∈ ball x₀ (2 * r) ∧ HasDerivWithinAt γ (-∇ F (γ t)) (Ici 0) t)
    (hγ_P : ∀ t ∈ Ico 0 T, P (γ t)) :
    ∀ t ∈ Ico 0 T, γ t ∈ closedBall x₀ r := by
  intro t ht
  by_contra hnot
  have hdist_gt : r < dist (γ t) x₀ := by simpa [mem_closedBall] using hnot
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hγ_cont : ContinuousOn γ (Icc 0 t) := fun s hs ↦
    ((hγ s (hsub hs)).2.continuousWithinAt).mono Icc_subset_Ici_self
  let D : ℝ → ℝ := fun s ↦ dist (γ s) x₀
  have hD_cont : ContinuousOn D (Icc 0 t) := by
    simpa [D, dist_eq_norm] using (hγ_cont.sub continuousOn_const).norm
  let S : Set ℝ := {s ∈ Icc 0 t | r ≤ D s}
  have hS_closed : IsClosed S := hD_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hdist_gt.le⟩
    ⟨0, fun _ h ↦ h.1.1⟩
  have h0_lt_tstar : 0 < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by
    have : D 0 = 0 := by simp [D, hγ0]
    linarith [h ▸ hmem.2])
  have hlt_before : ∀ s ∈ Ico 0 tstar, D s < r := fun s hs ↦ by
    by_contra hge
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
  have hclosed_before : ∀ s ∈ Icc 0 tstar, γ s ∈ closedBall x₀ r := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · have htend : Tendsto (fun τ ↦ dist (γ τ) x₀) (𝓝[<] tstar) (𝓝 (dist (γ tstar) x₀)) :=
        (hD_cont tstar hmem.1).mono_left (nhdsWithin_le_of_mem
          (mem_of_superset (Ioo_mem_nhdsLT h0_lt_tstar)
            fun _ h ↦ ⟨h.1.le, h.2.le.trans hmem.1.2⟩))
      exact mem_closedBall.mpr (le_of_tendsto htend
        (mem_of_superset (Ioo_mem_nhdsLT h0_lt_tstar)
          fun s hs' ↦ (hlt_before s ⟨hs'.1.le, hs'.2⟩).le))
    · exact mem_closedBall.mpr (hlt_before s ⟨hs.1, hlt⟩).le
  have hsub_tstar : Icc 0 tstar ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, (hs.2.trans hmem.1.2).trans_lt ht.2⟩
  have hFx₀_nn : 0 ≤ F x₀ := hF_nn x₀ (hball_sub (mem_ball_self (by linarith)))
  have hbound : ‖γ tstar - γ 0‖ ≤
      (2 / Real.sqrt α) * (Real.sqrt (F (γ 0)) - Real.sqrt (F (γ tstar))) :=
    norm_sub_le_sqrt_sub_sqrt_of_nonneg_Icc hU hF_smooth hα h0_lt_tstar.le
      (fun s hs ↦ hball_sub ((hγ s (hsub_tstar hs)).1))
      (fun s hs ↦ (hγ s (hsub_tstar (Ico_subset_Icc_self hs))).2.mono (Ici_subset_Ici.mpr hs.1))
      (hγ_cont.mono (Icc_subset_Icc_right hmem.1.2))
      hF_nn
      (fun s hs ↦ hpl (γ s) (hclosed_before s hs) (hγ_P s (hsub_tstar hs)))
  rw [hγ0] at hbound
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hC_le_r : (2 / Real.sqrt α) * Real.sqrt (F x₀) ≤ r := by
    refine le_of_sq_le_sq ?_ hr.le
    rw [mul_pow, div_pow, Real.sq_sqrt hα.le, Real.sq_sqrt hFx₀_nn]
    norm_num
    rw [div_mul_eq_mul_div, div_le_iff₀ hα]
    linarith
  rcases hFx₀_nn.eq_or_lt with hFx₀0 | hFx₀_pos
  · obtain ⟨_, hconst⟩ := const_of_nonneg_deriv_nonpos_on_Icc hU hF_smooth
      (fun s hs ↦ hball_sub ((hγ s (hsub_tstar hs)).1))
      (fun s hs ↦ (hγ s (hsub_tstar (Ico_subset_Icc_self hs))).2.mono (Ici_subset_Ici.mpr hs.1))
      (hγ_cont.mono (Icc_subset_Icc_right hmem.1.2)) hF_nn (by rw [hγ0, ← hFx₀0])
    have hD0 : D tstar = 0 := by
      simp [D, hconst tstar ⟨h0_lt_tstar.le, le_rfl⟩, hγ0]
    linarith [hmem.2]
  · have hF_pos_tstar : 0 < F (γ tstar) → False := fun hpos ↦ by
      have hsq_pos : 0 < Real.sqrt (F (γ tstar)) := Real.sqrt_pos.mpr hpos
      have hstrict : (2 / Real.sqrt α) * (Real.sqrt (F x₀) - Real.sqrt (F (γ tstar))) < r := by
        calc (2 / Real.sqrt α) * (Real.sqrt (F x₀) - Real.sqrt (F (γ tstar)))
            < (2 / Real.sqrt α) * Real.sqrt (F x₀) := by
                gcongr
                linarith
          _ ≤ r := hC_le_r
      have hDtstar : D tstar < r := by
        simpa [D, dist_eq_norm] using hbound.trans_lt hstrict
      linarith [hmem.2]
    have hFtstar_memU : γ tstar ∈ U :=
      hball_sub (hγ tstar ⟨h0_lt_tstar.le, hmem.1.2.trans_lt ht.2⟩).1
    rcases (hF_nn (γ tstar) hFtstar_memU).eq_or_lt with hFtstar0 | hFtstar_pos
    · have hsub_rem : Icc tstar t ⊆ Ico 0 T :=
        fun s hs ↦ ⟨h0_lt_tstar.le.trans hs.1, hs.2.trans_lt ht.2⟩
      obtain ⟨_, hconst⟩ := const_of_nonneg_deriv_nonpos_on_Icc hU hF_smooth
        (fun s hs ↦ hball_sub (hγ s (hsub_rem hs)).1)
        (fun s hs ↦ (hγ s (hsub_rem (Ico_subset_Icc_self hs))).2.mono
          (Ici_subset_Ici.mpr (h0_lt_tstar.le.trans hs.1)))
        (hγ_cont.mono (Icc_subset_Icc_left h0_lt_tstar.le))
        hF_nn hFtstar0.symm.le
      have hDt_eq : D t = D tstar := by simp [D, hconst t ⟨hmem.1.2, le_rfl⟩]
      have hsq_tstar : 0 ≤ Real.sqrt (F (γ tstar)) := Real.sqrt_nonneg _
      have hDtstar_le : D tstar ≤ r := by
        simpa [D, dist_eq_norm] using hbound.trans
          (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hC_le_r)
      linarith
    · exact hF_pos_tstar hFtstar_pos

end GradientFlow

section GradientFlowProper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- **Conserved-invariant form of local Polyak–Łojasiewicz convergence for gradient flow**: let `E`
be a proper real inner product space, `r > 0`, `α > 0`, and `F : E → ℝ` be `C²` and non-negative on
`Metric.ball x₀ (2 * r)`. Assume an invariant property `P : E → Prop` holds along every finite
horizon `[0, T)` gradient-flow trajectory starting at `x₀` in `Metric.ball x₀ (2 * r)`, the local
PŁ inequality `α * F x ≤ ‖∇ F x‖ ^ 2` holds for all `x ∈ Metric.closedBall x₀ r` satisfying `P x`,
and `4 * F x₀ ≤ r ^ 2 * α`. Then there exists a unique global forward solution `φ : ℝ → E` of
`φ' = -∇ F ∘ φ` starting at `x₀` and staying in `Metric.ball x₀ (2 * r)`; moreover
`φ t ∈ Metric.closedBall x₀ r`, `P (φ t)`, `F (φ t) ≤ F x₀ * Real.exp (-α * t)`, and `φ`
converges exponentially to `xStar ∈ Metric.closedBall x₀ r` with `F xStar = 0` and
`‖φ t - xStar‖ ≤ r * Real.exp (-α * t / 2)`. -/
theorem localPolyakLojasiewicz_gradientFlow_of_conserved {F : E → ℝ} {x₀ : E}
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (hF_smooth : ContDiffOn ℝ 2 F (ball x₀ (2 * r)))
    (hF_nn : ∀ x ∈ ball x₀ (2 * r), 0 ≤ F x) (P : E → Prop)
    (hP_inv : ∀ (T : ℝ) (γ : ℝ → E), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ ball x₀ (2 * r) ∧ HasDerivWithinAt γ (-∇ F (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, P (γ t))
    (hpl : ∀ x ∈ closedBall x₀ r, P x → α * F x ≤ ‖∇ F x‖ ^ 2)
    (hrad : 4 * F x₀ ≤ r ^ 2 * α) :
    ∃ φ : ℝ → E,
      φ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        φ t ∈ closedBall x₀ r ∧ P (φ t) ∧ HasDerivAt φ (-∇ F (φ t)) t ∧
        F (φ t) ≤ F x₀ * Real.exp (-α * t)) ∧
      (∃ xStar ∈ closedBall x₀ r,
        F xStar = 0 ∧ Tendsto φ atTop (𝓝 xStar) ∧
        ∀ t ≥ (0 : ℝ), ‖φ t - xStar‖ ≤ r * Real.exp (-α * t / 2)) ∧
      (∀ ψ : ℝ → E, ψ 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), ψ t ∈ ball x₀ (2 * r) ∧ HasDerivWithinAt ψ (-∇ F (ψ t)) (Ici 0) t) →
        EqOn ψ φ (Ici 0)) := by
  have hU : IsOpen (ball x₀ (2 * r)) := isOpen_ball
  have hv : ContDiffOn ℝ 1 (fun x ↦ -∇ F x) (ball x₀ (2 * r)) :=
    (contDiffOn_gradient hU hF_smooth (by decide)).neg
  have hx₀ : x₀ ∈ ball x₀ (2 * r) := mem_ball_self (by linarith)
  have hK : IsCompact (closedBall x₀ r) := isCompact_closedBall x₀ r
  have hKU : closedBall x₀ r ⊆ ball x₀ (2 * r) := closedBall_subset_ball (by linarith)
  have htrap : ∀ (T : ℝ) (γ : ℝ → E), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ ball x₀ (2 * r) ∧ HasDerivWithinAt γ (-∇ F (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ closedBall x₀ r := fun T γ hT hγ0 hγ ↦
    ball_two_trapping_of_local_pl_pred hU hF_smooth hr hα Subset.rfl hF_nn P hpl hrad hγ0 hγ
      (hP_inv T γ hT hγ0 hγ)
  obtain ⟨φ, hφ0, hφ_sol, huniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping hU hv hx₀ hK hKU htrap
  have hφ_P : ∀ t ∈ Ici (0 : ℝ), P (φ t) := fun t ht ↦
    hP_inv (t + 1) φ (by linarith [show 0 ≤ t from ht]) hφ0
      (fun s hs ↦ ⟨(hφ_sol s hs.1).1, (hφ_sol s hs.1).2.2.hasDerivWithinAt⟩)
      t ⟨ht, by linarith⟩
  have htraj := localPolyakLojasiewicz_gradientFlow_of_trajectory_pred hU hr hα hKU hF_smooth hF_nn
    P hpl hφ0 (fun t ht ↦ (hφ_sol t ht).2.1) hφ_P
    (fun t ht ↦ (hφ_sol t ht).2.2.hasDerivWithinAt)
  rcases htraj with ⟨hF_decay, xStar, hxStar_mem, hxStar_zero, hxStar_tend, hxStar_dist⟩
  exact ⟨φ, hφ0,
    fun t ht ↦ ⟨(hφ_sol t ht).2.1, hφ_P t ht, (hφ_sol t ht).2.2, hF_decay t ht⟩,
    ⟨xStar, hxStar_mem, hxStar_zero, hxStar_tend, hxStar_dist hrad⟩,
    huniq⟩

/-- **Existence, uniqueness, ball trapping, and exponential convergence under a local
Polyak–Łojasiewicz condition**: let `E` be a proper real inner product space, `r > 0`, `α > 0`,
and `F : E → ℝ` be `C²` and non-negative on `Metric.ball x₀ (2 * r)`. Assume `α * F x ≤ ‖∇ F x‖ ^ 2`
for all `x ∈ Metric.closedBall x₀ r` and `4 * F x₀ ≤ r ^ 2 * α`. Then there exists a unique global
forward solution `φ : ℝ → E` of `φ' = -∇ F ∘ φ` starting at `x₀` and remaining in
`Metric.ball x₀ (2 * r)`; moreover `φ t ∈ Metric.closedBall x₀ r` for all `t ≥ 0`,
`F (φ t) ≤ F x₀ * Real.exp (-α * t)`, and `φ` converges exponentially to some
`xStar ∈ Metric.closedBall x₀ r` with `F xStar = 0` and
`‖φ t - xStar‖ ≤ r * Real.exp (-α * t / 2)`. -/
theorem localPolyakLojasiewicz_gradientFlow {F : E → ℝ} {x₀ : E} {r α : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hF_smooth : ContDiffOn ℝ 2 F (ball x₀ (2 * r)))
    (hF_nn : ∀ x ∈ ball x₀ (2 * r), 0 ≤ F x)
    (hpl : ∀ x ∈ closedBall x₀ r, α * F x ≤ ‖∇ F x‖ ^ 2)
    (hrad : 4 * F x₀ ≤ r ^ 2 * α) :
    ∃ φ : ℝ → E,
      φ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        φ t ∈ closedBall x₀ r ∧ HasDerivAt φ (-∇ F (φ t)) t ∧
        F (φ t) ≤ F x₀ * Real.exp (-α * t)) ∧
      (∃ xStar ∈ closedBall x₀ r,
        F xStar = 0 ∧ Tendsto φ atTop (𝓝 xStar) ∧
        ∀ t ≥ (0 : ℝ), ‖φ t - xStar‖ ≤ r * Real.exp (-α * t / 2)) ∧
      (∀ ψ : ℝ → E, ψ 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), ψ t ∈ ball x₀ (2 * r) ∧ HasDerivWithinAt ψ (-∇ F (ψ t)) (Ici 0) t) →
        EqOn ψ φ (Ici 0)) := by
  obtain ⟨φ, hφ0, hφ_sol, hconv, huniq⟩ := localPolyakLojasiewicz_gradientFlow_of_conserved hr hα
    hF_smooth hF_nn (fun _ ↦ True) (fun _ _ _ _ _ _ _ ↦ trivial) (fun x hx _ ↦ hpl x hx) hrad
  exact ⟨φ, hφ0, fun t ht ↦ ⟨(hφ_sol t ht).1, (hφ_sol t ht).2.2.1, (hφ_sol t ht).2.2.2⟩, hconv,
    huniq⟩

/-- **Infimum-ratio formulation of Chatterjee's local Polyak–Łojasiewicz theorem**: if `F ≥ 0` is
`C²` on `Metric.ball x₀ (2 * r)` (`r > 0`) and satisfies Chatterjee's open-ball inequality
`4 * F x₀ < r ^ 2 * α` where `α := sInf {‖∇ F x‖ ^ 2 / F x | x ∈ closedBall x₀ r ∧ F x ≠ 0}`,
then `0 < α` and the unique gradient flow starting at `x₀` stays in `Metric.closedBall x₀ r`,
decays exponentially `F (φ t) ≤ F x₀ * Real.exp (-α * t)`, and converges exponentially to a zero
`xStar ∈ Metric.closedBall x₀ r` with `‖φ t - xStar‖ ≤ r * Real.exp (-α * t / 2)`. -/
theorem localPolyakLojasiewicz_gradientFlow_sInf {F : E → ℝ} {x₀ : E} {r : ℝ}
    (hr : 0 < r) (hF_smooth : ContDiffOn ℝ 2 F (ball x₀ (2 * r)))
    (hF_nn : ∀ x ∈ ball x₀ (2 * r), 0 ≤ F x)
    (hrad : 4 * F x₀ < r ^ 2 *
      sInf ((fun x ↦ ‖∇ F x‖ ^ 2 / F x) '' {x ∈ closedBall x₀ r | F x ≠ 0})) :
    let α : ℝ := sInf ((fun x ↦ ‖∇ F x‖ ^ 2 / F x) '' {x ∈ closedBall x₀ r | F x ≠ 0})
    0 < α ∧
    ∃ φ : ℝ → E,
      φ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        φ t ∈ closedBall x₀ r ∧ HasDerivAt φ (-∇ F (φ t)) t ∧
        F (φ t) ≤ F x₀ * Real.exp (-α * t)) ∧
      (∃ xStar ∈ closedBall x₀ r,
        F xStar = 0 ∧ Tendsto φ atTop (𝓝 xStar) ∧
        ∀ t ≥ (0 : ℝ), ‖φ t - xStar‖ ≤ r * Real.exp (-α * t / 2)) ∧
      (∀ ψ : ℝ → E, ψ 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), ψ t ∈ ball x₀ (2 * r) ∧ HasDerivWithinAt ψ (-∇ F (ψ t)) (Ici 0) t) →
        EqOn ψ φ (Ici 0)) := by
  intro α
  have hx₀ : x₀ ∈ ball x₀ (2 * r) := mem_ball_self (by linarith)
  have hFx₀_nn : 0 ≤ F x₀ := hF_nn x₀ hx₀
  have hα_pos : 0 < α := by
    have hprod_pos : 0 < r ^ 2 * α := lt_of_le_of_lt (by positivity) hrad
    exact pos_of_mul_pos_right hprod_pos (sq_nonneg r)
  have hbdd : BddBelow ((fun x ↦ ‖∇ F x‖ ^ 2 / F x) '' {x ∈ closedBall x₀ r | F x ≠ 0}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, ⟨hx_ball, _⟩, rfl⟩
    have hx_nn : 0 ≤ F x := hF_nn x (closedBall_subset_ball (by linarith) hx_ball)
    exact div_nonneg (sq_nonneg _) hx_nn
  have hpl : ∀ x ∈ closedBall x₀ r, α * F x ≤ ‖∇ F x‖ ^ 2 := fun x hx_ball ↦ by
    have hx_nn : 0 ≤ F x := hF_nn x (closedBall_subset_ball (by linarith) hx_ball)
    rcases hx_nn.eq_or_lt with hFx0 | hFx_pos
    · rw [← hFx0, mul_zero]; exact sq_nonneg _
    · have hmem : ‖∇ F x‖ ^ 2 / F x ∈
          (fun y ↦ ‖∇ F y‖ ^ 2 / F y) '' {y ∈ closedBall x₀ r | F y ≠ 0} :=
        ⟨x, ⟨hx_ball, hFx_pos.ne'⟩, rfl⟩
      exact (le_div_iff₀ hFx_pos).mp (csInf_le hbdd hmem)
  exact ⟨hα_pos, localPolyakLojasiewicz_gradientFlow hr hα_pos hF_smooth hF_nn hpl hrad.le⟩

private lemma sub_mem_of_neg_grad_tangent {U : Set E} {F : E → ℝ}
    {x₀ : E} {V : Submodule ℝ E} (hV_closed : IsClosed (V : Set E))
    (hgrad_V : ∀ x ∈ U, ∇ F x ∈ V) {T : ℝ} {γ : ℝ → E} (hγ0 : γ 0 = x₀)
    (hγ : ∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (-∇ F (γ t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    γ t - x₀ ∈ V := by
  have : CompleteSpace V := hV_closed.completeSpace_coe
  rcases eq_or_lt_of_le ht.1 with h0t | h0t
  · rw [← h0t, hγ0, sub_self]; exact V.zero_mem
  · have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    let q : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - V.subtypeL.comp V.orthogonalProjectionOnto
    have hq_mem : ∀ w : E, q w = 0 ↔ w ∈ V := fun w ↦ by
      change w - (V.orthogonalProjectionOnto w : E) = 0 ↔ w ∈ V
      rw [sub_eq_zero]
      exact ⟨fun h ↦ h ▸ (V.orthogonalProjectionOnto w).property,
        fun hw ↦ (congrArg Subtype.val
          (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hw⟩)).symm⟩
    have hq_const := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun s ↦ q (γ s - x₀))
      (fun s hs ↦ (q.hasFDerivAt.comp_hasDerivWithinAt s
        (((hγ s (hsub hs)).2.sub_const x₀).mono
          (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))).differentiableWithinAt)
      (fun s hs ↦ by
        have hd : HasDerivWithinAt (fun τ ↦ q (γ τ - x₀)) 0 (Icc 0 t) s := by
          have h1 := q.hasFDerivAt.comp_hasDerivWithinAt s
            (((hγ s (hsub hs)).2.sub_const x₀).mono
              (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))
          have hmemV : -∇ F (γ s) ∈ V := V.neg_mem (hgrad_V (γ s) (hγ s (hsub hs)).1)
          rw [(hq_mem (-∇ F (γ s))).mpr hmemV] at h1
          exact h1
        have hf := hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc h0t s hs)
        simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hf)
      ⟨ht.1, le_rfl⟩ ⟨le_rfl, ht.1⟩
    rw [hγ0, sub_self, map_zero] at hq_const
    exact (hq_mem _).mp hq_const

/-- **Invariant-subspace refinement of local Polyak–Łojasiewicz convergence for gradient flow**: if
`F ≥ 0` is `C²` on `Metric.ball x₀ (2 * r)`, `V : Submodule ℝ E` is a closed subspace containing
`∇ F x` for every `x ∈ Metric.ball x₀ (2 * r)`, `α * F x ≤ ‖∇ F x‖ ^ 2` holds for all
`x ∈ Metric.closedBall x₀ r` with `x - x₀ ∈ V`, and `4 * F x₀ ≤ r ^ 2 * α`, then the unique
gradient flow stays in `(x₀ +ᵥ V) ∩ Metric.closedBall x₀ r` and converges exponentially to a zero
`xStar ∈ Metric.closedBall x₀ r` with `xStar - x₀ ∈ V`. -/
theorem localPolyakLojasiewicz_gradientFlow_on_invariant {F : E → ℝ} {x₀ : E}
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (hF_smooth : ContDiffOn ℝ 2 F (ball x₀ (2 * r)))
    (hF_nn : ∀ x ∈ ball x₀ (2 * r), 0 ≤ F x) {V : Submodule ℝ E}
    (hV_closed : IsClosed (V : Set E)) (hgrad_V : ∀ x ∈ ball x₀ (2 * r), ∇ F x ∈ V)
    (hpl : ∀ x ∈ closedBall x₀ r, x - x₀ ∈ V → α * F x ≤ ‖∇ F x‖ ^ 2)
    (hrad : 4 * F x₀ ≤ r ^ 2 * α) :
    ∃ φ : ℝ → E,
      φ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        φ t ∈ closedBall x₀ r ∧ φ t - x₀ ∈ V ∧ HasDerivAt φ (-∇ F (φ t)) t ∧
        F (φ t) ≤ F x₀ * Real.exp (-α * t)) ∧
      (∃ xStar ∈ closedBall x₀ r,
        xStar - x₀ ∈ V ∧ F xStar = 0 ∧ Tendsto φ atTop (𝓝 xStar) ∧
        ∀ t ≥ (0 : ℝ), ‖φ t - xStar‖ ≤ r * Real.exp (-α * t / 2)) ∧
      (∀ ψ : ℝ → E, ψ 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), ψ t ∈ ball x₀ (2 * r) ∧ HasDerivWithinAt ψ (-∇ F (ψ t)) (Ici 0) t) →
        EqOn ψ φ (Ici 0)) := by
  obtain ⟨φ, hφ0, hφ_sol, ⟨xStar, hxStar_mem, hxStar_zero, hxStar_tend, hxStar_dist⟩, huniq⟩ :=
    localPolyakLojasiewicz_gradientFlow_of_conserved hr hα hF_smooth hF_nn (fun x ↦ x - x₀ ∈ V)
      (fun T γ _ hγ0 hγ t ht ↦ sub_mem_of_neg_grad_tangent hV_closed hgrad_V hγ0 hγ ht)
      hpl hrad
  have hxStar_V : xStar - x₀ ∈ V := by
    have hsub : Tendsto (fun t ↦ φ t - x₀) atTop (𝓝 (xStar - x₀)) :=
      Filter.Tendsto.sub hxStar_tend tendsto_const_nhds
    exact hV_closed.mem_of_tendsto hsub (eventually_atTop.2 ⟨0, fun t ht ↦ (hφ_sol t ht).2.1⟩)
  exact ⟨φ, hφ0, hφ_sol, ⟨xStar, hxStar_mem, hxStar_V, hxStar_zero, hxStar_tend, hxStar_dist⟩,
    huniq⟩

end GradientFlowProper

section GradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma sum_Ico_sub_eq_add {M : Type*} [AddCommGroup M] (f : ℕ → M) (j d : ℕ) :
    ∑ i ∈ Finset.Ico j (j + d), (f (i + 1) - f i) = f (j + d) - f j := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : j ≤ j + d := Nat.le_add_right j d
    rw [show j + (d + 1) = (j + d) + 1 by ring, Finset.sum_Ico_succ_top hle, ih]
    abel

private lemma sum_Ico_sub_eq {M : Type*} [AddCommGroup M] (f : ℕ → M) {j k : ℕ}
    (hjk : j ≤ k + 1) :
    ∑ i ∈ Finset.Ico j (k + 1), (f (i + 1) - f i) = f (k + 1) - f j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
  rw [hd]
  exact sum_Ico_sub_eq_add f j d

private lemma sum_Ico_sub_rev_eq {M : Type*} [AddCommGroup M] (f : ℕ → M) {j k : ℕ}
    (hjk : j ≤ k + 1) :
    ∑ i ∈ Finset.Ico j (k + 1), (f i - f (i + 1)) = f j - f (k + 1) := by
  have h1 := sum_Ico_sub_eq (fun i ↦ -f i) hjk
  simpa [sub_eq_add_neg, add_comm] using h1

private lemma quadratic_descent_on_closedBall {F : E → ℝ} {x₀ x : E} {r L G η : ℝ}
    {α : ℝ} (hL : 0 < L) (hη_pos : 0 < η) (hη_L : η ≤ 1 / L) (hη_G : η * G ≤ r)
    (hF_diff : ∀ y ∈ closedBall x₀ (2 * r), DifferentiableAt ℝ F y)
    (hF_lip : ∀ y ∈ closedBall x₀ (2 * r), ∀ z ∈ closedBall x₀ (2 * r),
      ‖∇ F y - ∇ F z‖ ≤ L * ‖y - z‖)
    (hG_bd : ∀ y ∈ closedBall x₀ r, ‖∇ F y‖ ≤ G)
    (hpl : ∀ y ∈ closedBall x₀ r, α * F y ≤ ‖∇ F y‖ ^ 2)
    (hx : x ∈ closedBall x₀ r) :
    let step : E → E := fun y ↦ y - η • ∇ F y
    F (step x) ≤ F x - (η / 2) * ‖∇ F x‖ ^ 2 ∧
    F (step x) ≤ (1 - η * α / 2) * F x := by
  intro step
  have hr_nonneg : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp hx)
  have hx_ball2 : x ∈ closedBall x₀ (2 * r) :=
    closedBall_subset_closedBall (by linarith) hx
  have hstep_dist : dist (step x) x₀ ≤ 2 * r := by
    have hdx : dist x x₀ ≤ r := mem_closedBall.mp hx
    have hstep_norm : ‖step x - x‖ ≤ r := by
      have h1 : ‖(-η) • ∇ F x‖ = η * ‖∇ F x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]
      have h2 : step x - x = (-η) • ∇ F x := by simp [step, neg_smul]
      rw [h2, h1]
      exact (mul_le_mul_of_nonneg_left (hG_bd x hx) hη_pos.le).trans hη_G
    calc dist (step x) x₀ ≤ dist (step x) x + dist x x₀ := dist_triangle _ _ _
      _ = ‖step x - x‖ + dist x x₀ := by rw [dist_eq_norm]
      _ ≤ r + r := add_le_add hstep_norm hdx
      _ = 2 * r := by ring
  have hconvex : Convex ℝ (closedBall x₀ (2 * r)) := convex_closedBall x₀ (2 * r)
  have hquad : F (step x) ≤ F x + ⟪∇ F x, step x - x⟫ + (L / 2) * ‖step x - x‖ ^ 2 := by
    let φ : ℝ → ℝ := fun t ↦ F (AffineMap.lineMap x (step x) t)
    let B : ℝ → ℝ := fun t ↦
      F x + t * ⟪∇ F x, step x - x⟫ + L * ‖step x - x‖ ^ 2 * (t * t / 2)
    have hmem_seg : ∀ t ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap x (step x) t ∈ closedBall x₀ (2 * r) := fun t ht ↦
      hconvex.lineMap_mem hx_ball2 hstep_dist ht
    have hφ : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt φ
        ⟪∇ F (AffineMap.lineMap x (step x) t), step x - x⟫ (Ici t) t := by
      intro t ht
      have hdiff := (hF_diff _ (hmem_seg t (Ico_subset_Icc_self ht))).hasGradientAt.hasFDerivAt
      have hd := hdiff.comp_hasDerivAt t (AffineMap.hasDerivAt_lineMap (a := x) (b := step x)
        (x := t))
      rw [InnerProductSpace.toDual_apply_apply] at hd
      exact hd.hasDerivWithinAt
    have hφ_cont : ContinuousOn φ (Icc 0 1) := by
      intro t ht
      exact (((hF_diff _ (hmem_seg t ht)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t
        (AffineMap.hasDerivAt_lineMap (a := x) (b := step x)
          (x := t))).continuousAt.continuousWithinAt)
    have hB : ∀ t ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt B (⟪∇ F x, step x - x⟫ + L * ‖step x - x‖ ^ 2 * t) (Ici t) t := by
      intro t _
      have hid := (hasDerivAt_id' t).mul_const ⟪∇ F x, step x - x⟫; rw [one_mul] at hid
      have hss : HasDerivAt ((fun s : ℝ ↦ s) * (fun s : ℝ ↦ s)) (1 * t + t * 1) t :=
        HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
      change HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t at hss
      have hcm := (hss.div_const (2 : ℝ)).const_mul (L * ‖step x - x‖ ^ 2)
      rw [show L * ‖step x - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖step x - x‖ ^ 2 * t by ring]
        at hcm
      exact ((hid.const_add (F x)).add hcm).hasDerivWithinAt
    have hB_cont : ContinuousOn B (Icc 0 1) := by fun_prop
    have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
        ⟪∇ F (AffineMap.lineMap x (step x) t), step x - x⟫ ≤
          ⟪∇ F x, step x - x⟫ + L * ‖step x - x‖ ^ 2 * t := fun t ht ↦ by
      have hcs := real_inner_le_norm (∇ F (AffineMap.lineMap x (step x) t) - ∇ F x) (step x - x)
      rw [inner_sub_left] at hcs
      have hlip := hF_lip _ (hmem_seg t (Ico_subset_Icc_self ht)) x hx_ball2
      have hsub : AffineMap.lineMap x (step x) t - x = t • (step x - x) := by
        rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip
      nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (step x - x))]
    have hle := image_le_of_deriv_right_le_deriv_boundary hφ_cont hφ (by simp [φ, B])
      hB_cont hB hbound (right_mem_Icc.mpr zero_le_one)
    have hφ1 : φ 1 = F (step x) := by simp [φ]
    have hB1 : B 1 = F x + ⟪∇ F x, step x - x⟫ + (L / 2) * ‖step x - x‖ ^ 2 := by
      simp [B]; ring
    rwa [hφ1, hB1] at hle
  have hstep_sub : step x - x = (-η) • ∇ F x := by simp [step, neg_smul]
  have hinner_eq : ⟪∇ F x, step x - x⟫ = -η * ‖∇ F x‖ ^ 2 := by
    rw [hstep_sub, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_sq_eq : ‖step x - x‖ ^ 2 = η ^ 2 * ‖∇ F x‖ ^ 2 := by
    rw [hstep_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos, mul_pow]
  rw [hinner_eq, hnorm_sq_eq] at hquad
  have hcoef : (L / 2) * (η ^ 2 * ‖∇ F x‖ ^ 2) ≤ (η / 2) * ‖∇ F x‖ ^ 2 := by
    have hLη : L * η ≤ 1 := by rwa [← le_div_iff₀' hL]
    have h1 : (L / 2) * η ^ 2 ≤ η / 2 := by nlinarith [hη_pos.le]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖∇ F x‖)
  have hdesc : F (step x) ≤ F x - (η / 2) * ‖∇ F x‖ ^ 2 := by linarith
  have hplx : α * F x ≤ ‖∇ F x‖ ^ 2 := hpl x hx
  have hmul : (η / 2) * (α * F x) ≤ (η / 2) * ‖∇ F x‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hplx (by positivity)
  refine ⟨hdesc, ?_⟩
  linarith

private lemma gd_step_length_le_sqrt_diff {F : E → ℝ} {x₀ : E} {r α L G η : ℝ}
    (hL : 0 < L) (hη_pos : 0 < η) (hη_L : η ≤ 1 / L) (hη_G : η * G ≤ r)
    (hF_diff : ∀ y ∈ closedBall x₀ (2 * r), DifferentiableAt ℝ F y)
    (hF_lip : ∀ y ∈ closedBall x₀ (2 * r), ∀ z ∈ closedBall x₀ (2 * r),
      ‖∇ F y - ∇ F z‖ ≤ L * ‖y - z‖)
    (hG_bd : ∀ y ∈ closedBall x₀ r, ‖∇ F y‖ ≤ G)
    (hpl : ∀ y ∈ closedBall x₀ r, α * F y ≤ ‖∇ F y‖ ^ 2)
    {x : E} (hx : x ∈ closedBall x₀ r) :
    let y : E := x - η • ∇ F x
    ‖y - x‖ ≤ Real.sqrt (2 * η) * Real.sqrt (F x - F y) := by
  intro y
  have hdesc := (quadratic_descent_on_closedBall hL hη_pos hη_L hη_G hF_diff hF_lip
    hG_bd hpl hx).1
  have hnorm_sq : ‖y - x‖ ^ 2 = η ^ 2 * ‖∇ F x‖ ^ 2 := by
    have hsub : y - x = (-η) • ∇ F x := by simp [y, neg_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos, mul_pow]
  have hdiff_nn : 0 ≤ F x - F y := by
    have h1 : 0 ≤ (η / 2) * ‖∇ F x‖ ^ 2 := by positivity
    linarith
  have hsq_le : ‖y - x‖ ^ 2 ≤ (2 * η) * (F x - F y) := by
    rw [hnorm_sq]
    have hmul : (2 * η) * ((η / 2) * ‖∇ F x‖ ^ 2) = η ^ 2 * ‖∇ F x‖ ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_left (show (η / 2) * ‖∇ F x‖ ^ 2 ≤ F x - F y by linarith)
      (by positivity : 0 ≤ 2 * η)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hdiff_nn]
  exact hsq_le

private lemma gd_step_tail_sum_le {j k : ℕ} (hjk : j ≤ k) {a : ℕ → ℝ} {η α : ℝ}
    (hη_pos : 0 < η) (hα : 0 < α) (hη_α : η * α ≤ 2)
    (ha_nn : ∀ i ≤ k + 1, 0 ≤ a i) (ha_dec : ∀ i ≤ k, a (i + 1) ≤ (1 - η * α / 2) * a i)
    (ha_geo : ∀ i ≤ k + 1, a i ≤ (1 - η * α / 2) ^ i * a 0) :
    ∑ i ∈ Finset.Ico j (k + 1), Real.sqrt (2 * η) * Real.sqrt (a i - a (i + 1)) ≤
      (4 / Real.sqrt α) * Real.sqrt (a 0) * (1 - η * α / 2) ^ ((j : ℝ) / 2) := by
  let q : ℝ := 1 - η * α / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; nlinarith [hη_pos.le, hα.le]
  have ha_le : ∀ i ≤ k, a (i + 1) ≤ a i := fun i hik ↦
    (ha_dec i hik).trans (mul_le_of_le_one_left (ha_nn i (hik.trans (Nat.le_succ k))) hq1)
  have hterm : ∀ i ∈ Finset.Ico j (k + 1),
      Real.sqrt (2 * η) * Real.sqrt (a i - a (i + 1)) ≤
        Real.sqrt (2 * η) * Real.sqrt (2 * Real.sqrt (a i)) *
          Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1))) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
    have hai : 0 ≤ a i := ha_nn i (hik.trans (Nat.le_succ k))
    have hai1 : 0 ≤ a (i + 1) := ha_nn (i + 1) (Nat.succ_le_succ hik)
    have hsq_le : Real.sqrt (a (i + 1)) ≤ Real.sqrt (a i) := Real.sqrt_le_sqrt (ha_le i hik)
    have hsum_le : Real.sqrt (a i) + Real.sqrt (a (i + 1)) ≤ 2 * Real.sqrt (a i) := by linarith
    calc Real.sqrt (2 * η) * Real.sqrt (a i - a (i + 1))
        = Real.sqrt (2 * η) *
            (Real.sqrt (Real.sqrt (a i) + Real.sqrt (a (i + 1))) *
             Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1)))) := by
            congr 1
            rw [← Real.sqrt_mul (by positivity), ← sq_sub_sq, Real.sq_sqrt hai, Real.sq_sqrt hai1]
      _ ≤ Real.sqrt (2 * η) *
            (Real.sqrt (2 * Real.sqrt (a i)) *
             Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1)))) := by
            gcongr
      _ = Real.sqrt (2 * η) * Real.sqrt (2 * Real.sqrt (a i)) *
            Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1))) := by ring
  have hsum1 :
      ∑ i ∈ Finset.Ico j (k + 1), Real.sqrt (2 * η) * Real.sqrt (a i - a (i + 1)) ≤
        Real.sqrt (4 * η) *
          ∑ i ∈ Finset.Ico j (k + 1),
            Real.sqrt (Real.sqrt (a i)) * Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1))) := by
    have hrew : ∀ i ∈ Finset.Ico j (k + 1),
        Real.sqrt (2 * η) * Real.sqrt (2 * Real.sqrt (a i)) *
          Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1))) =
        Real.sqrt (4 * η) *
          (Real.sqrt (Real.sqrt (a i)) * Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1)))) := by
      intro i _
      have h2η : Real.sqrt (2 * η) * Real.sqrt 2 = Real.sqrt (4 * η) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        ring
      rw [Real.sqrt_mul (by positivity) (Real.sqrt (a i))]
      calc Real.sqrt (2 * η) * (Real.sqrt 2 * Real.sqrt (Real.sqrt (a i))) *
            Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1)))
          = (Real.sqrt (2 * η) * Real.sqrt 2) *
              (Real.sqrt (Real.sqrt (a i)) *
                Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1)))) := by ring
        _ = Real.sqrt (4 * η) *
              (Real.sqrt (Real.sqrt (a i)) *
                Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1)))) := by rw [h2η]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ (hterm i hi).trans_eq (hrew i hi)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico j (k + 1))
    (fun i ↦ Real.sqrt (Real.sqrt (a i)))
    (fun i ↦ Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1))))
  have hA_sq :
      ∑ i ∈ Finset.Ico j (k + 1), (Real.sqrt (Real.sqrt (a i))) ^ 2 =
        ∑ i ∈ Finset.Ico j (k + 1), Real.sqrt (a i) :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (Real.sqrt_nonneg _)
  have hB_sq :
      ∑ i ∈ Finset.Ico j (k + 1), (Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1)))) ^ 2 =
        Real.sqrt (a j) - Real.sqrt (a (k + 1)) := by
    have hsq : ∀ i ∈ Finset.Ico j (k + 1),
        (Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1)))) ^ 2 =
          Real.sqrt (a i) - Real.sqrt (a (i + 1)) := fun i hi ↦ by
      have hik := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
      exact Real.sq_sqrt (sub_nonneg.mpr (Real.sqrt_le_sqrt (ha_le i hik)))
    rw [Finset.sum_congr rfl hsq]
    exact sum_Ico_sub_rev_eq (fun i ↦ Real.sqrt (a i)) (by omega)
  rw [hA_sq, hB_sq] at hcs
  have hsum_sq_geom :
      ∑ i ∈ Finset.Ico j (k + 1), Real.sqrt (a i) ≤
        Real.sqrt (a 0) * Real.sqrt q ^ j / (1 - Real.sqrt q) := by
    have hsqrt_pow_eq : ∀ i : ℕ, Real.sqrt (q ^ i) = (Real.sqrt q) ^ i := fun i ↦ by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hq0 i), ih]
    have hterm_sq : ∀ i ∈ Finset.Ico j (k + 1),
        Real.sqrt (a i) ≤ Real.sqrt (a 0) * (Real.sqrt q) ^ i := by
      intro i hi
      have hik := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
      have h1 := Real.sqrt_le_sqrt (ha_geo i (hik.trans (Nat.le_succ k)))
      rw [Real.sqrt_mul (pow_nonneg hq0 i), hsqrt_pow_eq i, mul_comm] at h1
      exact h1
    have hq_sqrt_lt : Real.sqrt q < 1 := by
      have hq_lt : q < 1 := by dsimp [q]; linarith [mul_pos hη_pos hα]
      exact Real.sqrt_lt' one_pos |>.mpr (by simpa using hq_lt)
    have hgeom : ∑ i ∈ Finset.Ico j (k + 1), (Real.sqrt q) ^ i ≤
        (Real.sqrt q) ^ j / (1 - Real.sqrt q) :=
      geom_sum_Ico_le_of_lt_one (Real.sqrt_nonneg q) hq_sqrt_lt
    calc ∑ i ∈ Finset.Ico j (k + 1), Real.sqrt (a i)
        ≤ ∑ i ∈ Finset.Ico j (k + 1), Real.sqrt (a 0) * (Real.sqrt q) ^ i :=
            Finset.sum_le_sum hterm_sq
      _ = Real.sqrt (a 0) * ∑ i ∈ Finset.Ico j (k + 1), (Real.sqrt q) ^ i := by
            rw [Finset.mul_sum]
      _ ≤ Real.sqrt (a 0) * ((Real.sqrt q) ^ j / (1 - Real.sqrt q)) :=
            mul_le_mul_of_nonneg_left hgeom (Real.sqrt_nonneg _)
      _ = Real.sqrt (a 0) * (Real.sqrt q) ^ j / (1 - Real.sqrt q) := by ring
  have hsqrtj_bd : Real.sqrt (a j) - Real.sqrt (a (k + 1)) ≤
      Real.sqrt (a 0) * (Real.sqrt q) ^ j := by
    have hsqrt_pow_eq : ∀ n : ℕ, Real.sqrt (q ^ n) = (Real.sqrt q) ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hq0 m), ih]
    have hj_bd : Real.sqrt (a j) ≤ Real.sqrt (a 0) * (Real.sqrt q) ^ j := by
      have h1 := Real.sqrt_le_sqrt (ha_geo j (hjk.trans (Nat.le_succ k)))
      rw [Real.sqrt_mul (pow_nonneg hq0 j), hsqrt_pow_eq j, mul_comm] at h1
      exact h1
    linarith [Real.sqrt_nonneg (a (k + 1))]
  have hden_lb : η * α / 4 ≤ 1 - Real.sqrt q := by
    have hsq_half : Real.sqrt q ≤ 1 - η * α / 4 := by
      dsimp [q]
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith [sq_nonneg (η * α)]
    linarith
  have hden_pos : 0 < 1 - Real.sqrt q := lt_of_lt_of_le (by positivity) hden_lb
  have hprod_cs :
      (∑ i ∈ Finset.Ico j (k + 1),
        Real.sqrt (Real.sqrt (a i)) * Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1)))) ^ 2 ≤
      (4 / (η * α)) * (a 0 * ((Real.sqrt q) ^ j) ^ 2) := by
    have hdiff_nn : 0 ≤ Real.sqrt (a j) - Real.sqrt (a (k + 1)) := by
      clear hsum1 hcs hsum_sq_geom hsqrtj_bd
      have htele : a (k + 1) ≤ a j := by
        have : ∀ d : ℕ, j + d ≤ k + 1 → a (j + d) ≤ a j := fun d hd ↦ by
          induction d with
          | zero => simp
          | succ d ih => exact (ha_le (j + d) (by omega)).trans (ih (by omega))
        simpa [Nat.add_sub_of_le (hjk.trans (Nat.le_succ k))] using
          this (k + 1 - j) (by omega)
      exact sub_nonneg.mpr (Real.sqrt_le_sqrt htele)
    have hmul_cs := mul_le_mul hsum_sq_geom hsqrtj_bd hdiff_nn
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) j)) hden_pos.le)
    have ha0_nn : 0 ≤ a 0 := ha_nn 0 (Nat.zero_le _)
    have h4 : (Real.sqrt (a 0) * (Real.sqrt q) ^ j / (1 - Real.sqrt q)) *
        (Real.sqrt (a 0) * (Real.sqrt q) ^ j) ≤
        (4 / (η * α)) * (a 0 * ((Real.sqrt q) ^ j) ^ 2) := by
      have hinv : 1 / (1 - Real.sqrt q) ≤ 4 / (η * α) := by
        rw [div_le_div_iff₀ hden_pos (by positivity)]
        linarith
      calc (Real.sqrt (a 0) * (Real.sqrt q) ^ j / (1 - Real.sqrt q)) *
            (Real.sqrt (a 0) * (Real.sqrt q) ^ j)
          = (1 / (1 - Real.sqrt q)) * ((Real.sqrt (a 0)) ^ 2 * ((Real.sqrt q) ^ j) ^ 2) := by
              ring
        _ = (1 / (1 - Real.sqrt q)) * (a 0 * ((Real.sqrt q) ^ j) ^ 2) := by
              rw [Real.sq_sqrt ha0_nn]
        _ ≤ (4 / (η * α)) * (a 0 * ((Real.sqrt q) ^ j) ^ 2) :=
              mul_le_mul_of_nonneg_right hinv (mul_nonneg ha0_nn (sq_nonneg _))
    exact hcs.trans (hmul_cs.trans h4)
  have hsum_inner_le :
      ∑ i ∈ Finset.Ico j (k + 1),
        Real.sqrt (Real.sqrt (a i)) * Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1))) ≤
      Real.sqrt (4 / (η * α)) * Real.sqrt (a 0) * (Real.sqrt q) ^ j := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (∑ i ∈ Finset.Ico j (k + 1),
            Real.sqrt (Real.sqrt (a i)) *
              Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1)))) ^ 2
        ≤ (4 / (η * α)) * (a 0 * ((Real.sqrt q) ^ j) ^ 2) := hprod_cs
      _ = (Real.sqrt (4 / (η * α)) * Real.sqrt (a 0) * (Real.sqrt q) ^ j) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
              Real.sq_sqrt (ha_nn 0 (Nat.zero_le _))]
            ring
  have hmul_const : Real.sqrt (4 * η) * Real.sqrt (4 / (η * α)) = 4 / Real.sqrt α := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : (4 * η) * (4 / (η * α)) = 16 / α := by
      have hηne : η ≠ 0 := hη_pos.ne'
      field_simp
      norm_num
    rw [heq, Real.sqrt_div (by positivity), show Real.sqrt 16 = 4 from by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hrpow_q : (Real.sqrt q) ^ j = q ^ ((j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0]
    congr 1
    ring
  calc ∑ i ∈ Finset.Ico j (k + 1), Real.sqrt (2 * η) * Real.sqrt (a i - a (i + 1))
      ≤ Real.sqrt (4 * η) *
          ∑ i ∈ Finset.Ico j (k + 1),
            Real.sqrt (Real.sqrt (a i)) * Real.sqrt (Real.sqrt (a i) - Real.sqrt (a (i + 1))) :=
          hsum1
    _ ≤ Real.sqrt (4 * η) *
          (Real.sqrt (4 / (η * α)) * Real.sqrt (a 0) * (Real.sqrt q) ^ j) :=
          mul_le_mul_of_nonneg_left hsum_inner_le (Real.sqrt_nonneg _)
    _ = (Real.sqrt (4 * η) * Real.sqrt (4 / (η * α))) * Real.sqrt (a 0) * (Real.sqrt q) ^ j := by
          ring
    _ = (4 / Real.sqrt α) * Real.sqrt (a 0) * q ^ ((j : ℝ) / 2) := by
          rw [hmul_const, hrpow_q]

/-- **Discrete-time local Polyak–Łojasiewicz convergence for gradient descent under local
Lipschitz gradient**: let `E` be a Hilbert space, `r > 0`, `α > 0`, `L > 0`, `G ≥ 0`, and
`F : E → ℝ` be differentiable and non-negative on `Metric.closedBall x₀ (2 * r)` with
`L`-Lipschitz gradient on `Metric.closedBall x₀ (2 * r)`. Assume `‖∇ F x‖ ≤ G` and
`α * F x ≤ ‖∇ F x‖ ^ 2` on `Metric.closedBall x₀ r`, and `16 * F x₀ ≤ r ^ 2 * α`. Then for any
stepsize `η > 0` satisfying `η ≤ 1 / L`, `η * G ≤ r`, and `η * α ≤ 2`, the gradient descent
iterates `x_{k+1} = x_k - η • ∇ F x_k` remain in `Metric.closedBall x₀ r`, satisfy
`F (x_k) ≤ (1 - η * α / 2) ^ k * F x₀`, and converge to a zero `xStar ∈ Metric.closedBall x₀ r`
with `F xStar = 0` and `‖x_k - xStar‖ ≤ r * (1 - η * α / 2) ^ ((k : ℝ) / 2)`. -/
theorem localPolyakLojasiewicz_gradientDescent_of_lipschitz {F : E → ℝ} {x₀ : E} {r α L G η : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hL : 0 < L) (hη_pos : 0 < η)
    (hη_L : η ≤ 1 / L) (hη_G : η * G ≤ r) (hη_α : η * α ≤ 2)
    (hF_nn : ∀ x ∈ closedBall x₀ (2 * r), 0 ≤ F x)
    (hF_diff : ∀ x ∈ closedBall x₀ (2 * r), DifferentiableAt ℝ F x)
    (hF_lip : ∀ x ∈ closedBall x₀ (2 * r), ∀ y ∈ closedBall x₀ (2 * r),
      ‖∇ F x - ∇ F y‖ ≤ L * ‖x - y‖)
    (hG_bd : ∀ x ∈ closedBall x₀ r, ‖∇ F x‖ ≤ G)
    (hpl : ∀ x ∈ closedBall x₀ r, α * F x ≤ ‖∇ F x‖ ^ 2)
    (hrad : 16 * F x₀ ≤ r ^ 2 * α) :
    let xs : ℕ → E := Nat.rec x₀ (fun _ x ↦ x - η • ∇ F x)
    (∀ k : ℕ, xs k ∈ closedBall x₀ r ∧ F (xs k) ≤ (1 - η * α / 2) ^ k * F x₀) ∧
    ∃ xStar ∈ closedBall x₀ r,
      F xStar = 0 ∧ Tendsto xs atTop (𝓝 xStar) ∧
      ∀ k : ℕ, ‖xs k - xStar‖ ≤ r * (1 - η * α / 2) ^ ((k : ℝ) / 2) := by
  intro xs
  let q : ℝ := 1 - η * α / 2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith [mul_pos hη_pos hα]
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hFx₀_nn : 0 ≤ F x₀ := hF_nn x₀ (mem_closedBall_self (by linarith))
  have hC_le_r : (4 / Real.sqrt α) * Real.sqrt (F x₀) ≤ r := by
    refine le_of_sq_le_sq ?_ hr.le
    rw [mul_pow, div_pow, Real.sq_sqrt hα.le, Real.sq_sqrt hFx₀_nn]
    norm_num
    rw [div_mul_eq_mul_div, div_le_iff₀ hα]
    linarith
  have hmain : ∀ k : ℕ,
      (∀ i ≤ k, xs i ∈ closedBall x₀ r) ∧
      (∀ i ≤ k, F (xs i) ≤ q ^ i * F x₀) ∧
      (∀ i < k, F (xs (i + 1)) ≤ q * F (xs i)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ by omega⟩
      · obtain rfl := Nat.le_zero.mp hi; exact mem_closedBall_self hr.le
      · obtain rfl := Nat.le_zero.mp hi; simp [xs]
    | succ k ih =>
      rcases ih with ⟨ih_ball, ih_geo, ih_step⟩
      have hxk_ball : xs k ∈ closedBall x₀ r := ih_ball k le_rfl
      have hquad := quadratic_descent_on_closedBall hL hη_pos hη_L hη_G hF_diff hF_lip
        hG_bd hpl hxk_ball
      have hsucc_eq : xs (k + 1) = xs k - η • ∇ F (xs k) := rfl
      have hstep_k : F (xs (k + 1)) ≤ q * F (xs k) := hsucc_eq ▸ hquad.2
      have hgeo_k1 : F (xs (k + 1)) ≤ q ^ (k + 1) * F x₀ := by
        calc F (xs (k + 1)) ≤ q * F (xs k) := hstep_k
          _ ≤ q * (q ^ k * F x₀) := mul_le_mul_of_nonneg_left (ih_geo k le_rfl) hq0
          _ = q ^ (k + 1) * F x₀ := by ring
      have ha_nn : ∀ i ≤ k + 1, 0 ≤ F (xs i) := fun i hi ↦ by
        rcases Nat.lt_or_eq_of_le hi with hik | rfl
        · have hi_le : i ≤ k := Nat.lt_succ_iff.mp hik
          exact hF_nn _ (closedBall_subset_closedBall (by linarith) (ih_ball i hi_le))
        · exact hF_nn _ (by
            have hstep_norm : ‖xs (k + 1) - xs k‖ ≤ r := by
              have hsub : xs (k + 1) - xs k = (-η) • ∇ F (xs k) := by simp [hsucc_eq, neg_smul]
              rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]
              exact (mul_le_mul_of_nonneg_left (hG_bd _ hxk_ball) hη_pos.le).trans hη_G
            calc dist (xs (k + 1)) x₀
                ≤ dist (xs (k + 1)) (xs k) + dist (xs k) x₀ := dist_triangle _ _ _
              _ = ‖xs (k + 1) - xs k‖ + dist (xs k) x₀ := by rw [dist_eq_norm]
              _ ≤ r + r := add_le_add hstep_norm (mem_closedBall.mp hxk_ball)
              _ = 2 * r := by ring)
      have ha_dec : ∀ i ≤ k, F (xs (i + 1)) ≤ q * F (xs i) := fun i hi ↦ by
        rcases Nat.lt_or_eq_of_le hi with hik | rfl
        · exact ih_step i hik
        · exact hstep_k
      have ha_geo : ∀ i ≤ k + 1, F (xs i) ≤ q ^ i * F x₀ := fun i hi ↦ by
        rcases Nat.lt_or_eq_of_le hi with hik | rfl
        · exact ih_geo i (Nat.lt_succ_iff.mp hik)
        · exact hgeo_k1
      have hdist_k1 : dist (xs (k + 1)) x₀ ≤ r := by
        rw [dist_eq_norm, show xs (k + 1) - x₀ = xs (k + 1) - xs 0 from rfl]
        have htri : ‖xs (k + 1) - xs 0‖ ≤ ∑ i ∈ Finset.Ico 0 (k + 1), ‖xs (i + 1) - xs i‖ := by
          rw [← sum_Ico_sub_eq xs (Nat.zero_le (k + 1))]
          exact norm_sum_le _ _
        have hstep_len : ∀ i ∈ Finset.Ico 0 (k + 1),
            ‖xs (i + 1) - xs i‖ ≤ Real.sqrt (2 * η) * Real.sqrt (F (xs i) - F (xs (i + 1))) :=
          fun i hi ↦ gd_step_length_le_sqrt_diff hL hη_pos hη_L hη_G hF_diff hF_lip hG_bd hpl
            (ih_ball i (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2))
        have htail := gd_step_tail_sum_le (Nat.zero_le k) hη_pos hα hη_α ha_nn ha_dec ha_geo
        simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one] at htail
        exact htri.trans ((Finset.sum_le_sum hstep_len).trans (htail.trans hC_le_r))
      refine ⟨fun i hi ↦ ?_, ha_geo, fun i hi ↦ ha_dec i (Nat.lt_succ_iff.mp hi)⟩
      rcases Nat.lt_or_eq_of_le hi with hik | rfl
      · exact ih_ball i (Nat.lt_succ_iff.mp hik)
      · exact mem_closedBall.mpr hdist_k1
  have hball_all : ∀ k : ℕ, xs k ∈ closedBall x₀ r := fun k ↦ (hmain k).1 k le_rfl
  have hgeo_all : ∀ k : ℕ, F (xs k) ≤ q ^ k * F x₀ := fun k ↦ (hmain k).2.1 k le_rfl
  have hstep_all : ∀ k : ℕ, F (xs (k + 1)) ≤ q * F (xs k) := fun k ↦
    (hmain (k + 1)).2.2 k (Nat.lt_succ_self k)
  have htail_norm : ∀ {j k : ℕ}, j ≤ k →
      ‖xs k - xs j‖ ≤ r * q ^ ((j : ℝ) / 2) := by
    intro j k hjk
    rcases eq_or_lt_of_le hjk with rfl | hjk_lt
    · simp only [sub_self, norm_zero]
      exact mul_nonneg hr.le (Real.rpow_nonneg hq0 _)
    · obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hjk_lt
      rw [hk']
      have htri : ‖xs (j + 1 + k') - xs j‖ ≤
          ∑ i ∈ Finset.Ico j (j + k' + 1), ‖xs (i + 1) - xs i‖ := by
        rw [show j + 1 + k' = j + k' + 1 by ring, ← sum_Ico_sub_eq xs (by omega)]
        exact norm_sum_le _ _
      have hstep_len : ∀ i ∈ Finset.Ico j (j + k' + 1),
          ‖xs (i + 1) - xs i‖ ≤ Real.sqrt (2 * η) * Real.sqrt (F (xs i) - F (xs (i + 1))) :=
        fun i _ ↦ gd_step_length_le_sqrt_diff hL hη_pos hη_L hη_G hF_diff hF_lip hG_bd hpl
          (hball_all i)
      have htail := gd_step_tail_sum_le (j := j) (k := j + k') (by omega) hη_pos hα hη_α
        (fun i _ ↦ hF_nn _ (closedBall_subset_closedBall (by linarith) (hball_all i)))
        (fun i _ ↦ hstep_all i) (fun i _ ↦ hgeo_all i)
      have htail_r : (4 / Real.sqrt α) * Real.sqrt (F (xs 0)) * q ^ ((j : ℝ) / 2) ≤
          r * q ^ ((j : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hC_le_r (Real.rpow_nonneg hq0 _)
      exact htri.trans ((Finset.sum_le_sum hstep_len).trans
        (by simpa only [show j + 1 + k' = j + k' + 1 by ring] using htail.trans htail_r))
  have hcauchy : CauchySeq xs := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend0 : Tendsto (fun j : ℕ ↦ r * q ^ ((j : ℝ) / 2)) atTop (𝓝 0) := by
      have hhalf : Tendsto (fun j : ℕ ↦ (Real.sqrt q) ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg q)
          ((Real.sqrt_lt' one_pos).mpr (by simpa using hq1))
      have hrpow_eq : ∀ j : ℕ, r * q ^ ((j : ℝ) / 2) = r * (Real.sqrt q) ^ j := fun j ↦ by
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0]
        congr 1
        ring
      simpa only [hrpow_eq, mul_zero] using tendsto_const_nhds.mul hhalf
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend0) (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbd_N : r * q ^ ((N : ℝ) / 2) < ε / 2 := by
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hr.le (Real.rpow_nonneg hq0 _))] at h1
      exact h1
    have hdist_N : ∀ k ≥ N, dist (xs k) (xs N) < ε / 2 := fun k hk ↦ by
      rw [dist_eq_norm]
      exact (htail_norm hk).trans_lt hbd_N
    calc dist (xs m) (xs n) ≤ dist (xs m) (xs N) + dist (xs N) (xs n) := dist_triangle _ _ _
      _ = dist (xs m) (xs N) + dist (xs n) (xs N) := by rw [dist_comm (xs N) (xs n)]
      _ < ε / 2 + ε / 2 := add_lt_add (hdist_N m hm) (hdist_N n hn)
      _ = ε := add_halves ε
  obtain ⟨xStar, hxStar_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxStar_mem : xStar ∈ closedBall x₀ r :=
    isClosed_closedBall.mem_of_tendsto hxStar_tend (Eventually.of_forall hball_all)
  have hxStar_zero : F xStar = 0 := by
    have hF_cont : ContinuousAt F xStar :=
      (hF_diff xStar (closedBall_subset_closedBall (by linarith) hxStar_mem)).continuousAt
    have hF_tend : Tendsto (fun k ↦ F (xs k)) atTop (𝓝 (F xStar)) :=
      hF_cont.tendsto.comp hxStar_tend
    have hF_upper : Tendsto (fun k : ℕ ↦ q ^ k * F x₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul tendsto_const_nhds
    have hle0 : F xStar ≤ 0 :=
      le_of_tendsto_of_tendsto hF_tend hF_upper (Eventually.of_forall hgeo_all)
    exact le_antisymm hle0 (hF_nn xStar (closedBall_subset_closedBall (by linarith) hxStar_mem))
  refine ⟨fun k ↦ ⟨hball_all k, hgeo_all k⟩, xStar, hxStar_mem, hxStar_zero, hxStar_tend,
    fun k ↦ ?_⟩
  have htend_norm : Tendsto (fun m ↦ ‖xs m - xs k‖) atTop (𝓝 ‖xStar - xs k‖) :=
    (Filter.Tendsto.sub hxStar_tend tendsto_const_nhds).norm
  have hdist_k : ‖xStar - xs k‖ ≤ r * q ^ ((k : ℝ) / 2) :=
    le_of_tendsto htend_norm (eventually_atTop.2 ⟨k, fun m hm ↦ htail_norm hm⟩)
  simpa only [norm_sub_rev] using hdist_k

end GradientDescent

section GradientDescentProper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- **Gradient-descent local Polyak–Łojasiewicz convergence for `C²` objectives**: let `E` be a
proper Hilbert space, `r > 0`, `α > 0`, and `F : E → ℝ` be `C²` and non-negative on
`Metric.ball x₀ (3 * r)` (so on the compact convex set `Metric.closedBall x₀ (2 * r)`). Assume
`α * F x ≤ ‖∇ F x‖ ^ 2` for all `x ∈ Metric.closedBall x₀ r` and `16 * F x₀ ≤ r ^ 2 * α`. Then
there exists `η₀ > 0` such that for every stepsize `η ∈ Set.Ioo 0 η₀`, the iterates
`x_{k+1} = x_k - η • ∇ F x_k` stay in `Metric.closedBall x₀ r`, decay geometrically
`F (x_k) ≤ (1 - η * α / 2) ^ k * F x₀`, and converge to a zero `xStar ∈ Metric.closedBall x₀ r`
with `F xStar = 0` and `‖x_k - xStar‖ ≤ r * (1 - η * α / 2) ^ ((k : ℝ) / 2)`. -/
theorem localPolyakLojasiewicz_gradientDescent {F : E → ℝ} {x₀ : E} {r α : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hF_smooth : ContDiffOn ℝ 2 F (ball x₀ (3 * r)))
    (hF_nn : ∀ x ∈ ball x₀ (3 * r), 0 ≤ F x)
    (hpl : ∀ x ∈ closedBall x₀ r, α * F x ≤ ‖∇ F x‖ ^ 2)
    (hrad : 16 * F x₀ ≤ r ^ 2 * α) :
    ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀,
      let xs : ℕ → E := Nat.rec x₀ (fun _ x ↦ x - η • ∇ F x)
      (∀ k : ℕ, xs k ∈ closedBall x₀ r ∧ F (xs k) ≤ (1 - η * α / 2) ^ k * F x₀) ∧
      ∃ xStar ∈ closedBall x₀ r,
        F xStar = 0 ∧ Tendsto xs atTop (𝓝 xStar) ∧
        ∀ k : ℕ, ‖xs k - xStar‖ ≤ r * (1 - η * α / 2) ^ ((k : ℝ) / 2) := by
  have hU : IsOpen (ball x₀ (3 * r)) := isOpen_ball
  have hK2 : closedBall x₀ (2 * r) ⊆ ball x₀ (3 * r) := closedBall_subset_ball (by linarith)
  have hgrad_c1 : ContDiffOn ℝ 1 (∇ F) (ball x₀ (3 * r)) :=
    contDiffOn_gradient hU hF_smooth (by decide)
  have hgrad_lip : ∃ L : ℝ≥0, LipschitzOnWith L (∇ F) (closedBall x₀ (2 * r)) :=
    (hgrad_c1.mono hK2).exists_lipschitzOnWith one_ne_zero (convex_closedBall x₀ (2 * r))
      (isCompact_closedBall x₀ (2 * r))
  rcases hgrad_lip with ⟨Lnn, hLnn⟩
  let L : ℝ := max (Lnn : ℝ) 1
  have hL : 0 < L := by positivity
  have hF_lip : ∀ x ∈ closedBall x₀ (2 * r), ∀ y ∈ closedBall x₀ (2 * r),
      ‖∇ F x - ∇ F y‖ ≤ L * ‖x - y‖ := fun x hx y hy ↦ by
    have h1 := hLnn.norm_sub_le hx hy
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hG_exists : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ∈ closedBall x₀ r, ‖∇ F x‖ ≤ G := by
    have hcont_grad : ContinuousOn (fun x ↦ ‖∇ F x‖) (closedBall x₀ r) :=
      (hgrad_c1.continuousOn.mono (closedBall_subset_ball (by linarith))).norm
    obtain ⟨x_max, -, hx_max⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn
      ⟨x₀, mem_closedBall_self hr.le⟩ hcont_grad
    exact ⟨‖∇ F x_max‖, norm_nonneg _, fun x hx ↦ hx_max hx⟩
  rcases hG_exists with ⟨G, hG_nn, hG_bd⟩
  let G' : ℝ := max G 1
  have hG' : 0 < G' := by positivity
  let η₀ : ℝ := min (1 / L) (min (r / G') (2 / α))
  have hη₀ : 0 < η₀ := lt_min (by positivity) (lt_min (div_pos hr hG') (div_pos two_pos hα))
  refine ⟨η₀, hη₀, fun η hη ↦ ?_⟩
  have hη_L : η ≤ 1 / L := hη.2.le.trans (min_le_left _ _)
  have hη_G : η * G' ≤ r := by
    have h1 : η ≤ r / G' := hη.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (le_div_iff₀ hG').mp h1
  have hη_α : η * α ≤ 2 := by
    have h1 : η ≤ 2 / α := hη.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (le_div_iff₀ hα).mp h1
  have hF_diff : ∀ x ∈ closedBall x₀ (2 * r), DifferentiableAt ℝ F x := fun x hx ↦
    (hF_smooth.differentiableOn (by decide)).differentiableAt (hU.mem_nhds (hK2 hx))
  exact localPolyakLojasiewicz_gradientDescent_of_lipschitz hr hα hL hη.1 hη_L hη_G hη_α
    (fun x hx ↦ hF_nn x (hK2 hx)) hF_diff hF_lip
    (fun x hx ↦ (hG_bd x hx).trans (le_max_left _ _)) hpl hrad

end GradientDescentProper

section Witnesses

private lemma real_gradient_eq_deriv {f : ℝ → ℝ} {d x : ℝ} (hd : HasDerivAt f d x) :
    ∇ f x = d := by
  simpa using hd.hasGradientAt.gradient

/-- **Active continuous-time witness**: for `F(x) = x ^ 2` on `ℝ`, `x₀ = 1`, `r = 2`, `α = 4`,
the local PŁ condition and radius condition `4 * F x₀ ≤ r ^ 2 * α` hold, yielding exponential decay
and convergence to `xStar = 0`. -/
theorem localPolyakLojasiewicz_gradientFlow_witness :
    ∃ φ : ℝ → ℝ,
      φ 0 = 1 ∧
      (∀ t ∈ Ici (0 : ℝ),
        φ t ∈ closedBall (1 : ℝ) 2 ∧ (φ t) ^ 2 ≤ 1 * Real.exp (-4 * t)) ∧
      ∃ xStar ∈ closedBall (1 : ℝ) 2,
        xStar ^ 2 = 0 ∧ Tendsto φ atTop (𝓝 xStar) := by
  let F : ℝ → ℝ := fun x ↦ x ^ 2
  have hF_smooth : ContDiffOn ℝ 2 F (ball (1 : ℝ) (2 * 2)) :=
    (contDiff_id.pow 2).contDiffOn
  have hgrad_sq : ∀ x : ℝ, ‖∇ F x‖ ^ 2 = 4 * x ^ 2 := fun x ↦ by
    have hd : HasDerivAt F (2 * x) x := by simpa [F] using hasDerivAt_pow 2 x
    rw [real_gradient_eq_deriv hd, Real.norm_eq_abs, sq_abs]
    ring
  obtain ⟨φ, hφ0, hφ_sol, ⟨xStar, hxStar_mem, hxStar_zero, hxStar_tend, _⟩, _⟩ :=
    localPolyakLojasiewicz_gradientFlow (x₀ := (1 : ℝ)) (r := 2) (α := 4)
      (by norm_num) (by norm_num) hF_smooth (fun x _ ↦ sq_nonneg x)
      (fun x _ ↦ by rw [hgrad_sq x]) (by norm_num [F])
  exact ⟨φ, hφ0, fun t ht ↦ ⟨(hφ_sol t ht).1, by simpa [F] using (hφ_sol t ht).2.2⟩,
    xStar, hxStar_mem, hxStar_zero, hxStar_tend⟩

/-- **Sharpness witness for the radius condition**: for `F(x) = (x - 2) ^ 2 / 4` on `ℝ` at
`x₀ = 0` and `r = 1`, `F` is smooth and non-negative with `‖∇ F x‖ ^ 2 = F x` (`α = 1`), yet
`4 * F 0 = 4 > 1 = r ^ 2 * α`, and the gradient flow `φ(t) = 2 - 2 * exp (-t / 2)` escapes
`closedBall 0 1` at `t = 4`. -/
theorem not_localPolyakLojasiewicz_without_radius_witness :
    let F : ℝ → ℝ := fun x ↦ (x - 2) ^ 2 / 4
    let φ : ℝ → ℝ := fun t ↦ 2 - 2 * Real.exp (-t / 2)
    ContDiffOn ℝ 2 F (ball (0 : ℝ) (2 * 1)) ∧
    (∀ x ∈ ball (0 : ℝ) (2 * 1), 0 ≤ F x) ∧
    (∀ x ∈ closedBall (0 : ℝ) 1, 1 * F x ≤ ‖∇ F x‖ ^ 2) ∧
    φ 0 = 0 ∧
    (∀ t : ℝ, HasDerivAt φ (-∇ F (φ t)) t) ∧
    (∃ t ≥ (0 : ℝ), φ t ∉ closedBall (0 : ℝ) 1) := by
  intro F φ
  have hgrad : ∀ x : ℝ, ∇ F x = (x - 2) / 2 := fun x ↦ by
    have hd : HasDerivAt F ((x - 2) / 2) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y - 2) 1 x := (hasDerivAt_id x).sub_const 2
      have h2 := (h1.pow 2).div_const 4
      refine h2.congr_deriv ?_
      ring
    exact real_gradient_eq_deriv hd
  refine ⟨((contDiff_id.sub contDiff_const).pow 2).div_const 4 |>.contDiffOn,
    fun x _ ↦ by positivity, fun x _ ↦ ?_, by norm_num [φ], fun t ↦ ?_, 4, by norm_num, ?_⟩
  · rw [hgrad x, Real.norm_eq_abs, sq_abs]
    dsimp [F]
    linarith [show ((x - 2) / 2) ^ 2 = (x - 2) ^ 2 / 4 from by ring]
  · rw [hgrad (φ t)]
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2)) (-(1 / 2) * Real.exp (-t / 2)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t := by
        refine ((hasDerivAt_id t).neg.div_const 2).congr_deriv ?_
        norm_num
      simpa [mul_comm] using hlin.exp
    have hd_φ : HasDerivAt φ (Real.exp (-t / 2)) t := by
      have h1 := (hd_exp.const_mul 2).const_sub 2
      refine h1.congr_deriv ?_
      ring
    refine hd_φ.congr_deriv ?_
    dsimp [φ]
    ring
  · rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le]
    have hexp_lt : Real.exp (-2 : ℝ) < 1 / 2 := by
      have hgt : (2 : ℝ) < Real.exp 2 := by
        linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by norm_num) hgt
    have hval : φ 4 = 2 - 2 * Real.exp (-2 : ℝ) := by norm_num [φ]
    rw [hval]
    have : 1 < 2 - 2 * Real.exp (-2 : ℝ) := by linarith
    exact lt_of_lt_of_le this (le_abs_self _)

/-- **Active discrete-time witness**: for `F(x) = x ^ 2` on `ℝ` with `x₀ = 1`, `r = 2`, `α = 4`,
the gradient descent theorem yields a positive stepsize threshold `η₀ > 0` and geometric decay
within `closedBall 1 2` for every `η ∈ Set.Ioo 0 η₀`. -/
theorem localPolyakLojasiewicz_gradientDescent_witness :
    ∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀,
      let xs : ℕ → ℝ := Nat.rec (1 : ℝ) (fun _ x ↦ x - η • ∇ (fun y : ℝ ↦ y ^ 2) x)
      (∀ k : ℕ, xs k ∈ closedBall (1 : ℝ) 2 ∧ (xs k) ^ 2 ≤ (1 - η * 4 / 2) ^ k * 1) ∧
      ∃ xStar ∈ closedBall (1 : ℝ) 2, xStar ^ 2 = 0 ∧ Tendsto xs atTop (𝓝 xStar) := by
  let F : ℝ → ℝ := fun x ↦ x ^ 2
  have hF_smooth : ContDiffOn ℝ 2 F (ball (1 : ℝ) (3 * 2)) := (contDiff_id.pow 2).contDiffOn
  have hgrad_sq : ∀ x : ℝ, ‖∇ F x‖ ^ 2 = 4 * x ^ 2 := fun x ↦ by
    have hd : HasDerivAt F (2 * x) x := by simpa [F] using hasDerivAt_pow 2 x
    rw [real_gradient_eq_deriv hd, Real.norm_eq_abs, sq_abs]
    ring
  obtain ⟨η₀, hη₀, hgd⟩ := localPolyakLojasiewicz_gradientDescent (x₀ := (1 : ℝ)) (r := 2) (α := 4)
    (by norm_num) (by norm_num) hF_smooth (fun x _ ↦ sq_nonneg x)
    (fun x _ ↦ by rw [hgrad_sq x]) (by norm_num [F])
  refine ⟨η₀, hη₀, fun η hη ↦ ?_⟩
  obtain ⟨hiter, xStar, hxStar_mem, hxStar_zero, hxStar_tend, _⟩ := hgd η hη
  exact ⟨fun k ↦ ⟨(hiter k).1, by simpa [F] using (hiter k).2⟩,
    xStar, hxStar_mem, hxStar_zero, hxStar_tend⟩

end Witnesses

end Optimization
