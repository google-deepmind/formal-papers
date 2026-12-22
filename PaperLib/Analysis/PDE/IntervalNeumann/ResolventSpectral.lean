/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.IntervalNeumann.Resolvent
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.Fourier.CosineSeries
import PaperLib.Analysis.PDE.IntervalNeumann.Poincare
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.ProjIcc

/-!
# Banach-Space Neumann Resolvent Compactness, Cosine Projections, and Spectral Tail Bounds

Lifts the classical 1D Neumann Helmholtz resolvent on `[0, L]` (`0 < L`) from
`PaperLib.Analysis.PDE.IntervalNeumann.Resolvent` to a bounded linear operator
`PDE.neumannResolventCLM` on `C(Icc 0 L, ℝ)`, establishes Arzelà–Ascoli precompactness on closed
balls and arbitrary bounded sets, constructs the cosine eigenmodes `PDE.neumannCosMode`,
finite-rank subspaces `PDE.neumannCosSubspace`, and commuting Fourier cosine projections
`PDE.neumannCosProj`, and proves both the sharp `L²(0, L)` spectral tail bound
`1 / (1 + ((N + 1) * π / L) ^ 2)` and the uniform `C(Icc 0 L, ℝ)` operator-norm decay
`L ^ 2 / ((N + 1) * π)`.

## Main declarations

* `PDE.neumannResolventCLM`, `PDE.norm_neumannResolventCLM_le`, `PDE.neumannResolventCLM_ode`,
  `PDE.isCompact_closure_neumannResolventCLM_image_closedBall`,
  `PDE.isCompact_closure_image_neumannResolventCLM`:
  contractive continuous linear resolvent on `C(Icc 0 L, ℝ)` and Arzelà–Ascoli compactness.
* `PDE.neumannCosMode`, `PDE.neumannResolventCLM_neumannCosMode`, `PDE.neumannCosSubspace`,
  `PDE.neumannCosCoeff`, `PDE.neumannCosProj`, `PDE.neumannCosProj_idem`,
  `PDE.neumannResolventCLM_comp_neumannCosProj`:
  cosine eigenmodes, finite-dimensional subspaces, and commuting finite-rank projections.
* `PDE.integral_sq_intervalNeumannResolvent_le_of_forall_cos_eq_zero`,
  `PDE.integral_sq_neumannResolventCLM_sub_neumannCosProj_le`,
  `PDE.norm_neumannResolventCLM_comp_sub_neumannCosProj_le`,
  `PDE.exists_norm_neumannResolventCLM_comp_sub_lt`:
  sharp `L²` spectral multiplier bound `1 / (1 + ((N + 1) * π / L) ^ 2)` and uniform `C([0, L])`
  operator-norm tail decay.
* `PDE.neumannResolventCLM_const_one`, `PDE.norm_neumannResolventCLM_eq_one`,
  `PDE.neumannResolventCLM_cos_mode_witness`, `PDE.neumannResolventCLM_succ_mode_tail_eq`,
  `PDE.neumannCosMode_succ_not_mem_neumannCosSubspace`:
  exact operator-norm and `(N + 1)`-st mode sharpness witnesses.

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PDE

open MeasureTheory Filter Metric Real Set Topology intervalIntegral
open scoped Interval BoundedContinuousFunction

/-! ### Private Cauchy–Schwarz and zero-crossing helpers -/

section Helpers

private lemma sq_intervalIntegral_mul_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  have hf_u : ContinuousOn f [[a, b]] := by rwa [uIcc_of_le hab]
  have hg_u : ContinuousOn g [[a, b]] := by rwa [uIcc_of_le hab]
  have hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b := (hf_u.pow 2).intervalIntegrable
  have hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b := (hg_u.pow 2).intervalIntegrable
  have hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b := (hf_u.mul hg_u).intervalIntegrable
  set A := ∫ x in a..b, f x ^ 2; set B := ∫ x in a..b, f x * g x; set C := ∫ x in a..b, g x ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t ↦ by
    have hnn : 0 ≤ ∫ x in a..b, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ ↦ by
        rw [show (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 = (t * f x - g x) ^ 2 by ring]
        exact sq_nonneg _
    rw [intervalIntegral.integral_add ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2,
      intervalIntegral.integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have h := hquad ((C + 1) / (2 * B)); rw [← hA0] at h
      have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
      linarith
    rw [hB0, ← hA0]; norm_num
  · have hmul : 0 ≤ A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) := mul_nonneg hA (hquad (B / A))
    have hne : A ≠ 0 := hApos.ne'
    have hid : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by field_simp; ring
    linarith

private lemma exists_eq_zero_of_intervalIntegral_eq_zero {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 L)) (hv_int : ∫ x in (0 : ℝ)..L, v x = 0) :
    ∃ x₀ ∈ Icc 0 L, v x₀ = 0 := by
  by_contra hne; push Not at hne
  let sgn : ℝ := if 0 < v 0 then 1 else -1; let w : ℝ → ℝ := fun x ↦ sgn * v x
  have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  have hw_cont : ContinuousOn w (Icc 0 L) := continuousOn_const.mul hv_cont
  have hw0 : 0 < w 0 := by
    dsimp [w, sgn]
    rcases lt_or_gt_of_ne (hne 0 (left_mem_Icc.mpr hL.le)) with hlt | hgt
    · simp only [hlt.not_gt, ↓reduceIte]; linarith
    · simp only [hgt, ↓reduceIte]; linarith
  have hw_pos : ∀ x ∈ Icc 0 L, 0 < w x := fun x hx ↦ by
    have hwx_ne : w x ≠ 0 := mul_ne_zero hsgn_ne (hne x hx)
    by_contra hle
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := intermediate_value_Icc' hx.1
      (hw_cont.mono (Icc_subset_Icc_right hx.2))
      ⟨(lt_of_le_of_ne (not_lt.mp hle) hwx_ne).le, hw0.le⟩
    exact absurd hx₀_eq (mul_ne_zero hsgn_ne (hne x₀ ⟨hx₀.1, hx₀.2.trans hx.2⟩))
  obtain ⟨xm, hxm, hxm_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) hw_cont
  have hle := intervalIntegral.integral_mono_on (μ := volume) hL.le intervalIntegrable_const
    ((hw_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable) fun x hx ↦ hxm_min hx
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, hv_int, mul_zero] at hle
  nlinarith [hw_pos xm hxm]

end Helpers

/-! ### Section 1: Bounded Linear Resolvent on `C(Icc 0 L, ℝ)` and Arzelà–Ascoli Compactness -/

section ResolventCLM

private def neumannResolventLM (L : ℝ) (hL : 0 < L) :
    C(Icc 0 L, ℝ) →ₗ[ℝ] C(Icc 0 L, ℝ) where
  toFun g := ⟨fun x ↦ intervalNeumannResolvent L (Set.IccExtend hL.le g) x,
    ((continuous_intervalNeumannResolvent hL
      (g.continuous.Icc_extend' (h := hL.le)).continuousOn).comp continuous_subtypeVal)⟩
  map_add' g₁ g₂ := by
    ext x
    exact intervalNeumannResolvent_add ((g₁.continuous.Icc_extend' (h := hL.le)).intervalIntegrable
      0 L) ((g₂.continuous.Icc_extend' (h := hL.le)).intervalIntegrable 0 L) x
  map_smul' c g := by
    ext x; exact intervalNeumannResolvent_smul L c (Set.IccExtend hL.le g) x

/-- Continuous linear Neumann resolvent `(-d²/dx² + I)⁻¹` on `C(Icc 0 L, ℝ)` for `0 < L`. -/
def neumannResolventCLM (L : ℝ) (hL : 0 < L) : C(Icc 0 L, ℝ) →L[ℝ] C(Icc 0 L, ℝ) :=
  (neumannResolventLM L hL).mkContinuous 1 fun g ↦ by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]; intro x
    refine abs_intervalNeumannResolvent_le hL x.property
      ((g.continuous.Icc_extend' (h := hL.le)).intervalIntegrable 0 L) fun s hs ↦ ?_
    rw [Set.IccExtend_of_mem hL.le g hs]; exact g.norm_coe_le_norm ⟨s, hs⟩

/-- Pointwise evaluation formula for `neumannResolventCLM`. -/
@[simp, grind =]
theorem neumannResolventCLM_apply (L : ℝ) (hL : 0 < L) (g : C(Icc 0 L, ℝ)) (x : Icc 0 L) :
    neumannResolventCLM L hL g x =
      intervalNeumannResolvent L (Set.IccExtend hL.le g) x := by rfl

/-- Explicit integral formula for `neumannResolventCLM`. -/
theorem neumannResolventCLM_def (L : ℝ) (hL : 0 < L) (g : C(Icc 0 L, ℝ)) (x : Icc 0 L) :
    neumannResolventCLM L hL g x =
      ∫ s in (0 : ℝ)..L, intervalNeumannKernel L x s * Set.IccExtend hL.le g s := by
  rw [neumannResolventCLM_apply, intervalNeumannResolvent_def]

/-- Uniform operator norm bound `‖neumannResolventCLM L hL‖ ≤ 1`. -/
theorem norm_neumannResolventCLM_le (L : ℝ) (hL : 0 < L) :
    ‖neumannResolventCLM L hL‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Classical ODE and Neumann boundary-value bridge for `neumannResolventCLM L hL g`. -/
theorem neumannResolventCLM_ode (L : ℝ) (hL : 0 < L) (g : C(Icc 0 L, ℝ)) :
    let v := intervalNeumannResolvent L (Set.IccExtend hL.le g)
    let v' := intervalNeumannResolventDeriv L (Set.IccExtend hL.le g)
    (∀ x (hx : x ∈ Icc 0 L), neumannResolventCLM L hL g ⟨x, hx⟩ = v x) ∧
      ContinuousOn v (Icc 0 L) ∧ ContinuousOn v' (Icc 0 L) ∧ Differentiable ℝ v ∧
      (∀ x ∈ Icc 0 L, HasDerivAt v (v' x) x) ∧
      (∀ x (hx : x ∈ Ioo 0 L), HasDerivAt v' (v x - g ⟨x, Ioo_subset_Icc_self hx⟩) x) ∧
      HasDerivWithinAt v 0 (Ici 0) 0 ∧ HasDerivWithinAt v 0 (Iic L) L ∧
      (∀ x ∈ Icc 0 L, |v' x| ≤ ‖g‖) := by
  have hg : ContinuousOn (Set.IccExtend hL.le g) (Icc 0 L) :=
    (g.continuous.Icc_extend' (h := hL.le)).continuousOn
  refine ⟨fun _ _ ↦ rfl, (continuous_intervalNeumannResolvent hL hg).continuousOn,
    continuousOn_intervalNeumannResolventDeriv hL hg, differentiable_intervalNeumannResolvent hL hg,
    fun x hx ↦ hasDerivAt_intervalNeumannResolvent hL hg hx, fun x hx ↦ ?_,
    hasDerivWithinAt_intervalNeumannResolvent_zero hL hg,
    hasDerivWithinAt_intervalNeumannResolvent_right hL hg,
    fun x hx ↦ abs_intervalNeumannResolventDeriv_le hL hg hx fun s hs ↦ ?_⟩
  · simpa [Set.IccExtend_of_mem hL.le g (Ioo_subset_Icc_self hx)] using
      hasDerivAt_intervalNeumannResolventDeriv hL hg hx
  · rw [Set.IccExtend_of_mem hL.le g hs]; exact g.norm_coe_le_norm ⟨s, hs⟩

/-- Precompactness of the image of every closed ball under `neumannResolventCLM L hL` in
`C(Icc 0 L, ℝ)`, proved via Arzelà–Ascoli (`BoundedContinuousFunction.arzela_ascoli`) transferred
along `ContinuousMap.isometryEquivBoundedOfCompact`. -/
theorem isCompact_closure_neumannResolventCLM_image_closedBall (L : ℝ) (hL : 0 < L) (r : ℝ) :
    IsCompact (closure (neumannResolventCLM L hL '' Metric.closedBall 0 r)) := by
  let Φ := ContinuousMap.isometryEquivBoundedOfCompact (Icc 0 L) ℝ
  let S : Set C(Icc 0 L, ℝ) := neumannResolventCLM L hL '' Metric.closedBall 0 r
  let A : Set (Icc 0 L →ᵇ ℝ) := Φ '' S; let R : ℝ := max r 0
  have hcompA : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) R)
      (isCompact_closedBall 0 R) A ?_ ?_
    · rintro _ x ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have hgn : ‖g‖ ≤ R := (mem_closedBall_zero_iff.mp hg).trans (le_max_left _ _)
      have hbd : ‖neumannResolventCLM L hL g‖ ≤ ‖g‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by
          nlinarith [norm_neumannResolventCLM_le L hL, norm_nonneg g])
      exact ((neumannResolventCLM L hL g).norm_coe_le_norm x).trans (hbd.trans hgn)
    · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ R * t)
        (by simpa only [mul_zero] using (continuous_const_mul R).tendsto 0) _ ?_
      rintro x y ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩⟩
      have hgn : ‖g‖ ≤ R := (mem_closedBall_zero_iff.mp hg).trans (le_max_left _ _)
      obtain ⟨happly, _, hv'_cont, _, hv_deriv, _, _, _, hv'_bd⟩ := neumannResolventCLM_ode L hL g
      have hsub : [[(x : ℝ), (y : ℝ)]] ⊆ Icc 0 L := Set.uIcc_subset_Icc x.property y.property
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ hv_deriv z (hsub hz))
        ((hv'_cont.mono hsub).intervalIntegrable)
      have hnorm : ‖intervalNeumannResolvent L (Set.IccExtend hL.le g) y -
          intervalNeumannResolvent L (Set.IccExtend hL.le g) x‖ ≤ R * |y.val - x.val| := by
        rw [← hftc]
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦
          (hv'_bd z (hsub (Set.uIoc_subset_uIcc hz))).trans hgn
      change dist (neumannResolventCLM L hL g x) (neumannResolventCLM L hL g y) ≤ R * dist x y
      rw [happly x.val x.property, happly y.val y.property, Real.dist_eq]
      simpa only [Real.norm_eq_abs, Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hnorm
  have himg : Φ.symm.toHomeomorph '' closure A = closure S := by
    rw [Φ.symm.toHomeomorph.image_closure, ← Set.image_comp,
      show (Φ.symm.toHomeomorph ∘ Φ : C(Icc 0 L, ℝ) → C(Icc 0 L, ℝ)) = id from
        funext fun u ↦ Φ.symm_apply_apply u, Set.image_id]
  rw [← himg]; exact hcompA.image Φ.symm.continuous

/-- Compactness of the Neumann resolvent operator on `C(Icc 0 L, ℝ)`: every bounded subset of
`C(Icc 0 L, ℝ)` has precompact image under `neumannResolventCLM L hL`. -/
theorem isCompact_closure_image_neumannResolventCLM (L : ℝ) (hL : 0 < L)
    {s : Set C(Icc 0 L, ℝ)} (hs : Bornology.IsBounded s) :
    IsCompact (closure (neumannResolventCLM L hL '' s)) := by
  obtain ⟨r, hr⟩ := hs.subset_closedBall 0
  exact (isCompact_closure_neumannResolventCLM_image_closedBall L hL r).of_isClosed_subset
    isClosed_closure (closure_mono (Set.image_mono hr))

end ResolventCLM

/-! ### Section 2: Cosine Eigenmodes, Finite-Rank Subspaces, and Commuting Projections -/

section CosineModesAndProjections

/-- `j`-th Neumann cosine eigenmode `x ↦ cos (j π x / L)` as a continuous function on `[0, L]`. -/
def neumannCosMode (L : ℝ) (j : ℕ) : C(Icc 0 L, ℝ) :=
  ⟨fun x ↦ cos (j * π * x / L), continuous_cos.comp (by fun_prop)⟩

/-- Pointwise evaluation formula for `neumannCosMode`. -/
@[simp, grind =]
theorem neumannCosMode_apply (L : ℝ) (j : ℕ) (x : Icc 0 L) :
    neumannCosMode L j x = cos (j * π * x / L) := by rfl

/-- Uniform norm bound `‖neumannCosMode L j‖ ≤ 1`. -/
theorem norm_neumannCosMode_le (L : ℝ) (j : ℕ) : ‖neumannCosMode L j‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro x; rw [neumannCosMode_apply, Real.norm_eq_abs]; exact abs_cos_le_one _

private lemma norm_neumannCosMode_eq_one {L : ℝ} (hL : 0 < L) (j : ℕ) :
    ‖neumannCosMode L j‖ = 1 :=
  le_antisymm (norm_neumannCosMode_le L j) <| by
    simpa [neumannCosMode_apply] using
      (neumannCosMode L j).norm_coe_le_norm ⟨0, left_mem_Icc.mpr hL.le⟩

/-- Exact eigenfunction action of `neumannResolventCLM L hL` on the `j`-th Neumann cosine mode:
`R_L (cos (j π x / L)) = (1 + (j π / L)^2)⁻¹ cos (j π x / L)`. -/
theorem neumannResolventCLM_neumannCosMode (L : ℝ) (hL : 0 < L) (j : ℕ) :
    neumannResolventCLM L hL (neumannCosMode L j) =
      (1 + ((j : ℝ) * π / L) ^ 2)⁻¹ • neumannCosMode L j := by
  ext x
  rw [neumannResolventCLM_apply, smul_apply, neumannCosMode_apply, smul_eq_mul]
  have hcongr : intervalNeumannResolvent L (Set.IccExtend hL.le (neumannCosMode L j)) x.val =
      intervalNeumannResolvent L (fun s ↦ cos (j * π * s / L)) x.val := by
    rw [intervalNeumannResolvent_def, intervalNeumannResolvent_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hL.le] at hs; rw [Set.IccExtend_of_mem hL.le _ hs, neumannCosMode_apply]
  rw [hcongr, intervalNeumannResolvent_cos_mode hL j x.property]

/-- Finite-dimensional subspace of `C(Icc 0 L, ℝ)` spanned by the Neumann cosine modes
`0 ≤ j ≤ N`. -/
def neumannCosSubspace (L : ℝ) (N : ℕ) : Submodule ℝ C(Icc 0 L, ℝ) :=
  Submodule.span ℝ ((fun j ↦ neumannCosMode L j) '' Set.Iic N)

/-- Unfolding formula for `neumannCosSubspace`. -/
theorem neumannCosSubspace_def (L : ℝ) (N : ℕ) :
    neumannCosSubspace L N = Submodule.span ℝ ((fun j ↦ neumannCosMode L j) '' Set.Iic N) := by rfl

/-- `neumannCosSubspace L N` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalNeumannCosSubspace (L : ℝ) (N : ℕ) :
    FiniteDimensional ℝ (neumannCosSubspace L N) := by
  rw [neumannCosSubspace_def]; exact FiniteDimensional.span_of_finite ℝ ((Set.finite_Iic N).image _)

private def neumannCosCoeffLM (L : ℝ) (hL : 0 < L) (j : ℕ) : C(Icc 0 L, ℝ) →ₗ[ℝ] ℝ where
  toFun g := (if j = 0 then L⁻¹ else 2 / L) *
    ∫ s in (0 : ℝ)..L, Set.IccExtend hL.le g s * cos (j * π * s / L)
  map_add' g₁ g₂ := by
    have hcos : Continuous (fun s : ℝ ↦ cos (j * π * s / L)) := continuous_cos.comp (by fun_prop)
    have h1 : IntervalIntegrable (fun s ↦ Set.IccExtend hL.le g₁ s * cos (j * π * s / L))
        volume 0 L := ((g₁.continuous.Icc_extend' (h := hL.le)).mul hcos).intervalIntegrable 0 L
    have h2 : IntervalIntegrable (fun s ↦ Set.IccExtend hL.le g₂ s * cos (j * π * s / L))
        volume 0 L := ((g₂.continuous.Icc_extend' (h := hL.le)).mul hcos).intervalIntegrable 0 L
    simp_rw [show ∀ s, Set.IccExtend hL.le (g₁ + g₂) s =
      Set.IccExtend hL.le g₁ s + Set.IccExtend hL.le g₂ s from fun _ ↦ rfl, add_mul]
    rw [intervalIntegral.integral_add h1 h2, mul_add]
  map_smul' c g := by
    simp_rw [show ∀ s, Set.IccExtend hL.le (c • g) s = c * Set.IccExtend hL.le g s from fun _ ↦ rfl,
      mul_assoc]
    rw [intervalIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul, mul_left_comm]

/-- Continuous linear `j`-th Fourier cosine coefficient functional on `C(Icc 0 L, ℝ)`:
`c₀(g) = L⁻¹ ∫_0^L g` and `c_j(g) = (2 / L) ∫_0^L g(s) cos (j π s / L) ds` for `j ≥ 1`. -/
def neumannCosCoeff (L : ℝ) (hL : 0 < L) (j : ℕ) : C(Icc 0 L, ℝ) →L[ℝ] ℝ :=
  (neumannCosCoeffLM L hL j).mkContinuous 2 fun g ↦ by
    change |(if j = 0 then L⁻¹ else 2 / L) *
        ∫ s in (0 : ℝ)..L, Set.IccExtend hL.le g s * cos (j * π * s / L)| ≤ 2 * ‖g‖
    have hint : |∫ s in (0 : ℝ)..L, Set.IccExtend hL.le g s * cos (j * π * s / L)| ≤ ‖g‖ * L := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := L)
        (C := ‖g‖) (f := fun s ↦ Set.IccExtend hL.le g s * cos (j * π * s / L)) fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |Set.IccExtend hL.le g s| ≤ ‖g‖ := g.norm_coe_le_norm (Set.projIcc 0 L hL.le s)
          simpa only [mul_one] using mul_le_mul h1 (abs_cos_le_one (j * π * s / L)) (abs_nonneg _)
            (norm_nonneg g)
      simpa [Real.norm_eq_abs, abs_of_pos hL] using hb
    have hwt : |(if j = 0 then L⁻¹ else 2 / L)| ≤ 2 / L := by
      split_ifs
      · rw [abs_of_pos (inv_pos.mpr hL), inv_eq_one_div]
        exact div_le_div_of_nonneg_right one_le_two hL.le
      · rw [abs_of_pos (div_pos two_pos hL)]
    rw [abs_mul]
    exact (mul_le_mul hwt hint (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hL.ne'] )

/-- Evaluation formula for `neumannCosCoeff`. -/
@[simp, grind =]
theorem neumannCosCoeff_apply (L : ℝ) (hL : 0 < L) (j : ℕ) (g : C(Icc 0 L, ℝ)) :
    neumannCosCoeff L hL j g = (if j = 0 then L⁻¹ else 2 / L) *
      ∫ s in (0 : ℝ)..L, Set.IccExtend hL.le g s * cos (j * π * s / L) := by rfl

/-- Orthogonality evaluation of `neumannCosCoeff` on cosine modes:
`c_j(cos_m) = 1` if `j = m` and `0` otherwise. -/
theorem neumannCosCoeff_neumannCosMode (L : ℝ) (hL : 0 < L) (j m : ℕ) :
    neumannCosCoeff L hL j (neumannCosMode L m) = if j = m then 1 else 0 := by
  rw [neumannCosCoeff_apply]
  have hcongr : ∫ s in (0 : ℝ)..L, Set.IccExtend hL.le (neumannCosMode L m) s *
        cos (j * π * s / L) =
      ∫ s in (0 : ℝ)..L, cos (m * π * (s - 0) / (L - 0)) * cos (j * π * (s - 0) / (L - 0)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hL.le] at hs
      rw [Set.IccExtend_of_mem hL.le _ hs, neumannCosMode_apply, sub_zero, sub_zero]
  rw [hcongr]
  by_cases hjm : j = m
  · subst hjm; simp_rw [← sq]
    rw [TauCeti.integral_cos_sq (a := 0) (b := L) j, sub_zero]
    by_cases hj : j = 0 <;> simp [hj, hL.ne', inv_mul_cancel₀]
  · rw [TauCeti.integral_cos_mul_cos_eq_zero (a := 0) (b := L) (Ne.symm hjm), mul_zero]; simp [hjm]

private lemma integral_resolvent_mul_cos (L : ℝ) (hL : 0 < L) (j : ℕ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) :
    ∫ x in (0 : ℝ)..L, intervalNeumannResolvent L g x * cos (j * π * x / L) =
      (1 + ((j : ℝ) * π / L) ^ 2)⁻¹ * ∫ x in (0 : ℝ)..L, g x * cos (j * π * x / L) := by
  let k : ℝ := (j : ℝ) * π / L; let v := intervalNeumannResolvent L g
  let v' := intervalNeumannResolventDeriv L g
  have hv_cont : ContinuousOn v [[0, L]] := by
    rw [uIcc_of_le hL.le]; exact (continuous_intervalNeumannResolvent hL hg).continuousOn
  have hv'_cont : ContinuousOn v' [[0, L]] := by
    rw [uIcc_of_le hL.le]; exact continuousOn_intervalNeumannResolventDeriv hL hg
  have hv_int : IntervalIntegrable v volume 0 L := hv_cont.intervalIntegrable
  have hg_int : IntervalIntegrable g volume 0 L :=
    (by rwa [uIcc_of_le hL.le] : ContinuousOn g [[0, L]]).intervalIntegrable
  have hcos_d : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ cos (k * y)) (-k * sin (k * x)) x := fun x ↦
    ((hasDerivAt_cos (k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul k)).congr_deriv
      (by ring)
  have hsin_d : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ sin (k * y)) (k * cos (k * x)) x := fun x ↦
    ((hasDerivAt_sin (k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul k)).congr_deriv
      (by ring)
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x ↦ cos (k * x)) (v := v') (u' := fun x ↦ -k * sin (k * x)) (v' := fun x ↦ v x - g x)
    (continuous_cos.comp (continuous_const_mul k)).continuousOn hv'_cont (fun x _ ↦ hcos_d x)
    (fun x hx ↦ hasDerivAt_intervalNeumannResolventDeriv hL hg
      (by simpa [min_eq_left hL.le, max_eq_right hL.le] using hx))
    ((continuous_const.mul (continuous_sin.comp (continuous_const_mul k))).intervalIntegrable 0 L)
    (hv_int.sub hg_int)
  rw [show v' L = 0 from intervalNeumannResolventDeriv_right L g,
    show v' 0 = 0 from intervalNeumannResolventDeriv_zero L g, mul_zero, mul_zero, sub_self,
    zero_sub] at hibp1
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x ↦ sin (k * x)) (v := v) (u' := fun x ↦ k * cos (k * x)) (v' := v')
    (continuous_sin.comp (continuous_const_mul k)).continuousOn hv_cont (fun x _ ↦ hsin_d x)
    (fun x hx ↦ hasDerivAt_intervalNeumannResolvent hL hg
      (Ioo_subset_Icc_self (by simpa [min_eq_left hL.le, max_eq_right hL.le] using hx)))
    ((continuous_const.mul (continuous_cos.comp (continuous_const_mul k))).intervalIntegrable 0 L)
    hv'_cont.intervalIntegrable
  have hsinL : sin (k * L) = 0 := by
    rw [show k * L = (j : ℝ) * π by dsimp only [k]; field_simp [hL.ne'] ]
    exact Real.sin_nat_mul_pi j
  rw [hsinL, zero_mul, mul_zero, sin_zero, zero_mul, sub_self, zero_sub] at hibp2
  have hlhs_split : ∫ x in (0 : ℝ)..L, cos (k * x) * (v x - g x) =
      (∫ x in (0 : ℝ)..L, v x * cos (k * x)) - ∫ x in (0 : ℝ)..L, g x * cos (k * x) := by
    have hck : ContinuousOn (fun x ↦ cos (k * x)) [[0, L]] :=
      (continuous_cos.comp (continuous_const_mul k)).continuousOn
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (hv_int.continuousOn_mul hck) (hg_int.continuousOn_mul hck)]
    congr 1 <;> exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hrhs1 : -∫ x in (0 : ℝ)..L, -k * sin (k * x) * v' x =
      k * ∫ x in (0 : ℝ)..L, sin (k * x) * v' x := by
    rw [show (fun x ↦ -k * sin (k * x) * v' x) = fun x ↦ (-k) * (sin (k * x) * v' x) from
      funext fun x ↦ by ring, intervalIntegral.integral_const_mul]; ring
  have hrhs2 : -∫ x in (0 : ℝ)..L, k * cos (k * x) * v x =
      -k * ∫ x in (0 : ℝ)..L, v x * cos (k * x) := by
    rw [show (fun x ↦ k * cos (k * x) * v x) = fun x ↦ k * (v x * cos (k * x)) from
      funext fun x ↦ by ring, intervalIntegral.integral_const_mul]; ring
  rw [hlhs_split, hrhs1] at hibp1; rw [hrhs2] at hibp2
  have hrel : (1 + k ^ 2) * ∫ x in (0 : ℝ)..L, v x * cos (k * x) =
      ∫ x in (0 : ℝ)..L, g x * cos (k * x) := by linarith [hibp1, congrArg (fun t ↦ k * t) hibp2]
  have hsol : ∫ x in (0 : ℝ)..L, v x * cos (k * x) =
      (1 + k ^ 2)⁻¹ * ∫ x in (0 : ℝ)..L, g x * cos (k * x) := by
    rw [← hrel, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  simp_rw [show ∀ x, k * x = j * π * x / L from fun x ↦ by dsimp only [k]; ring] at hsol
  exact hsol

/-- Commutation of the `j`-th cosine coefficient functional with `neumannResolventCLM`:
`c_j(R_L g) = (1 + (j π / L)^2)⁻¹ * c_j(g)`. -/
theorem neumannCosCoeff_neumannResolventCLM (L : ℝ) (hL : 0 < L) (j : ℕ) (g : C(Icc 0 L, ℝ)) :
    neumannCosCoeff L hL j (neumannResolventCLM L hL g) =
      (1 + ((j : ℝ) * π / L) ^ 2)⁻¹ * neumannCosCoeff L hL j g := by
  rw [neumannCosCoeff_apply, neumannCosCoeff_apply]
  have hcongr : ∫ s in (0 : ℝ)..L, Set.IccExtend hL.le (neumannResolventCLM L hL g) s *
        cos (j * π * s / L) =
      ∫ s in (0 : ℝ)..L, intervalNeumannResolvent L (Set.IccExtend hL.le g) s *
        cos (j * π * s / L) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hL.le] at hs; rw [Set.IccExtend_of_mem hL.le _ hs, neumannResolventCLM_apply]
  rw [hcongr, integral_resolvent_mul_cos L hL j
    (g.continuous.Icc_extend' (h := hL.le)).continuousOn]; ring

/-- Finite-rank Fourier cosine projection `P_N` onto `neumannCosSubspace L N` in `C(Icc 0 L, ℝ)`. -/
def neumannCosProj (L : ℝ) (hL : 0 < L) (N : ℕ) : C(Icc 0 L, ℝ) →L[ℝ] C(Icc 0 L, ℝ) :=
  ∑ j ∈ Finset.range (N + 1), (neumannCosCoeff L hL j).smulRight (neumannCosMode L j)

/-- Sum expansion of `neumannCosProj L hL N g` in terms of `neumannCosCoeff` and
`neumannCosMode`. -/
theorem neumannCosProj_eq_sum (L : ℝ) (hL : 0 < L) (N : ℕ) (g : C(Icc 0 L, ℝ)) :
    neumannCosProj L hL N g =
      ∑ j ∈ Finset.range (N + 1), neumannCosCoeff L hL j g • neumannCosMode L j := by
  simp only [neumannCosProj, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]

/-- Pointwise evaluation formula for `neumannCosProj`. -/
@[simp, grind =]
theorem neumannCosProj_apply (L : ℝ) (hL : 0 < L) (N : ℕ) (g : C(Icc 0 L, ℝ)) (x : Icc 0 L) :
    neumannCosProj L hL N g x =
      ∑ j ∈ Finset.range (N + 1), neumannCosCoeff L hL j g * neumannCosMode L j x := by
  rw [neumannCosProj]
  induction (Finset.range (N + 1)) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, ih]

/-- The range of `neumannCosProj L hL N` lies in `neumannCosSubspace L N`. -/
theorem neumannCosProj_mem (L : ℝ) (hL : 0 < L) (N : ℕ) (g : C(Icc 0 L, ℝ)) :
    neumannCosProj L hL N g ∈ neumannCosSubspace L N := by
  rw [neumannCosProj_eq_sum, neumannCosSubspace_def]
  exact Submodule.sum_mem _ fun j hj ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_range_succ_iff.mp hj, rfl⟩)

/-- `neumannCosProj L hL N` fixes every element of `neumannCosSubspace L N`. -/
theorem neumannCosProj_fix (L : ℝ) (hL : 0 < L) (N : ℕ) {g : C(Icc 0 L, ℝ)}
    (hg : g ∈ neumannCosSubspace L N) : neumannCosProj L hL N g = g := by
  rw [neumannCosSubspace_def] at hg
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
    (fun c x _ hx ↦ by simp [hx]) hg
  rintro _ ⟨m, hm, rfl⟩
  rw [neumannCosProj_eq_sum]
  simp_rw [neumannCosCoeff_neumannCosMode, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']; simp [Finset.mem_range_succ_iff.mpr hm]

/-- Idempotence `P_N ∘ P_N = P_N` of the finite-rank Fourier cosine projection. -/
theorem neumannCosProj_idem (L : ℝ) (hL : 0 < L) (N : ℕ) :
    (neumannCosProj L hL N).comp (neumannCosProj L hL N) = neumannCosProj L hL N := by
  ext1 g; exact neumannCosProj_fix L hL N (neumannCosProj_mem L hL N g)

/-- Commutation of the Neumann resolvent `neumannResolventCLM L hL` with the finite-rank cosine
projection `neumannCosProj L hL N`. -/
theorem neumannResolventCLM_comp_neumannCosProj (L : ℝ) (hL : 0 < L) (N : ℕ) :
    (neumannResolventCLM L hL).comp (neumannCosProj L hL N) =
      (neumannCosProj L hL N).comp (neumannResolventCLM L hL) := by
  ext1 g; simp only [ContinuousLinearMap.comp_apply]
  rw [neumannCosProj_eq_sum, neumannCosProj_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, neumannResolventCLM_neumannCosMode, neumannCosCoeff_neumannResolventCLM,
    smul_smul, mul_comm]

end CosineModesAndProjections

/-! ### Section 3: Spectral `L²` Multiplier Bound and Uniform Operator-Norm Tail Decay -/

section SpectralTailBounds

private lemma integral_sub_proj_mul_cos_eq_zero (L : ℝ) (hL : 0 < L) (N : ℕ)
    (g : C(Icc 0 L, ℝ)) {j : ℕ} (hj : j ≤ N) :
    ∫ s in (0 : ℝ)..L,
      Set.IccExtend hL.le (g - neumannCosProj L hL N g) s * cos (j * π * s / L) = 0 := by
  have hzero : neumannCosCoeff L hL j (g - neumannCosProj L hL N g) = 0 := by
    rw [map_sub, neumannCosProj_eq_sum, map_sum]
    simp_rw [map_smul, smul_eq_mul, neumannCosCoeff_neumannCosMode, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp [Finset.mem_range_succ_iff.mpr hj]
  rw [neumannCosCoeff_apply] at hzero
  have hwt_ne : (if j = 0 then L⁻¹ else 2 / L) ≠ 0 := by
    split_ifs
    · exact inv_ne_zero hL.ne'
    · exact div_ne_zero two_pos.ne' hL.ne'
  exact (mul_eq_zero.mp hzero).resolve_left hwt_ne

private lemma neumann_energy_identity (L : ℝ) (hL : 0 < L) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc 0 L)) :
    (∫ s in (0 : ℝ)..L, intervalNeumannResolventDeriv L w s ^ 2) +
        (∫ s in (0 : ℝ)..L, intervalNeumannResolvent L w s ^ 2) =
      ∫ s in (0 : ℝ)..L, w s * intervalNeumannResolvent L w s := by
  let v := intervalNeumannResolvent L w; let v' := intervalNeumannResolventDeriv L w
  have hw_u : ContinuousOn w [[0, L]] := by rwa [uIcc_of_le hL.le]
  have hv_u : ContinuousOn v [[0, L]] :=
    (continuous_intervalNeumannResolvent hL hw_cont).continuousOn
  have hv'_u : ContinuousOn v' [[0, L]] := by
    rw [uIcc_of_le hL.le]; exact continuousOn_intervalNeumannResolventDeriv hL hw_cont
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := v) (v := v') (u' := v') (v' := fun s ↦ v s - w s) hv_u hv'_u
    (fun s hs ↦ hasDerivAt_intervalNeumannResolvent hL hw_cont
      (Ioo_subset_Icc_self (by simpa [min_eq_left hL.le, max_eq_right hL.le] using hs)))
    (fun s hs ↦ hasDerivAt_intervalNeumannResolventDeriv hL hw_cont
      (by simpa [min_eq_left hL.le, max_eq_right hL.le] using hs))
    hv'_u.intervalIntegrable (hv_u.sub hw_u).intervalIntegrable
  dsimp only [v'] at hibp
  rw [intervalNeumannResolventDeriv_right, intervalNeumannResolventDeriv_zero, mul_zero, mul_zero,
    sub_self, zero_sub] at hibp
  have hi1 : IntervalIntegrable (fun s ↦ v s * v s) volume 0 L := (hv_u.mul hv_u).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s ↦ v s * w s) volume 0 L := (hv_u.mul hw_u).intervalIntegrable
  have hsub : ∫ s in (0 : ℝ)..L, v s * (v s - w s) =
      (∫ s in (0 : ℝ)..L, v s ^ 2) - ∫ s in (0 : ℝ)..L, w s * v s := by
    simp_rw [mul_sub]; rw [intervalIntegral.integral_sub hi1 hi2]
    congr 1
    · exact intervalIntegral.integral_congr fun s _ ↦ (sq (v s)).symm
    · exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hsq' : ∫ s in (0 : ℝ)..L, v' s * v' s = ∫ s in (0 : ℝ)..L, v' s ^ 2 :=
    intervalIntegral.integral_congr fun s _ ↦ (sq (v' s)).symm
  dsimp only [v'] at hsq'; rw [hsub, hsq'] at hibp; linarith

private lemma abs_sq_le_length_mul_integral_deriv_sq {L : ℝ} (hL : 0 < L) {v v' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 L)) (hv'_cont : ContinuousOn v' (Icc 0 L))
    (hv_deriv : ∀ y ∈ Icc 0 L, HasDerivAt v (v' y) y)
    (hv_zero : ∫ s in (0 : ℝ)..L, v s = 0) {x : ℝ} (hx : x ∈ Icc 0 L) :
    v x ^ 2 ≤ L * ∫ s in (0 : ℝ)..L, v' s ^ 2 := by
  obtain ⟨x₀, hx₀, hvx₀⟩ := exists_eq_zero_of_intervalIntegral_eq_zero hL hv_cont hv_zero
  have hsub : [[x₀, x]] ⊆ Icc 0 L := Set.uIcc_subset_Icc hx₀ hx
  have hv_ftc : ∫ s in x₀..x, v' s = v x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ hv_deriv z (hsub hz))
      ((hv'_cont.mono hsub).intervalIntegrable), hvx₀, sub_zero]
  set a₁ : ℝ := min x₀ x; set b₁ : ℝ := max x₀ x
  have hab₁ : a₁ ≤ b₁ := min_le_max
  have ha₁ : 0 ≤ a₁ := le_min hx₀.1 hx.1; have hb₁ : b₁ ≤ L := max_le hx₀.2 hx.2
  have hsub₁ : Icc a₁ b₁ ⊆ Icc 0 L := Icc_subset_Icc ha₁ hb₁
  have hsq_eq : (∫ s in x₀..x, v' s) ^ 2 = (∫ s in a₁..b₁, 1 * v' s) ^ 2 := by
    dsimp only [a₁, b₁]
    rcases le_total x₀ x with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]; simp only [one_mul]
    · rw [min_eq_right hle, max_eq_left hle, intervalIntegral.integral_symm x₀ x]
      simp only [one_mul, neg_sq]
  have hcs := sq_intervalIntegral_mul_le hab₁ (continuousOn_const (c := (1 : ℝ)))
    (hv'_cont.mono hsub₁)
  have hi_full : IntervalIntegrable (fun s ↦ v' s ^ 2) volume 0 L :=
    ((hv'_cont.pow 2).mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
  have hi1 := hi_full.mono_set (by
    rw [uIcc_of_le ha₁, uIcc_of_le hL.le]; exact Icc_subset_Icc_right (hab₁.trans hb₁))
  have hi2 := hi_full.mono_set (by rw [uIcc_of_le hab₁, uIcc_of_le hL.le]; exact hsub₁)
  have hi3 := hi_full.mono_set (by
    rw [uIcc_of_le hb₁, uIcc_of_le hL.le]; exact Icc_subset_Icc_left (ha₁.trans hab₁))
  have htot : (∫ s in (0 : ℝ)..a₁, v' s ^ 2) + (∫ s in a₁..b₁, v' s ^ 2) +
      (∫ s in b₁..L, v' s ^ 2) = ∫ s in (0 : ℝ)..L, v' s ^ 2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have hsub_int : ∫ s in a₁..b₁, v' s ^ 2 ≤ ∫ s in (0 : ℝ)..L, v' s ^ 2 := by
    linarith [intervalIntegral.integral_nonneg (μ := volume) ha₁ fun s _ ↦ sq_nonneg (v' s),
      intervalIntegral.integral_nonneg (μ := volume) hb₁ fun s _ ↦ sq_nonneg (v' s)]
  have hlen : ∫ _ in a₁..b₁, (1 : ℝ) ^ 2 ≤ L := by
    rw [one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one]; linarith
  calc v x ^ 2 = (∫ s in x₀..x, v' s) ^ 2 := by rw [hv_ftc]
    _ = (∫ s in a₁..b₁, 1 * v' s) ^ 2 := hsq_eq
    _ ≤ (∫ _ in a₁..b₁, (1 : ℝ) ^ 2) * (∫ s in a₁..b₁, v' s ^ 2) := hcs
    _ ≤ L * ∫ s in (0 : ℝ)..L, v' s ^ 2 :=
        mul_le_mul hlen hsub_int (intervalIntegral.integral_nonneg hab₁ fun _ _ ↦ sq_nonneg _) hL.le

private lemma integral_sq_sub_proj_le (L : ℝ) (hL : 0 < L) (N : ℕ) (g : C(Icc 0 L, ℝ)) :
    ∫ s in (0 : ℝ)..L, Set.IccExtend hL.le (g - neumannCosProj L hL N g) s ^ 2 ≤
      ∫ s in (0 : ℝ)..L, Set.IccExtend hL.le g s ^ 2 := by
  let p := neumannCosProj L hL N g
  let u := g - p
  let gExt : ℝ → ℝ := Set.IccExtend hL.le g
  let pExt : ℝ → ℝ := Set.IccExtend hL.le p
  let w : ℝ → ℝ := Set.IccExtend hL.le u
  have hw_eq : w = fun s ↦ gExt s - pExt s := by ext s; rfl
  have hw_cont : Continuous w := u.continuous.Icc_extend' (h := hL.le)
  have hp_cont : Continuous pExt := p.continuous.Icc_extend' (h := hL.le)
  have hwp_ortho : ∫ s in (0 : ℝ)..L, w s * pExt s = 0 := by
    have hcongr : ∫ s in (0 : ℝ)..L, w s * pExt s =
        ∫ s in (0 : ℝ)..L, ∑ j ∈ Finset.range (N + 1), neumannCosCoeff L hL j g *
          (w s * cos (j * π * s / L)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hL.le] at hs; dsimp only [pExt]
        rw [Set.IccExtend_of_mem hL.le p hs, neumannCosProj_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [neumannCosMode_apply]; ring
    rw [hcongr, intervalIntegral.integral_finsetSum (f := fun j s ↦
        neumannCosCoeff L hL j g * (w s * cos (j * π * s / L))) (fun j _ ↦
      ((continuous_const.mul (hw_cont.mul (continuous_cos.comp (by fun_prop)))).intervalIntegrable
        0 L))]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hj' := integral_sub_proj_mul_cos_eq_zero L hL N g (Finset.mem_range_succ_iff.mp hj)
      rw [intervalIntegral.integral_const_mul, show w = Set.IccExtend hL.le
        (g - neumannCosProj L hL N g) from rfl, hj', mul_zero]
  have hiw2 : IntervalIntegrable (fun s ↦ w s ^ 2) volume 0 L :=
    (hw_cont.pow 2).intervalIntegrable 0 L
  have hiwp : IntervalIntegrable (fun s ↦ 2 * (w s * pExt s)) volume 0 L :=
    ((hw_cont.mul hp_cont).const_mul 2).intervalIntegrable 0 L
  have hip2 : IntervalIntegrable (fun s ↦ pExt s ^ 2) volume 0 L :=
    (hp_cont.pow 2).intervalIntegrable 0 L
  have hpyth : ∫ s in (0 : ℝ)..L, gExt s ^ 2 =
      (∫ s in (0 : ℝ)..L, w s ^ 2) + ∫ s in (0 : ℝ)..L, pExt s ^ 2 := by
    simp_rw [show ∀ s, gExt s ^ 2 = w s ^ 2 + 2 * (w s * pExt s) + pExt s ^ 2 from fun s ↦ by
      rw [hw_eq]; ring]
    rw [intervalIntegral.integral_add (hiw2.add hiwp) hip2,
      intervalIntegral.integral_add hiw2 hiwp, intervalIntegral.integral_const_mul,
      hwp_ortho, mul_zero, add_zero]
  have hp_nn := intervalIntegral.integral_nonneg (μ := volume) hL.le fun s _ ↦ sq_nonneg (pExt s)
  change ∫ s in (0 : ℝ)..L, w s ^ 2 ≤ ∫ s in (0 : ℝ)..L, gExt s ^ 2
  linarith

private lemma intervalNeumannResolvent_tail_estimates {L : ℝ} (hL : 0 < L) (N : ℕ) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc 0 L))
    (hw_ortho : ∀ j ≤ N, ∫ s in (0 : ℝ)..L, w s * cos (j * π * s / L) = 0) :
    ∫ s in (0 : ℝ)..L, intervalNeumannResolvent L w s ^ 2 ≤
        (1 / (1 + ((N + 1 : ℝ) * π / L) ^ 2)) ^ 2 * (∫ s in (0 : ℝ)..L, w s ^ 2) ∧
      ∫ s in (0 : ℝ)..L, intervalNeumannResolventDeriv L w s ^ 2 ≤
        (L / ((N + 1 : ℝ) * π)) ^ 2 * (∫ s in (0 : ℝ)..L, w s ^ 2) ∧
      ∫ s in (0 : ℝ)..L, intervalNeumannResolvent L w s = 0 := by
  let v := intervalNeumannResolvent L w
  let v' := intervalNeumannResolventDeriv L w
  have hv_cont : Continuous v := continuous_intervalNeumannResolvent hL hw_cont
  have hv'_cont : ContinuousOn v' (Icc 0 L) := continuousOn_intervalNeumannResolventDeriv hL hw_cont
  have hv_ortho : ∀ j ≤ N,
      ∫ s in (0 : ℝ)..L, v s * cos (j * π * (s - 0) / (L - 0)) = 0 := fun j hj ↦ by
    simp_rw [sub_zero]; rw [integral_resolvent_mul_cos L hL j hw_cont, hw_ortho j hj, mul_zero]
  have hpoincare : ∫ s in (0 : ℝ)..L, v s ^ 2 ≤
      (L / ((N + 1 : ℝ) * π)) ^ 2 * ∫ s in (0 : ℝ)..L, v' s ^ 2 := by
    simpa only [sub_zero] using interval_neumann_poincare_of_continuousOn_deriv hL N
      hv_cont.continuousOn hv'_cont
      (fun y hy ↦ hasDerivAt_intervalNeumannResolvent hL hw_cont (Ioo_subset_Icc_self hy)) hv_ortho
  set lamN : ℝ := L / ((N + 1 : ℝ) * π)
  set μ : ℝ := ((N + 1 : ℝ) * π / L) ^ 2
  set A : ℝ := ∫ s in (0 : ℝ)..L, v s ^ 2
  set B : ℝ := ∫ s in (0 : ℝ)..L, v' s ^ 2
  set W : ℝ := ∫ s in (0 : ℝ)..L, w s ^ 2
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hW_nn : 0 ≤ W := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hμ_pos : 0 < μ := sq_pos_of_pos (by positivity : 0 < (N + 1 : ℝ) * π / L)
  have hμ_inv : μ * lamN ^ 2 = 1 := by
    dsimp only [μ, lamN]
    have hL_ne : L ≠ 0 := hL.ne'
    have hN_ne : (N + 1 : ℝ) ≠ 0 := by positivity
    have hpi_ne : π ≠ 0 := Real.pi_ne_zero
    field_simp
  have hμA_le_B : μ * A ≤ B := by
    have hm := mul_le_mul_of_nonneg_left hpoincare hμ_pos.le
    rwa [← mul_assoc, hμ_inv, one_mul] at hm
  have hcs_wv : (B + A) ^ 2 ≤ W * A := by
    rw [neumann_energy_identity L hL hw_cont]
    exact sq_intervalIntegral_mul_le hL.le hw_cont hv_cont.continuousOn
  have hL2 : A ≤ (1 / (1 + μ)) ^ 2 * W := by
    have hsq_le : ((1 + μ) * A) ^ 2 ≤ W * A :=
      (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans hcs_wv
    rcases hA_nn.eq_or_lt with hA0 | hApos
    · rw [← hA0]; positivity
    · have h1 : (1 + μ) ^ 2 * A ≤ W := le_of_mul_le_mul_right
        (by linarith [show ((1 + μ) * A) ^ 2 = (1 + μ) ^ 2 * A * A by ring]) hApos
      have hpos1 : (1 + μ) ^ 2 ≠ 0 := by positivity
      calc A = (1 / (1 + μ)) ^ 2 * ((1 + μ) ^ 2 * A) := by field_simp
        _ ≤ (1 / (1 + μ)) ^ 2 * W := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have hB_W : B ≤ lamN ^ 2 * W := by
    rcases hB_nn.eq_or_lt with hB0 | hBpos
    · rw [← hB0]; exact mul_nonneg (sq_nonneg _) hW_nn
    · refine le_of_mul_le_mul_right ?_ hBpos
      calc B * B = B ^ 2 := (sq B).symm
        _ ≤ (B + A) ^ 2 := pow_le_pow_left₀ hB_nn (by linarith) 2
        _ ≤ W * A := hcs_wv
        _ ≤ W * (lamN ^ 2 * B) := mul_le_mul_of_nonneg_left hpoincare hW_nn
        _ = (lamN ^ 2 * W) * B := by ring
  have hv_zero : ∫ s in (0 : ℝ)..L, v s = 0 := by
    simpa only [Nat.cast_zero, zero_mul, zero_div, cos_zero, mul_one] using
      hv_ortho 0 (Nat.zero_le N)
  exact ⟨hL2, hB_W, hv_zero⟩

/-- Sharp `L²(0, L)` spectral tail bound for `intervalNeumannResolvent`:
if `w ∈ C([0, L])` is orthogonal to `cos (j π s / L)` for all `0 ≤ j ≤ N`, then
`∫_0^L (R_L w)² ≤ (1 / (1 + ((N + 1) π / L)²))² ∫_0^L w²`. -/
theorem integral_sq_intervalNeumannResolvent_le_of_forall_cos_eq_zero {L : ℝ} (hL : 0 < L)
    (N : ℕ) {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Icc 0 L))
    (hw_ortho : ∀ j ≤ N, ∫ s in (0 : ℝ)..L, w s * cos (j * π * s / L) = 0) :
    ∫ s in (0 : ℝ)..L, intervalNeumannResolvent L w s ^ 2 ≤
      (1 / (1 + ((N + 1 : ℝ) * π / L) ^ 2)) ^ 2 * ∫ s in (0 : ℝ)..L, w s ^ 2 :=
  (intervalNeumannResolvent_tail_estimates hL N hw_cont hw_ortho).1

/-- Sharp `L²(0, L)` spectral tail bound for `neumannResolventCLM` after projecting off the first
`N + 1` cosine modes: the `L²` norm decays with exact factor `1 / (1 + ((N + 1) π / L)²)`. -/
theorem integral_sq_neumannResolventCLM_sub_neumannCosProj_le (L : ℝ) (hL : 0 < L) (N : ℕ)
    (g : C(Icc 0 L, ℝ)) :
    ∫ s in (0 : ℝ)..L,
        Set.IccExtend hL.le
          (neumannResolventCLM L hL (g - neumannCosProj L hL N g)) s ^ 2 ≤
      (1 / (1 + ((N + 1 : ℝ) * π / L) ^ 2)) ^ 2 *
        ∫ s in (0 : ℝ)..L, Set.IccExtend hL.le g s ^ 2 := by
  let u := g - neumannCosProj L hL N g
  let w : ℝ → ℝ := Set.IccExtend hL.le u
  have hw_cont : ContinuousOn w (Icc 0 L) := (u.continuous.Icc_extend' (h := hL.le)).continuousOn
  have hcongr : ∫ s in (0 : ℝ)..L, Set.IccExtend hL.le (neumannResolventCLM L hL u) s ^ 2 =
      ∫ s in (0 : ℝ)..L, intervalNeumannResolvent L w s ^ 2 :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hL.le] at hs; rw [Set.IccExtend_of_mem hL.le _ hs, neumannResolventCLM_apply]
  rw [hcongr]
  exact (integral_sq_intervalNeumannResolvent_le_of_forall_cos_eq_zero hL N hw_cont fun j hj ↦
    integral_sub_proj_mul_cos_eq_zero L hL N g hj).trans
      (mul_le_mul_of_nonneg_left (integral_sq_sub_proj_le L hL N g) (sq_nonneg _))

/-- Uniform operator-norm tail decay on `C(Icc 0 L, ℝ)` for `neumannResolventCLM` composed with
`(id - P_N)`: `‖R_L ∘ (id - P_N)‖ ≤ L ^ 2 / ((N + 1) * π)`. -/
theorem norm_neumannResolventCLM_comp_sub_neumannCosProj_le (L : ℝ) (hL : 0 < L) (N : ℕ) :
    ‖(neumannResolventCLM L hL).comp (ContinuousLinearMap.id ℝ _ - neumannCosProj L hL N)‖ ≤
      L ^ 2 / ((N + 1 : ℝ) * π) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  let u := g - neumannCosProj L hL N g
  let gExt : ℝ → ℝ := Set.IccExtend hL.le g
  let w : ℝ → ℝ := Set.IccExtend hL.le u
  have hg_cont : Continuous gExt := g.continuous.Icc_extend' (h := hL.le)
  have hw_cont : ContinuousOn w (Icc 0 L) := (u.continuous.Icc_extend' (h := hL.le)).continuousOn
  obtain ⟨_, hB_W, hv_zero_int⟩ := intervalNeumannResolvent_tail_estimates hL N hw_cont fun j hj ↦
    integral_sub_proj_mul_cos_eq_zero L hL N g hj
  have hg_bd : ∫ s in (0 : ℝ)..L, gExt s ^ 2 ≤ L * ‖g‖ ^ 2 := by
    calc ∫ s in (0 : ℝ)..L, gExt s ^ 2
        ≤ ∫ _ in (0 : ℝ)..L, ‖g‖ ^ 2 :=
          intervalIntegral.integral_mono_on hL.le ((hg_cont.pow 2).intervalIntegrable 0 L)
            intervalIntegrable_const fun s hs ↦ by
              dsimp only [gExt]; rw [Set.IccExtend_of_mem hL.le g hs, ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (g.norm_coe_le_norm ⟨s, hs⟩) 2
      _ = L * ‖g‖ ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  set lamN : ℝ := L / ((N + 1 : ℝ) * π)
  have hB_le : ∫ s in (0 : ℝ)..L, intervalNeumannResolventDeriv L w s ^ 2 ≤
      lamN ^ 2 * (L * ‖g‖ ^ 2) :=
    hB_W.trans (mul_le_mul_of_nonneg_left ((integral_sq_sub_proj_le L hL N g).trans hg_bd)
      (sq_nonneg _))
  have hvx_sq : intervalNeumannResolvent L w x.val ^ 2 ≤ (L * lamN * ‖g‖) ^ 2 :=
    (abs_sq_le_length_mul_integral_deriv_sq hL (continuous_intervalNeumannResolvent hL
      hw_cont).continuousOn (continuousOn_intervalNeumannResolventDeriv hL hw_cont)
      (fun y hy ↦ hasDerivAt_intervalNeumannResolvent hL hw_cont hy) hv_zero_int x.property).trans
      ((mul_le_mul_of_nonneg_left hB_le hL.le).trans_eq (by ring))
  change ‖(neumannResolventCLM L hL u) x‖ ≤ L ^ 2 / ((N + 1 : ℝ) * π) * ‖g‖
  rw [neumannResolventCLM_apply, Real.norm_eq_abs,
    show L ^ 2 / ((N + 1 : ℝ) * π) * ‖g‖ = L * lamN * ‖g‖ by dsimp only [lamN]; ring]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hvx_sq (by positivity))

/-- Arbitrarily small tail operator norm for `R_L ∘ (id - P_N)` on `C(Icc 0 L, ℝ)` as `N → ∞`. -/
theorem exists_norm_neumannResolventCLM_comp_sub_lt (L : ℝ) (hL : 0 < L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, ‖(neumannResolventCLM L hL).comp
      (ContinuousLinearMap.id ℝ _ - neumannCosProj L hL N)‖ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (L ^ 2 / (ε * π))
  refine ⟨N, (norm_neumannResolventCLM_comp_sub_neumannCosProj_le L hL N).trans_lt ?_⟩
  have hN1 : L ^ 2 / (ε * π) < (N + 1 : ℝ) := lt_trans hN (by linarith)
  have hpi : 0 < π := Real.pi_pos
  have hN1_pos : (0 : ℝ) < N + 1 := by positivity
  rw [div_lt_iff₀ (mul_pos hN1_pos hpi)]
  rw [div_lt_iff₀ (mul_pos hε hpi)] at hN1
  linarith

end SpectralTailBounds

/-! ### Section 4: Non-Vacuity, Operator-Norm, and Spectral Sharpness Witnesses -/

section Witnesses

/-- Constant-one eigenfunction witness: `neumannResolventCLM L hL 1 = 1` for every `0 < L`. -/
theorem neumannResolventCLM_const_one (L : ℝ) (hL : 0 < L) :
    neumannResolventCLM L hL (1 : C(Icc 0 L, ℝ)) = 1 := by
  have hone : (1 : C(Icc 0 L, ℝ)) = neumannCosMode L 0 := by ext x; simp [neumannCosMode_apply]
  rw [hone, neumannResolventCLM_neumannCosMode L hL 0]
  simp

/-- Exact operator norm of `neumannResolventCLM L hL` is `1` for every `0 < L`. -/
theorem norm_neumannResolventCLM_eq_one (L : ℝ) (hL : 0 < L) :
    ‖neumannResolventCLM L hL‖ = 1 := by
  refine le_antisymm (norm_neumannResolventCLM_le L hL) ?_
  have : Nonempty (Icc (0 : ℝ) L) := ⟨⟨0, left_mem_Icc.mpr hL.le⟩⟩
  have h1 := (neumannResolventCLM L hL).le_opNorm (1 : C(Icc 0 L, ℝ))
  rw [neumannResolventCLM_const_one L hL, norm_one, mul_one] at h1
  exact h1

/-- Concrete cosine eigenmode witness on `[0, π]`: `R_π (cos x) = (1 / 2) cos x`, with norm
`1 / 2`. -/
theorem neumannResolventCLM_cos_mode_witness :
    neumannResolventCLM π Real.pi_pos (neumannCosMode π 1) =
      (1 / 2 : ℝ) • neumannCosMode π 1 ∧
      ‖neumannResolventCLM π Real.pi_pos (neumannCosMode π 1)‖ = 1 / 2 := by
  have heig := neumannResolventCLM_neumannCosMode π Real.pi_pos 1
  rw [show (1 + ((1 : ℕ) * π / π) ^ 2)⁻¹ = (1 / 2 : ℝ) by norm_num [div_self Real.pi_ne_zero] ]
    at heig
  refine ⟨heig, ?_⟩
  rw [heig, norm_smul, Real.norm_of_nonneg (by norm_num),
    norm_neumannCosMode_eq_one Real.pi_pos 1, mul_one]

/-- Exact spectral tail eigenvalue witness at the `(N + 1)`-st cosine mode:
`neumannCosProj L hL N` annihilates `neumannCosMode L (N + 1)`, and the tail resolvent image has
exact norm `1 / (1 + ((N + 1) * π / L) ^ 2)`. -/
theorem neumannResolventCLM_succ_mode_tail_eq (L : ℝ) (hL : 0 < L) (N : ℕ) :
    let u := neumannCosMode L (N + 1)
    neumannCosProj L hL N u = 0 ∧
      neumannResolventCLM L hL (u - neumannCosProj L hL N u) =
        (1 / (1 + ((N + 1 : ℝ) * π / L) ^ 2)) • u ∧
      ‖neumannResolventCLM L hL (u - neumannCosProj L hL N u)‖ =
        1 / (1 + ((N + 1 : ℝ) * π / L) ^ 2) := by
  let u := neumannCosMode L (N + 1)
  have hproj : neumannCosProj L hL N u = 0 := by
    rw [neumannCosProj_eq_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : j ≠ N + 1 := Nat.ne_of_lt (Finset.mem_range.mp hj)
    rw [show u = neumannCosMode L (N + 1) from rfl, neumannCosCoeff_neumannCosMode,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_smul]
  have heig : neumannResolventCLM L hL u = (1 / (1 + ((N + 1 : ℝ) * π / L) ^ 2)) • u := by
    rw [neumannResolventCLM_neumannCosMode, Nat.cast_add, Nat.cast_one, one_div]
  refine ⟨hproj, by rw [hproj, sub_zero, heig], ?_⟩
  rw [hproj, sub_zero, heig, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_neumannCosMode_eq_one hL (N + 1), mul_one]

/-- Non-orthogonality witness: for `0 < L`, the first oscillating mode `neumannCosMode L 1` is
not in `neumannCosSubspace L 0`, is annihilated by `neumannCosProj L hL 0`, yet has non-zero
resolvent image and `L²` norm squared `L / 2 > 0`. -/
theorem neumannCosMode_succ_not_mem_neumannCosSubspace (L : ℝ) (hL : 0 < L) :
    neumannCosMode L 1 ∉ neumannCosSubspace L 0 ∧
      neumannCosProj L hL 0 (neumannCosMode L 1) = 0 ∧
      neumannResolventCLM L hL (neumannCosMode L 1) ≠ 0 ∧
      ∫ x in (0 : ℝ)..L, Set.IccExtend hL.le (neumannCosMode L 1) x ^ 2 = L / 2 := by
  obtain ⟨hproj, _, hnorm⟩ := neumannResolventCLM_succ_mode_tail_eq L hL 0
  have hnot : neumannCosMode L 1 ∉ neumannCosSubspace L 0 := fun hmem ↦ by
    have h0 := DFunLike.congr_fun (hproj.symm.trans (neumannCosProj_fix L hL 0 hmem))
      ⟨0, left_mem_Icc.mpr hL.le⟩
    simp [neumannCosMode_apply] at h0
  have hne : neumannResolventCLM L hL (neumannCosMode L 1) ≠ 0 := fun h0 ↦ by
    rw [hproj, sub_zero, h0, norm_zero] at hnorm
    linarith [show (0 : ℝ) < 1 / (1 + ((0 + 1 : ℝ) * π / L) ^ 2) by positivity]
  have hsq : ∫ x in (0 : ℝ)..L, Set.IccExtend hL.le (neumannCosMode L 1) x ^ 2 = L / 2 := by
    have hcongr : ∫ x in (0 : ℝ)..L, Set.IccExtend hL.le (neumannCosMode L 1) x ^ 2 =
        ∫ x in (0 : ℝ)..L, cos ((1 : ℕ) * π * (x - 0) / (L - 0)) ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hL.le] at hx
        rw [Set.IccExtend_of_mem hL.le _ hx, neumannCosMode_apply, sub_zero, sub_zero]
    rw [hcongr]; simpa only [sub_zero] using TauCeti.integral_cos_sq_pos (a := 0) (b := L) one_pos
  exact ⟨hnot, hproj, hne, hsq⟩

end Witnesses

end PDE

end
