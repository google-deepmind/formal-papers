/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.IntervalNeumann.Comparison
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Analytic.NemytskiiContinuousMap
import PaperLib.Analysis.PDE.IntervalNeumann.EnergyDissipation
import PaperLib.Analysis.PDE.IntervalNeumann.LojasiewiczSimon
import PaperLib.Analysis.PDE.IntervalNeumann.OmegaLimit
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Convergence to Steady States for 1D Neumann Reaction-Diffusion Equations

Formalizes asymptotic convergence as `t → ∞` of bounded classical solutions to one-dimensional
homogeneous Neumann semilinear parabolic equations on `[0, L]` (`0 < L`) with real-analytic
autonomous reaction nonlinearity `f` and exponentially decaying non-autonomous forcing `g`,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Chill–Jendoubi–Zelenyak Łojasiewicz–Simon convergence theorem**
   (`PDE.asymptotically_autonomous_neumann_tendsto_steadyState`):
   a bounded classical solution `u` on `[0, L] × [T₀, ∞)` of
   `u_t - d₁ u_{xx} = f(u) + g(x, t)` with `u_x(0⁺, t) = u_x(L⁻, t) = 0`, uniform `t ≥ T₀ + 1`
   spatial `C²` bound, `f` real-analytic on an open neighborhood of `[m, M]`, and exponential
   forcing decay `|g(x, t)| ≤ C_g e^{-μ t}` (`μ > 0`) converges uniformly on `[0, L]` as `t → ∞`
   to a `C²([0, L])` steady state `w` solving `d₁ w'' + f(w) = 0` with `w'(0⁺) = w'(L⁻) = 0`.
2. **Autonomous and coupled reaction-diffusion corollaries**
   (`PDE.autonomous_neumann_tendsto_steadyState`,
   `PDE.coupled_neumann_tendsto_scalar_steadyState_of_exp_decay`):
   when the second component `v` of a bounded coupled 1D Neumann system decays exponentially and
   `|F₁(u, v) - f(u)| ≤ L_R |v|` for real-analytic `f`, `u(·, t)` converges uniformly on `[0, L]`
   to a scalar Neumann steady state `w` of `d₁ w'' + f(w) = 0`.
3. **Linear-damping quantitative exponential decay and slow-decay sharpness counterexample**
   (`PDE.abs_le_exp_of_linear_damping_exp_forcing_neumann`,
   `PDE.tendsto_zero_of_linear_damping_exp_forcing_neumann`,
   `PDE.exists_nonconvergent_slow_decay_neumann_solution`):
   proved via the 1D parabolic Neumann comparison principle against an explicit exponential ODE
   supersolution, paired with the spatially homogeneous counterexample `u(x, t) = sin(log(t + 2))`
   showing failure of convergence when exponential forcing decay is relaxed to `O(1 / (t + 2))`.

## Source correspondence

* Literature references: R. Chill and M. A. Jendoubi (2003), "Convergence to steady states in
  asymptotically autonomous semilinear evolution equations", *Differential and Integral Equations*
  **16**(9), 1117–1140, Theorem 2.5 and Corollary 4.2 (extending T. I. Zelenyak 1968,
  *Mat. Sb.* **75**(117), 474–487; J. K. Hale 1988, *Asymptotic Behavior of Dissipative Systems*,
  AMS Mathematical Surveys and Monographs **25**, Section 5.4).

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PDE

open PaperLib PaperLib.PDE Filter Metric Real Set Topology

/-! ### Section 1: Endpoint Neumann Boundary Derivative and Interior `C²([0, L])` Helpers -/

section BoundaryHelpers

/-- Equivalence between one-sided `[0, ∞)` and interval `[0, L]` right-derivatives at `0` when
`0 < L`. -/
theorem hasDerivWithinAt_Ici_iff_Icc {L d : ℝ} (hL : 0 < L) {w : ℝ → ℝ} :
    HasDerivWithinAt w d (Ici 0) 0 ↔ HasDerivWithinAt w d (Icc 0 L) 0 :=
  ⟨fun h ↦ h.mono Icc_subset_Ici_self,
   fun h ↦ h.mono_of_mem_nhdsWithin (by
     rw [← Ici_inter_Iic]
     exact inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds hL))⟩

/-- Equivalence between one-sided `(-∞, L]` and interval `[0, L]` left-derivatives at `L` when
`0 < L`. -/
theorem hasDerivWithinAt_Iic_iff_Icc {L d : ℝ} (hL : 0 < L) {w : ℝ → ℝ} :
    HasDerivWithinAt w d (Iic L) L ↔ HasDerivWithinAt w d (Icc 0 L) L :=
  ⟨fun h ↦ h.mono Icc_subset_Iic_self,
   fun h ↦ h.mono_of_mem_nhdsWithin (by
     rw [← Ici_inter_Iic, inter_comm]
     exact inter_mem_nhdsWithin (Iic L) (Ici_mem_nhds hL))⟩

/-- Homogeneous one-sided Neumann boundary conditions at `0` and `L` imply vanishing
`derivWithin · (Icc 0 L)` at both endpoints (`0 < L`). -/
theorem derivWithin_Icc_eq_zero_of_hasDerivWithinAt {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (h0 : HasDerivWithinAt w 0 (Ici 0) 0) (hL_bc : HasDerivWithinAt w 0 (Iic L) L) :
    derivWithin w (Icc 0 L) 0 = 0 ∧ derivWithin w (Icc 0 L) L = 0 :=
  ⟨(h0.mono Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc hL _ (left_mem_Icc.mpr hL.le)),
   (hL_bc.mono Icc_subset_Iic_self).derivWithin
     (uniqueDiffOn_Icc hL _ (right_mem_Icc.mpr hL.le))⟩

/-- Interior first- and second-order differentiability on `(0, L)` from
`ContDiffOn ℝ 2 w (Icc 0 L)`. -/
theorem differentiableAt_and_deriv_of_contDiffOn_two_Icc {L x : ℝ} {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 L)) (hx : x ∈ Ioo 0 L) :
    DifferentiableAt ℝ w x ∧ DifferentiableAt ℝ (deriv w) x := by
  have hc : ContDiffAt ℝ 2 w x := hw.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hc1 : ContDiffAt ℝ 1 (fderiv ℝ w) x := hc.fderiv_right (m := 1) (by norm_num)
  refine ⟨hc.differentiableAt two_ne_zero, ?_⟩
  simpa [Function.comp_def, fderiv_apply_one_eq_deriv] using
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
      (hc1.differentiableAt one_ne_zero))

end BoundaryHelpers

/-! ### Section 2: Chill–Jendoubi–Zelenyak Asymptotic Convergence Theorem and Corollaries -/

section ConvergenceTheorem

private lemma rpow_one_sub_sub_ge {θ y₁ y₂ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hy₂ : 0 < y₂) (hy : y₂ ≤ y₁) :
    (1 - θ) * y₁ ^ (-θ) * (y₁ - y₂) ≤ y₁ ^ (1 - θ) - y₂ ^ (1 - θ) := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun y : ℝ ↦ y ^ (1 - θ)) (Icc y₂ y₁) :=
      continuousOn_id.rpow_const fun y hy' ↦ Or.inl (lt_of_lt_of_le hy₂ hy'.1).ne'
    have hderiv : ∀ y ∈ Ioo y₂ y₁,
        HasDerivAt (fun z : ℝ ↦ z ^ (1 - θ)) ((1 - θ) * y ^ (-θ)) y := fun y hy' ↦ by
      have h1 := Real.hasDerivAt_rpow_const (p := 1 - θ) (x := y)
        (Or.inl (hy₂.trans hy'.1).ne')
      rwa [show (1 - θ) - 1 = -θ by ring] at h1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ (1 - θ))
      (fun y ↦ (1 - θ) * y ^ (-θ)) hlt hcont hderiv
    have hc_pos : 0 < c := hy₂.trans hc.1
    have hmono : y₁ ^ (-θ) ≤ c ^ (-θ) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    have hdiff_pos : 0 < y₁ - y₂ := sub_pos.mpr hlt
    have hmul : (1 - θ) * y₁ ^ (-θ) ≤ (y₁ ^ (1 - θ) - y₂ ^ (1 - θ)) / (y₁ - y₂) := by
      rw [← hslope]
      exact mul_le_mul_of_nonneg_left hmono (by linarith)
    exact (le_div_iff₀ hdiff_pos).mp hmul

private lemma integral_rpow_neg_mul_le_of_antitone_diss {θ a b : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hab : a ≤ b) {Ψ D : ℝ → ℝ}
    (hΨ_cont : ContinuousOn Ψ (Icc a b))
    (hΨ_pos : ∀ t ∈ Icc a b, 0 < Ψ t)
    (hΨ_anti : AntitoneOn Ψ (Icc a b))
    (hD_nn : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hD_int : IntervalIntegrable D MeasureTheory.volume a b)
    (hdiss : ∀ s₁ s₂, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b → ∫ t in s₁..s₂, D t ≤ Ψ s₁ - Ψ s₂) :
    ∫ t in a..b, Ψ t ^ (-θ) * D t ≤ (1 - θ)⁻¹ * (Ψ a ^ (1 - θ) - Ψ b ^ (1 - θ)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let φ : ℝ → ℝ := fun t ↦ Ψ t ^ (-θ)
    have hφ_cont : ContinuousOn φ (Icc a b) :=
      hΨ_cont.rpow_const fun t ht ↦ Or.inl (hΨ_pos t ht).ne'
    have hφ_nn : ∀ t ∈ Icc a b, 0 ≤ φ t := fun t ht ↦ Real.rpow_nonneg (hΨ_pos t ht).le _
    have hφD_int : IntervalIntegrable (fun t ↦ φ t * D t) MeasureTheory.volume a b :=
      hD_int.continuousOn_mul (by rwa [Set.uIcc_of_le hab])
    have hφ_uc : UniformContinuousOn φ (Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont
    have hID_nn : 0 ≤ ∫ t in a..b, D t :=
      intervalIntegral.integral_nonneg hab fun t ht ↦ hD_nn t ht
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set I_D : ℝ := ∫ t in a..b, D t
    let η : ℝ := ε / (I_D + 1)
    have hη_pos : 0 < η := div_pos hε (by linarith)
    obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hφ_uc η hη_pos
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
    let N : ℕ := N₀ + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hstep_lt : (b - a) / (N : ℝ) < δ := by
      have hgt : (b - a) / δ < (N : ℝ) := hN₀.trans (by exact_mod_cast Nat.lt_succ_self N₀)
      exact (div_lt_iff₀ hN_pos).mpr <| by
        have := (div_lt_iff₀ hδ_pos).mp hgt; linarith
    let s : ℕ → ℝ := fun i ↦ a + (i : ℝ) * ((b - a) / (N : ℝ))
    have hs0 : s 0 = a := by simp [s]
    have hsN : s N = b := by dsimp [s]; field_simp [hN_pos.ne']; ring
    have hs_mem : ∀ i ≤ N, s i ∈ Icc a b := fun i hi ↦ by
      have hi' : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hi
      have hfrac : 0 ≤ (b - a) / (N : ℝ) := by positivity
      refine ⟨by dsimp [s]; nlinarith [Nat.cast_nonneg (α := ℝ) i], ?_⟩
      dsimp [s]
      have hmul : (i : ℝ) * ((b - a) / (N : ℝ)) ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hi' hfrac
      have hNmul : (N : ℝ) * ((b - a) / (N : ℝ)) = b - a := mul_div_cancel₀ _ hN_pos.ne'
      linarith
    have hs_le : ∀ i, s i ≤ s (i + 1) := fun i ↦ by
      dsimp [s]; push_cast; nlinarith [div_nonneg (sub_nonneg.mpr hab) hN_pos.le]
    have hs_sub_Icc : ∀ i < N, Icc (s i) (s (i + 1)) ⊆ Icc a b := fun i hi _ ht ↦
      ⟨(hs_mem i hi.le).1.trans ht.1, ht.2.trans (hs_mem (i + 1) hi).2⟩
    have hD_sub : ∀ i < N, IntervalIntegrable D MeasureTheory.volume (s i) (s (i + 1)) :=
      fun i hi ↦ hD_int.mono_set (by
        rw [Set.uIcc_of_le (hs_le i), Set.uIcc_of_le hab]; exact hs_sub_Icc i hi)
    have hφD_sub : ∀ i < N,
        IntervalIntegrable (fun t ↦ φ t * D t) MeasureTheory.volume (s i) (s (i + 1)) :=
      fun i hi ↦ hφD_int.mono_set (by
        rw [Set.uIcc_of_le (hs_le i), Set.uIcc_of_le hab]; exact hs_sub_Icc i hi)
    have hterm : ∀ i ∈ Finset.range N,
        ∫ t in s i..s (i + 1), φ t * D t ≤
          (1 - θ)⁻¹ * (Ψ (s i) ^ (1 - θ) - Ψ (s (i + 1)) ^ (1 - θ)) +
            η * ∫ t in s i..s (i + 1), D t := fun i hi ↦ by
      have hiN : i < N := Finset.mem_range.mp hi
      have hsi := hs_mem i hiN.le
      have hsi1 := hs_mem (i + 1) hiN
      have hdist : dist (s (i + 1)) (s i) < δ := by
        rw [Real.dist_eq, show s (i + 1) - s i = (b - a) / (N : ℝ) by dsimp [s]; push_cast; ring,
          abs_of_pos (div_pos (sub_pos.mpr hlt) hN_pos)]
        exact hstep_lt
      have hφ_diff : φ (s (i + 1)) ≤ φ (s i) + η := by
        have := hδ_uc (s (i + 1)) hsi1 (s i) hsi hdist
        rw [Real.dist_eq, abs_lt] at this; linarith
      have hpt : ∀ t ∈ Icc (s i) (s (i + 1)), φ t * D t ≤ (φ (s i) + η) * D t := fun t ht ↦ by
        have ht_mem := hs_sub_Icc i hiN ht
        have hΨ_ge : Ψ (s (i + 1)) ≤ Ψ t := hΨ_anti ht_mem hsi1 ht.2
        have hφ_le : φ t ≤ φ (s (i + 1)) :=
          Real.rpow_le_rpow_of_nonpos (hΨ_pos _ hsi1) hΨ_ge (by linarith)
        exact mul_le_mul_of_nonneg_right (hφ_le.trans hφ_diff) (hD_nn t ht_mem)
      have hint1 : ∫ t in s i..s (i + 1), φ t * D t ≤
          (φ (s i) + η) * ∫ t in s i..s (i + 1), D t :=
        (intervalIntegral.integral_mono_on (hs_le i) (hφD_sub i hiN)
          ((hD_sub i hiN).const_mul _) hpt).trans_eq (intervalIntegral.integral_const_mul _ _)
      have hdiss_i := hdiss (s i) (s (i + 1)) hsi.1 (hs_le i) hsi1.2
      have hconc : φ (s i) * (Ψ (s i) - Ψ (s (i + 1))) ≤
          (1 - θ)⁻¹ * (Ψ (s i) ^ (1 - θ) - Ψ (s (i + 1)) ^ (1 - θ)) := by
        have h1 := rpow_one_sub_sub_ge hθ0 hθ1 (hΨ_pos _ hsi1) (hΨ_anti hsi hsi1 (hs_le i))
        have h1θ : 0 < 1 - θ := by linarith
        rw [← div_eq_inv_mul, le_div_iff₀ h1θ]
        dsimp only [φ]; linarith
      have hmul_diss : φ (s i) * ∫ t in s i..s (i + 1), D t ≤
          φ (s i) * (Ψ (s i) - Ψ (s (i + 1))) :=
        mul_le_mul_of_nonneg_left hdiss_i (hφ_nn _ hsi)
      linarith
    have hsum_le := Finset.sum_le_sum hterm
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun i hi ↦ hφD_sub i hi), hs0, hsN,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      intervalIntegral.sum_integral_adjacent_intervals (fun i hi ↦ hD_sub i hi), hs0, hsN,
      Finset.sum_range_sub' (fun i ↦ Ψ (s i) ^ (1 - θ)) N, hs0, hsN] at hsum_le
    have hη_bound : η * I_D ≤ ε := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < I_D + 1)]
      nlinarith
    linarith

private lemma sqrt_integral_sq_add_le {L : ℝ} (hL : 0 < L) {p q : ℝ → ℝ}
    (hp : IntervalIntegrable (fun x ↦ p x ^ 2) MeasureTheory.volume 0 L)
    (hq : IntervalIntegrable (fun x ↦ q x ^ 2) MeasureTheory.volume 0 L)
    (hpq : IntervalIntegrable (fun x ↦ p x * q x) MeasureTheory.volume 0 L) :
    Real.sqrt (∫ x in (0 : ℝ)..L, (p x + q x) ^ 2) ≤
      Real.sqrt (∫ x in (0 : ℝ)..L, p x ^ 2) + Real.sqrt (∫ x in (0 : ℝ)..L, q x ^ 2) := by
  set A : ℝ := ∫ x in (0 : ℝ)..L, p x ^ 2
  set B : ℝ := ∫ x in (0 : ℝ)..L, p x * q x
  set C : ℝ := ∫ x in (0 : ℝ)..L, q x ^ 2
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t ↦ by
    have h0 : 0 ≤ ∫ x in (0 : ℝ)..L, (t * p x - q x) ^ 2 :=
      intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
    have hexp : ∫ x in (0 : ℝ)..L, (t * p x - q x) ^ 2 = t ^ 2 * A - 2 * t * B + C := by
      have hcongr : (fun x ↦ (t * p x - q x) ^ 2) =
          fun x ↦ (t ^ 2 * p x ^ 2 - 2 * t * (p x * q x)) + q x ^ 2 := by ext x; ring
      rw [hcongr, intervalIntegral.integral_add
        ((hp.const_mul (t ^ 2)).sub (hpq.const_mul (2 * t))) hq,
        intervalIntegral.integral_sub (hp.const_mul (t ^ 2)) (hpq.const_mul (2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hcs_sq : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · by_contra hgt
      have hBne : B ≠ 0 := by intro hB0; rw [hB0, hA0] at hgt; norm_num at hgt
      have hq' := hquad ((C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_sub] at hq'
      have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hq' := hquad (B / A)
      have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [hsimp, le_div_iff₀ hApos] at hq'
      linarith
  have hcs : B ≤ Real.sqrt A * Real.sqrt C := by
    rw [← Real.sqrt_mul hA_nn]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hsum_eq : ∫ x in (0 : ℝ)..L, (p x + q x) ^ 2 = A + 2 * B + C := by
    have hcongr : (fun x ↦ (p x + q x) ^ 2) =
        fun x ↦ (p x ^ 2 + 2 * (p x * q x)) + q x ^ 2 := by ext x; ring
    rw [hcongr, intervalIntegral.integral_add (hp.add (hpq.const_mul 2)) hq,
      intervalIntegral.integral_add hp (hpq.const_mul 2), intervalIntegral.integral_const_mul]
  rw [hsum_eq]
  have hle : A + 2 * B + C ≤ (Real.sqrt A + Real.sqrt C) ^ 2 := by
    nlinarith [Real.sq_sqrt hA_nn, Real.sq_sqrt hC_nn]
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))

private lemma continuousOn_l2_dist_Ici {L T₀ m M : ℝ} (hL : 0 < L) {u : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici T₀))
    (hu_bds : ∀ t ≥ T₀, ∀ x ∈ Icc 0 L, m ≤ u x t ∧ u x t ≤ M)
    (hw_cont : ContinuousOn w (Icc 0 L))
    (hw_bds : ∀ x ∈ Icc 0 L, m ≤ w x ∧ w x ≤ M) :
    ContinuousOn (fun t ↦ Real.sqrt (∫ x in (0 : ℝ)..L, (u x t - w x) ^ 2)) (Ici T₀) := by
  refine ContinuousOn.sqrt fun t₀ ht₀ ↦ ?_
  rw [ContinuousWithinAt]
  simp_rw [intervalIntegral.integral_of_le hL.le]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (M - m) ^ 2) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have huc : ContinuousOn (fun x ↦ u x t) (Icc 0 L) :=
      hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht⟩
    exact (((huc.sub hw_cont).pow 2).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
    have hxc := Ioc_subset_Icc_self hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |u x t - w x| ≤ M - m :=
      abs_le.mpr ⟨by linarith [(hu_bds t ht x hxc).1, (hw_bds x hxc).2],
        by linarith [(hu_bds t ht x hxc).2, (hw_bds x hxc).1]⟩
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  · exact MeasureTheory.integrable_const _
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
    have hxc := Ioc_subset_Icc_self hx
    have hu_t : ContinuousWithinAt (fun t ↦ u x t) (Ici T₀) t₀ :=
      (hu_cont (x, t₀) ⟨hxc, ht₀⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id)
        (fun t ht ↦ ⟨hxc, ht⟩)
    exact (hu_t.sub continuousWithinAt_const).pow 2

/-- **Chill–Jendoubi–Zelenyak theorem** on uniform convergence to a single steady state for
asymptotically autonomous one-dimensional Neumann semilinear parabolic equations with real-analytic
nonlinearity and exponentially decaying forcing.

Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
via parabolic Fourier-cosine energy dissipation (`PDE.neumannEnergy_dissipation_and_arcLength`),
Arzelà–Ascoli `ω`-limit steady states (`PDE.exists_omegaLimit_neumann_steadyState`), the 1D Neumann
Łojasiewicz–Simon gradient inequality (`PDE.exists_neumann_lojasiewicz_simon`), and a
Łojasiewicz–Simon arc-length exit-time argument.

Reference: R. Chill and M. A. Jendoubi, "Convergence to steady states in asymptotically
autonomous semilinear evolution equations", *Differential and Integral Equations* 16(9) (2003),
1117–1140, Theorem 2.5 and Corollary 4.2 (extending T. I. Zelenyak, *Mat. Sb. (N.S.)* 75(117)
(1968), 474–487 [*Math. USSR-Sb.* 4 (1968), 435–446]; J. K. Hale, *Asymptotic Behavior of
Dissipative Systems*, Mathematical Surveys and Monographs 25, Amer. Math. Soc., Providence, RI,
1988, Section 5.4). -/
theorem asymptotically_autonomous_neumann_tendsto_steadyState
    {L d₁ T₀ m M : ℝ} {U : Set ℝ} (f : ℝ → ℝ) (g u : ℝ → ℝ → ℝ)
    (hL : 0 < L) (hd₁ : 0 < d₁) (hT₀ : 0 ≤ T₀) (hmM : m ≤ M)
    (hU_open : IsOpen U) (hU_sub : Icc m M ⊆ U) (hf_anal : AnalyticOnNhd ℝ f U)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici T₀))
    (hg_cont : ContinuousOn (Function.uncurry g) (Icc 0 L ×ˢ Ici T₀))
    (hu_bds : ∀ t ≥ T₀, ∀ x ∈ Icc 0 L, m ≤ u x t ∧ u x t ≤ M)
    (hu_reg : ∀ t > T₀, ContDiffOn ℝ 2 (fun y ↦ u y t) (Icc 0 L))
    (hu_pde : ∀ t > T₀, ∀ x ∈ Ioo 0 L,
      DifferentiableAt ℝ (u x) t ∧
      deriv (u x) t - d₁ * deriv (deriv (fun y ↦ u y t)) x = f (u x t) + g x t)
    (hu_bc : ∀ t > T₀,
      HasDerivWithinAt (fun y ↦ u y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ u y t) 0 (Iic L) L)
    (hu_c2_bdd : ∃ K₂ : ℝ, 0 ≤ K₂ ∧
      ∀ t ≥ T₀ + 1, ∀ x ∈ Icc 0 L, |deriv (deriv (fun y ↦ u y t)) x| ≤ K₂)
    (hg_decay : ∃ C_g μ : ℝ, 0 ≤ C_g ∧ 0 < μ ∧
      ∀ t ≥ T₀, ∀ x ∈ Icc 0 L, |g x t| ≤ C_g * Real.exp (-μ * t)) :
    ∃ w : ℝ → ℝ,
      ContDiffOn ℝ 2 w (Icc 0 L) ∧
      (∀ x ∈ Icc 0 L, m ≤ w x ∧ w x ≤ M) ∧
      (∀ x ∈ Ioo 0 L, d₁ * deriv (deriv w) x + f (w x) = 0) ∧
      (HasDerivWithinAt w 0 (Ici 0) 0 ∧ HasDerivWithinAt w 0 (Iic L) L) ∧
      (∀ ε > 0, ∃ T ≥ T₀, ∀ t ≥ T, ∀ x ∈ Icc 0 L, |u x t - w x| < ε) := by
  obtain ⟨K₂, hK₂, hu_c2⟩ := hu_c2_bdd
  obtain ⟨C_g, μ, hC_g, hμ, hg_dec⟩ := hg_decay
  obtain ⟨δ, hδ_pos, hIoo_sub, hF_anal, hF_deriv⟩ :=
    AnalyticOnNhd.exists_open_Ioo_antideriv hmM hU_open hU_sub hf_anal
  let F : ℝ → ℝ := fun s ↦ ∫ r in m..s, f r
  have hf_cont : ContinuousOn f (Ioo (m - δ) (M + δ)) := hf_anal.continuousOn.mono hIoo_sub
  obtain ⟨hE_cont, hInt_RGV, _, hArc, E_inf, hH_anti, hH_lim, hE_lim, hH_diss⟩ :=
    neumannEnergy_dissipation_and_arcLength hL hd₁ hT₀ hmM hδ_pos hC_g hμ hK₂ hf_cont hF_deriv
      hu_cont hg_cont hu_bds hu_reg hu_pde hu_bc hu_c2 hg_dec
  obtain ⟨w, tSeq, hw_reg, hw_bds, hw_ode, hw_bc, hw_E, htSeq_ge, htSeq_top, htSeq_l2⟩ :=
    exists_omegaLimit_neumann_steadyState hL hd₁ hT₀ hmM hδ_pos hC_g hμ hK₂ hf_cont hF_deriv
      hu_cont hg_cont hu_bds hu_reg hu_pde hu_bc hu_c2 hg_dec hE_lim
  obtain ⟨σ, hσ_pos, C_LS, hC_LS_pos, θ, hθ_Ico, hLS⟩ :=
    exists_neumann_lojasiewicz_simon hL hd₁ hmM hδ_pos hU_sub hIoo_sub hf_anal hF_anal hF_deriv
      hw_reg hw_bds hw_ode hw_bc
  obtain ⟨sf, -, hsf_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hmM)
    (hf_anal.continuousOn.mono hU_sub).abs
  set M_f : ℝ := |f sf|
  set B : ℝ := max K₂ (d₁⁻¹ * M_f)
  have hB_nn : 0 ≤ B := le_trans hK₂ (le_max_left _ _)
  have hw_c2 : ∀ x ∈ Ioo 0 L, |deriv (deriv w) x| ≤ B := fun x hx ↦ by
    have h1 : deriv (deriv w) x = -(d₁⁻¹ * f (w x)) := by
      have := hw_ode x hx; field_simp [hd₁.ne']; linarith
    rw [h1, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hd₁)]
    exact (mul_le_mul_of_nonneg_left (hsf_max (hw_bds x (Ioo_subset_Icc_self hx)))
      (inv_nonneg.mpr hd₁.le)).trans (le_max_right _ _)
  obtain ⟨ρ, hρ_pos, hρ_interp⟩ := neumann_l2_to_c1_interpolation hL hB_nn hσ_pos
  let T₁ : ℝ := T₀ + 1
  let E : ℝ → ℝ := fun t ↦ neumannEnergy L d₁ F (fun y ↦ u y t)
  let A : ℝ → ℝ → ℝ := fun x t ↦ d₁ * deriv (deriv (fun y ↦ u y t)) x + f (u x t)
  let R : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..L, A x t ^ 2
  let V : ℝ → ℝ := fun t ↦ Real.sqrt (∫ x in (0 : ℝ)..L, (A x t + g x t) ^ 2)
  let c₀ : ℝ := L * C_g ^ 2 / (4 * μ)
  have hc₀_nn : 0 ≤ c₀ := by positivity
  let H : ℝ → ℝ := fun t ↦ E t + c₀ * Real.exp (-2 * μ * t)
  let Ψ : ℝ → ℝ := fun t ↦ H t - E_inf + Real.exp (-2 * μ * t)
  let D : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * R t + 2 * μ * Real.exp (-2 * μ * t)
  have hH_ge : ∀ t ≥ T₁, E_inf ≤ H t := fun t ht ↦
    le_of_tendsto hH_lim (Filter.eventually_atTop.mpr ⟨t, fun s hs ↦ hH_anti ht (ht.trans hs) hs⟩)
  have hΨ_pos : ∀ t ≥ T₁, 0 < Ψ t := fun t ht ↦ by
    dsimp only [Ψ]; linarith [hH_ge t ht, Real.exp_pos (-2 * μ * t)]
  have hΨ_cont : ContinuousOn Ψ (Ici T₁) := by
    have hexp_c : Continuous fun t : ℝ ↦ Real.exp (-2 * μ * t) :=
      Real.continuous_exp.comp (continuous_const_mul _)
    exact (((hE_cont.add (continuousOn_const.mul hexp_c.continuousOn)).sub
      continuousOn_const).add hexp_c.continuousOn)
  have hΨ_diss : ∀ s₁ s₂, T₁ ≤ s₁ → s₁ ≤ s₂ → ∫ t in s₁..s₂, D t ≤ Ψ s₁ - Ψ s₂ :=
    fun s₁ s₂ hs₁ hs₁₂ ↦ by
      have hRi : IntervalIntegrable R MeasureTheory.volume s₁ s₂ :=
        (hInt_RGV s₁ s₂ hs₁ hs₁₂).1
      have hexp_ii : IntervalIntegrable (fun t ↦ 2 * μ * Real.exp (-2 * μ * t))
          MeasureTheory.volume s₁ s₂ :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const_mul _))).intervalIntegrable s₁ s₂
      have hexp_int : ∫ t in s₁..s₂, 2 * μ * Real.exp (-2 * μ * t) =
          Real.exp (-2 * μ * s₁) - Real.exp (-2 * μ * s₂) := by
        have hd : ∀ t : ℝ, HasDerivAt (fun r ↦ -Real.exp (-2 * μ * r))
            (2 * μ * Real.exp (-2 * μ * t)) t := fun t ↦ by
          have hlin : HasDerivAt (fun r : ℝ ↦ -2 * μ * r) (-2 * μ) t := by
            simpa [mul_assoc] using (hasDerivAt_id t).const_mul (-2 * μ)
          exact ((Real.hasDerivAt_exp (-2 * μ * t)).comp t hlin).neg.congr_deriv (by ring)
        linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hexp_ii]
      have hH_step := hH_diss s₁ s₂ hs₁ hs₁₂
      rw [show ∫ t in s₁..s₂, D t =
          (1 / 2 : ℝ) * (∫ t in s₁..s₂, R t) + ∫ t in s₁..s₂, 2 * μ * Real.exp (-2 * μ * t) by
        dsimp only [D]
        rw [intervalIntegral.integral_add (hRi.const_mul _) hexp_ii,
          intervalIntegral.integral_const_mul], hexp_int]
      dsimp only [Ψ]; linarith
  have hΨ_anti : AntitoneOn Ψ (Ici T₁) := fun s₁ hs₁ s₂ hs₂ hs₁₂ ↦ by
    have hD_nn : ∀ t ∈ Icc s₁ s₂, 0 ≤ D t := fun t _ ↦ by
      dsimp only [D, R]
      have hR_nn : 0 ≤ ∫ x in (0 : ℝ)..L, A x t ^ 2 :=
        intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
      have hexp_nn : 0 ≤ 2 * μ * Real.exp (-2 * μ * t) := by positivity
      linarith
    have h0 : 0 ≤ ∫ t in s₁..s₂, D t := intervalIntegral.integral_nonneg hs₁₂ hD_nn
    linarith [hΨ_diss s₁ s₂ hs₁ hs₁₂]
  have hΨ_lim : Tendsto Ψ atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t ↦ Real.exp (-2 * μ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    simpa [Ψ, H, c₀] using (hH_lim.sub (tendsto_const_nhds (x := E_inf))).add hexp0
  have hθ0 : 0 ≤ θ := by linarith [hθ_Ico.1]
  have h1θ_pos : 0 < 1 - θ := by linarith [hθ_Ico.2]
  let K : ℝ := C_LS * Real.sqrt 2 + (c₀ + 1) ^ θ / Real.sqrt (2 * μ)
  have hK_pos : 0 < K := by positivity
  let distL2 : ℝ → ℝ := fun t ↦ Real.sqrt (∫ x in (0 : ℝ)..L, (u x t - w x) ^ 2)
  have hdist_cont : ContinuousOn distL2 (Ici T₀) :=
    continuousOn_l2_dist_Ici hL hu_cont hu_bds hw_reg.continuousOn hw_bds
  have hV_le : ∀ t ≥ T₁, V t ≤ Real.sqrt (R t) + Real.sqrt L * C_g * Real.exp (-μ * t) := by
    intro t ht
    have ht0 : T₀ < t := by dsimp only [T₁] at ht; linarith
    have hu_reg_t := hu_reg t ht0
    have hu2_cont : ContinuousOn (derivWithin (derivWithin (fun y ↦ u y t) (Icc 0 L)) (Icc 0 L))
        (Icc 0 L) :=
      ((hu_reg_t.derivWithin (uniqueDiffOn_Icc hL)
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).derivWithin (uniqueDiffOn_Icc hL)
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
    have hu2_eq : ∀ x ∈ Ioo 0 L,
        deriv (deriv (fun y ↦ u y t)) x =
          derivWithin (derivWithin (fun y ↦ u y t) (Icc 0 L)) (Icc 0 L) x := fun x hx ↦ by
      have h1 : ∀ y ∈ Ioo 0 L, derivWithin (fun z ↦ u z t) (Icc 0 L) y =
          deriv (fun z ↦ u z t) y := fun y hy ↦
        ((hu_reg_t.differentiableOn (by norm_num) y
          (Ioo_subset_Icc_self hy)).hasDerivWithinAt.hasDerivAt
            (Icc_mem_nhds hy.1 hy.2)).deriv.symm
      have hev : derivWithin (fun z ↦ u z t) (Icc 0 L) =ᶠ[𝓝 x] deriv (fun z ↦ u z t) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) h1
      have hd2 := ((hu_reg_t.derivWithin (uniqueDiffOn_Icc hL)
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn (by norm_num) x
          (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      rw [← hev.deriv_eq, hd2.deriv]
    have hA_ae : (fun x ↦ A x t) =ᵐ[MeasureTheory.volume.restrict (Ioc 0 L)]
        fun x ↦ d₁ * derivWithin (derivWithin (fun y ↦ u y t) (Icc 0 L)) (Icc 0 L) x +
          f (u x t) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
        MeasureTheory.ae_restrict_of_ae (show ∀ᵐ x : ℝ, x ≠ L by rw [MeasureTheory.ae_iff]; simp)]
        with x hx hxL
      dsimp only [A]
      rw [hu2_eq x ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩]
    have hAc_cont : ContinuousOn
        (fun x ↦ d₁ * derivWithin (derivWithin (fun y ↦ u y t) (Icc 0 L)) (Icc 0 L) x + f (u x t))
        (Icc 0 L) :=
      (continuousOn_const.mul hu2_cont).add
        ((hf_anal.continuousOn.mono hU_sub).comp
          (hu_reg_t.continuousOn) fun x hx ↦ hu_bds t ht0.le x hx)
    have hgc_cont : ContinuousOn (fun x ↦ g x t) (Icc 0 L) :=
      hg_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht0.le⟩
    have hA_sq_ii : IntervalIntegrable (fun x ↦ A x t ^ 2) MeasureTheory.volume 0 L :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2 <|
        ((hAc_cont.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr
          (hA_ae.mono fun x hx ↦ by simp [hx])
    have hg_sq_ii : IntervalIntegrable (fun x ↦ g x t ^ 2) MeasureTheory.volume 0 L :=
      (hgc_cont.pow 2).intervalIntegrable_of_Icc hL.le
    have hAg_ii : IntervalIntegrable (fun x ↦ A x t * g x t) MeasureTheory.volume 0 L :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2 <|
        ((hAc_cont.mul hgc_cont).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr
          (hA_ae.mono fun x hx ↦ by simp [hx])
    have htri := sqrt_integral_sq_add_le hL hA_sq_ii hg_sq_ii hAg_ii
    have hg_l2 : Real.sqrt (∫ x in (0 : ℝ)..L, g x t ^ 2) ≤
        Real.sqrt L * C_g * Real.exp (-μ * t) := by
      have hsq_le : ∫ x in (0 : ℝ)..L, g x t ^ 2 ≤ L * (C_g * Real.exp (-μ * t)) ^ 2 :=
        (intervalIntegral.integral_mono_on hL.le hg_sq_ii intervalIntegrable_const fun x hx ↦ by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg_dec t ht0.le x hx) 2).trans_eq
          (by simp [intervalIntegral.integral_const, smul_eq_mul])
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq <| by
        rw [Real.sqrt_mul hL.le, Real.sqrt_sq (by positivity), mul_assoc]
    exact htri.trans (add_le_add le_rfl hg_l2)
  -- Key exit-time claim: for every `r ∈ (0, ρ)`, eventually `distL2 t < r` for all large `t`.
  have hL2_small : ∀ r > 0, r < ρ → ∃ a ≥ T₁, ∀ t ≥ a, distL2 t < r := by
    intro r hr_pos hr_lt
    have hΨ_rpow_lim : Tendsto (fun t ↦ Real.sqrt 2 * K * (1 - θ)⁻¹ * Ψ t ^ (1 - θ))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun t ↦ Ψ t ^ (1 - θ)) atTop (𝓝 ((0 : ℝ) ^ (1 - θ))) :=
        (Real.continuous_rpow_const h1θ_pos.le).tendsto 0 |>.comp hΨ_lim
      rw [Real.zero_rpow h1θ_pos.ne'] at hpow
      simpa using hpow.const_mul (Real.sqrt 2 * K * (1 - θ)⁻¹)
    have hexp_lim : Tendsto (fun t ↦ (Real.sqrt L * C_g / μ) * Real.exp (-μ * t))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ Real.exp (-μ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
      simpa using h1.const_mul (Real.sqrt L * C_g / μ)
    have hev1 : ∀ᶠ k in atTop, distL2 (tSeq k) < r / 3 :=
      htSeq_l2.eventually (Iio_mem_nhds (by linarith))
    have hev2 : ∀ᶠ k in atTop,
        Real.sqrt 2 * K * (1 - θ)⁻¹ * Ψ (tSeq k) ^ (1 - θ) < r / 3 :=
      (hΨ_rpow_lim.comp htSeq_top).eventually (Iio_mem_nhds (by linarith))
    have hev3 : ∀ᶠ k in atTop,
        (Real.sqrt L * C_g / μ) * Real.exp (-μ * tSeq k) < r / 3 :=
      (hexp_lim.comp htSeq_top).eventually (Iio_mem_nhds (by linarith))
    obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
    let a : ℝ := tSeq k
    have ha_ge : T₁ ≤ a := htSeq_ge k
    refine ⟨a, ha_ge, fun t₁ ht₁ ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t ∈ Icc a t₁ | r ≤ distL2 t}
    have hS_ne : S.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, hnot⟩
    have hS_bdd : BddBelow S := ⟨a, fun t ht ↦ ht.1.1⟩
    have hS_closed : IsClosed S := by
      have hsub_t0 : Icc a t₁ ⊆ Ici T₀ := fun t ht ↦
        show T₀ ≤ t by dsimp only [T₁] at ha_ge; linarith [ha_ge, ht.1]
      exact (hdist_cont.mono hsub_t0).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let b : ℝ := sInf S
    have hb_mem : b ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hab : a ≤ b := hb_mem.1.1
    have hbt₁ : b ≤ t₁ := hb_mem.1.2
    have hb_ge : r ≤ distL2 b := hb_mem.2
    have hab_lt : a < b := lt_of_le_of_ne hab (fun heq ↦ by
      rw [← heq] at hb_ge; linarith [hk1])
    have hlt_on : ∀ t ∈ Ico a b, distL2 t < r := fun t ht ↦ by
      by_contra hge; push Not at hge
      have hmem : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hbt₁⟩, hge⟩
      linarith [csInf_le hS_bdd hmem, ht.2]
    have hb_le_r : distL2 b ≤ r := by
      have hsub_t0 : Icc a b ⊆ Ici T₀ := fun t ht ↦
        show T₀ ≤ t by dsimp only [T₁] at ha_ge; linarith [ha_ge, ht.1]
      have hcont_b : ContinuousWithinAt distL2 (Ico a b) b :=
        (hdist_cont.mono hsub_t0 b ⟨hab, le_rfl⟩).mono Ico_subset_Icc_self
      have : Filter.NeBot (𝓝[Ico a b] b) := mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ico hab_lt.ne]; exact right_mem_Icc.mpr hab)
      exact le_of_tendsto hcont_b (Filter.eventually_of_mem self_mem_nhdsWithin
        fun t ht ↦ (hlt_on t ht).le)
    have hdist_lt_ρ : ∀ t ∈ Icc a b, distL2 t < ρ := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hb_le_r.trans_lt hr_lt
      · exact (hlt_on t ⟨ht.1, hlt⟩).trans hr_lt
    -- On `[a, b]`, apply Łojasiewicz–Simon at every `t ∈ [a, b]`.
    have hsqrtR_le : ∀ t ∈ Icc a b,
        Real.sqrt (R t) ≤ Real.sqrt 2 * K * (Ψ t ^ (-θ) * D t) := fun t ht ↦ by
      have ht_T₁ : T₁ ≤ t := ha_ge.trans ht.1
      have ht_T₀ : T₀ < t := by dsimp only [T₁] at ht_T₁; linarith
      have ht_nn : 0 ≤ t := by dsimp only [T₁] at ht_T₁; linarith
      have hc1 := hρ_interp (hu_reg t ht_T₀) hw_reg (hu_bc t ht_T₀).1 (hu_bc t ht_T₀).2
        hw_bc.1 hw_bc.2
        (fun x hx ↦ ⟨(hu_c2 t ht_T₁ x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _),
          hw_c2 x hx⟩)
        (hdist_lt_ρ t ht)
      have hLS_t := hLS (fun y ↦ u y t) (hu_reg t ht_T₀) (hu_bc t ht_T₀).1 (hu_bc t ht_T₀).2
        (fun x hx ↦ (hc1 x hx).1) (fun x hx ↦ (hc1 x hx).2)
      have hE_diff_ls : |E t - E_inf| ^ θ ≤ C_LS * Real.sqrt (R t) := by
        rw [← hw_E]; dsimp only [E, R]; rwa [neumannEnergy_def, neumannEnergy_def]
      have hΨ_le_sum : Ψ t ≤ |E t - E_inf| + (c₀ + 1) * Real.exp (-2 * μ * t) := by
        have h1 : E t - E_inf ≤ |E t - E_inf| := le_abs_self _
        dsimp only [Ψ, H]; linarith
      have hΨ_rpow_le : Ψ t ^ θ ≤
          |E t - E_inf| ^ θ + (c₀ + 1) ^ θ * Real.exp (-μ * t) := by
        have h1 := Real.rpow_le_rpow (hΨ_pos t ht_T₁).le hΨ_le_sum hθ0
        have h2 := Real.rpow_add_le_add_rpow (abs_nonneg (E t - E_inf))
          (by positivity : 0 ≤ (c₀ + 1) * Real.exp (-2 * μ * t)) hθ0 hθ_Ico.2.le
        have h3 : ((c₀ + 1) * Real.exp (-2 * μ * t)) ^ θ ≤
            (c₀ + 1) ^ θ * Real.exp (-μ * t) := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hμt : 0 ≤ μ * t := mul_nonneg hμ.le ht_nn
          nlinarith [hθ_Ico.1]
        linarith
      have hR_nn : 0 ≤ R t := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
      have hD_pos : 0 < D t := by dsimp only [D]; positivity
      have hsqrtR_D : Real.sqrt (R t) ≤ Real.sqrt 2 * Real.sqrt (D t) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by
          have hexp_nn : 0 ≤ 2 * μ * Real.exp (-2 * μ * t) := by positivity
          dsimp only [D]; linarith)
      have hexp_D : Real.exp (-μ * t) ≤ Real.sqrt (D t) / Real.sqrt (2 * μ) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        rw [← Real.sqrt_sq (Real.exp_pos (-μ * t)).le, ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        have hsq_exp : Real.exp (-μ * t) ^ 2 = Real.exp (-2 * μ * t) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [hsq_exp]; dsimp only [D]; linarith
      have hΨ_K : Ψ t ^ θ ≤ K * Real.sqrt (D t) := by
        have h1 : C_LS * Real.sqrt (R t) ≤ C_LS * Real.sqrt 2 * Real.sqrt (D t) := by
          calc C_LS * Real.sqrt (R t) ≤ C_LS * (Real.sqrt 2 * Real.sqrt (D t)) :=
                mul_le_mul_of_nonneg_left hsqrtR_D hC_LS_pos.le
            _ = C_LS * Real.sqrt 2 * Real.sqrt (D t) := by ring
        have h2 : (c₀ + 1) ^ θ * Real.exp (-μ * t) ≤
            ((c₀ + 1) ^ θ / Real.sqrt (2 * μ)) * Real.sqrt (D t) := by
          calc (c₀ + 1) ^ θ * Real.exp (-μ * t)
              ≤ (c₀ + 1) ^ θ * (Real.sqrt (D t) / Real.sqrt (2 * μ)) :=
                mul_le_mul_of_nonneg_left hexp_D (by positivity)
            _ = ((c₀ + 1) ^ θ / Real.sqrt (2 * μ)) * Real.sqrt (D t) := by ring
        dsimp only [K]; linarith
      have hsqrtD_le : Real.sqrt (D t) ≤ K * (Ψ t ^ (-θ) * D t) := by
        have hΨθ_pos : 0 < Ψ t ^ θ := Real.rpow_pos_of_pos (hΨ_pos t ht_T₁) θ
        have hinv : Ψ t ^ (-θ) = (Ψ t ^ θ)⁻¹ := Real.rpow_neg (hΨ_pos t ht_T₁).le θ
        rw [hinv]
        have hmul_pos := mul_le_mul_of_nonneg_right hΨ_K (Real.sqrt_nonneg (D t))
        rw [mul_assoc, Real.mul_self_sqrt hD_pos.le] at hmul_pos
        have hdiv := (le_div_iff₀' hΨθ_pos).mpr hmul_pos
        rw [div_eq_inv_mul] at hdiv
        linarith [show (Ψ t ^ θ)⁻¹ * (K * D t) = K * ((Ψ t ^ θ)⁻¹ * D t) by ring]
      exact hsqrtR_D.trans ((mul_le_mul_of_nonneg_left hsqrtD_le (Real.sqrt_nonneg 2)).trans_eq
        (by ring))
    -- Integrate `V(t)` over `[a, b]` using the telescoping Łojasiewicz integral bound.
    have hRi : IntervalIntegrable R MeasureTheory.volume a b := (hInt_RGV a b ha_ge hab).1
    have hVi : IntervalIntegrable V MeasureTheory.volume a b := (hInt_RGV a b ha_ge hab).2.2
    have hD_int : IntervalIntegrable D MeasureTheory.volume a b :=
      (hRi.const_mul _).add ((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const_mul _))).intervalIntegrable a b)
    have hΨ_sub_cont : ContinuousOn Ψ (Icc a b) :=
      hΨ_cont.mono fun t ht ↦ ha_ge.trans ht.1
    have hφD_int : IntervalIntegrable (fun t ↦ Ψ t ^ (-θ) * D t) MeasureTheory.volume a b :=
      hD_int.continuousOn_mul (by
        rw [Set.uIcc_of_le hab]
        exact hΨ_sub_cont.rpow_const fun t ht ↦ Or.inl (hΨ_pos t (ha_ge.trans ht.1)).ne')
    have hexp_mu_ii : IntervalIntegrable (fun t ↦ Real.sqrt L * C_g * Real.exp (-μ * t))
        MeasureTheory.volume a b :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const_mul _))).intervalIntegrable
        a b
    have hV_int_le : ∫ t in a..b, V t ≤
        (Real.sqrt 2 * K * (1 - θ)⁻¹ * Ψ a ^ (1 - θ)) +
          ((Real.sqrt L * C_g / μ) * Real.exp (-μ * a)) := by
      have hpt : ∀ t ∈ Icc a b,
          V t ≤ (Real.sqrt 2 * K) * (Ψ t ^ (-θ) * D t) +
            Real.sqrt L * C_g * Real.exp (-μ * t) := fun t ht ↦
        (hV_le t (ha_ge.trans ht.1)).trans (add_le_add (hsqrtR_le t ht) le_rfl)
      have hint1 := intervalIntegral.integral_mono_on hab hVi
        ((hφD_int.const_mul (Real.sqrt 2 * K)).add hexp_mu_ii) hpt
      rw [intervalIntegral.integral_add (hφD_int.const_mul _) hexp_mu_ii,
        intervalIntegral.integral_const_mul] at hint1
      have htele := integral_rpow_neg_mul_le_of_antitone_diss hθ0 hθ_Ico.2 hab
        hΨ_sub_cont (fun t ht ↦ hΨ_pos t (ha_ge.trans ht.1))
        (hΨ_anti.mono fun t ht ↦ ha_ge.trans ht.1)
        (fun t _ ↦ by
          dsimp only [D, R]
          have : 0 ≤ ∫ x in (0 : ℝ)..L, A x t ^ 2 :=
            intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
          have : 0 ≤ 2 * μ * Real.exp (-2 * μ * t) := by positivity
          linarith)
        hD_int (fun s₁ s₂ hs₁ hs₁₂ _ ↦ hΨ_diss s₁ s₂ (ha_ge.trans hs₁) hs₁₂)
      have hΨb_nn : 0 ≤ Ψ b ^ (1 - θ) := Real.rpow_nonneg (hΨ_pos b (ha_ge.trans hab)).le _
      have hterm1 : (Real.sqrt 2 * K) * ∫ t in a..b, Ψ t ^ (-θ) * D t ≤
          Real.sqrt 2 * K * (1 - θ)⁻¹ * Ψ a ^ (1 - θ) := by
        have h1 : (1 - θ)⁻¹ * (Ψ a ^ (1 - θ) - Ψ b ^ (1 - θ)) ≤ (1 - θ)⁻¹ * Ψ a ^ (1 - θ) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr h1θ_pos.le)
        exact (mul_le_mul_of_nonneg_left (htele.trans h1) (by positivity)).trans_eq (by ring)
      have hterm2 : ∫ t in a..b, Real.sqrt L * C_g * Real.exp (-μ * t) ≤
          (Real.sqrt L * C_g / μ) * Real.exp (-μ * a) := by
        have hd : ∀ t : ℝ, HasDerivAt
            (fun r ↦ -(Real.sqrt L * C_g / μ) * Real.exp (-μ * r))
            (Real.sqrt L * C_g * Real.exp (-μ * t)) t := fun t ↦ by
          have hlin : HasDerivAt (fun r : ℝ ↦ -μ * r) (-μ) t := by
            simpa [mul_assoc] using (hasDerivAt_id t).const_mul (-μ)
          exact (((Real.hasDerivAt_exp (-μ * t)).comp t hlin).const_mul
            (-(Real.sqrt L * C_g / μ))).congr_deriv (by field_simp [hμ.ne'])
        have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hexp_mu_ii
        have hnn : 0 ≤ (Real.sqrt L * C_g / μ) * Real.exp (-μ * b) := by positivity
        linarith
      linarith
    have harc_ab : Real.sqrt (∫ x in (0 : ℝ)..L, (u x b - u x a) ^ 2) ≤ ∫ t in a..b, V t :=
      hArc a b ha_ge hab
    -- Triangle inequality in `L²`: `distL2 b ≤ ‖u(·, b) - u(·, a)‖_{L²} + distL2 a < r`.
    have htri_l2 : distL2 b ≤
        Real.sqrt (∫ x in (0 : ℝ)..L, (u x b - u x a) ^ 2) + distL2 a := by
      have hub_c : ContinuousOn (fun x ↦ u x b) (Icc 0 L) :=
        (hu_reg b (by dsimp only [T₁] at ha_ge; linarith)).continuousOn
      have hua_c : ContinuousOn (fun x ↦ u x a) (Icc 0 L) :=
        (hu_reg a (by dsimp only [T₁] at ha_ge; linarith)).continuousOn
      have h1 := sqrt_integral_sq_add_le hL
        (p := fun x ↦ u x b - u x a) (q := fun x ↦ u x a - w x)
        (((hub_c.sub hua_c).pow 2).intervalIntegrable_of_Icc hL.le)
        (((hua_c.sub hw_reg.continuousOn).pow 2).intervalIntegrable_of_Icc hL.le)
        (((hub_c.sub hua_c).mul (hua_c.sub hw_reg.continuousOn)).intervalIntegrable_of_Icc hL.le)
      simpa [distL2, sub_add_sub_cancel] using h1
    linarith
  refine ⟨w, hw_reg, hw_bds, hw_ode, hw_bc, fun ε hε ↦ ?_⟩
  obtain ⟨r_ε, hr_ε_pos, hε_interp⟩ := neumann_l2_to_c1_interpolation hL hB_nn hε
  let r : ℝ := min (ρ / 2) r_ε
  have hr_pos : 0 < r := lt_min (half_pos hρ_pos) hr_ε_pos
  have hr_lt_ρ : r < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ_pos)
  obtain ⟨a, ha_ge, ha_bd⟩ := hL2_small r hr_pos hr_lt_ρ
  refine ⟨a, by dsimp only [T₁] at ha_ge; linarith, fun t ht x hx ↦ ?_⟩
  have ht_T₁ : T₁ ≤ t := ha_ge.trans ht
  have ht_T₀ : T₀ < t := by dsimp only [T₁] at ht_T₁; linarith
  exact (hε_interp (hu_reg t ht_T₀) hw_reg (hu_bc t ht_T₀).1 (hu_bc t ht_T₀).2 hw_bc.1 hw_bc.2
    (fun y hy ↦ ⟨(hu_c2 t ht_T₁ y (Ioo_subset_Icc_self hy)).trans (le_max_left _ _), hw_c2 y hy⟩)
    ((ha_bd t ht).trans_le (min_le_right _ _)) x hx).1

/-- Autonomous (`g = 0`) specialization of
`PDE.asymptotically_autonomous_neumann_tendsto_steadyState`: every bounded classical 1D Neumann
solution with real-analytic reaction `f` and uniform `t ≥ T₀ + 1` spatial `C²` bound converges
uniformly on `[0, L]` to a `C²([0, L])` Neumann steady state. -/
theorem autonomous_neumann_tendsto_steadyState
    {L d₁ T₀ m M : ℝ} {U : Set ℝ} (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (hL : 0 < L) (hd₁ : 0 < d₁) (hT₀ : 0 ≤ T₀) (hmM : m ≤ M)
    (hU_open : IsOpen U) (hU_sub : Icc m M ⊆ U) (hf_anal : AnalyticOnNhd ℝ f U)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici T₀))
    (hu_bds : ∀ t ≥ T₀, ∀ x ∈ Icc 0 L, m ≤ u x t ∧ u x t ≤ M)
    (hu_reg : ∀ t > T₀, ContDiffOn ℝ 2 (fun y ↦ u y t) (Icc 0 L))
    (hu_pde : ∀ t > T₀, ∀ x ∈ Ioo 0 L,
      DifferentiableAt ℝ (u x) t ∧
      deriv (u x) t - d₁ * deriv (deriv (fun y ↦ u y t)) x = f (u x t))
    (hu_bc : ∀ t > T₀,
      HasDerivWithinAt (fun y ↦ u y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ u y t) 0 (Iic L) L)
    (hu_c2_bdd : ∃ K₂ : ℝ, 0 ≤ K₂ ∧
      ∀ t ≥ T₀ + 1, ∀ x ∈ Icc 0 L, |deriv (deriv (fun y ↦ u y t)) x| ≤ K₂) :
    ∃ w : ℝ → ℝ,
      ContDiffOn ℝ 2 w (Icc 0 L) ∧
      (∀ x ∈ Icc 0 L, m ≤ w x ∧ w x ≤ M) ∧
      (∀ x ∈ Ioo 0 L, d₁ * deriv (deriv w) x + f (w x) = 0) ∧
      (HasDerivWithinAt w 0 (Ici 0) 0 ∧ HasDerivWithinAt w 0 (Iic L) L) ∧
      (∀ ε > 0, ∃ T ≥ T₀, ∀ t ≥ T, ∀ x ∈ Icc 0 L, |u x t - w x| < ε) :=
  asymptotically_autonomous_neumann_tendsto_steadyState f (fun _ _ ↦ 0) u hL hd₁ hT₀ hmM
    hU_open hU_sub hf_anal hu_cont continuousOn_const hu_bds hu_reg
    (fun t ht x hx ↦ ⟨(hu_pde t ht x hx).1, by rw [(hu_pde t ht x hx).2, add_zero]⟩)
    hu_bc hu_c2_bdd ⟨0, 1, le_rfl, one_pos, fun _ _ _ _ ↦ by simp⟩

/-- Coupled-to-scalar asymptotic reduction: for a bounded solution `(u, v)` in `[0, M₁] × [0, M₂]`
on `[0, L] × [T₀, ∞)` where `v` decays exponentially (`v(x, t) ≤ C_v e^{-μ t}`) and the reaction
term `F₁(u, v)` decomposes as `f(u) + (F₁(u, v) - f(u))` with `f` real-analytic on an open
neighborhood of `[0, M₁]` and `|F₁(a, b) - f(a)| ≤ L_R |b|`, `u(·, t)` converges uniformly on
`[0, L]` as `t → ∞` to a `C²([0, L])` Neumann steady state `w` of `d₁ w'' + f(w) = 0`. -/
theorem coupled_neumann_tendsto_scalar_steadyState_of_exp_decay
    {L d₁ T₀ M₁ M₂ : ℝ} {U : Set ℝ}
    (f : ℝ → ℝ) (F₁ u v : ℝ → ℝ → ℝ)
    (hL : 0 < L) (hd₁ : 0 < d₁) (hT₀ : 0 ≤ T₀) (hM₁ : 0 ≤ M₁)
    (hU_open : IsOpen U) (hU_sub : Icc 0 M₁ ⊆ U) (hf_anal : AnalyticOnNhd ℝ f U)
    (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Icc 0 M₁ ×ˢ Icc 0 M₂))
    (hR_lip : ∃ L_R : ℝ, 0 ≤ L_R ∧
      ∀ a ∈ Icc 0 M₁, ∀ b ∈ Icc 0 M₂, |F₁ a b - f a| ≤ L_R * |b|)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici T₀))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 L ×ˢ Ici T₀))
    (hbox : ∀ t ≥ T₀, ∀ x ∈ Icc 0 L, u x t ∈ Icc 0 M₁ ∧ v x t ∈ Icc 0 M₂)
    (hu_reg : ∀ t > T₀, ContDiffOn ℝ 2 (fun y ↦ u y t) (Icc 0 L))
    (hu_pde : ∀ t > T₀, ∀ x ∈ Ioo 0 L,
      DifferentiableAt ℝ (u x) t ∧
      deriv (u x) t - d₁ * deriv (deriv (fun y ↦ u y t)) x = F₁ (u x t) (v x t))
    (hu_bc : ∀ t > T₀,
      HasDerivWithinAt (fun y ↦ u y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ u y t) 0 (Iic L) L)
    (hu_c2_bdd : ∃ K₂ : ℝ, 0 ≤ K₂ ∧
      ∀ t ≥ T₀ + 1, ∀ x ∈ Icc 0 L, |deriv (deriv (fun y ↦ u y t)) x| ≤ K₂)
    (hv_decay : ∃ C_v μ : ℝ, 0 ≤ C_v ∧ 0 < μ ∧
      ∀ t ≥ T₀, ∀ x ∈ Icc 0 L, v x t ≤ C_v * Real.exp (-μ * t)) :
    ∃ w : ℝ → ℝ,
      ContDiffOn ℝ 2 w (Icc 0 L) ∧
      (∀ x ∈ Icc 0 L, 0 ≤ w x ∧ w x ≤ M₁) ∧
      (∀ x ∈ Ioo 0 L, d₁ * deriv (deriv w) x + f (w x) = 0) ∧
      (HasDerivWithinAt w 0 (Ici 0) 0 ∧ HasDerivWithinAt w 0 (Iic L) L) ∧
      (∀ ε > 0, ∃ T ≥ T₀, ∀ t ≥ T, ∀ x ∈ Icc 0 L, |u x t - w x| < ε) := by
  obtain ⟨L_R, hL_R, hR_bd⟩ := hR_lip
  obtain ⟨C_v, μ, hC_v, hμ, hv_exp⟩ := hv_decay
  let g : ℝ → ℝ → ℝ := fun x t ↦ F₁ (u x t) (v x t) - f (u x t)
  have hg_cont : ContinuousOn (Function.uncurry g) (Icc 0 L ×ˢ Ici T₀) :=
    (hF₁_cont.comp (hu_cont.prodMk hv_cont) fun p hp ↦ hbox p.2 hp.2 p.1 hp.1).sub
      (hf_anal.continuousOn.comp hu_cont fun p hp ↦ hU_sub (hbox p.2 hp.2 p.1 hp.1).1)
  refine asymptotically_autonomous_neumann_tendsto_steadyState f g u hL hd₁ hT₀ hM₁
    hU_open hU_sub hf_anal hu_cont hg_cont (fun t ht x hx ↦ (hbox t ht x hx).1) hu_reg
    (fun t ht x hx ↦ ⟨(hu_pde t ht x hx).1, ?_⟩) hu_bc hu_c2_bdd
    ⟨L_R * C_v, μ, mul_nonneg hL_R hC_v, hμ, fun t ht x hx ↦ ?_⟩
  · rw [(hu_pde t ht x hx).2]; dsimp only [g]; ring
  · have hb := hbox t ht x hx
    calc |g x t| = |F₁ (u x t) (v x t) - f (u x t)| := rfl
      _ ≤ L_R * |v x t| := hR_bd _ hb.1 _ hb.2
      _ = L_R * v x t := by rw [abs_of_nonneg hb.2.1]
      _ ≤ L_R * (C_v * Real.exp (-μ * t)) := mul_le_mul_of_nonneg_left (hv_exp t ht x hx) hL_R
      _ = L_R * C_v * Real.exp (-μ * t) := by ring

end ConvergenceTheorem

/-! ### Section 3: Unconditional Linear-Damping Base Case and Slow-Decay Counterexample -/

section StandardAxiomsWitnesses

private lemma upper_exp_of_linear_damping_neumann
    {L d₁ T₀ η C_g μ M₀ : ℝ} (hL : 0 < L) (hd₁ : 0 ≤ d₁) (hT₀ : 0 ≤ T₀)
    (hη : 0 < η) (hC_g : 0 ≤ C_g) (hμ : 0 < μ) (hM₀ : 0 ≤ M₀)
    {g u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici T₀))
    (hu_init : ∀ x ∈ Icc 0 L, u x T₀ ≤ M₀)
    (hu_diff_x : ∀ t > T₀, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_diff_xx : ∀ t > T₀, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_diff_t : ∀ t > T₀, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (u x) t)
    (hu_pde : ∀ t > T₀, ∀ x ∈ Ioo 0 L,
      deriv (u x) t - d₁ * deriv (deriv (fun y ↦ u y t)) x ≤ -η * u x t + g x t)
    (hu_bc : ∀ t > T₀,
      HasDerivWithinAt (fun y ↦ u y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ u y t) 0 (Iic L) L)
    (hg_decay : ∀ t ≥ T₀, ∀ x ∈ Icc 0 L, g x t ≤ C_g * Real.exp (-μ * t)) :
    let ν : ℝ := min η μ / 2
    let C₁ : ℝ := M₀ + C_g / (η - ν)
    ∀ t ≥ T₀, ∀ x ∈ Icc 0 L, u x t ≤ C₁ * Real.exp (-ν * (t - T₀)) := by
  intro ν C₁ t ht x hx
  have hν_pos : 0 < ν := half_pos (lt_min hη hμ)
  have hν_le_η : ν ≤ η / 2 := by dsimp [ν]; linarith [min_le_left η μ]
  have hν_le_μ : ν ≤ μ := (half_le_self (lt_min hη hμ).le).trans (min_le_right η μ)
  have hην : 0 < η - ν := by linarith
  let V : ℝ → ℝ → ℝ := fun _ s ↦ C₁ * Real.exp (-ν * (s - T₀))
  let G : ℝ → ℝ → ℝ → ℝ := fun _ s y ↦ -η * y + C_g * Real.exp (-ν * (s - T₀))
  have hV_dt : ∀ s : ℝ, HasDerivAt (fun r ↦ C₁ * Real.exp (-ν * (r - T₀)))
      (-ν * C₁ * Real.exp (-ν * (s - T₀))) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -ν * (r - T₀)) (-ν) s := by
      simpa using ((hasDerivAt_id s).sub_const T₀).const_mul (-ν)
    exact (hlin.exp.const_mul C₁).congr_deriv (by ring)
  have hcmp := interval_parabolic_neumann_comparison_le (a := 0) (b := L) (t₀ := T₀) (T := t)
    (D₀ := d₁) (L := 0) (u := u) (v := V) (α := fun _ _ ↦ d₁) (g := G)
    hL ht hd₁
    (hu_cont.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self))
    (continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_snd.sub continuous_const))).continuousOn)
    (fun y hy ↦ by
      dsimp [V, C₁]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]
      linarith [hu_init y hy, div_nonneg hC_g hην.le])
    (fun s hs y hy ↦ hu_diff_x s hs.1 y hy)
    (fun _ _ _ _ ↦ differentiableAt_const _)
    (fun y hy s hs _ ↦ hu_diff_t s hs.1 y hy)
    (fun _ _ s _ _ ↦ (hV_dt s).differentiableAt)
    (fun y hy s hs _ ↦ hu_diff_xx s hs.1 y hy)
    (fun _ _ s _ _ ↦ by simp [V])
    (fun _ _ _ _ _ ↦ hd₁)
    (fun _ _ _ _ _ ↦ le_rfl)
    (fun y hy s hs _ ↦ by
      have hexp : Real.exp (-μ * s) ≤ Real.exp (-ν * (s - T₀)) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.1, hT₀, hν_pos, hν_le_μ])
      have hg_s := (hg_decay s hs.1.le y ⟨hy.1.le, hy.2.le⟩).trans
        (mul_le_mul_of_nonneg_left hexp hC_g)
      dsimp only [G]; linarith [hu_pde s hs.1 y hy])
    (fun _ _ s _ _ ↦ by
      dsimp only [V, G]
      rw [(hV_dt s).deriv, show deriv (fun _ : ℝ ↦ C₁ * Real.exp (-ν * (s - T₀))) =
        fun _ ↦ (0 : ℝ) from funext fun _ ↦ deriv_const _ _, deriv_const, mul_zero, sub_zero]
      have hC_eq : (η - ν) * C₁ - C_g = (η - ν) * M₀ := by
        dsimp [C₁]; field_simp [hην.ne']; ring
      have hnonneg : 0 ≤ ((η - ν) * C₁ - C_g) * Real.exp (-ν * (s - T₀)) := by
        rw [hC_eq]; positivity
      linarith)
    (fun _ _ _ _ hlt ↦ by dsimp only [G]; nlinarith)
    (fun s hs _ ↦ ⟨0, 0, (hu_bc s hs.1).1, hasDerivWithinAt_const 0 (Ici 0) _, le_rfl⟩)
    (fun s hs _ ↦ ⟨0, 0, (hu_bc s hs.1).2, hasDerivWithinAt_const L (Iic L) _, le_rfl⟩)
  exact hcmp x hx t ⟨ht, le_rfl⟩

/-- Quantitative exponential decay under standard Lean axioms for linearly damped 1D Neumann
parabolic equations `u_t - d₁ u_{xx} = -η u + g(x, t)` (`η > 0`) with `|g(x, t)| ≤ C_g e^{-μ t}`
(`μ > 0`), proved by parabolic Neumann comparison against `C₁ e^{-ν(t - T₀)}` with
`ν = min(η, μ) / 2`. -/
theorem abs_le_exp_of_linear_damping_exp_forcing_neumann
    {L d₁ T₀ η C_g μ : ℝ} (hL : 0 < L) (hd₁ : 0 ≤ d₁) (hT₀ : 0 ≤ T₀)
    (hη : 0 < η) (hC_g : 0 ≤ C_g) (hμ : 0 < μ)
    {g u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici T₀))
    (hu_diff_x : ∀ t > T₀, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_diff_xx : ∀ t > T₀, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_diff_t : ∀ t > T₀, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (u x) t)
    (hu_pde : ∀ t > T₀, ∀ x ∈ Ioo 0 L,
      deriv (u x) t - d₁ * deriv (deriv (fun y ↦ u y t)) x = -η * u x t + g x t)
    (hu_bc : ∀ t > T₀,
      HasDerivWithinAt (fun y ↦ u y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ u y t) 0 (Iic L) L)
    (hg_decay : ∀ t ≥ T₀, ∀ x ∈ Icc 0 L, |g x t| ≤ C_g * Real.exp (-μ * t)) :
    ∃ C₁ ν : ℝ, 0 ≤ C₁ ∧ 0 < ν ∧
      ∀ t ≥ T₀, ∀ x ∈ Icc 0 L, |u x t| ≤ C₁ * Real.exp (-ν * (t - T₀)) := by
  have hu0_c : ContinuousOn (fun x ↦ u x T₀) (Icc 0 L) :=
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, le_rfl⟩
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu0_c
  let M₀ : ℝ := max B₀ 0
  have hM₀_bd : ∀ x ∈ Icc 0 L, |u x T₀| ≤ M₀ := fun x hx ↦ by
    have hb : |u x T₀| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ x hx
    exact hb.trans (le_max_left B₀ 0)
  let ν : ℝ := min η μ / 2
  have hν_pos : 0 < ν := half_pos (lt_min hη hμ)
  have hν_le_η : ν ≤ η / 2 := by dsimp [ν]; linarith [min_le_left η μ]
  have hην : 0 < η - ν := by linarith
  let C₁ : ℝ := M₀ + C_g / (η - ν)
  have hpos := upper_exp_of_linear_damping_neumann hL hd₁ hT₀ hη hC_g hμ (le_max_right B₀ 0)
    hu_cont (fun x hx ↦ (le_abs_self _).trans (hM₀_bd x hx)) hu_diff_x hu_diff_xx hu_diff_t
    (fun t ht x hx ↦ (hu_pde t ht x hx).le) hu_bc
    (fun t ht x hx ↦ (le_abs_self _).trans (hg_decay t ht x hx))
  have hneg := upper_exp_of_linear_damping_neumann (u := fun x t ↦ -u x t)
    (g := fun x t ↦ -g x t) hL hd₁ hT₀ hη hC_g hμ (le_max_right B₀ 0)
    hu_cont.neg (fun x hx ↦ (neg_le_abs _).trans (hM₀_bd x hx))
    (fun t ht x hx ↦ (hu_diff_x t ht x hx).neg)
    (fun t ht x hx ↦ (hu_diff_xx t ht x hx).neg.congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y hy ↦
        (hu_diff_x t ht y hy).hasDerivAt.neg.deriv))
    (fun t ht x hx ↦ (hu_diff_t t ht x hx).neg)
    (fun t ht x hx ↦ by
      have hdt : deriv (fun s ↦ -u x s) t = -deriv (u x) t :=
        (hu_diff_t t ht x hx).hasDerivAt.neg.deriv
      have hEv : ∀ᶠ y in 𝓝 x, deriv (fun z ↦ -u z t) y = -deriv (fun z ↦ u z t) y :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y hy ↦
          (hu_diff_x t ht y hy).hasDerivAt.neg.deriv
      have hdxx : deriv (deriv (fun z ↦ -u z t)) x = -deriv (deriv (fun z ↦ u z t)) x :=
        ((hu_diff_xx t ht x hx).hasDerivAt.neg.congr_of_eventuallyEq hEv).deriv
      rw [hdt, hdxx]; linarith [hu_pde t ht x hx])
    (fun t ht ↦
      ⟨by simpa [neg_one_mul] using (hu_bc t ht).1.const_mul (-1 : ℝ),
       by simpa [neg_one_mul] using (hu_bc t ht).2.const_mul (-1 : ℝ)⟩)
    (fun t ht x hx ↦ (neg_le_abs _).trans (hg_decay t ht x hx))
  refine ⟨C₁, ν, by dsimp [C₁, M₀]; positivity, hν_pos, fun t ht x hx ↦ abs_le.mpr ?_⟩
  exact ⟨by linarith [hneg t ht x hx], hpos t ht x hx⟩

/-- Base-case convergence theorem under standard Lean axioms: for `f(u) = -η u` (`η > 0`) and
exponentially decaying forcing `|g(x, t)| ≤ C_g e^{-μ t}` (`μ > 0`), every classical 1D Neumann
solution on `[0, L] × [T₀, ∞)` converges uniformly on `[0, L]` to the steady state `w ≡ 0` as
`t → ∞`. -/
theorem tendsto_zero_of_linear_damping_exp_forcing_neumann
    {L d₁ T₀ η C_g μ : ℝ} (hL : 0 < L) (hd₁ : 0 ≤ d₁) (hT₀ : 0 ≤ T₀)
    (hη : 0 < η) (hC_g : 0 ≤ C_g) (hμ : 0 < μ)
    {g u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici T₀))
    (hu_diff_x : ∀ t > T₀, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_diff_xx : ∀ t > T₀, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_diff_t : ∀ t > T₀, ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (u x) t)
    (hu_pde : ∀ t > T₀, ∀ x ∈ Ioo 0 L,
      deriv (u x) t - d₁ * deriv (deriv (fun y ↦ u y t)) x = -η * u x t + g x t)
    (hu_bc : ∀ t > T₀,
      HasDerivWithinAt (fun y ↦ u y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ u y t) 0 (Iic L) L)
    (hg_decay : ∀ t ≥ T₀, ∀ x ∈ Icc 0 L, |g x t| ≤ C_g * Real.exp (-μ * t)) :
    ∀ ε > 0, ∃ T ≥ T₀, ∀ t ≥ T, ∀ x ∈ Icc 0 L, |u x t| < ε := by
  obtain ⟨C₁, ν, hC₁, hν, hbd⟩ := abs_le_exp_of_linear_damping_exp_forcing_neumann hL hd₁ hT₀
    hη hC_g hμ hu_cont hu_diff_x hu_diff_xx hu_diff_t hu_pde hu_bc hg_decay
  intro ε hε
  let R : ℝ := (C₁ + 1) / ε
  have hR_pos : 0 < R := div_pos (by positivity) hε
  let T : ℝ := T₀ + max 0 (Real.log R / ν) + 1
  refine ⟨T, by dsimp [T]; linarith [le_max_left (0 : ℝ) (Real.log R / ν)], fun t ht x hx ↦ ?_⟩
  have ht_gt : Real.log R / ν < t - T₀ := by
    have hm := le_max_right (0 : ℝ) (Real.log R / ν)
    dsimp [T] at ht; linarith
  have hνt : Real.log R < ν * (t - T₀) := by rw [mul_comm]; exact (div_lt_iff₀ hν).mp ht_gt
  have hexp_gt : R < Real.exp (ν * (t - T₀)) := by
    rw [← Real.exp_log hR_pos]; exact Real.exp_lt_exp.mpr hνt
  have hexp_lt : Real.exp (-ν * (t - T₀)) < ε / (C₁ + 1) := by
    rw [show -ν * (t - T₀) = -(ν * (t - T₀)) by ring, Real.exp_neg]
    have hinv := inv_strictAnti₀ hR_pos hexp_gt
    rwa [show R⁻¹ = ε / (C₁ + 1) by dsimp [R]; rw [inv_div]] at hinv
  have hmul : C₁ * Real.exp (-ν * (t - T₀)) < ε := by
    calc C₁ * Real.exp (-ν * (t - T₀))
        ≤ (C₁ + 1) * Real.exp (-ν * (t - T₀)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ < (C₁ + 1) * (ε / (C₁ + 1)) := mul_lt_mul_of_pos_left hexp_lt (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact (hbd t (by dsimp [T] at ht; linarith [le_max_left (0 : ℝ) (Real.log R / ν)]) x hx).trans_lt
    hmul

/-- Sharpness counterexample under standard Lean axioms: when exponential decay of the
non-autonomous forcing `g` in `u_t - d₁ u_{xx} = f(u) + g(x, t)` is relaxed to algebraic decay
`O(1 / (t + 2))` (`f = 0`, `u(x, t) = sin(log(t + 2))`, `g(x, t) = cos(log(t + 2)) / (t + 2)`),
`u` is a bounded smooth classical 1D Neumann solution on `[0, L] × [0, ∞)` with `g(·, t) → 0`
uniformly on `[0, L]` as `t → ∞`, yet `u(·, t)` fails to converge as `t → ∞`. -/
theorem exists_nonconvergent_slow_decay_neumann_solution {L d₁ : ℝ} (hL : 0 < L) :
    ∃ g u : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0) ∧
      ContinuousOn (Function.uncurry g) (Icc 0 L ×ˢ Ici 0) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc 0 L, -1 ≤ u x t ∧ u x t ≤ 1) ∧
      (∀ t > 0, ContDiffOn ℝ 2 (fun y ↦ u y t) (Icc 0 L)) ∧
      (∀ t > 0, ∀ x ∈ Ioo 0 L,
        DifferentiableAt ℝ (u x) t ∧
        deriv (u x) t - d₁ * deriv (deriv (fun y ↦ u y t)) x = 0 + g x t) ∧
      (∀ t > 0,
        HasDerivWithinAt (fun y ↦ u y t) 0 (Ici 0) 0 ∧
        HasDerivWithinAt (fun y ↦ u y t) 0 (Iic L) L) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc 0 L, |deriv (deriv (fun y ↦ u y t)) x| ≤ 0) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc 0 L, |g x t| ≤ 1 / (t + 2)) ∧
      (∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Icc 0 L, |g x t| < ε) ∧
      ¬ ∃ w : ℝ → ℝ, ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ x ∈ Icc 0 L, |u x t - w x| < ε := by
  let u : ℝ → ℝ → ℝ := fun _ t ↦ Real.sin (Real.log (t + 2))
  let g : ℝ → ℝ → ℝ := fun _ t ↦ Real.cos (Real.log (t + 2)) / (t + 2)
  have hlog_c : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (p.2 + 2)) (Icc 0 L ×ˢ Ici 0) :=
    Real.continuousOn_log.comp (continuous_snd.add continuous_const).continuousOn
      fun p hp ↦ ne_of_gt (by have h0 : 0 ≤ p.2 := hp.2; linarith)
  have hu_c : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ Ici 0) :=
    Real.continuous_sin.comp_continuousOn hlog_c
  have hg_c : ContinuousOn (Function.uncurry g) (Icc 0 L ×ˢ Ici 0) :=
    (Real.continuous_cos.comp_continuousOn hlog_c).div
      (continuous_snd.add continuous_const).continuousOn
      fun p hp ↦ ne_of_gt (by have h0 : 0 ≤ p.2 := hp.2; linarith)
  have hu_dt : ∀ t ≥ 0, ∀ x, HasDerivAt (u x) (g x t) t := fun t ht _ ↦ by
    have ht2 : t + 2 ≠ 0 := ne_of_gt (by linarith)
    have hd_add : HasDerivAt (fun s : ℝ ↦ s + 2) 1 t := (hasDerivAt_id t).add_const 2
    exact ((hd_add.log ht2).sin).congr_deriv (by dsimp [g]; ring)
  have hg_bd : ∀ t ≥ 0, ∀ x ∈ Icc 0 L, |g x t| ≤ 1 / (t + 2) := fun t ht _ _ ↦ by
    dsimp only [g]; rw [abs_div, abs_of_pos (by linarith : 0 < t + 2)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by linarith)
  refine ⟨g, u, hu_c, hg_c,
    fun _ _ _ _ ↦ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩,
    fun _ _ ↦ contDiffOn_const,
    fun t ht x _ ↦ ⟨(hu_dt t ht.le x).differentiableAt, by
      rw [(hu_dt t ht.le x).deriv, show deriv (fun _ : ℝ ↦ Real.sin (Real.log (t + 2))) =
        fun _ ↦ (0 : ℝ) from funext fun _ ↦ deriv_const _ _, deriv_const, mul_zero, sub_zero,
        zero_add]⟩,
    fun _ _ ↦ ⟨hasDerivWithinAt_const 0 (Ici 0) _, hasDerivWithinAt_const L (Iic L) _⟩,
    fun t _ x _ ↦ by
      rw [show deriv (fun _ : ℝ ↦ Real.sin (Real.log (t + 2))) =
        fun _ ↦ (0 : ℝ) from funext fun _ ↦ deriv_const _ _, deriv_const, abs_zero],
    hg_bd, fun ε hε ↦ ⟨1 / ε, by positivity, fun t ht x hx ↦ ?_⟩, ?_⟩
  · refine (hg_bd t (le_trans (by positivity) ht) x hx).trans_lt ?_
    rw [one_div_lt (by linarith [show 0 ≤ 1 / ε by positivity] : 0 < t + 2) hε]
    linarith
  · rintro ⟨w, hw⟩
    obtain ⟨T, hT, hTw⟩ := hw (1 / 2) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_ge ((T + 2) / (2 * Real.pi))
    let θ₁ : ℝ := Real.pi / 2 + (n : ℝ) * (2 * Real.pi)
    let θ₂ : ℝ := Real.pi / 2 + Real.pi + (n : ℝ) * (2 * Real.pi)
    let t₁ : ℝ := Real.exp θ₁ - 2
    let t₂ : ℝ := Real.exp θ₂ - 2
    have hmul_pi : T + 2 ≤ (n : ℝ) * (2 * Real.pi) :=
      (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hn
    have hθ₁_ge : T + 2 ≤ θ₁ := by dsimp [θ₁]; linarith [Real.pi_pos]
    have ht₁_ge : T ≤ t₁ := by
      have hexp := Real.add_one_le_exp θ₁
      dsimp [t₁]; linarith
    have ht₂_ge : T ≤ t₂ := by
      have hθ₁₂ : θ₁ ≤ θ₂ := by dsimp [θ₁, θ₂]; linarith [Real.pi_pos]
      have hexp : Real.exp θ₁ ≤ Real.exp θ₂ := Real.exp_le_exp.mpr hθ₁₂
      dsimp [t₁, t₂] at ht₁_ge ⊢; linarith
    have hx0 : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
    have hu₁ : u 0 t₁ = 1 := by
      dsimp [u, t₁, θ₁]
      rw [sub_add_cancel, Real.log_exp, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hu₂ : u 0 t₂ = -1 := by
      dsimp [u, t₂, θ₂]
      rw [sub_add_cancel, Real.log_exp, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi,
        Real.sin_pi_div_two]
    have h1 := hTw t₁ ht₁_ge 0 hx0
    have h2 := hTw t₂ ht₂_ge 0 hx0
    rw [hu₁] at h1; rw [hu₂] at h2
    linarith [abs_lt.mp h1, abs_lt.mp h2]

end StandardAxiomsWitnesses

end PDE

end
