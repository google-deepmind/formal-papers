/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.HerglotzSecondVar

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Herglotz Jacobi Reduction, Potential-Damping Specialization, and Witnesses

Jacobi quadratic-form reduction, self-adjoint `C²` Jacobi differential operator, 1D
potential-damping specialization, and active witnesses for the Herglotz second variation on
`[a, b] ⊆ ℝ` (`a < b`) in a real Hilbert space `E`, building on
`PaperLib.Analysis.Variational.HerglotzSecondVar`.

## Main declarations

* `Variational.herglotzReducedSecondVar`, `Variational.herglotzR`, `Variational.herglotzJacobiOp`,
  `Variational.herglotzReducedSecondVar_eq_jacobi`,
  `Variational.herglotzReducedSecondVar_eq_integral_inner_jacobiOp`: exponential gauge reduction
  `η(t) = exp(-(1/2) ∫_a^t B) • y(t)` to the Jacobi quadratic form and `C²` self-adjoint operator
  form `∫_a^b ⟪η t, Λ η t⟫_ℝ dt` under standard Lean axioms.
* `Variational.herglotzPotentialDampingLagrangian`, `Variational.herglotz_eulerLagrange_1D_iff`,
  `Variational.herglotzP_potentialDamping_1D`, `Variational.herglotzQ_potentialDamping_1D`,
  `Variational.herglotzR_potentialDamping_1D`, `Variational.herglotzReducedSecondVar_1D`: 1D
  specialization for `L(t, q, v, S) = (1/2) m v² - U(t, q) + g(t) S`.
* `Variational.exists_damped_free_particle_herglotz_witness`,
  `Variational.exists_damped_oscillator_stabilization_witness`: active `[Nontrivial E]`
  Hilbert-space and 1D critical-damping stabilization witnesses.

## References

* Joseph Ryan, *When action is not least for systems with action-dependent Lagrangians*,
  arXiv:2205.10318 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped ContDiff Gradient Interval InnerProductSpace Topology

namespace Variational

/-! ### Private Calculus & Integral Helpers -/

section Helpers

private lemma integral_congr_Icc₃ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {f g : ℝ → F} (hab : a ≤ b) (h : ∀ t ∈ Icc a b, f t = g t) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t := intervalIntegral.integral_congr (uIcc_of_le hab ▸ h)

private lemma hasDerivWithinAt_primitive_Icc₃ {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {a b : ℝ} {f : ℝ → F} (hf : ContinuousOn f (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ s in a..x, f s) (f t) (Icc a b) t :=
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

private lemma contDiffOn_primitive_Icc₃ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a b : ℝ} (hab : a < b) {f : ℝ → F} (hf : ContinuousOn f (Icc a b)) :
    ContDiffOn ℝ 1 (fun x ↦ ∫ s in a..x, f s) (Icc a b) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).2
    ⟨fun _ ht ↦ (hasDerivWithinAt_primitive_Icc₃ hf ht).differentiableWithinAt,
      hf.congr fun _ ht ↦
        (hasDerivWithinAt_primitive_Icc₃ hf ht).derivWithin (uniqueDiffOn_Icc hab _ ht)⟩

private lemma continuousOn_jet4_Icc₃ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {x : ℝ → E} {S₀ : ℝ → ℝ} (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hS₀ : ContinuousOn S₀ (Icc a b)) :
    ContinuousOn (fun t ↦ (t, x t, derivWithin x (Icc a b) t, S₀ t)) (Icc a b) :=
  continuousOn_id.prodMk (hx.continuousOn.prodMk
    ((hx.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).prodMk hS₀))

private lemma integral_inner_derivWithin_eq_sub₃ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : ℝ} (hab : a < b) {F η : ℝ → E}
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    (∫ t in a..b, ⟪derivWithin F (Icc a b) t, η t⟫_ℝ) =
      ⟪F b, η b⟫_ℝ - ⟪F a, η a⟫_ℝ - ∫ t in a..b, ⟪F t, derivWithin η (Icc a b) t⟫_ℝ := by
  have hu := uniqueDiffOn_Icc hab
  have hint₁ : IntervalIntegrable (fun t ↦ ⟪derivWithin F (Icc a b) t, η t⟫_ℝ) volume a b :=
    ((hF.continuousOn_derivWithin hu le_rfl).inner hη.continuousOn).intervalIntegrable_of_Icc hab.le
  have hint₂ : IntervalIntegrable (fun t ↦ ⟪F t, derivWithin η (Icc a b) t⟫_ℝ) volume a b :=
    (hF.continuousOn.inner (hη.continuousOn_derivWithin hu le_rfl)).intervalIntegrable_of_Icc hab.le
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (hF.continuousOn.inner hη.continuousOn) (fun t ht ↦ by
      simpa only [add_comm] using (((hF.differentiableOn one_ne_zero t
        (Ioo_subset_Icc_self ht)).hasDerivWithinAt.inner ℝ ((hη.differentiableOn one_ne_zero t
        (Ioo_subset_Icc_self ht)).hasDerivWithinAt)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
    (hint₁.add hint₂)
  rw [intervalIntegral.integral_add hint₁ hint₂] at hsum; linarith

end Helpers

/-! ### 1. Jacobi Reduction and Self-Adjoint Jacobi Operator -/

section JacobiReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Reduced second variation** `exp(-∫_a^b B_L) * herglotzSecondVar L x S₀ y a b`. -/
def herglotzReducedSecondVar (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (y : ℝ → E)
    (a b : ℝ) : ℝ :=
  Real.exp (-(∫ s in a..b, herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s))) *
    herglotzSecondVar L x S₀ y a b

/-- Definitional unfolding of `Variational.herglotzReducedSecondVar`. -/
theorem herglotzReducedSecondVar_def (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ)
    (y : ℝ → E) (a b : ℝ) :
    herglotzReducedSecondVar L x S₀ y a b =
      Real.exp (-(∫ s in a..b, herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s))) *
        herglotzSecondVar L x S₀ y a b := by rfl

@[simp, grind =] theorem herglotzReducedSecondVar_same (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E)
    (S₀ : ℝ → ℝ) (y : ℝ → E) (a : ℝ) : herglotzReducedSecondVar L x S₀ y a a = 0 := by
  simp [herglotzReducedSecondVar_def]

@[simp, grind =] theorem herglotzReducedSecondVar_zero_dir (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E)
    (S₀ : ℝ → ℝ) (a b : ℝ) : herglotzReducedSecondVar L x S₀ 0 a b = 0 := by
  simp [herglotzReducedSecondVar_def]

/-- Integral representation of `Variational.herglotzReducedSecondVar` without the terminal
exponential factor. -/
theorem herglotzReducedSecondVar_eq_integral (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ)
    (y : ℝ → E) (a b : ℝ) :
    herglotzReducedSecondVar L x S₀ y a b =
      ∫ τ in a..b,
        herglotzSecondaryLagrangian L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)
          (y τ) (derivWithin y (Icc a b) τ) *
        Real.exp (-(∫ s in a..τ, herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s))) := by
  rw [herglotzReducedSecondVar_def, herglotzSecondVar_def, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]

/-- **Jacobi effective potential bilinear form** `R_L(t)` on `[a, b]`. -/
def herglotzR (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (a b t : ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let z := fun τ ↦ (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)
  let B := fun τ ↦ herglotzDerivS L (z τ)
  herglotzR0 L (z t) +
    ((1 / 2 : ℝ) * B t) • (herglotzQ L (z t) + (herglotzQ L (z t)).flip) +
    ((1 / 4 : ℝ) * B t ^ 2) • herglotzP L (z t) -
    (1 / 2 : ℝ) • derivWithin (fun τ ↦ B τ • herglotzP L (z τ)) (Icc a b) t

/-- Definitional unfolding of `Variational.herglotzR`. -/
theorem herglotzR_def (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (a b t : ℝ) :
    herglotzR L x S₀ a b t =
      let z := fun τ ↦ (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)
      let B := fun τ ↦ herglotzDerivS L (z τ)
      herglotzR0 L (z t) +
        ((1 / 2 : ℝ) * B t) • (herglotzQ L (z t) + (herglotzQ L (z t)).flip) +
        ((1 / 4 : ℝ) * B t ^ 2) • herglotzP L (z t) -
        (1 / 2 : ℝ) • derivWithin (fun τ ↦ B τ • herglotzP L (z τ)) (Icc a b) t := by rfl

@[simp, grind =] theorem herglotzR_zero (x : ℝ → E) (S₀ : ℝ → ℝ) (a b t : ℝ) :
    herglotzR (0 : ℝ × E × E × ℝ → ℝ) x S₀ a b t = 0 := by
  ext u w; rw [herglotzR_def]; dsimp only
  have hBP : (fun τ ↦ herglotzDerivS (0 : ℝ × E × E × ℝ → ℝ)
      (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ) •
      herglotzP (0 : ℝ × E × E × ℝ → ℝ) (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)) =
      Function.const ℝ (0 : E →L[ℝ] E →L[ℝ] ℝ) := by ext τ a' b'; simp
  rw [hBP, congrFun (derivWithin_const (Icc a b) (0 : E →L[ℝ] E →L[ℝ] ℝ)) t]; simp

private lemma continuousOn_herglotzR_diag {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L)
    {x η : ℝ → E} {S₀ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hS₀ : ContinuousOn S₀ (Icc a b)) (hη : ContinuousOn η (Icc a b))
    (hBP : ContDiffOn ℝ 1 (fun τ ↦
      herglotzDerivS L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ) •
        herglotzP L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)) (Icc a b)) :
    ContinuousOn (fun t ↦ herglotzR L x S₀ a b t (η t) (η t)) (Icc a b) := by
  let z := fun τ ↦ (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)
  have hjet := continuousOn_jet4_Icc₃ hab hx hS₀
  have hB := (contDiff_herglotzDerivS (m := 0) (hL.of_le (by simp))).continuous.comp_continuousOn
    hjet
  have hP := (contDiff_herglotzP (m := 0) hL).continuous.comp_continuousOn hjet
  have hQ := (contDiff_herglotzQ (m := 0) hL).continuous.comp_continuousOn hjet
  have hR0 := (contDiff_herglotzR0 (m := 0) hL).continuous.comp_continuousOn hjet
  have heq : (fun t ↦ herglotzR L x S₀ a b t (η t) (η t)) = fun t ↦
      herglotzR0 L (z t) (η t) (η t) +
      ((1 / 2 : ℝ) * herglotzDerivS L (z t)) * (2 * herglotzQ L (z t) (η t) (η t)) +
      ((1 / 4 : ℝ) * herglotzDerivS L (z t) ^ 2) * herglotzP L (z t) (η t) (η t) -
      (1 / 2 : ℝ) * derivWithin (fun τ ↦ herglotzDerivS L (z τ) • herglotzP L (z τ))
        (Icc a b) t (η t) (η t) := by
    ext t; simp only [herglotzR_def, sub_apply, add_apply, smul_apply, flip_apply, smul_eq_mul, z]
    ring
  rw [heq]
  exact (((hR0.clm_apply hη).clm_apply hη).add
    ((continuousOn_const.mul hB).mul (continuousOn_const.mul ((hQ.clm_apply hη).clm_apply hη)))).add
    ((continuousOn_const.mul (hB.pow 2)).mul ((hP.clm_apply hη).clm_apply hη)) |>.sub
    (continuousOn_const.mul (((hBP.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).clm_apply
      hη).clm_apply hη))

/-- **Jacobi quadratic-form reduction** of the Herglotz second variation via the exponential gauge
transformation `η(t) = exp(-(1/2) ∫_a^t B_L) • y(t)` for fixed-endpoint `C¹` variations
`y a = y b = 0`. -/
theorem herglotzReducedSecondVar_eq_jacobi {L : ℝ × E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L)
    {x y : ℝ → E} {S₀ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hy : ContDiffOn ℝ 1 y (Icc a b)) (hya : y a = 0) (hyb : y b = 0)
    (hS₀ : ContinuousOn S₀ (Icc a b))
    (hBP : ContDiffOn ℝ 1 (fun τ ↦
      herglotzDerivS L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ) •
        herglotzP L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)) (Icc a b)) :
    let z := fun τ ↦ (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)
    let η : ℝ → E := fun t ↦ Real.exp (-(1 / 2 : ℝ) * ∫ s in a..t, herglotzDerivS L (z s)) • y t
    ContDiffOn ℝ 1 η (Icc a b) ∧ η a = 0 ∧ η b = 0 ∧
      herglotzReducedSecondVar L x S₀ y a b =
        ∫ t in a..b, (herglotzP L (z t) (derivWithin η (Icc a b) t) (derivWithin η (Icc a b) t) +
          2 * herglotzQ L (z t) (η t) (derivWithin η (Icc a b) t) +
          herglotzR L x S₀ a b t (η t) (η t)) := by
  intro z η; let B := fun τ ↦ herglotzDerivS L (z τ)
  have hu := uniqueDiffOn_Icc hab; have hjet := continuousOn_jet4_Icc₃ hab hx hS₀
  have hB_cont : ContinuousOn B (Icc a b) :=
    (contDiff_herglotzDerivS (m := 0) (hL.of_le (by simp))).continuous.comp_continuousOn hjet
  have hη_cd : ContDiffOn ℝ 1 η (Icc a b) :=
    ((contDiffOn_const.mul (contDiffOn_primitive_Icc₃ hab hB_cont)).exp).smul hy
  have hηa : η a = 0 := by simp [η, hya]
  have hηb : η b = 0 := by simp [η, hyb]
  refine ⟨hη_cd, hηa, hηb, ?_⟩
  let E_pos : ℝ → ℝ := fun t ↦ Real.exp ((1 / 2 : ℝ) * ∫ s in a..t, B s)
  have hy_eq : ∀ t, y t = E_pos t • η t := fun t ↦ by
    simp only [E_pos, η, smul_smul, ← Real.exp_add, B]
    rw [show (1 / 2 : ℝ) * (∫ s in a..t, B s) + -(1 / 2 : ℝ) * (∫ s in a..t, B s) = 0 by ring,
      Real.exp_zero, one_smul]
  have hy'_eq : ∀ t ∈ Icc a b, derivWithin y (Icc a b) t =
      E_pos t • (derivWithin η (Icc a b) t + ((1 / 2 : ℝ) * B t) • η t) := fun t ht ↦ by
    have hEd : HasDerivWithinAt E_pos (((1 / 2 : ℝ) * B t) * E_pos t) (Icc a b) t :=
      (((hasDerivWithinAt_primitive_Icc₃ hB_cont ht).const_mul (1 / 2 : ℝ)).exp).congr_deriv
        (by ring)
    have hprod := (HasDerivWithinAt.fun_smul hEd
      (hη_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt).congr
      (fun s _ ↦ hy_eq s) (hy_eq t)
    rw [hprod.derivWithin (hu t ht), smul_add, mul_comm ((1 / 2 : ℝ) * B t), mul_smul]
  let M : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun τ ↦ B τ • herglotzP L (z τ)
  let g : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * M τ (η τ) (η τ)
  let g' : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * derivWithin M (Icc a b) τ (η τ) (η τ) +
    B τ * herglotzP L (z τ) (η τ) (derivWithin η (Icc a b) τ)
  have hg_cont : ContinuousOn g (Icc a b) := continuousOn_const.mul
    ((hBP.continuousOn.clm_apply hη_cd.continuousOn).clm_apply hη_cd.continuousOn)
  have hη'_cont := hη_cd.continuousOn_derivWithin hu le_rfl
  have hP_c := (contDiff_herglotzP (m := 0) hL).continuous.comp_continuousOn hjet
  have hQ_c := (contDiff_herglotzQ (m := 0) hL).continuous.comp_continuousOn hjet
  have hg'_cont : ContinuousOn g' (Icc a b) :=
    (continuousOn_const.mul (((hBP.continuousOn_derivWithin hu le_rfl).clm_apply
      hη_cd.continuousOn).clm_apply hη_cd.continuousOn)).add
      (hB_cont.mul ((hP_c.clm_apply hη_cd.continuousOn).clm_apply hη'_cont))
  have hg_deriv : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht_ab := Ioo_subset_Icc_self ht
    have hηd := (hη_cd.differentiableOn one_ne_zero t ht_ab).hasDerivWithinAt
    have h1 := HasDerivWithinAt.clm_apply
      (hBP.differentiableOn one_ne_zero t ht_ab).hasDerivWithinAt hηd
    refine (((HasDerivWithinAt.clm_apply h1 hηd).const_mul (1 / 2 : ℝ)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).congr_deriv ?_
    have hsym := herglotzP_symm hL (z t) (derivWithin η (Icc a b) t) (η t)
    dsimp only [g', M, B, z] at hsym ⊢; simp only [add_apply, smul_apply, smul_eq_mul, hsym]; ring
  have hibp : (∫ t in a..b, g' t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hg_cont hg_deriv
      (hg'_cont.intervalIntegrable_of_Icc hab.le)]; simp [g, hηa, hηb]
  let J : ℝ → ℝ := fun t ↦
    herglotzP L (z t) (derivWithin η (Icc a b) t) (derivWithin η (Icc a b) t) +
      2 * herglotzQ L (z t) (η t) (derivWithin η (Icc a b) t) +
      herglotzR L x S₀ a b t (η t) (η t)
  have hJ_cont : ContinuousOn J (Icc a b) :=
    (((hP_c.clm_apply hη'_cont).clm_apply hη'_cont).add
      (continuousOn_const.mul ((hQ_c.clm_apply hη_cd.continuousOn).clm_apply hη'_cont))).add
      (continuousOn_herglotzR_diag hL hab hx hS₀ hη_cd.continuousOn hBP)
  have hpt : ∀ t ∈ Icc a b,
      herglotzSecondaryLagrangian L (z t) (y t) (derivWithin y (Icc a b) t) *
        Real.exp (-(∫ s in a..t, B s)) = J t + g' t := fun t ht ↦ by
    rw [hy_eq t, hy'_eq t ht, herglotzSecondaryLagrangian_def]
    have hexp_cancel : E_pos t * E_pos t * Real.exp (-(∫ s in a..t, B s)) = 1 := by
      simp only [E_pos, ← Real.exp_add]
      rw [show (1 / 2 : ℝ) * (∫ s in a..t, B s) + (1 / 2 : ℝ) * (∫ s in a..t, B s) +
        -(∫ s in a..t, B s) = 0 by ring, Real.exp_zero]
    simp only [J, g', herglotzR_def, map_smul, map_add, smul_apply, add_apply, sub_apply,
      flip_apply, smul_eq_mul, herglotzP_symm hL (z t) (derivWithin η (Icc a b) t) (η t), M, B, z]
    linear_combination (herglotzP L (z t) (derivWithin η (Icc a b) t) (derivWithin η (Icc a b) t) +
      B t * herglotzP L (z t) (η t) (derivWithin η (Icc a b) t) +
      (1 / 4 : ℝ) * B t ^ 2 * herglotzP L (z t) (η t) (η t) +
      2 * herglotzQ L (z t) (η t) (derivWithin η (Icc a b) t) +
      B t * herglotzQ L (z t) (η t) (η t) + herglotzR0 L (z t) (η t) (η t)) * hexp_cancel
  rw [herglotzReducedSecondVar_eq_integral, integral_congr_Icc₃ hab.le hpt,
    intervalIntegral.integral_add (hJ_cont.intervalIntegrable_of_Icc hab.le)
      (hg'_cont.intervalIntegrable_of_Icc hab.le), hibp, add_zero]

/-- **Self-adjoint Herglotz Jacobi differential operator** `Λ η(t)` on `[a, b]`. -/
def herglotzJacobiOp (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (a b : ℝ)
    (η : ℝ → E) (t : ℝ) : E :=
  let z := fun τ ↦ (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)
  (-(derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzP L (z τ))
      (derivWithin η (Icc a b) τ)) (Icc a b) t)) -
    derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzQ L (z τ)) (η τ)) (Icc a b) t +
    continuousLinearMapOfBilin ((herglotzQ L (z t)).flip) (derivWithin η (Icc a b) t) +
    continuousLinearMapOfBilin (herglotzR L x S₀ a b t) (η t)

/-- Definitional unfolding of `Variational.herglotzJacobiOp`. -/
theorem herglotzJacobiOp_def (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E) (S₀ : ℝ → ℝ) (a b : ℝ)
    (η : ℝ → E) (t : ℝ) :
    herglotzJacobiOp L x S₀ a b η t =
      let z := fun τ ↦ (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)
      (-(derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzP L (z τ))
          (derivWithin η (Icc a b) τ)) (Icc a b) t)) -
        derivWithin (fun τ ↦ continuousLinearMapOfBilin (herglotzQ L (z τ)) (η τ)) (Icc a b) t +
        continuousLinearMapOfBilin ((herglotzQ L (z t)).flip) (derivWithin η (Icc a b) t) +
        continuousLinearMapOfBilin (herglotzR L x S₀ a b t) (η t) := by rfl

@[simp, grind =] theorem herglotzJacobiOp_zero_dir (L : ℝ × E × E × ℝ → ℝ) (x : ℝ → E)
    (S₀ : ℝ → ℝ) (a b t : ℝ) : herglotzJacobiOp L x S₀ a b 0 t = 0 := by
  have h1 : (fun τ ↦ continuousLinearMapOfBilin
      (herglotzP L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ))
      (derivWithin (0 : ℝ → E) (Icc a b) τ)) = 0 := by ext τ; simp
  have h2 : (fun τ ↦ continuousLinearMapOfBilin
      (herglotzQ L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)) ((0 : ℝ → E) τ)) = 0 := by
    ext τ; simp
  rw [herglotzJacobiOp_def]; dsimp only; rw [h1, h2, derivWithin_zero]; simp

end JacobiReduction

section BilinSmulHelper

private lemma contDiffOn_smul_bilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {B : ℝ → ℝ} {P : ℝ → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ContDiffOn ℝ 1 B (Icc a b)) (hP : ContDiffOn ℝ 1 P (Icc a b)) :
    ContDiffOn ℝ 1 (fun t ↦ B t • P t) (Icc a b) := by
  have heq : (fun t ↦ B t • P t) = fun t ↦
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) (B t)).comp
        (P t) := by ext t u w; rfl
  rw [heq]
  exact (((ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)).contDiff.comp_contDiffOn hB).clm_comp hP)

end BilinSmulHelper

section JacobiOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma integral_jacobi_form_eq_inner_op {a b : ℝ} (hab : a < b)
    {P Q R : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {η : ℝ → E}
    (hP : ContDiffOn ℝ 1 P (Icc a b)) (hQ : ContDiffOn ℝ 1 Q (Icc a b))
    (hR : ContinuousOn (fun t ↦ R t (η t) (η t)) (Icc a b))
    (hη : ContDiffOn ℝ 2 η (Icc a b)) (hηa : η a = 0) (hηb : η b = 0) :
    (∫ t in a..b, (P t (derivWithin η (Icc a b) t) (derivWithin η (Icc a b) t) +
      2 * Q t (η t) (derivWithin η (Icc a b) t) + R t (η t) (η t))) =
    ∫ t in a..b, ⟪η t,
      (-(derivWithin (fun τ ↦ continuousLinearMapOfBilin (P τ) (derivWithin η (Icc a b) τ))
        (Icc a b) t)) -
      derivWithin (fun τ ↦ continuousLinearMapOfBilin (Q τ) (η τ)) (Icc a b) t +
      continuousLinearMapOfBilin ((Q t).flip) (derivWithin η (Icc a b) t) +
      continuousLinearMapOfBilin (R t) (η t)⟫_ℝ := by
  have hu := uniqueDiffOn_Icc hab; have hη1 := hη.of_le one_le_two
  have hη' : ContDiffOn ℝ 1 (derivWithin η (Icc a b)) (Icc a b) := hη.derivWithin hu le_rfl
  let clmOfB : StrongDual ℝ E →L[ℝ] E :=
    (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hP_op : ContDiffOn ℝ 1
      (fun τ ↦ continuousLinearMapOfBilin (P τ) (derivWithin η (Icc a b) τ)) (Icc a b) :=
    clmOfB.contDiff.comp_contDiffOn (hP.clm_apply hη')
  have hQ_op : ContDiffOn ℝ 1 (fun τ ↦ continuousLinearMapOfBilin (Q τ) (η τ)) (Icc a b) :=
    clmOfB.contDiff.comp_contDiffOn (hQ.clm_apply hη1)
  have hibp_P := integral_inner_derivWithin_eq_sub₃ hab hP_op hη1
  have hibp_Q := integral_inner_derivWithin_eq_sub₃ hab hQ_op hη1
  rw [hηa, hηb, inner_zero_right, inner_zero_right, sub_self, zero_sub] at hibp_P hibp_Q
  let P_t := fun t ↦ ⟪continuousLinearMapOfBilin (P t) (derivWithin η (Icc a b) t),
    derivWithin η (Icc a b) t⟫_ℝ
  let Q1_t := fun t ↦ ⟪continuousLinearMapOfBilin (Q t) (η t), derivWithin η (Icc a b) t⟫_ℝ
  let Q2_t := fun t ↦ ⟪η t, continuousLinearMapOfBilin ((Q t).flip) (derivWithin η (Icc a b) t)⟫_ℝ
  let R_t := fun t ↦ ⟪η t, continuousLinearMapOfBilin (R t) (η t)⟫_ℝ
  let dP_t := fun t ↦ ⟪derivWithin (fun τ ↦ continuousLinearMapOfBilin (P τ)
    (derivWithin η (Icc a b) τ)) (Icc a b) t, η t⟫_ℝ
  let dQ_t := fun t ↦ ⟪derivWithin (fun τ ↦ continuousLinearMapOfBilin (Q τ) (η τ)) (Icc a b) t,
    η t⟫_ℝ
  have hP_i : IntervalIntegrable P_t volume a b :=
    (hP_op.continuousOn.inner hη'.continuousOn).intervalIntegrable_of_Icc hab.le
  have hQ1_i : IntervalIntegrable Q1_t volume a b :=
    (hQ_op.continuousOn.inner hη'.continuousOn).intervalIntegrable_of_Icc hab.le
  have hQ2_i : IntervalIntegrable Q2_t volume a b :=
    (show Q2_t = Q1_t from funext fun t ↦ by
      simp only [Q2_t, Q1_t]
      rw [real_inner_comm _ (η t), continuousLinearMapOfBilin_apply, flip_apply,
        continuousLinearMapOfBilin_apply]) ▸ hQ1_i
  have hR_i : IntervalIntegrable R_t volume a b :=
    (show R_t = fun t ↦ R t (η t) (η t) from funext fun t ↦ by
      simp only [R_t]; rw [real_inner_comm _ (η t), continuousLinearMapOfBilin_apply]) ▸
      hR.intervalIntegrable_of_Icc hab.le
  have hdP_i : IntervalIntegrable dP_t volume a b :=
    ((hP_op.continuousOn_derivWithin hu le_rfl).inner hη1.continuousOn).intervalIntegrable_of_Icc
      hab.le
  have hdQ_i : IntervalIntegrable dQ_t volume a b :=
    ((hQ_op.continuousOn_derivWithin hu le_rfl).inner hη1.continuousOn).intervalIntegrable_of_Icc
      hab.le
  have hlhs : (∫ t in a..b, (P t (derivWithin η (Icc a b) t) (derivWithin η (Icc a b) t) +
      2 * Q t (η t) (derivWithin η (Icc a b) t) + R t (η t) (η t))) =
      ∫ t in a..b, (P_t t + Q1_t t + Q2_t t + R_t t) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      simp only [P_t, Q1_t, Q2_t, R_t]
      rw [continuousLinearMapOfBilin_apply, continuousLinearMapOfBilin_apply,
        real_inner_comm _ (η t), continuousLinearMapOfBilin_apply, flip_apply,
        real_inner_comm _ (η t), continuousLinearMapOfBilin_apply]; ring
  have hneg_i : IntervalIntegrable (fun t ↦ -dP_t t) volume a b := hdP_i.neg
  have hsub_i : IntervalIntegrable (fun t ↦ -dP_t t - dQ_t t) volume a b := hneg_i.sub hdQ_i
  have hrhs : (∫ t in a..b, ⟪η t,
      (-(derivWithin (fun τ ↦ continuousLinearMapOfBilin (P τ) (derivWithin η (Icc a b) τ))
        (Icc a b) t)) -
      derivWithin (fun τ ↦ continuousLinearMapOfBilin (Q τ) (η τ)) (Icc a b) t +
      continuousLinearMapOfBilin ((Q t).flip) (derivWithin η (Icc a b) t) +
      continuousLinearMapOfBilin (R t) (η t)⟫_ℝ) =
      -(∫ t in a..b, dP_t t) - (∫ t in a..b, dQ_t t) +
        (∫ t in a..b, Q2_t t) + (∫ t in a..b, R_t t) := by
    rw [show (fun t ↦ ⟪η t,
        (-(derivWithin (fun τ ↦ continuousLinearMapOfBilin (P τ) (derivWithin η (Icc a b) τ))
          (Icc a b) t)) -
        derivWithin (fun τ ↦ continuousLinearMapOfBilin (Q τ) (η τ)) (Icc a b) t +
        continuousLinearMapOfBilin ((Q t).flip) (derivWithin η (Icc a b) t) +
        continuousLinearMapOfBilin (R t) (η t)⟫_ℝ) = fun t ↦ (-dP_t t - dQ_t t) + Q2_t t + R_t t by
          ext t; simp only [dP_t, dQ_t, Q2_t, R_t, inner_add_right, inner_sub_right,
            inner_neg_right, real_inner_comm (η t) (derivWithin _ _ _)],
      intervalIntegral.integral_add (hsub_i.add hQ2_i) hR_i,
      intervalIntegral.integral_add hsub_i hQ2_i,
      intervalIntegral.integral_sub hneg_i hdQ_i, intervalIntegral.integral_neg]
  rw [hlhs, hrhs, intervalIntegral.integral_add ((hP_i.add hQ1_i).add hQ2_i) hR_i,
    intervalIntegral.integral_add (hP_i.add hQ1_i) hQ2_i, intervalIntegral.integral_add hP_i hQ1_i,
    show (∫ t in a..b, dP_t t) = -(∫ t in a..b, P_t t) from hibp_P,
    show (∫ t in a..b, dQ_t t) = -(∫ t in a..b, Q1_t t) from hibp_Q]; ring

/-- **`C²` self-adjoint Jacobi operator formula** `δ²H_red = ∫_a^b ⟪η t, Λ η t⟫_ℝ dt`. -/
theorem herglotzReducedSecondVar_eq_integral_inner_jacobiOp {L : ℝ × E × E × ℝ → ℝ}
    (hL : ContDiff ℝ 3 L) {x y : ℝ → E} {S₀ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hx : ContDiffOn ℝ 2 x (Icc a b)) (hy : ContDiffOn ℝ 2 y (Icc a b))
    (hya : y a = 0) (hyb : y b = 0) (hS₀ : ContDiffOn ℝ 1 S₀ (Icc a b)) :
    let z := fun τ ↦ (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)
    let η : ℝ → E := fun t ↦ Real.exp (-(1 / 2 : ℝ) * ∫ s in a..t, herglotzDerivS L (z s)) • y t
    ContDiffOn ℝ 2 η (Icc a b) ∧
      herglotzReducedSecondVar L x S₀ y a b =
        ∫ t in a..b, ⟪η t, herglotzJacobiOp L x S₀ a b η t⟫_ℝ := by
  intro z η; have hu := uniqueDiffOn_Icc hab
  have hz : ContDiffOn ℝ 1 z (Icc a b) :=
    contDiffOn_id.prodMk ((hx.of_le one_le_two).prodMk ((hx.derivWithin hu le_rfl).prodMk hS₀))
  have hL2 : ContDiff ℝ 2 L := hL.of_le (by norm_num)
  have hB : ContDiffOn ℝ 1 (fun τ ↦ herglotzDerivS L (z τ)) (Icc a b) :=
    (contDiff_herglotzDerivS (m := 1) hL2).comp_contDiffOn hz
  have hprim2 : ContDiffOn ℝ 2 (fun t ↦ ∫ s in a..t, herglotzDerivS L (z s)) (Icc a b) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 by norm_num, contDiffOn_succ_iff_derivWithin hu]
    exact ⟨(contDiffOn_primitive_Icc₃ hab hB.continuousOn).differentiableOn one_ne_zero, by simp,
      hB.congr fun t ht ↦ (hasDerivWithinAt_primitive_Icc₃ hB.continuousOn ht).derivWithin
        (hu t ht)⟩
  have hη2 : ContDiffOn ℝ 2 η (Icc a b) := ((contDiffOn_const.mul hprim2).exp).smul hy
  have hP1 := (contDiff_herglotzP (m := 1) hL).comp_contDiffOn hz
  have hQ1 := (contDiff_herglotzQ (m := 1) hL).comp_contDiffOn hz
  have hBP := contDiffOn_smul_bilin hB hP1
  obtain ⟨_, hηa_raw, hηb_raw, hjac⟩ := herglotzReducedSecondVar_eq_jacobi hL2 hab
    (hx.of_le one_le_two) (hy.of_le one_le_two) hya hyb hS₀.continuousOn hBP
  exact ⟨hη2, hjac.trans (integral_jacobi_form_eq_inner_op hab hP1 hQ1
    (continuousOn_herglotzR_diag hL2 hab (hx.of_le one_le_two) hS₀.continuousOn hη2.continuousOn
      hBP) hη2 hηa_raw hηb_raw)⟩

end JacobiOperator

/-! ### 2. 1D Potential-Damping Specialization -/

section OneDimSpecialization

/-- **1D potential-damping Herglotz Lagrangian**
`L(t, q, v, S) = (1 / 2) * m * v ^ 2 - U t q + g t * S`. -/
def herglotzPotentialDampingLagrangian (m : ℝ) (U : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * m * z.2.2.1 ^ 2 - U z.1 z.2.1 + g z.1 * z.2.2.2

/-- Definitional unfolding of `Variational.herglotzPotentialDampingLagrangian`. -/
theorem herglotzPotentialDampingLagrangian_def (m : ℝ) (U : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ) :
    herglotzPotentialDampingLagrangian m U g z =
      (1 / 2 : ℝ) * m * z.2.2.1 ^ 2 - U z.1 z.2.1 + g z.1 * z.2.2.2 := by rfl

@[simp, grind =] theorem herglotzPotentialDampingLagrangian_zero (z : ℝ × ℝ × ℝ × ℝ) :
    herglotzPotentialDampingLagrangian 0 0 0 z = 0 := by
  simp [herglotzPotentialDampingLagrangian_def]

private lemma contDiff_potentialDamping {k : ℕ∞} {m : ℝ} {U : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hU : ContDiff ℝ k U.uncurry) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (herglotzPotentialDampingLagrangian m U g) :=
  ((contDiff_const.mul (contDiff_snd.snd.fst.pow 2)).sub
    (hU.comp (contDiff_fst.prodMk contDiff_snd.fst))).add
    ((hg.comp contDiff_fst).mul contDiff_snd.snd.snd)

private lemma derivS_potentialDamping (m : ℝ) (U : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ) : herglotzDerivS (herglotzPotentialDampingLagrangian m U g) z = g z.1 := by
  have hd : HasDerivAt (fun s : ℝ ↦
      (1 / 2 : ℝ) * m * z.2.2.1 ^ 2 - U z.1 z.2.1 + g z.1 * s) (g z.1) z.2.2.2 :=
    ((hasDerivAt_const z.2.2.2 _).add
      (((hasDerivAt_id' z.2.2.2).const_mul (g z.1)).congr_deriv (mul_one _))).congr_deriv
      (zero_add _)
  rw [herglotzDerivS_def]; simp_rw [herglotzPotentialDampingLagrangian_def]
  exact hd.deriv

private lemma gradV_potentialDamping (m : ℝ) (U : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ) :
    herglotzGradV (herglotzPotentialDampingLagrangian m U g) z = m * z.2.2.1 := by
  rw [herglotzGradV_def, gradient_eq_deriv']
  have hd : HasDerivAt (fun v : ℝ ↦
      (1 / 2 : ℝ) * m * v ^ 2 - U z.1 z.2.1 + g z.1 * z.2.2.2) (m * z.2.2.1) z.2.2.1 :=
    ((((hasDerivAt_pow 2 z.2.2.1).const_mul ((1 / 2 : ℝ) * m)).sub
      (hasDerivAt_const _ _)).add (hasDerivAt_const _ _)).congr_deriv (by push_cast; ring)
  exact hd.deriv

private lemma gradQ_potentialDamping (m : ℝ) {U : ℝ → ℝ → ℝ} (g : ℝ → ℝ)
    (hU : ContDiff ℝ 1 U.uncurry) (z : ℝ × ℝ × ℝ × ℝ) :
    herglotzGradQ (herglotzPotentialDampingLagrangian m U g) z = -deriv (U z.1) z.2.1 := by
  rw [herglotzGradQ_def, gradient_eq_deriv']
  have hUq : DifferentiableAt ℝ (U z.1) z.2.1 :=
    (hU.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero z.2.1
  have hd : HasDerivAt (fun q : ℝ ↦
      (1 / 2 : ℝ) * m * z.2.2.1 ^ 2 - U z.1 q + g z.1 * z.2.2.2) (-deriv (U z.1) z.2.1) z.2.1 :=
    ((((hasDerivAt_const z.2.1 _).fun_sub hUq.hasDerivAt).fun_add
      (hasDerivAt_const z.2.1 _)).congr_deriv (by ring))
  exact hd.deriv

/-- **1D potential-damping Euler–Lagrange equivalence**: for `x ∈ C²([a, b])`, the Herglotz
Euler–Lagrange equation is equivalent to `m x''(t) - m g(t) x'(t) + ∂_q U(t, x(t)) = 0`. -/
theorem herglotz_eulerLagrange_1D_iff {m : ℝ} {U : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hU : ContDiff ℝ 1 U.uncurry) {x S₀ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hx : ContDiffOn ℝ 2 x (Icc a b)) :
    let L := herglotzPotentialDampingLagrangian m U g
    (∀ t ∈ Icc a b,
        derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ))
          (Icc a b) t =
        herglotzGradQ L (t, x t, derivWithin x (Icc a b) t, S₀ t) +
          herglotzDerivS L (t, x t, derivWithin x (Icc a b) t, S₀ t) •
            herglotzGradV L (t, x t, derivWithin x (Icc a b) t, S₀ t)) ↔
      ∀ t ∈ Icc a b,
        m * derivWithin (derivWithin x (Icc a b)) (Icc a b) t -
          m * g t * derivWithin x (Icc a b) t + deriv (U t) (x t) = 0 := by
  intro L
  have hx'd := (hx.derivWithin (uniqueDiffOn_Icc hab) le_rfl).differentiableOn one_ne_zero
  have hgv_eq : (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)) =
      fun τ ↦ m * derivWithin x (Icc a b) τ := funext fun τ ↦ gradV_potentialDamping m U g _
  refine forall₂_congr fun t ht ↦ ?_
  rw [hgv_eq, derivWithin_const_mul _ (hx'd t ht), gradQ_potentialDamping m g hU,
    derivS_potentialDamping, gradV_potentialDamping, smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- Evaluation of `Variational.herglotzP` for `Variational.herglotzPotentialDampingLagrangian`:
`P_L(z)(w₁, w₂) = m * w₁ * w₂`. -/
theorem herglotzP_potentialDamping_1D (m : ℝ) (U : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ) (w₁ w₂ : ℝ) :
    herglotzP (herglotzPotentialDampingLagrangian m U g) z w₁ w₂ = m * w₁ * w₂ := by
  rw [herglotzP_def, TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv]
  simp only [herglotzPotentialDampingLagrangian_def]
  have hd1 : deriv (fun v' : ℝ ↦
      (1 / 2 : ℝ) * m * v' ^ 2 - U z.1 z.2.1 + g z.1 * z.2.2.2) = fun v' ↦ m * v' :=
    funext fun v' ↦ (((((hasDerivAt_pow 2 v').const_mul ((1 / 2 : ℝ) * m)).fun_sub
      (hasDerivAt_const _ _)).fun_add (hasDerivAt_const _ _)).congr_deriv
      (by push_cast; ring)).deriv
  have hd2 : iteratedDeriv 2 (fun v' : ℝ ↦
      (1 / 2 : ℝ) * m * v' ^ 2 - U z.1 z.2.1 + g z.1 * z.2.2.2) z.2.2.1 = m := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((hasDerivAt_id' z.2.2.1).const_mul m).congr_deriv (mul_one m)).deriv
  rw [hd2, smul_eq_mul]; ring

/-- Vanishing of `Variational.herglotzQ` for `Variational.herglotzPotentialDampingLagrangian`:
`Q_L(z) = 0`. -/
theorem herglotzQ_potentialDamping_1D {m : ℝ} {U : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U.uncurry) (z : ℝ × ℝ × ℝ × ℝ) :
    herglotzQ (herglotzPotentialDampingLagrangian m U g) z = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
  have hBv : (fun v' : ℝ ↦
      herglotzDerivS (herglotzPotentialDampingLagrangian m U g) (z.1, z.2.1, v', z.2.2.2)) =
      Function.const ℝ (g z.1) := funext fun _ ↦ derivS_potentialDamping m U g _
  rw [herglotzQ_def, hBv, fderiv_const]
  simp only [add_apply, bilinearComp_apply, inl_apply, inr_apply, smulRight_apply,
    innerSL_apply_apply, Pi.zero_apply, zero_apply]
  let φ : ℝ → ℝ := fun q ↦ -U z.1 q + g z.1 * z.2.2.2
  let ψ : ℝ → ℝ := fun v ↦ (1 / 2 : ℝ) * m * v ^ 2
  have hsep : (fun p : ℝ × ℝ ↦
      herglotzPotentialDampingLagrangian m U g (z.1, p.1, p.2, z.2.2.2)) =
      φ ∘ Prod.fst + ψ ∘ Prod.snd := by
    ext p; simp only [herglotzPotentialDampingLagrangian_def, Pi.add_apply, Function.comp_apply,
      φ, ψ]; ring
  have hφ_cd : ContDiffAt ℝ 2 φ z.2.1 :=
    (((hU.comp (contDiff_const.prodMk contDiff_id)).neg).add contDiff_const).contDiffAt
  have hψ_cd : ContDiffAt ℝ 2 ψ z.2.2.1 := (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt
  rw [hsep, TauCeti.fderiv_fderiv_comp_fst_add_comp_snd hφ_cd hψ_cd]
  simp [ContinuousLinearMap.coprodEquivL_apply_apply]

private lemma contDiffOn_potentialDamping_P {m : ℝ} {U : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {x S₀ : ℝ → ℝ} {a b : ℝ} :
    ContDiffOn ℝ 1 (fun τ ↦ herglotzP (herglotzPotentialDampingLagrangian m U g)
      (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)) (Icc a b) := by
  let P₀ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).comp (m • ContinuousLinearMap.id ℝ ℝ)
  exact (contDiffOn_const (c := P₀)).congr fun τ _ ↦ ContinuousLinearMap.ext fun a' ↦
    ContinuousLinearMap.ext fun b' ↦ by
      rw [herglotzP_potentialDamping_1D]
      simp only [P₀, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.mul_apply', smul_eq_mul, mul_assoc]

/-- Evaluation of `Variational.herglotzR` for `Variational.herglotzPotentialDampingLagrangian`:
`R_L(t)(u₁, u₂) = (-∂_{qq} U(t, x t) + (m / 4) * (g t ^ 2 - 2 * deriv g t)) * u₁ * u₂`. -/
theorem herglotzR_potentialDamping_1D {m : ℝ} {U : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U.uncurry) (hg : ContDiff ℝ 1 g) {x S₀ : ℝ → ℝ} {a b t : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) (u₁ u₂ : ℝ) :
    herglotzR (herglotzPotentialDampingLagrangian m U g) x S₀ a b t u₁ u₂ =
      (-deriv (deriv (U t)) (x t) + (m / 4 : ℝ) * (g t ^ 2 - 2 * deriv g t)) * u₁ * u₂ := by
  let L := herglotzPotentialDampingLagrangian m U g
  have hB_q : (fun q' : ℝ ↦ herglotzDerivS L (t, q', derivWithin x (Icc a b) t, S₀ t)) =
      Function.const ℝ (g t) := funext fun _ ↦ derivS_potentialDamping m U g _
  have hB_s : (fun s' : ℝ ↦ herglotzDerivS L (t, x t, derivWithin x (Icc a b) t, s')) =
      fun _ ↦ g t := funext fun _ ↦ derivS_potentialDamping m U g _
  have hR0 : herglotzR0 L (t, x t, derivWithin x (Icc a b) t, S₀ t) u₁ u₂ =
      -deriv (deriv (U t)) (x t) * u₁ * u₂ := by
    have hUq : ContDiff ℝ 2 (U t) := hU.comp (contDiff_const.prodMk contDiff_id)
    have hd1 : deriv (fun q' : ℝ ↦ L (t, q', derivWithin x (Icc a b) t, S₀ t)) = -deriv (U t) :=
      funext fun q' ↦ ((((hasDerivAt_const q' ((1 / 2 : ℝ) * m *
        derivWithin x (Icc a b) t ^ 2)).fun_sub (hUq.differentiable two_ne_zero q').hasDerivAt)
        |>.fun_add (hasDerivAt_const q' (g t * S₀ t))).congr_deriv
        (by simp only [Pi.neg_apply]; ring)).deriv
    have hR0_clm : herglotzR0 L (t, x t, derivWithin x (Icc a b) t, S₀ t) =
        fderiv ℝ (fderiv ℝ (fun q' ↦ L (t, q', derivWithin x (Icc a b) t, S₀ t))) (x t) := by
      refine ContinuousLinearMap.ext fun a' ↦ ContinuousLinearMap.ext fun b' ↦ ?_
      rw [herglotzR0_def]; dsimp only
      rw [hB_q, hB_s, fderiv_const, deriv_const]; simp
    rw [hR0_clm, TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, iteratedDeriv_succ,
      iteratedDeriv_one, hd1, deriv.neg, smul_eq_mul]
    ring
  have hBP_d : derivWithin (fun τ ↦ herglotzDerivS L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ) •
      herglotzP L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)) (Icc a b) t u₁ u₂ =
      deriv g t * m * u₁ * u₂ := by
    have hB_cd : ContDiffOn ℝ 1 (fun τ ↦
        herglotzDerivS L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)) (Icc a b) :=
      hg.contDiffOn.congr fun τ _ ↦ derivS_potentialDamping m U g _
    have hBP_cd := contDiffOn_smul_bilin hB_cd
      (contDiffOn_potentialDamping_P (m := m) (U := U) (g := g) (x := x) (S₀ := S₀) (a := a)
        (b := b))
    have h2 := HasDerivWithinAt.clm_apply (HasDerivWithinAt.clm_apply
      (hBP_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      (hasDerivWithinAt_const t (Icc a b) u₁)) (hasDerivWithinAt_const t (Icc a b) u₂)
    have hev : (fun τ ↦ (herglotzDerivS L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ) •
        herglotzP L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)) u₁ u₂) =
        fun τ ↦ g τ * (m * u₁ * u₂) := funext fun τ ↦ by
      rw [smul_apply, smul_apply, derivS_potentialDamping, herglotzP_potentialDamping_1D,
        smul_eq_mul]
    have hdirect := ((hg.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt
      (s := Icc a b)).mul_const (m * u₁ * u₂)
    have hu := uniqueDiffOn_Icc hab t ht
    have heq := ((h2.congr (fun τ _ ↦ (congrFun hev τ).symm) (congrFun hev t).symm).derivWithin
      hu).symm.trans (hdirect.derivWithin hu)
    simp only [map_zero, add_zero] at heq; linarith
  rw [herglotzR_def]; dsimp only
  rw [sub_apply, sub_apply, add_apply, add_apply, add_apply, add_apply, smul_apply, smul_apply,
    smul_apply, smul_apply, smul_apply, smul_apply, add_apply, add_apply, flip_apply,
    herglotzQ_potentialDamping_1D hU, zero_apply, zero_apply, zero_apply, zero_apply,
    hR0, hBP_d, derivS_potentialDamping, herglotzP_potentialDamping_1D]
  simp only [smul_eq_mul, add_zero, mul_zero]; ring

/-- **1D potential-damping Jacobi formula** for `L(t, q, v, S) = (1/2) m v² - U(t, q) + g(t) S`. -/
theorem herglotzReducedSecondVar_1D {m : ℝ} {U : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U.uncurry) (hg : ContDiff ℝ 2 g) {x y S₀ : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b))
    (hya : y a = 0) (hyb : y b = 0) (hS₀ : ContinuousOn S₀ (Icc a b)) :
    let η : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2 : ℝ) * ∫ s in a..t, g s) * y t
    herglotzReducedSecondVar (herglotzPotentialDampingLagrangian m U g) x S₀ y a b =
      ∫ t in a..b, (m * derivWithin η (Icc a b) t ^ 2 +
        (-deriv (deriv (U t)) (x t) + (m / 4 : ℝ) * (g t ^ 2 - 2 * deriv g t)) * η t ^ 2) := by
  intro η; let L := herglotzPotentialDampingLagrangian m U g
  have hB1 : ContDiffOn ℝ 1 (fun τ ↦
      herglotzDerivS L (τ, x τ, derivWithin x (Icc a b) τ, S₀ τ)) (Icc a b) :=
    (hg.of_le one_le_two).contDiffOn.congr fun τ _ ↦ derivS_potentialDamping m U g _
  obtain ⟨_, _, _, hjac⟩ := herglotzReducedSecondVar_eq_jacobi (contDiff_potentialDamping hU hg)
    hab hx hy hya hyb hS₀ (contDiffOn_smul_bilin hB1
      (contDiffOn_potentialDamping_P (m := m) (U := U) (g := g) (x := x) (S₀ := S₀) (a := a)
        (b := b)))
  have hη_eq : (fun t ↦ Real.exp (-(1 / 2 : ℝ) * ∫ s in a..t,
      herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s)) • y t) = η := funext fun t ↦ by
    have hint : (∫ s in a..t, herglotzDerivS L (s, x s, derivWithin x (Icc a b) s, S₀ s)) =
        ∫ s in a..t, g s :=
      intervalIntegral.integral_congr fun s _ ↦ derivS_potentialDamping m U g _
    simp [η, hint, smul_eq_mul]
  rw [hjac, hη_eq]
  refine integral_congr_Icc₃ hab.le fun t ht ↦ ?_
  rw [herglotzP_potentialDamping_1D, herglotzQ_potentialDamping_1D hU, zero_apply, zero_apply,
    mul_zero, add_zero, herglotzR_potentialDamping_1D hU (hg.of_le one_le_two) hab ht]; ring

end OneDimSpecialization

/-! ### 3. Active Hilbert-Space and 1D Damping Stabilization Witnesses -/

section SecondVarWitnesses

/-- **Active Hilbert-space second-variation witness.** On any nontrivial real Hilbert space `E`,
for `L(t, q, v, S) = (1 / 2) * ‖v‖ ^ 2 - S` on `[0, 1]`, the damped extremal
`x(t) = (1 - exp (-t)) • v₀` (`v₀ ≠ 0`) with
`S₀(t) = (1 / 2) * ‖v₀‖ ^ 2 * (exp (-t) - exp (-2 * t))` has strictly positive second variation
along `y(t) = (t * (1 - t)) • v₀`, while `w(t) = t • v₀` violates Herglotz stationarity. -/
theorem exists_damped_free_particle_herglotz_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (L : ℝ × E × E × ℝ → ℝ) (v₀ : E) (x w y : ℝ → E) (S₀ : ℝ → ℝ),
      v₀ ≠ 0 ∧ ContDiff ℝ ∞ L ∧
      ContDiffOn ℝ 1 x (Icc 0 1) ∧ ContDiffOn ℝ 1 w (Icc 0 1) ∧ ContDiffOn ℝ 1 y (Icc 0 1) ∧
      y 0 = 0 ∧ y 1 = 0 ∧ 0 < S₀ 1 ∧
      IsHerglotzActionSolOn L x 0 1 0 S₀ ∧
      (∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc 0 1) → η 0 = 0 → η 1 = 0 →
        herglotzFirstVar L x S₀ η 0 1 = 0) ∧
      0 < herglotzSecondVar L x S₀ y 0 1 ∧
      ¬ (∀ η : ℝ → E, ContDiffOn ℝ 1 η (Icc 0 1) → η 0 = 0 → η 1 = 0 →
        herglotzFirstVar L w 0 η 0 1 = 0) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let L : ℝ × E × E × ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2.2.1‖ ^ 2 - z.2.2.2
  let x : ℝ → E := fun t ↦ (1 - Real.exp (-t)) • v₀; let w : ℝ → E := fun t ↦ t • v₀
  let y : ℝ → E := fun t ↦ (t * (1 - t)) • v₀
  let S₀ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖v₀‖ ^ 2 * (Real.exp (-t) - Real.exp (-(2 * t)))
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd.snd.fst)).sub contDiff_snd.snd.snd
  have hx : ContDiffOn ℝ 1 x (Icc 0 1) :=
    (contDiffOn_const.sub contDiffOn_id.neg.exp).smul contDiffOn_const
  have hw : ContDiffOn ℝ 1 w (Icc 0 1) := contDiffOn_id.smul contDiffOn_const
  have hy : ContDiffOn ℝ 1 y (Icc 0 1) :=
    (contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)).smul contDiffOn_const
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hx' : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin x (Icc 0 1) t = Real.exp (-t) • v₀ := fun t ht ↦
    ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t).fun_neg.exp).congr_deriv
      (by ring)).hasDerivWithinAt.smul_const v₀).derivWithin (hu t ht)
  have hw' : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin w (Icc 0 1) t = v₀ := fun t ht ↦ by
    simpa using ((hasDerivWithinAt_id t (Icc 0 1)).smul_const v₀).derivWithin (hu t ht)
  have hy' : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin y (Icc 0 1) t = (1 - 2 * t) • v₀ := fun t ht ↦
    ((((hasDerivAt_id' t).mul ((hasDerivAt_const t (1 : ℝ)).fun_sub
      (hasDerivAt_id' t))).congr_deriv (by ring)).hasDerivWithinAt.smul_const v₀).derivWithin
      (hu t ht)
  have hGq : ∀ z, herglotzGradQ L z = 0 := fun z ↦ by simp [herglotzGradQ_def, L]
  have hGv : ∀ z : ℝ × E × E × ℝ, herglotzGradV L z = z.2.2.1 := fun z ↦ by
    rw [herglotzGradV_def]
    exact (hasGradientAt_iff_hasFDerivAt.2
      ((((hasStrictFDerivAt_norm_sq z.2.2.1).hasFDerivAt.const_mul (1 / 2 : ℝ)).sub
        (hasFDerivAt_const z.2.2.2 z.2.2.1)).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ by
          simp only [sub_apply, smul_apply, zero_apply, InnerProductSpace.toDual_apply_apply,
            innerSL_apply_apply, smul_eq_mul]; ring))).gradient
  have hB : ∀ z, herglotzDerivS L z = -1 := fun z ↦ by
    rw [herglotzDerivS_def]
    exact (((hasDerivAt_const z.2.2.2 ((1 / 2 : ℝ) * ‖z.2.2.1‖ ^ 2)).sub
      (hasDerivAt_id' z.2.2.2)).congr_deriv (by ring)).deriv
  have hP_eval : ∀ z, herglotzP L z = innerSL ℝ := fun z ↦ by
    have hf1 : fderiv ℝ (fun v' : E ↦ (1 / 2 : ℝ) * ‖v'‖ ^ 2 - z.2.2.2) = innerSL ℝ := by
      ext v' u; rw [(((hasStrictFDerivAt_norm_sq v').hasFDerivAt.const_mul (1 / 2 : ℝ)).fun_sub
        (hasFDerivAt_const z.2.2.2 v')).fderiv]
      simp only [sub_apply, smul_apply, zero_apply, innerSL_apply_apply, smul_eq_mul]; ring
    rw [herglotzP_def, hf1]; exact (innerSL ℝ).fderiv
  have hQ_eval : ∀ z, herglotzQ L z = 0 := fun z ↦
    ContinuousLinearMap.ext fun u₁ ↦ ContinuousLinearMap.ext fun u₂ ↦ by
      have hqp : (fun p : E × E ↦ L (z.1, p.1, p.2, z.2.2.2)) =
          (fun _ : E ↦ -z.2.2.2) ∘ Prod.fst + (fun v : E ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) ∘ Prod.snd := by
        ext p; simp only [L, Pi.add_apply, Function.comp_apply]; ring
      rw [herglotzQ_def, hqp, show (fun v' : E ↦ herglotzDerivS L (z.1, z.2.1, v', z.2.2.2)) =
        Function.const E (-1 : ℝ) from funext fun _ ↦ hB _, fderiv_const,
        TauCeti.fderiv_fderiv_comp_fst_add_comp_snd contDiffAt_const
          ((contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt)]
      simp [ContinuousLinearMap.coprodEquivL_apply_apply]
  have hR0_eval : ∀ z, herglotzR0 L z = 0 := fun z ↦
    ContinuousLinearMap.ext fun u₁ ↦ ContinuousLinearMap.ext fun u₂ ↦ by
      rw [herglotzR0_def, show (fun q' : E ↦ herglotzDerivS L (z.1, q', z.2.2.1, z.2.2.2)) =
        Function.const E (-1 : ℝ) from funext fun _ ↦ hB _,
        show (fun s' : ℝ ↦ herglotzDerivS L (z.1, z.2.1, z.2.2.1, s')) = fun _ ↦ (-1 : ℝ) from
          funext fun _ ↦ hB _,
        show (fun q' : E ↦ L (z.1, q', z.2.2.1, z.2.2.2)) =
          Function.const E ((1 / 2 : ℝ) * ‖z.2.2.1‖ ^ 2 - z.2.2.2) from rfl,
        fderiv_const, deriv_const]; simp
  have hv_pos : 0 < ‖v₀‖ ^ 2 := pow_pos (norm_pos_iff.2 hv₀) 2
  have hS₀_sol : IsHerglotzActionSolOn L x 0 1 0 S₀ := by
    rw [isHerglotzActionSolOn_iff]
    refine ⟨by simp [S₀], ((contDiff_const.mul (contDiff_id.neg.exp.sub
      (contDiff_const.mul contDiff_id).neg.exp) : ContDiff ℝ 1 S₀)).continuous.continuousOn,
      fun t ht ↦ ?_⟩
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).fun_neg.exp
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 * s))) (-2 * Real.exp (-(2 * t))) t :=
      ((((hasDerivAt_id' t).const_mul (2 : ℝ)).fun_neg).exp).congr_deriv (by ring)
    refine (((hd1.sub hd2).const_mul ((1 / 2 : ℝ) * ‖v₀‖ ^ 2)).hasDerivWithinAt).congr_deriv ?_
    rw [hx' t ht]; simp only [L, S₀, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [mul_pow, show Real.exp (-t) ^ 2 = Real.exp (-(2 * t)) by
      rw [sq, ← Real.exp_add]; congr 1; ring]; ring
  have hgv_x : ContDiffOn ℝ 1
      (fun t ↦ herglotzGradV L (t, x t, derivWithin x (Icc 0 1) t, S₀ t)) (Icc 0 1) :=
    ((contDiffOn_id.neg.exp).smul (contDiffOn_const (c := v₀))).congr
      fun t ht ↦ by simp [hGv, hx' t ht]
  have hEL_x : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 1) τ, S₀ τ))
        (Icc 0 1) t =
      herglotzGradQ L (t, x t, derivWithin x (Icc 0 1) t, S₀ t) +
        herglotzDerivS L (t, x t, derivWithin x (Icc 0 1) t, S₀ t) •
          herglotzGradV L (t, x t, derivWithin x (Icc 0 1) t, S₀ t) := fun t ht ↦ by
    have hev : EqOn (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 1) τ, S₀ τ))
        (fun τ ↦ Real.exp (-τ) • v₀) (Icc 0 1) := fun τ hτ ↦ by simp [hGv, hx' τ hτ]
    rw [Filter.EventuallyEq.derivWithin_eq (eventually_nhdsWithin_of_forall hev) (hev ht),
      ((((by simpa using (hasDerivAt_id' t).fun_neg.exp :
        HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t).hasDerivWithinAt).smul_const
        v₀).derivWithin (hu t ht))]; simp [hGq, hB, hGv, hx' t ht, neg_smul]
  have hsec_pos : 0 < herglotzSecondVar L x S₀ y 0 1 := by
    rw [herglotzSecondVar_def]; refine mul_pos (Real.exp_pos _) ?_
    rw [integral_congr_Icc₃ zero_le_one (g := fun τ ↦ (1 - 2 * τ) ^ 2 * ‖v₀‖ ^ 2 * Real.exp τ)
      fun τ hτ ↦ by
        rw [herglotzSecondaryLagrangian_def, hP_eval, hQ_eval, hR0_eval, hy' τ hτ,
          show Real.exp (-(∫ s in (0 : ℝ)..τ, herglotzDerivS L
            (s, x s, derivWithin x (Icc 0 1) s, S₀ s))) = Real.exp τ by simp [hB],
          innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        simp only [zero_apply, mul_zero, add_zero]; ring]
    exact intervalIntegral.integral_pos zero_lt_one (by fun_prop)
      (fun τ _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le)
      ⟨0, left_mem_Icc.2 zero_le_one, by positivity⟩
  refine ⟨L, v₀, x, w, y, S₀, hv₀, hL, hx, hw, hy, by simp [y], by simp [y],
    mul_pos (by positivity) (sub_pos.2 (Real.exp_lt_exp.2 (by norm_num))), hS₀_sol,
    (herglotz_firstVariation_eq_zero_iff_eulerLagrange (hL.of_le (by simp)) zero_lt_one hx
      (isHerglotzActionSolOn_iff.1 hS₀_sol).2.1).2 ⟨hgv_x, hEL_x⟩,
    hsec_pos, fun hstat_w ↦ ?_⟩
  have hev : EqOn (fun τ ↦ herglotzGradV L (τ, w τ, derivWithin w (Icc 0 1) τ, 0))
      (Function.const ℝ v₀) (Icc 0 1) := fun τ hτ ↦ by simp [hGv, hw' τ hτ]
  have hEL_w := ((herglotz_firstVariation_eq_zero_iff_eulerLagrange (S₀ := 0)
    (hL.of_le (by simp)) zero_lt_one hw continuousOn_const).1 hstat_w).2 0
    (left_mem_Icc.2 zero_le_one)
  simp only [Pi.zero_apply] at hEL_w
  rw [Filter.EventuallyEq.derivWithin_eq (eventually_nhdsWithin_of_forall hev)
    (hev (left_mem_Icc.2 zero_le_one)), derivWithin_const] at hEL_w
  simp only [Pi.zero_apply, hGq, hB, hGv, hw' 0 (left_mem_Icc.2 zero_le_one), zero_add, neg_smul,
    one_smul, zero_eq_neg] at hEL_w
  exact hv₀ hEL_w

/-- **1D critical-damping Jacobi stabilization witness.** On `[0, 4]` for
`U(t, q) = (1 / 2) * q ^ 2` and `m = 1` at the equilibrium `x = 0`, `S₀ = 0` along
`y(t) = t * (4 - t)`, the conservative harmonic oscillator (`g = 0`) is past its first conjugate
point (`π < 4`) with strictly negative second variation `-64 / 5 < 0`, whereas critical Herglotz
damping (`g = -2`) annihilates the Jacobi potential `R_L ≡ 0` and yields strictly positive second
variation `0 < herglotzSecondVar`. -/
theorem exists_damped_oscillator_stabilization_witness :
    let U : ℝ → ℝ → ℝ := fun _ q ↦ (1 / 2 : ℝ) * q ^ 2
    let y : ℝ → ℝ := fun t ↦ t * (4 - t)
    herglotzSecondVar (herglotzPotentialDampingLagrangian 1 U 0) 0 0 y 0 4 = -64 / 5 ∧
      herglotzSecondVar (herglotzPotentialDampingLagrangian 1 U 0) 0 0 y 0 4 < 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 4, ∀ u₁ u₂ : ℝ,
        herglotzR (herglotzPotentialDampingLagrangian 1 U (fun _ ↦ -2)) 0 0 0 4 t u₁ u₂ = 0) ∧
      0 < herglotzSecondVar (herglotzPotentialDampingLagrangian 1 U (fun _ ↦ -2)) 0 0 y 0 4 := by
  intro U y
  have hU : ContDiff ℝ 2 U.uncurry := contDiff_const.mul (contDiff_snd.pow 2)
  have hy : ContDiffOn ℝ 1 y (Icc 0 4) := contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)
  have hy0 : y 0 = 0 := by simp [y]
  have hy4 : y 4 = 0 := by simp [y]
  have hU'' : ∀ t, deriv (deriv (U t)) 0 = 1 := fun t ↦ by
    have hd1 : deriv (U t) = fun q : ℝ ↦ q := funext fun q ↦
      (((hasDerivAt_pow 2 q).const_mul (1 / 2 : ℝ)).congr_deriv (by push_cast; ring)).deriv
    rw [hd1, deriv_id'']
  have hy' : ∀ t ∈ Icc (0 : ℝ) 4, derivWithin y (Icc 0 4) t = 4 - 2 * t := fun t ht ↦
    ((((hasDerivAt_id' t).mul ((hasDerivAt_const t (4 : ℝ)).fun_sub
      (hasDerivAt_id' t))).congr_deriv (by ring)).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc (by norm_num) t ht)
  have h_undamped :
      herglotzSecondVar (herglotzPotentialDampingLagrangian 1 U 0) 0 0 y 0 4 = -64 / 5 := by
    have hred := herglotzReducedSecondVar_1D (m := 1) (U := U) (g := fun _ ↦ 0) (x := 0) (y := y)
      (S₀ := 0) hU contDiff_const (by norm_num : (0 : ℝ) < 4) (contDiffOn_const (c := (0 : ℝ))) hy
      hy0 hy4 (continuousOn_const (c := (0 : ℝ)))
    simp only [herglotzReducedSecondVar_def, derivS_potentialDamping,
      intervalIntegral.integral_zero, neg_zero, mul_zero, Real.exp_zero, one_mul, Pi.zero_apply,
      deriv_const] at hred
    rw [show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl] at hred
    rw [hred, integral_congr_Icc₃ (by norm_num) (show ∀ t ∈ Icc (0 : ℝ) 4,
      derivWithin (fun t ↦ y t) (Icc 0 4) t ^ 2 +
        (-deriv (deriv (U t)) 0 + (1 / 4 : ℝ) * (0 ^ 2 - 0)) * y t ^ 2 =
      16 - 16 * t - 12 * t ^ 2 + 8 * t ^ 3 - t ^ 4 from fun t ht ↦ by
        rw [show derivWithin (fun t ↦ y t) (Icc 0 4) t = 4 - 2 * t from hy' t ht, hU'' t]
        dsimp only [y]; ring)]
    have hd : ∀ t ∈ uIcc (0 : ℝ) 4, HasDerivAt
        (fun s : ℝ ↦ 16 * s - 8 * s ^ 2 - 4 * s ^ 3 + 2 * s ^ 4 - (1 / 5 : ℝ) * s ^ 5)
        (16 - 16 * t - 12 * t ^ 2 + 8 * t ^ 3 - t ^ 4) t := fun t _ ↦
      (((((((hasDerivAt_id' t).const_mul (16 : ℝ)).fun_sub
        ((hasDerivAt_pow 2 t).const_mul (8 : ℝ))).fun_sub
        ((hasDerivAt_pow 3 t).const_mul (4 : ℝ))).fun_add
        ((hasDerivAt_pow 4 t).const_mul (2 : ℝ))).fun_sub
        ((hasDerivAt_pow 5 t).const_mul (1 / 5 : ℝ))).congr_deriv (by push_cast; ring))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 4)]; norm_num
  have hR_damped : ∀ t ∈ Icc (0 : ℝ) 4, ∀ u₁ u₂ : ℝ,
      herglotzR (herglotzPotentialDampingLagrangian 1 U (fun _ ↦ -2)) 0 0 0 4 t u₁ u₂ = 0 :=
    fun t ht u₁ u₂ ↦ by
      rw [herglotzR_potentialDamping_1D (m := 1) (U := U) (g := fun _ ↦ -2) (x := 0) (S₀ := 0)
        hU contDiff_const (by norm_num : (0 : ℝ) < 4) ht u₁ u₂, Pi.zero_apply, hU'' t,
        deriv_const]; ring
  have h_damped_pos :
      0 < herglotzSecondVar (herglotzPotentialDampingLagrangian 1 U (fun _ ↦ -2)) 0 0 y 0 4 := by
    let L₂ := herglotzPotentialDampingLagrangian 1 U (fun _ ↦ -2)
    have hred := herglotzReducedSecondVar_1D (m := 1) (U := U) (g := fun _ ↦ -2) (x := 0) (y := y)
      (S₀ := 0) hU contDiff_const (by norm_num : (0 : ℝ) < 4) (contDiffOn_const (c := (0 : ℝ))) hy
      hy0 hy4 (continuousOn_const (c := (0 : ℝ)))
    let η : ℝ → ℝ := fun t ↦ Real.exp t * y t
    have hη_eq : (fun t ↦ Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (-2 : ℝ)) * y t) = η := by
      ext t; simp only [η, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; congr 2; ring
    simp only [hη_eq, Pi.zero_apply, hU'', deriv_const] at hred
    rw [show (-1 + (1 / 4 : ℝ) * ((-2 : ℝ) ^ 2 - 2 * 0)) = 0 by norm_num] at hred
    simp only [zero_mul, add_zero, one_mul] at hred
    have hη' : ∀ t ∈ Icc (0 : ℝ) 4,
        derivWithin η (Icc 0 4) t = Real.exp t * (4 - 2 * t + t * (4 - t)) := fun t ht ↦
      (((Real.hasDerivAt_exp t).fun_mul ((hasDerivAt_id' t).fun_mul
        ((hasDerivAt_const t (4 : ℝ)).fun_sub (hasDerivAt_id' t)))).congr_deriv
        (by ring)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)
    have h_red_pos : 0 < herglotzReducedSecondVar L₂ 0 0 y 0 4 := by
      rw [hred]; refine intervalIntegral.integral_pos (by norm_num)
        ((show Continuous (fun t : ℝ ↦ (Real.exp t * (4 - 2 * t + t * (4 - t))) ^ 2) by
          fun_prop).continuousOn.congr fun t ht ↦ by rw [hη' t ht])
        (fun _ _ ↦ sq_nonneg _) ⟨0, left_mem_Icc.2 (by norm_num), ?_⟩
      rw [hη' 0 (left_mem_Icc.2 (by norm_num))]; norm_num
    have hsec_eq : herglotzSecondVar L₂ 0 0 y 0 4 =
        Real.exp (∫ s in (0 : ℝ)..4, herglotzDerivS L₂
          (s, (0 : ℝ → ℝ) s, derivWithin (0 : ℝ → ℝ) (Icc 0 4) s, (0 : ℝ → ℝ) s)) *
        herglotzReducedSecondVar L₂ 0 0 y 0 4 := by
      rw [herglotzReducedSecondVar_def, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]
    rw [hsec_eq]
    exact mul_pos (Real.exp_pos _) h_red_pos
  exact ⟨h_undamped, by linarith, hR_damped, h_damped_pos⟩

end SecondVarWitnesses

end Variational
