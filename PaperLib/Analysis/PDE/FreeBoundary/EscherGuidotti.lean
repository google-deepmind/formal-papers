/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FreeBoundary.DropletFlow
public import PaperLib.Meta.Megatheorem

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.Gradient

/-!
# Escher–Guidotti Short-Time Well-Posedness and Stationary Unit-Ball Witnesses

Introduces the canonical `megatheorem` for local-in-time classical well-posedness of the
quasi-static droplet free-boundary problem
(`PaperLib.Analysis.FreeBoundary.escher_guidotti_droplet_wellPosedness`, Escher–Guidotti 2015),
provides standard `@[megatheorem_corollary]` existence and overlap-uniqueness interfaces, and
establishes unmarked theorems under standard Lean axioms for the exact radial stationary
equilibrium on the unit Euclidean ball and hypothesis-sharpness counterexamples.

## Main definitions

* `PaperLib.Analysis.FreeBoundary.unitBallTorsionIntegral`: integrated torsion profile
  `I_n = ∫ x in ball 0 1, (1 - ‖x‖²) / (2 n)` on the unit Euclidean ball `ball 0 1 ⊆ ℝⁿ`.
* `PaperLib.Analysis.FreeBoundary.unitBallTorsionBoundaryGradNorm`: constant boundary gradient norm
  `r_n = (n I_n)⁻¹` of the normalized torsion solution on `frontier (ball 0 1)`.

## Main results

* `PaperLib.Analysis.FreeBoundary.unitBallTorsionIntegral_pos`,
  `PaperLib.Analysis.FreeBoundary.unitBallTorsionBoundaryGradNorm_pos`,
  `PaperLib.Analysis.FreeBoundary.norm_normalizedTorsionGrad_unitBall`: positivity of `I_n` and
  `r_n`, and exact normalized boundary gradient norm `‖∇ u_{B_1(0)}(z)‖ = r_n` on
  `frontier (ball 0 1)` (`n ≥ 2`), proved under standard Lean axioms.
* `PaperLib.Analysis.FreeBoundary.isClassicalDropletSolution_zero_unitBall`: unmarked theorem
  (under standard Lean axioms) showing `ρ ≡ 0` is a global classical droplet solution on
  `ball 0 1` for `F(r) = r - r_n`.
* `PaperLib.Analysis.FreeBoundary.not_isClassicalDropletSolution_zero_unitBall_of_ne`,
  `PaperLib.Analysis.FreeBoundary.not_posDeriv_neg_id_and_invalid_domains`: unmarked sharpness
  counterexamples (under standard Lean axioms) for unbalanced speed laws (`F(r_n) ≠ 0`), decreasing
  speeds (`F(r) = -r`), and empty/unbounded domains.
* `PaperLib.Analysis.FreeBoundary.escher_guidotti_droplet_wellPosedness`: canonical Escher–Guidotti
  (2015) short-time existence and overlap-uniqueness megatheorem.
* `PaperLib.Analysis.FreeBoundary.exists_classicalDropletSolution`,
  `PaperLib.Analysis.FreeBoundary.eqOn_Icc_of_isClassicalDropletSolution`:
  `@[megatheorem_corollary]` extraction interfaces.

## References

* J. Escher and P. Guidotti, "Local well-posedness for a quasi-stationary droplet model",
  *Calculus of Variations and Partial Differential Equations* **54** (2015), 1147–1160,
  DOI `10.1007/s00526-015-0820-7`.
* J. Escher and G. Simonett, "Classical solutions for Hele-Shaw models with surface tension",
  *Advances in Differential Equations* (1997), DOI `10.57262/ade/1366741151`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, DOI `10.1007/978-3-642-61798-0`.
* J. Prüss and G. Simonett, *Moving Interfaces and Quasilinear Parabolic Evolution Equations*,
  Birkhäuser, 2016, DOI `10.1007/978-3-319-27698-4`.
* Albert Chau, Ben Weinkove, *Instantaneous convexity breaking for the quasi-static droplet
  model*, arXiv:2210.12281 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Analysis.FreeBoundary

open Filter MeasureTheory Metric Set Topology TauCeti.PDE
open scoped Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Stationary Unit-Ball Equilibrium and Hypothesis Sharpness (Standard Axioms) -/

section StationaryBallAndSharpness

/-- Integrated torsion profile `I_n = ∫ x in ball 0 1, (1 - ‖x‖²) / (2 n)` on the unit ball
`ball 0 1 ⊆ ℝⁿ`. -/
def unitBallTorsionIntegral (n : ℕ) : ℝ :=
  ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, (1 - ‖x‖ ^ 2) / (2 * (n : ℝ))

/-- Unfolding equality for `PaperLib.Analysis.FreeBoundary.unitBallTorsionIntegral`. -/
theorem unitBallTorsionIntegral_def (n : ℕ) :
    unitBallTorsionIntegral n =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, (1 - ‖x‖ ^ 2) / (2 * (n : ℝ)) := by
  rw [unitBallTorsionIntegral]

/-- Constant boundary gradient norm `r_n = (n I_n)⁻¹` of the normalized torsion solution on
`frontier (ball 0 1)`. -/
def unitBallTorsionBoundaryGradNorm (n : ℕ) : ℝ :=
  ((n : ℝ) * unitBallTorsionIntegral n)⁻¹

/-- Unfolding equality for `PaperLib.Analysis.FreeBoundary.unitBallTorsionBoundaryGradNorm`. -/
theorem unitBallTorsionBoundaryGradNorm_def (n : ℕ) :
    unitBallTorsionBoundaryGradNorm n = ((n : ℝ) * unitBallTorsionIntegral n)⁻¹ := by
  rw [unitBallTorsionBoundaryGradNorm]

/-- For every `n ≥ 1`, `unitBallTorsionIntegral n > 0`. -/
theorem unitBallTorsionIntegral_pos {n : ℕ} (hn : 0 < n) : 0 < unitBallTorsionIntegral n := by
  let Ω : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) / (2 * (n : ℝ))
  have hw_cont : Continuous w :=
    (continuous_const.sub (continuous_norm.pow 2)).div_const (2 * (n : ℝ))
  have hw_int : IntegrableOn w Ω :=
    (hw_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have hw_pos : ∀ x ∈ Ω, 0 < w x := fun x hx ↦ by
    rw [mem_ball, dist_zero_right] at hx
    have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    have hnum : 0 < 1 - ‖x‖ ^ 2 := sub_pos.mpr hsq
    have hden : 0 < 2 * (n : ℝ) := by positivity
    exact div_pos hnum hden
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hw_int).2 ?_
  · rw [EventuallyLE, ae_restrict_iff' isOpen_ball.measurableSet]
    exact Eventually.of_forall fun x hx ↦ (hw_pos x hx).le
  · have hsupp : Function.support w ∩ Ω = Ω :=
      inter_eq_self_of_subset_right fun x hx ↦ (hw_pos x hx).ne'
    rw [hsupp]
    exact isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩

/-- For every `n ≥ 1`, the unit-ball boundary torsion gradient norm
`unitBallTorsionBoundaryGradNorm n` is strictly positive. -/
theorem unitBallTorsionBoundaryGradNorm_pos {n : ℕ} (hn : 0 < n) :
    0 < unitBallTorsionBoundaryGradNorm n := by
  rw [unitBallTorsionBoundaryGradNorm_def]
  have hI := unitBallTorsionIntegral_pos hn
  positivity

/-- Exact value `‖∇ u_{B_1(0)}(z)‖ = unitBallTorsionBoundaryGradNorm n` at every point
`z ∈ frontier (ball 0 1)` (`n ≥ 2`, `0 < α < 1`), proved under standard Lean axioms. -/
theorem norm_normalizedTorsionGrad_unitBall {n : ℕ} (hn : 2 ≤ n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    ‖normalizedTorsionGrad (by omega) hα hα1
        (isSmoothConnectedDomain_unitBall.toIsC2AlphaDomain hn hα1.le) z‖ =
      unitBallTorsionBoundaryGradNorm n := by
  let Ω : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
  let hΩ_c2 : IsC2AlphaDomain (by omega) Ω α :=
    isSmoothConnectedDomain_unitBall.toIsC2AlphaDomain hn hα1.le
  obtain ⟨-, hu_pair, _⟩ := isNormalizedTorsionPair_unitBall (n := n) (by omega) hα1.le
  let c_n : ℝ := (∫ x in Ω, (1 - ‖x‖ ^ 2))⁻¹
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c_n * (1 - ‖x‖ ^ 2)
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ -(2 * c_n) • x
  have hIn : unitBallTorsionIntegral n = (∫ x in Ω, (1 - ‖x‖ ^ 2)) / (2 * (n : ℝ)) := by
    rw [unitBallTorsionIntegral_def]
    simp_rw [div_eq_mul_inv]
    exact integral_mul_const _ _
  have hI_pos : 0 < ∫ x in Ω, (1 - ‖x‖ ^ 2) := by
    have h1 := unitBallTorsionIntegral_pos (n := n) (by omega)
    rw [hIn] at h1
    have hden : 0 < 2 * (n : ℝ) := by positivity
    exact (div_pos_iff_of_pos_right hden).mp h1
  have hr_eq : unitBallTorsionBoundaryGradNorm n = 2 * c_n := by
    rw [unitBallTorsionBoundaryGradNorm_def, hIn]
    dsimp only [c_n]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne, hI_pos.ne']
  have hg_cont : ContinuousOn g (closure Ω) :=
    (continuous_id.const_smul (-(2 * c_n))).continuousOn
  have hg_eq : Set.EqOn g (gradient u) Ω := fun x _ ↦ by
    have hsplit : u = fun y : EuclideanSpace ℝ (Fin n) ↦
        (-c_n) • ‖y - 0‖ ^ 2 + c_n := by
      ext y; simp [u]; ring
    have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (-c_n) • ‖y - 0‖ ^ 2 + c_n)
        ((-c_n) • ((2 : ℝ) • (x - 0))) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine ((hasGradientAt_iff_hasFDerivAt.mp
        (TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n)) x)).const_smul
        (-c_n)).add_const c_n |>.congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
    have hsm : -(2 * c_n) • x = (-c_n) • ((2 : ℝ) • (x - 0)) := by
      rw [sub_zero, smul_smul]
      congr 1
      ring
    rw [hsplit, h1.gradient, ← hsm]
  have hEq := normalizedTorsionGrad_eq_of_isNormalizedTorsionPair (by omega) hα hα1 hΩ_c2 hu_pair
    hg_cont hg_eq (frontier_subset_closure hz)
  have hz_norm : ‖z‖ = 1 := by
    have hz' := hz
    rwa [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero, mem_sphere, dist_zero_right]
      at hz'
  rw [← hEq, hr_eq]
  dsimp only [g]
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), hz_norm, mul_one]

/-- Positive base-case theorem under standard Lean axioms: on the unit Euclidean ball
`ball 0 1 ⊆ ℝⁿ` (`n ≥ 2`, `0 < α < 1`) with balanced linear speed
`F(r) = r - unitBallTorsionBoundaryGradNorm n`, the constant zero family `ρ ≡ 0` is a global
classical droplet solution on `[0, T]` for every `T > 0`. -/
theorem isClassicalDropletSolution_zero_unitBall {n : ℕ} (hn : 2 ≤ n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {T : ℝ} (hT : 0 < T) :
    IsClassicalDropletSolution hn (isSmoothConnectedDomain_unitBall (n := n)) hα hα1
      (fun r ↦ r - unitBallTorsionBoundaryGradNorm n) T (fun _ ↦ 0) := by
  let Ω₀ : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
  let hΩ₀ : IsSmoothConnectedDomain Ω₀ := isSmoothConnectedDomain_unitBall
  rw [isClassicalDropletSolution_iff]
  have hsup : sSup ((fun _ : ℝ ↦ boundaryC1Norm (α := α) Ω₀ 0) '' Icc 0 T) <
      normalGraphThreshold hn hΩ₀ := by
    have him : ((fun _ : ℝ ↦ boundaryC1Norm (α := α) Ω₀ 0) '' Icc 0 T) = {0} := by
      ext y
      simp only [boundaryC1Norm_zero, mem_image, mem_Icc, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, ⟨le_rfl, hT.le⟩, hy.symm⟩⟩
    rw [him, csSup_singleton]
    exact normalGraphThreshold_pos hn hΩ₀
  have hderiv0 : ∀ t : ℝ, HasDerivWithinAt
      (fun _ : ℝ ↦ boundaryInclusionOrderL 1 hα1.le Ω₀ (0 : BoundaryCkAlphaSpace 2 α Ω₀))
      (0 : BoundaryCkAlphaSpace 1 α Ω₀) (Icc 0 T) t := fun t ↦ by
    simp only [map_zero]
    exact hasDerivWithinAt_const t (Icc 0 T) (0 : BoundaryCkAlphaSpace 1 α Ω₀)
  refine ⟨hT, rfl, continuousOn_const, ⟨fun _ ↦ 0, fun t _ ↦ hderiv0 t, continuousOn_const⟩,
    hsup, fun t ht _ z hz ↦ ?_⟩
  have hvel : dropletNormalVelocity hn hΩ₀ hα1.le (fun _ ↦ 0) T t z = 0 := by
    have hv := dropletNormalVelocity_eq_of_hasDerivWithinAt hn hΩ₀ hα1.le hT ht (hderiv0 t) z
    simpa using hv
  have hdom : normalGraphDomain hn hΩ₀ (0 : BoundaryCkAlphaSpace 2 α Ω₀) = Ω₀ :=
    normalGraphDomain_zero hn hΩ₀
  have hΩ₀_c2 : IsC2AlphaDomain (by omega) Ω₀ α := hΩ₀.toIsC2AlphaDomain hn hα1.le
  have hΩ_t : IsC2AlphaDomain (by omega)
      (normalGraphDomain hn hΩ₀ (0 : BoundaryCkAlphaSpace 2 α Ω₀)) α :=
    isC2AlphaDomain_normalGraphDomain hn hΩ₀ hα1.le 0
      (by rw [boundaryC1Norm_zero]; exact (normalGraphThreshold_pos hn hΩ₀).le)
  have hpair : IsNormalizedTorsionPair α
      (normalGraphDomain hn hΩ₀ (0 : BoundaryCkAlphaSpace 2 α Ω₀))
      (normalizedTorsionSol (by omega) hα hα1 hΩ₀_c2)
      (normalizedTorsionLambda (by omega) hα hα1 hΩ₀_c2) := by
    rw [hdom]
    exact normalizedTorsionPair_spec (by omega) hα hα1 hΩ₀_c2
  have hg_cont : ContinuousOn (normalizedTorsionGrad (by omega) hα hα1 hΩ₀_c2)
      (closure (normalGraphDomain hn hΩ₀ (0 : BoundaryCkAlphaSpace 2 α Ω₀))) := by
    rw [hdom]
    exact continuousOn_normalizedTorsionGrad (by omega) hα hα1 hΩ₀_c2
  have hg_eq : Set.EqOn (normalizedTorsionGrad (by omega) hα hα1 hΩ₀_c2)
      (gradient (normalizedTorsionSol (by omega) hα hα1 hΩ₀_c2))
      (normalGraphDomain hn hΩ₀ (0 : BoundaryCkAlphaSpace 2 α Ω₀)) := fun x hx ↦ by
    rw [hdom] at hx
    exact normalizedTorsionGrad_eq_gradient_of_mem (by omega) hα hα1 hΩ₀_c2 hx
  have hgrad_eq := normalizedTorsionGrad_eq_of_isNormalizedTorsionPair (by omega) hα hα1 hΩ_t
    hpair hg_cont hg_eq (by rw [hdom]; exact frontier_subset_closure hz)
  have heval0 : z + boundaryEval hΩ₀.isBounded (0 : BoundaryCkAlphaSpace 2 α Ω₀) z •
      c1OutwardNormal (by omega) Ω₀ z = z := by
    simp
  rw [hvel, heval0, ← hgrad_eq, norm_normalizedTorsionGrad_unitBall hn hα hα1 hz, sub_self]

/-- Hypothesis-sharpness counterexample under standard Lean axioms: for `n ≥ 2`, `0 < α < 1`,
and any horizon `T : ℝ`, if `F(r_n) ≠ 0`, then `ρ ≡ 0` is not a classical droplet solution on
`ball 0 1 ⊆ ℝⁿ`. -/
theorem not_isClassicalDropletSolution_zero_unitBall_of_ne {n : ℕ} (hn : 2 ≤ n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {F : ℝ → ℝ}
    (hF : F (unitBallTorsionBoundaryGradNorm n) ≠ 0) {T : ℝ} :
    ¬ IsClassicalDropletSolution hn (isSmoothConnectedDomain_unitBall (n := n)) hα hα1
        F T (fun _ ↦ 0) := by
  intro hsol
  let z₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hz₀ : z₀ ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero, mem_sphere, dist_zero_right]
    simp [z₀]
  have hd := hasDerivWithinAt_boundaryEval_zero_of_isClassicalDropletSolution hsol hz₀
  have hconst : (fun _ : ℝ ↦
      boundaryEval isSmoothConnectedDomain_unitBall.isBounded
        (0 : BoundaryCkAlphaSpace 2 α (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) z₀) =
      fun _ ↦ 0 := funext fun _ ↦ boundaryEval_zero _ _
  have hd0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc 0 T) 0 :=
    hasDerivWithinAt_const 0 (Icc 0 T) (0 : ℝ)
  have huniq : F ‖normalizedTorsionGrad (by omega) hα hα1
      (isSmoothConnectedDomain_unitBall.toIsC2AlphaDomain hn hα1.le) z₀‖ = 0 := by
    have h0' : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ))
        (F ‖normalizedTorsionGrad (by omega) hα hα1
          (isSmoothConnectedDomain_unitBall.toIsC2AlphaDomain hn hα1.le) z₀‖) (Icc 0 T) 0 := by
      simpa [hconst] using hd
    have hud : UniqueDiffWithinAt ℝ (Icc 0 T) 0 :=
      uniqueDiffOn_Icc hsol.pos_time 0 ⟨le_rfl, hsol.pos_time.le⟩
    exact (h0'.derivWithin hud).symm.trans (hd0.derivWithin hud)
  rw [norm_normalizedTorsionGrad_unitBall hn hα hα1 hz₀] at huniq
  exact hF huniq

/-- Hypothesis-sharpness counterexamples under standard Lean axioms for the regularity and
speed-law assumptions of Escher–Guidotti: `F(r) = -r` fails `F' > 0`, and neither `∅` nor `Set.univ`
is a smooth connected bounded domain. -/
theorem not_posDeriv_neg_id_and_invalid_domains {n : ℕ} (hn : 2 ≤ n) :
    ¬ (∀ r > 0, 0 < deriv (fun s : ℝ ↦ -s) r) ∧
      ¬ IsSmoothConnectedDomain (∅ : Set (EuclideanSpace ℝ (Fin n))) ∧
      ¬ IsSmoothConnectedDomain (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨fun h ↦ ?_, not_isSmoothConnectedDomain_empty, fun h ↦
    not_isSmoothBoundedDomain_univ (by omega) h.isSmoothBoundedDomain⟩
  have h1 := h 1 zero_lt_one
  have hd : deriv (fun s : ℝ ↦ -s) 1 = -1 := by simp
  linarith

end StationaryBallAndSharpness

/-! ### Escher–Guidotti Short-Time Classical Well-Posedness Megatheorem -/

section EscherGuidottiPillar

/-- **Escher–Guidotti short-time classical well-posedness** (J. Escher and P. Guidotti,
"Local well-posedness for a quasi-stationary droplet model",
*Calculus of Variations and Partial Differential Equations* **54** (2015), 1147–1160,
DOI `10.1007/s00526-015-0820-7`): for any smooth connected bounded domain `Ω₀ ⊆ ℝⁿ` (`n ≥ 2`),
Hölder exponent `α ∈ (0, 1)`, and real-analytic boundary speed law `F : (0, ∞) → ℝ` satisfying
`F'(r) > 0` for all `r > 0`, there exist `T > 0` and a classical solution
`ρ : ℝ → C^{2,α}(frontier Ω₀)` to the quasi-static droplet model on `[0, T]` with initial domain
`Ω₀` and speed law `F`, and any two classical solutions on `[0, T₁]` and `[0, T₂]` agree
identically on `[0, min T₁ T₂]`. -/
megatheorem escher_guidotti_droplet_wellPosedness {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {F : ℝ → ℝ}
    (hFa : AnalyticOnNhd ℝ F (Set.Ioi 0)) (hFp : ∀ r > 0, 0 < deriv F r) :
    (∃ (T : ℝ) (ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀),
      IsClassicalDropletSolution hn hΩ₀ hα hα1 F T ρ) ∧
    (∀ (T₁ T₂ : ℝ) (ρ₁ ρ₂ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀),
      IsClassicalDropletSolution hn hΩ₀ hα hα1 F T₁ ρ₁ →
      IsClassicalDropletSolution hn hΩ₀ hα hα1 F T₂ ρ₂ →
        ∀ t ∈ Set.Icc 0 (min T₁ T₂), ρ₁ t = ρ₂ t)

/-- Short-time existence of a classical solution to the quasi-static droplet free-boundary problem
for smooth connected bounded initial domains `Ω₀ ⊆ ℝⁿ` (`n ≥ 2`). -/
@[megatheorem_corollary]
theorem exists_classicalDropletSolution {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {F : ℝ → ℝ}
    (hFa : AnalyticOnNhd ℝ F (Set.Ioi 0)) (hFp : ∀ r > 0, 0 < deriv F r) :
    ∃ (T : ℝ) (ρ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀),
      IsClassicalDropletSolution hn hΩ₀ hα hα1 F T ρ :=
  (escher_guidotti_droplet_wellPosedness hn hΩ₀ hα hα1 hFa hFp).1

/-- Overlap uniqueness for classical solutions to the quasi-static droplet free-boundary problem
with common initial domain `Ω₀ ⊆ ℝⁿ` (`n ≥ 2`) and speed law `F`. -/
@[megatheorem_corollary]
theorem eqOn_Icc_of_isClassicalDropletSolution {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {F : ℝ → ℝ}
    (hFa : AnalyticOnNhd ℝ F (Set.Ioi 0)) (hFp : ∀ r > 0, 0 < deriv F r)
    {T₁ T₂ : ℝ} {ρ₁ ρ₂ : ℝ → BoundaryCkAlphaSpace 2 α Ω₀}
    (h₁ : IsClassicalDropletSolution hn hΩ₀ hα hα1 F T₁ ρ₁)
    (h₂ : IsClassicalDropletSolution hn hΩ₀ hα hα1 F T₂ ρ₂) :
    Set.EqOn ρ₁ ρ₂ (Set.Icc 0 (min T₁ T₂)) :=
  (escher_guidotti_droplet_wellPosedness hn hΩ₀ hα hα1 hFa hFp).2 T₁ T₂ ρ₁ ρ₂ h₁ h₂

end EscherGuidottiPillar

end PaperLib.Analysis.FreeBoundary

end
