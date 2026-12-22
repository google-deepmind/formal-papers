module

public import PaperLib.Dynamics.Billiard.BialyMironovIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.JointImplicitFunction

/-!
# Angular Birkhoff Billiard Twist Map

This module formalizes the planar Birkhoff billiard dynamics in angular support coordinates
$(\psi, \delta)$ and symplectic line coordinates $(p, \varphi)$ on the universal cover
$\mathbb{R} \times \mathbb{R}$ of the phase cylinder, following.

## Main declarations

- `Dynamics.deriv_fst_bialyMironovGenFunc`, `Dynamics.deriv_snd_bialyMironovGenFunc`,
  `Dynamics.deriv_fst_deriv_fst_bialyMironovGenFunc`,
  `Dynamics.deriv_snd_deriv_snd_bialyMironovGenFunc`,
  `Dynamics.deriv_snd_deriv_fst_bialyMironovGenFunc`,
  `Dynamics.deriv_fst_deriv_snd_bialyMironovGenFunc`,
  `Dynamics.bmS12_pos`, `Dynamics.bmS11_add_two_mul_bmS12_add_bmS22`: exact `deriv` formulas for the
  first and second partial derivatives of `Dynamics.bialyMironovGenFunc`, twist positivity, and sum
  of second partials.
- `Dynamics.angularStrip`, `Dynamics.billiardPhaseSpace`, `Dynamics.angularToSymplectic`,
  `Dynamics.angularToNextSymplectic`, `Dynamics.angularOfSymplectic`,
  `Dynamics.angularOfNextSymplectic`, `Dynamics.billiardMap`, `Dynamics.billiardMapInv`,
  `Dynamics.billiardTimeReversal`: the open angular strip, symplectic phase space, coordinate
  diffeomorphisms, forward and backward billiard twist maps, and time-reversal map, with bijection,
  `2π`-equivariance, generating-function relations, time-reversal conjugacy, `C¹` smoothness, exact
  Jacobian determinants, area-preserving change-of-variables formulas, and unit-circle witness.

## References

* Misha Bialy, *Effective rigidity away from the boundary for centrally-symmetric billiards*,
  arXiv:2209.12743 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open ContinuousLinearMap Filter Function MeasureTheory Set Topology
open scoped ContDiff

/-! ### Part 1A: Exact `deriv` formulas for `bialyMironovGenFunc` -/

section GeneratingDerivatives

private lemma hasDerivAt_deriv_of_contDiff_two {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (x : ℝ) :
    HasDerivAt h (deriv h x) x ∧ HasDerivAt (deriv h) (deriv (deriv h) x) x :=
  ⟨((hh.differentiable two_ne_zero) x).hasDerivAt, ((hh.differentiable_deriv_two) x).hasDerivAt⟩

private lemma contDiff_one_deriv_of_contDiff_two {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (deriv h) := by
  have h1 : ContDiff ℝ (1 + 1) h := hh
  exact (contDiff_succ_iff_deriv.mp h1).2.2

/-- First partial derivative $\partial_\varphi S(\varphi, \varphi_1) = -p$ of
`Dynamics.bialyMironovGenFunc` for a $C^1$ support function $h$. -/
theorem deriv_fst_bialyMironovGenFunc {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (φ φ₁ : ℝ) :
    deriv (fun u ↦ bialyMironovGenFunc h u φ₁) φ =
      -bmMomentumP (h (bmPsi φ φ₁)) (deriv h (bmPsi φ φ₁)) (bmDelta φ φ₁) :=
  (hasDerivAt_bialyMironovGenFunc_fst
    ((hh.differentiable one_ne_zero) (bmPsi φ φ₁)).hasDerivAt).deriv

/-- First partial derivative $\partial_{\varphi_1} S(\varphi, \varphi_1) = p_1$ of
`Dynamics.bialyMironovGenFunc` for a $C^1$ support function $h$. -/
theorem deriv_snd_bialyMironovGenFunc {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (φ φ₁ : ℝ) :
    deriv (fun u ↦ bialyMironovGenFunc h φ u) φ₁ =
      bmMomentumPPrime (h (bmPsi φ φ₁)) (deriv h (bmPsi φ φ₁)) (bmDelta φ φ₁) :=
  (hasDerivAt_bialyMironovGenFunc_snd
    ((hh.differentiable one_ne_zero) (bmPsi φ φ₁)).hasDerivAt).deriv

/-- Second partial derivative $S_{11}(\varphi, \varphi_1)$ of `Dynamics.bialyMironovGenFunc` for a
$C^2$ support function $h$. -/
theorem deriv_fst_deriv_fst_bialyMironovGenFunc {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (φ φ₁ : ℝ) :
    deriv (fun u ↦ deriv (fun v ↦ bialyMironovGenFunc h v φ₁) u) φ =
      bmS11 (h (bmPsi φ φ₁)) (deriv h (bmPsi φ φ₁)) (deriv (deriv h) (bmPsi φ φ₁))
        (bmDelta φ φ₁) := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have heq : (fun u ↦ deriv (fun v ↦ bialyMironovGenFunc h v φ₁) u) =
      fun u ↦ -bmMomentumP (h (bmPsi u φ₁)) (deriv h (bmPsi u φ₁)) (bmDelta u φ₁) :=
    funext fun u ↦ deriv_fst_bialyMironovGenFunc hh1 u φ₁
  rw [heq]
  obtain ⟨hd0, hd1⟩ := hasDerivAt_deriv_of_contDiff_two hh (bmPsi φ φ₁)
  exact (hasDerivAt_neg_bmMomentumP_fst hd0 hd1).deriv

/-- Second partial derivative $S_{22}(\varphi, \varphi_1)$ of `Dynamics.bialyMironovGenFunc` for a
$C^2$ support function $h$. -/
theorem deriv_snd_deriv_snd_bialyMironovGenFunc {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (φ φ₁ : ℝ) :
    deriv (fun u ↦ deriv (fun v ↦ bialyMironovGenFunc h φ v) u) φ₁ =
      bmS22 (h (bmPsi φ φ₁)) (deriv h (bmPsi φ φ₁)) (deriv (deriv h) (bmPsi φ φ₁))
        (bmDelta φ φ₁) := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have heq : (fun u ↦ deriv (fun v ↦ bialyMironovGenFunc h φ v) u) =
      fun u ↦ bmMomentumPPrime (h (bmPsi φ u)) (deriv h (bmPsi φ u)) (bmDelta φ u) :=
    funext fun u ↦ deriv_snd_bialyMironovGenFunc hh1 φ u
  rw [heq]
  obtain ⟨hd0, hd1⟩ := hasDerivAt_deriv_of_contDiff_two hh (bmPsi φ φ₁)
  exact (hasDerivAt_bmMomentumPPrime_snd hd0 hd1).deriv

/-- Mixed second partial derivative
$S_{12}(\varphi, \varphi_1) = \partial_{\varphi_1} \partial_\varphi S$ of
`Dynamics.bialyMironovGenFunc` for a $C^2$ support function $h$. -/
theorem deriv_snd_deriv_fst_bialyMironovGenFunc {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (φ φ₁ : ℝ) :
    deriv (fun u ↦ deriv (fun v ↦ bialyMironovGenFunc h v u) φ) φ₁ =
      bmS12 (h (bmPsi φ φ₁)) (deriv (deriv h) (bmPsi φ φ₁)) (bmDelta φ φ₁) := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have heq : (fun u ↦ deriv (fun v ↦ bialyMironovGenFunc h v u) φ) =
      fun u ↦ -bmMomentumP (h (bmPsi φ u)) (deriv h (bmPsi φ u)) (bmDelta φ u) :=
    funext fun u ↦ deriv_fst_bialyMironovGenFunc hh1 φ u
  rw [heq]
  obtain ⟨hd0, hd1⟩ := hasDerivAt_deriv_of_contDiff_two hh (bmPsi φ φ₁)
  exact (hasDerivAt_neg_bmMomentumP_snd hd0 hd1).deriv

/-- Mixed second partial derivative
$S_{21}(\varphi, \varphi_1) = \partial_\varphi \partial_{\varphi_1} S$ of
`Dynamics.bialyMironovGenFunc` for a $C^2$ support function $h$. -/
theorem deriv_fst_deriv_snd_bialyMironovGenFunc {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (φ φ₁ : ℝ) :
    deriv (fun u ↦ deriv (fun v ↦ bialyMironovGenFunc h u v) φ₁) φ =
      bmS12 (h (bmPsi φ φ₁)) (deriv (deriv h) (bmPsi φ φ₁)) (bmDelta φ φ₁) := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have heq : (fun u ↦ deriv (fun v ↦ bialyMironovGenFunc h u v) φ₁) =
      fun u ↦ bmMomentumPPrime (h (bmPsi u φ₁)) (deriv h (bmPsi u φ₁)) (bmDelta u φ₁) :=
    funext fun u ↦ deriv_snd_bialyMironovGenFunc hh1 u φ₁
  rw [heq]
  obtain ⟨hd0, hd1⟩ := hasDerivAt_deriv_of_contDiff_two hh (bmPsi φ φ₁)
  exact (hasDerivAt_bmMomentumPPrime_fst hd0 hd1).deriv

/-- Strict twist positivity $S_{12}(h, h'', \delta) > 0$ when $h + h'' > 0$ and
$\sin \delta > 0$. -/
theorem bmS12_pos {h ddh δ : ℝ} (hρ : 0 < h + ddh) (hsin : 0 < Real.sin δ) :
    0 < bmS12 h ddh δ := by
  rw [bmS12_apply]
  positivity

/-- Sum of second partial derivatives:
$S_{11}(h, h', h'', \delta) + 2 S_{12}(h, h'', \delta) + S_{22}(h, h', h'', \delta) =
2 h'' \sin \delta$. -/
theorem bmS11_add_two_mul_bmS12_add_bmS22 (h dh ddh δ : ℝ) :
    bmS11 h dh ddh δ + 2 * bmS12 h ddh δ + bmS22 h dh ddh δ = 2 * ddh * Real.sin δ := by
  rw [bmS11_apply, bmS12_apply, bmS22_apply]
  ring

end GeneratingDerivatives

/-! ### Part 1B: Angular strip, symplectic phase space, coordinate maps, and billiard twist map -/

section BilliardMap

/-- The open angular strip $\{(\psi, \delta) \in \mathbb{R} \times \mathbb{R} \mid
\delta \in (0, \pi)\}$ parameterizing oriented chords of a convex billiard table. -/
def angularStrip : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.2 ∈ Ioo 0 Real.pi}

lemma angularStrip_def : angularStrip = {q : ℝ × ℝ | q.2 ∈ Ioo 0 Real.pi} := rfl

@[simp, grind =]
lemma mem_angularStrip_iff {q : ℝ × ℝ} : q ∈ angularStrip ↔ 0 < q.2 ∧ q.2 < Real.pi := Iff.rfl

/-- Openness of `Dynamics.angularStrip`. -/
lemma isOpen_angularStrip : IsOpen angularStrip :=
  isOpen_Ioo.preimage continuous_snd

/-- Measurability of `Dynamics.angularStrip`. -/
lemma measurableSet_angularStrip : MeasurableSet angularStrip :=
  isOpen_angularStrip.measurableSet

/-- The open symplectic billiard phase space
$\{(p, \varphi) \in \mathbb{R} \times \mathbb{R} \mid -h(\varphi + \pi) < p < h(\varphi)\}$
of oriented lines intersecting the convex table with support function $h$. -/
def billiardPhaseSpace (h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | -h (z.2 + Real.pi) < z.1 ∧ z.1 < h z.2}

lemma billiardPhaseSpace_def (h : ℝ → ℝ) :
    billiardPhaseSpace h = {z : ℝ × ℝ | -h (z.2 + Real.pi) < z.1 ∧ z.1 < h z.2} :=
  rfl

@[simp, grind =]
lemma mem_billiardPhaseSpace_iff {h : ℝ → ℝ} {z : ℝ × ℝ} :
    z ∈ billiardPhaseSpace h ↔ -h (z.2 + Real.pi) < z.1 ∧ z.1 < h z.2 :=
  Iff.rfl

/-- Openness of `Dynamics.billiardPhaseSpace` for a continuous support function $h$. -/
lemma isOpen_billiardPhaseSpace {h : ℝ → ℝ} (hh : Continuous h) :
    IsOpen (billiardPhaseSpace h) := by
  have h1 : Continuous fun z : ℝ × ℝ ↦ -h (z.2 + Real.pi) := by fun_prop
  have h2 : Continuous fun z : ℝ × ℝ ↦ h z.2 := by fun_prop
  exact (isOpen_lt h1 continuous_fst).inter (isOpen_lt continuous_fst h2)

/-- Measurability of `Dynamics.billiardPhaseSpace` for a continuous support function $h$. -/
lemma measurableSet_billiardPhaseSpace {h : ℝ → ℝ} (hh : Continuous h) :
    MeasurableSet (billiardPhaseSpace h) :=
  (isOpen_billiardPhaseSpace hh).measurableSet

/-- Coordinate map $\Phi_h(\psi, \delta) = (p(\psi, \delta), \psi - \delta)$ sending angular
midpoint/half-angle coordinates $(\psi, \delta)$ to incoming symplectic coordinates
$(p, \varphi)$. -/
noncomputable def angularToSymplectic (h : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (bmMomentumP (h q.1) (deriv h q.1) q.2, q.1 - q.2)

lemma angularToSymplectic_def (h : ℝ → ℝ) (q : ℝ × ℝ) :
    angularToSymplectic h q = (bmMomentumP (h q.1) (deriv h q.1) q.2, q.1 - q.2) :=
  rfl

@[simp, grind =]
lemma angularToSymplectic_apply (h : ℝ → ℝ) (q : ℝ × ℝ) :
    angularToSymplectic h q = (bmMomentumP (h q.1) (deriv h q.1) q.2, q.1 - q.2) :=
  rfl

/-- Coordinate map $\Psi_h(\psi, \delta) = (p_1(\psi, \delta), \psi + \delta)$ sending angular
midpoint/half-angle coordinates $(\psi, \delta)$ to outgoing symplectic coordinates
$(p_1, \varphi_1)$. -/
noncomputable def angularToNextSymplectic (h : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (bmMomentumPPrime (h q.1) (deriv h q.1) q.2, q.1 + q.2)

lemma angularToNextSymplectic_def (h : ℝ → ℝ) (q : ℝ × ℝ) :
    angularToNextSymplectic h q = (bmMomentumPPrime (h q.1) (deriv h q.1) q.2, q.1 + q.2) :=
  rfl

@[simp, grind =]
lemma angularToNextSymplectic_apply (h : ℝ → ℝ) (q : ℝ × ℝ) :
    angularToNextSymplectic h q = (bmMomentumPPrime (h q.1) (deriv h q.1) q.2, q.1 + q.2) :=
  rfl

/-- Auxiliary incoming fiber momentum profile
$f_{h, \varphi}(\delta) = p(\varphi + \delta, \delta)$. -/
private noncomputable def fiberMomIn (h : ℝ → ℝ) (φ δ : ℝ) : ℝ :=
  bmMomentumP (h (φ + δ)) (deriv h (φ + δ)) δ

/-- Auxiliary outgoing fiber momentum profile
$g_{h, \varphi_1}(\delta) = p_1(\varphi_1 - \delta, \delta)$. -/
private noncomputable def fiberMomOut (h : ℝ → ℝ) (φ₁ δ : ℝ) : ℝ :=
  bmMomentumPPrime (h (φ₁ - δ)) (deriv h (φ₁ - δ)) δ

private lemma hasDerivAt_fiberMomIn {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (φ δ : ℝ) :
    HasDerivAt (fiberMomIn h φ)
      (-(h (φ + δ) + deriv (deriv h) (φ + δ)) * Real.sin δ) δ := by
  obtain ⟨hd0, hd1⟩ := hasDerivAt_deriv_of_contDiff_two hh (φ + δ)
  have hshift : HasDerivAt (fun u : ℝ ↦ φ + u) (0 + 1) δ :=
    (hasDerivAt_const δ φ).add (hasDerivAt_id δ)
  have hh_comp : HasDerivAt (fun u ↦ h (φ + u)) (deriv h (φ + δ) * (0 + 1)) δ :=
    hd0.comp δ hshift
  have hdh_comp : HasDerivAt (fun u ↦ deriv h (φ + u)) (deriv (deriv h) (φ + δ) * (0 + 1)) δ :=
    hd1.comp δ hshift
  have htot := (hh_comp.mul (Real.hasDerivAt_cos δ)).sub (hdh_comp.mul (Real.hasDerivAt_sin δ))
  exact htot.congr_deriv (by ring)

private lemma hasDerivAt_fiberMomOut {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (φ₁ δ : ℝ) :
    HasDerivAt (fiberMomOut h φ₁)
      (-(h (φ₁ - δ) + deriv (deriv h) (φ₁ - δ)) * Real.sin δ) δ := by
  obtain ⟨hd0, hd1⟩ := hasDerivAt_deriv_of_contDiff_two hh (φ₁ - δ)
  have hshift : HasDerivAt (fun u : ℝ ↦ φ₁ - u) (0 - 1) δ :=
    (hasDerivAt_const δ φ₁).sub (hasDerivAt_id δ)
  have hh_comp : HasDerivAt (fun u ↦ h (φ₁ - u)) (deriv h (φ₁ - δ) * (0 - 1)) δ :=
    hd0.comp δ hshift
  have hdh_comp : HasDerivAt (fun u ↦ deriv h (φ₁ - u)) (deriv (deriv h) (φ₁ - δ) * (0 - 1)) δ :=
    hd1.comp δ hshift
  have htot := (hh_comp.mul (Real.hasDerivAt_cos δ)).add (hdh_comp.mul (Real.hasDerivAt_sin δ))
  exact htot.congr_deriv (by ring)

private lemma strictAntiOn_fiberMomIn {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) (φ : ℝ) :
    StrictAntiOn (fiberMomIn h φ) (Icc 0 Real.pi) := by
  have hcont : Continuous (fiberMomIn h φ) :=
    continuous_iff_continuousAt.mpr fun δ ↦ (hasDerivAt_fiberMomIn hh φ δ).continuousAt
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) hcont.continuousOn fun δ hδ ↦ ?_
  rw [interior_Icc] at hδ
  rw [(hasDerivAt_fiberMomIn hh φ δ).deriv]
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2
  have hpos : 0 < (h (φ + δ) + deriv (deriv h) (φ + δ)) * Real.sin δ :=
    mul_pos (hρ (φ + δ)) hsin
  linarith

private lemma strictAntiOn_fiberMomOut {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) (φ₁ : ℝ) :
    StrictAntiOn (fiberMomOut h φ₁) (Icc 0 Real.pi) := by
  have hcont : Continuous (fiberMomOut h φ₁) :=
    continuous_iff_continuousAt.mpr fun δ ↦ (hasDerivAt_fiberMomOut hh φ₁ δ).continuousAt
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) hcont.continuousOn fun δ hδ ↦ ?_
  rw [interior_Icc] at hδ
  rw [(hasDerivAt_fiberMomOut hh φ₁ δ).deriv]
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2
  have hpos : 0 < (h (φ₁ - δ) + deriv (deriv h) (φ₁ - δ)) * Real.sin δ :=
    mul_pos (hρ (φ₁ - δ)) hsin
  linarith

private lemma image_Ioo_fiberMomIn {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) (φ : ℝ) :
    fiberMomIn h φ '' Ioo 0 Real.pi = Ioo (-h (φ + Real.pi)) (h φ) := by
  have hcont : Continuous (fiberMomIn h φ) :=
    continuous_iff_continuousAt.mpr fun δ ↦ (hasDerivAt_fiberMomIn hh φ δ).continuousAt
  have himg := hcont.continuousOn.image_Ioo_of_strictAntiOn Real.pi_pos.le
    (strictAntiOn_fiberMomIn hh hρ φ)
  have h0 : fiberMomIn h φ 0 = h φ := by
    simp [fiberMomIn, bmMomentumP_apply]
  have hpi : fiberMomIn h φ Real.pi = -h (φ + Real.pi) := by
    simp [fiberMomIn, bmMomentumP_apply]
  rw [h0, hpi] at himg
  exact himg

private lemma image_Ioo_fiberMomOut {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) (φ₁ : ℝ) :
    fiberMomOut h φ₁ '' Ioo 0 Real.pi = Ioo (-h (φ₁ + Real.pi)) (h φ₁) := by
  have hcont : Continuous (fiberMomOut h φ₁) :=
    continuous_iff_continuousAt.mpr fun δ ↦ (hasDerivAt_fiberMomOut hh φ₁ δ).continuousAt
  have himg := hcont.continuousOn.image_Ioo_of_strictAntiOn Real.pi_pos.le
    (strictAntiOn_fiberMomOut hh hρ φ₁)
  have h0 : fiberMomOut h φ₁ 0 = h φ₁ := by
    simp [fiberMomOut, bmMomentumPPrime_apply]
  have hpi : fiberMomOut h φ₁ Real.pi = -h (φ₁ + Real.pi) := by
    have hp := hper (φ₁ - Real.pi)
    have heq : φ₁ - Real.pi + 2 * Real.pi = φ₁ + Real.pi := by ring
    rw [heq] at hp
    simp [fiberMomOut, bmMomentumPPrime_apply, hp]
  rw [h0, hpi] at himg
  exact himg

/-- `Dynamics.angularToSymplectic` maps `Dynamics.angularStrip` into
`Dynamics.billiardPhaseSpace`. -/
theorem mapsTo_angularToSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    MapsTo (angularToSymplectic h) angularStrip (billiardPhaseSpace h) := by
  rintro ⟨ψ, δ⟩ hδ
  have hmem : fiberMomIn h (ψ - δ) δ ∈ fiberMomIn h (ψ - δ) '' Ioo 0 Real.pi :=
    ⟨δ, hδ, rfl⟩
  rw [image_Ioo_fiberMomIn hh hρ (ψ - δ)] at hmem
  simpa [fiberMomIn, angularToSymplectic_apply, sub_add_cancel] using hmem

/-- `Dynamics.angularToNextSymplectic` maps `Dynamics.angularStrip` into
`Dynamics.billiardPhaseSpace`. -/
theorem mapsTo_angularToNextSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    MapsTo (angularToNextSymplectic h) angularStrip (billiardPhaseSpace h) := by
  rintro ⟨ψ, δ⟩ hδ
  have hmem : fiberMomOut h (ψ + δ) δ ∈ fiberMomOut h (ψ + δ) '' Ioo 0 Real.pi :=
    ⟨δ, hδ, rfl⟩
  rw [image_Ioo_fiberMomOut hh hper hρ (ψ + δ)] at hmem
  simpa [fiberMomOut, angularToNextSymplectic_apply, add_sub_cancel_right] using hmem

/-- `Dynamics.angularToSymplectic` is a bijection from `Dynamics.angularStrip` onto
`Dynamics.billiardPhaseSpace`. -/
theorem bijOn_angularToSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    BijOn (angularToSymplectic h) angularStrip (billiardPhaseSpace h) := by
  refine ⟨mapsTo_angularToSymplectic hh hρ, ?_, ?_⟩
  · rintro ⟨ψ₁, δ₁⟩ h₁ ⟨ψ₂, δ₂⟩ h₂ heq
    simp only [angularToSymplectic_apply, Prod.mk.injEq] at heq
    obtain ⟨hp, hφ⟩ := heq
    have h1 : ψ₁ = (ψ₁ - δ₁) + δ₁ := by ring
    have h2 : ψ₂ = (ψ₁ - δ₁) + δ₂ := by linarith
    have hfeq : fiberMomIn h (ψ₁ - δ₁) δ₁ = fiberMomIn h (ψ₁ - δ₁) δ₂ := by
      simp only [fiberMomIn, ← h1, ← h2, hp]
    have hδeq : δ₁ = δ₂ :=
      ((strictAntiOn_fiberMomIn hh hρ (ψ₁ - δ₁)).mono Ioo_subset_Icc_self).injOn h₁ h₂ hfeq
    exact Prod.ext (by linarith) hδeq
  · rintro ⟨p, φ⟩ hz
    have hp : p ∈ fiberMomIn h φ '' Ioo 0 Real.pi := by
      rw [image_Ioo_fiberMomIn hh hρ φ]
      exact hz
    rcases hp with ⟨δ, hδ, rfl⟩
    refine ⟨(φ + δ, δ), hδ, ?_⟩
    simp [angularToSymplectic_apply, fiberMomIn]

/-- `Dynamics.angularToNextSymplectic` is a bijection from `Dynamics.angularStrip` onto
`Dynamics.billiardPhaseSpace`. -/
theorem bijOn_angularToNextSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    BijOn (angularToNextSymplectic h) angularStrip (billiardPhaseSpace h) := by
  refine ⟨mapsTo_angularToNextSymplectic hh hper hρ, ?_, ?_⟩
  · rintro ⟨ψ₁, δ₁⟩ h₁ ⟨ψ₂, δ₂⟩ h₂ heq
    simp only [angularToNextSymplectic_apply, Prod.mk.injEq] at heq
    obtain ⟨hp, hφ⟩ := heq
    have h1 : ψ₁ = (ψ₁ + δ₁) - δ₁ := by ring
    have h2 : ψ₂ = (ψ₁ + δ₁) - δ₂ := by linarith
    have hfeq : fiberMomOut h (ψ₁ + δ₁) δ₁ = fiberMomOut h (ψ₁ + δ₁) δ₂ := by
      simp only [fiberMomOut, ← h1, ← h2, hp]
    have hδeq : δ₁ = δ₂ :=
      ((strictAntiOn_fiberMomOut hh hρ (ψ₁ + δ₁)).mono Ioo_subset_Icc_self).injOn h₁ h₂ hfeq
    exact Prod.ext (by linarith) hδeq
  · rintro ⟨p₁, φ₁⟩ hz
    have hp : p₁ ∈ fiberMomOut h φ₁ '' Ioo 0 Real.pi := by
      rw [image_Ioo_fiberMomOut hh hper hρ φ₁]
      exact hz
    rcases hp with ⟨δ, hδ, rfl⟩
    refine ⟨(φ₁ - δ, δ), hδ, ?_⟩
    simp [angularToNextSymplectic_apply, fiberMomOut]

/-- Inverse coordinate map $\Phi_h^{-1} : (p, \varphi) \mapsto (\psi, \delta)$ on
`Dynamics.billiardPhaseSpace`, recovering the unique incoming half-angle $\delta \in (0, \pi)$ and
midpoint $\psi = \varphi + \delta$ (and defaulting to $(z.2, 0)$ outside the phase space). -/
noncomputable def angularOfSymplectic (h : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  @dite _ (∃ δ ∈ Ioo 0 Real.pi, bmMomentumP (h (z.2 + δ)) (deriv h (z.2 + δ)) δ = z.1)
    (Classical.propDecidable _)
    (fun hmem ↦ (z.2 + Classical.choose hmem, Classical.choose hmem))
    (fun _ ↦ (z.2, 0))

lemma angularOfSymplectic_def (h : ℝ → ℝ) (z : ℝ × ℝ) :
    angularOfSymplectic h z =
      @dite _ (∃ δ ∈ Ioo 0 Real.pi, bmMomentumP (h (z.2 + δ)) (deriv h (z.2 + δ)) δ = z.1)
        (Classical.propDecidable _)
        (fun hmem ↦ (z.2 + Classical.choose hmem, Classical.choose hmem))
        (fun _ ↦ (z.2, 0)) :=
  rfl

/-- Inverse coordinate map $\Psi_h^{-1} : (p_1, \varphi_1) \mapsto (\psi, \delta)$ on
`Dynamics.billiardPhaseSpace`, recovering the unique outgoing half-angle $\delta \in (0, \pi)$ and
midpoint $\psi = \varphi_1 - \delta$ (and defaulting to $(z.2, 0)$ outside the phase space). -/
noncomputable def angularOfNextSymplectic (h : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  @dite _ (∃ δ ∈ Ioo 0 Real.pi, bmMomentumPPrime (h (z.2 - δ)) (deriv h (z.2 - δ)) δ = z.1)
    (Classical.propDecidable _)
    (fun hmem ↦ (z.2 - Classical.choose hmem, Classical.choose hmem))
    (fun _ ↦ (z.2, 0))

lemma angularOfNextSymplectic_def (h : ℝ → ℝ) (z : ℝ × ℝ) :
    angularOfNextSymplectic h z =
      @dite _ (∃ δ ∈ Ioo 0 Real.pi, bmMomentumPPrime (h (z.2 - δ)) (deriv h (z.2 - δ)) δ = z.1)
        (Classical.propDecidable _)
        (fun hmem ↦ (z.2 - Classical.choose hmem, Classical.choose hmem))
        (fun _ ↦ (z.2, 0)) :=
  rfl

/-- `Dynamics.angularOfSymplectic` maps `Dynamics.billiardPhaseSpace` into `Dynamics.angularStrip`
and is the right inverse of `Dynamics.angularToSymplectic`. -/
theorem angularToSymplectic_angularOfSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) :
    angularOfSymplectic h z ∈ angularStrip ∧
      angularToSymplectic h (angularOfSymplectic h z) = z := by
  have hex : ∃ δ ∈ Ioo 0 Real.pi, bmMomentumP (h (z.2 + δ)) (deriv h (z.2 + δ)) δ = z.1 := by
    have hp : z.1 ∈ fiberMomIn h z.2 '' Ioo 0 Real.pi := by
      rw [image_Ioo_fiberMomIn hh hρ z.2]
      exact hz
    rcases hp with ⟨δ, hδ, hfeq⟩
    exact ⟨δ, hδ, hfeq⟩
  rw [angularOfSymplectic_def, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hδ, hfeq⟩ := Classical.choose_spec hex
  refine ⟨hδ, ?_⟩
  ext
  · simp only [angularToSymplectic_apply]
    exact hfeq
  · simp only [angularToSymplectic_apply]
    ring

/-- Left-inverse identity `angularOfSymplectic h (angularToSymplectic h q) = q` on
`Dynamics.angularStrip`. -/
theorem angularOfSymplectic_angularToSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) {q : ℝ × ℝ} (hq : q ∈ angularStrip) :
    angularOfSymplectic h (angularToSymplectic h q) = q := by
  have hz : angularToSymplectic h q ∈ billiardPhaseSpace h :=
    mapsTo_angularToSymplectic hh hρ hq
  obtain ⟨hmem, hright⟩ := angularToSymplectic_angularOfSymplectic hh hρ hz
  exact (bijOn_angularToSymplectic hh hρ).injOn hmem hq hright

/-- `Dynamics.angularOfNextSymplectic` maps `Dynamics.billiardPhaseSpace` into
`Dynamics.angularStrip` and is the right inverse of `Dynamics.angularToNextSymplectic`. -/
theorem angularToNextSymplectic_angularOfNextSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) :
    angularOfNextSymplectic h z ∈ angularStrip ∧
      angularToNextSymplectic h (angularOfNextSymplectic h z) = z := by
  have hex : ∃ δ ∈ Ioo 0 Real.pi, bmMomentumPPrime (h (z.2 - δ)) (deriv h (z.2 - δ)) δ = z.1 := by
    have hp : z.1 ∈ fiberMomOut h z.2 '' Ioo 0 Real.pi := by
      rw [image_Ioo_fiberMomOut hh hper hρ z.2]
      exact hz
    rcases hp with ⟨δ, hδ, hfeq⟩
    exact ⟨δ, hδ, hfeq⟩
  rw [angularOfNextSymplectic_def, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hδ, hfeq⟩ := Classical.choose_spec hex
  refine ⟨hδ, ?_⟩
  ext
  · simp only [angularToNextSymplectic_apply]
    exact hfeq
  · simp only [angularToNextSymplectic_apply]
    ring

/-- Left-inverse identity `angularOfNextSymplectic h (angularToNextSymplectic h q) = q` on
`Dynamics.angularStrip`. -/
theorem angularOfNextSymplectic_angularToNextSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {q : ℝ × ℝ} (hq : q ∈ angularStrip) :
    angularOfNextSymplectic h (angularToNextSymplectic h q) = q := by
  have hz : angularToNextSymplectic h q ∈ billiardPhaseSpace h :=
    mapsTo_angularToNextSymplectic hh hper hρ hq
  obtain ⟨hmem, hright⟩ := angularToNextSymplectic_angularOfNextSymplectic hh hper hρ hz
  exact (bijOn_angularToNextSymplectic hh hper hρ).injOn hmem hq hright

/-- The forward planar Birkhoff billiard twist map $T_h = \Psi_h \circ \Phi_h^{-1}$ in symplectic
line coordinates $(p, \varphi) \in \mathbb{R} \times \mathbb{R}$. -/
noncomputable def billiardMap (h : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  angularToNextSymplectic h (angularOfSymplectic h z)

lemma billiardMap_def (h : ℝ → ℝ) (z : ℝ × ℝ) :
    billiardMap h z = angularToNextSymplectic h (angularOfSymplectic h z) :=
  rfl

@[simp, grind =]
lemma billiardMap_apply (h : ℝ → ℝ) (z : ℝ × ℝ) :
    billiardMap h z = angularToNextSymplectic h (angularOfSymplectic h z) :=
  rfl

/-- The backward planar Birkhoff billiard map $T_h^{-1} = \Phi_h \circ \Psi_h^{-1}$ in symplectic
line coordinates $(p, \varphi) \in \mathbb{R} \times \mathbb{R}$. -/
noncomputable def billiardMapInv (h : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  angularToSymplectic h (angularOfNextSymplectic h z)

lemma billiardMapInv_def (h : ℝ → ℝ) (z : ℝ × ℝ) :
    billiardMapInv h z = angularToSymplectic h (angularOfNextSymplectic h z) :=
  rfl

@[simp, grind =]
lemma billiardMapInv_apply (h : ℝ → ℝ) (z : ℝ × ℝ) :
    billiardMapInv h z = angularToSymplectic h (angularOfNextSymplectic h z) :=
  rfl

/-- Conjugacy identity `billiardMap h (angularToSymplectic h q) = angularToNextSymplectic h q` on
`Dynamics.angularStrip`. -/
theorem billiardMap_angularToSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) {q : ℝ × ℝ} (hq : q ∈ angularStrip) :
    billiardMap h (angularToSymplectic h q) = angularToNextSymplectic h q := by
  rw [billiardMap_apply, angularOfSymplectic_angularToSymplectic hh hρ hq]

/-- Left-inverse identity `billiardMapInv h (billiardMap h z) = z` on
`Dynamics.billiardPhaseSpace`. -/
theorem billiardMapInv_billiardMap {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) :
    billiardMapInv h (billiardMap h z) = z := by
  obtain ⟨hq, hright⟩ := angularToSymplectic_angularOfSymplectic hh hρ hz
  rw [billiardMap_apply, billiardMapInv_apply,
    angularOfNextSymplectic_angularToNextSymplectic hh hper hρ hq, hright]

/-- Right-inverse identity `billiardMap h (billiardMapInv h z) = z` on
`Dynamics.billiardPhaseSpace`. -/
theorem billiardMap_billiardMapInv {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) :
    billiardMap h (billiardMapInv h z) = z := by
  obtain ⟨hq, hright⟩ := angularToNextSymplectic_angularOfNextSymplectic hh hper hρ hz
  rw [billiardMapInv_apply, billiardMap_apply,
    angularOfSymplectic_angularToSymplectic hh hρ hq, hright]

/-- `Dynamics.billiardMap` maps `Dynamics.billiardPhaseSpace` bijectively onto itself. -/
theorem bijOn_billiardMap {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    BijOn (billiardMap h) (billiardPhaseSpace h) (billiardPhaseSpace h) := by
  refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun z hz ↦ ?_⟩
  · exact mapsTo_angularToNextSymplectic hh hper hρ
      (angularToSymplectic_angularOfSymplectic hh hρ hz).1
  · have h1 := congrArg (billiardMapInv h) heq
    rwa [billiardMapInv_billiardMap hh hper hρ hz₁,
      billiardMapInv_billiardMap hh hper hρ hz₂] at h1
  · refine ⟨billiardMapInv h z, ?_, billiardMap_billiardMapInv hh hper hρ hz⟩
    exact mapsTo_angularToSymplectic hh hρ
      (angularToNextSymplectic_angularOfNextSymplectic hh hper hρ hz).1

/-- `Dynamics.billiardMapInv` maps `Dynamics.billiardPhaseSpace` bijectively onto itself. -/
theorem bijOn_billiardMapInv {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    BijOn (billiardMapInv h) (billiardPhaseSpace h) (billiardPhaseSpace h) := by
  refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun z hz ↦ ?_⟩
  · exact mapsTo_angularToSymplectic hh hρ
      (angularToNextSymplectic_angularOfNextSymplectic hh hper hρ hz).1
  · have h1 := congrArg (billiardMap h) heq
    rwa [billiardMap_billiardMapInv hh hper hρ hz₁,
      billiardMap_billiardMapInv hh hper hρ hz₂] at h1
  · refine ⟨billiardMap h z, (bijOn_billiardMap hh hper hρ).mapsTo hz,
      billiardMapInv_billiardMap hh hper hρ hz⟩

/-- Generating-function characterization of `Dynamics.billiardMap`: for $z = (p, \varphi)$ in
`Dynamics.billiardPhaseSpace` and $(p_1, \varphi_1) = T_h(z)$, one has
$\varphi_1 - \varphi \in (0, 2\pi)$, $p = -\partial_\varphi S(\varphi, \varphi_1)$, and
$p_1 = \partial_{\varphi_1} S(\varphi, \varphi_1)$. -/
theorem billiardMap_generating_relations {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) :
    (billiardMap h z).2 - z.2 ∈ Ioo 0 (2 * Real.pi) ∧
      z.1 = -deriv (fun u ↦ bialyMironovGenFunc h u (billiardMap h z).2) z.2 ∧
      (billiardMap h z).1 = deriv (fun u ↦ bialyMironovGenFunc h z.2 u) (billiardMap h z).2 := by
  set q := angularOfSymplectic h z
  obtain ⟨hq, hqz⟩ := angularToSymplectic_angularOfSymplectic hh hρ hz
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hφ : z.2 = q.1 - q.2 := by
    simpa [angularToSymplectic_apply] using (congrArg Prod.snd hqz).symm
  have hp : z.1 = bmMomentumP (h q.1) (deriv h q.1) q.2 := by
    simpa [angularToSymplectic_apply] using (congrArg Prod.fst hqz).symm
  have hφ₁ : (billiardMap h z).2 = q.1 + q.2 := rfl
  have hp₁ : (billiardMap h z).1 = bmMomentumPPrime (h q.1) (deriv h q.1) q.2 := rfl
  have hpsi : bmPsi z.2 (billiardMap h z).2 = q.1 := by
    rw [bmPsi_apply, hφ, hφ₁]; ring
  have hdel : bmDelta z.2 (billiardMap h z).2 = q.2 := by
    rw [bmDelta_apply, hφ, hφ₁]; ring
  refine ⟨⟨by linarith [hq.1, hφ, hφ₁], by linarith [hq.2, hφ, hφ₁]⟩, ?_, ?_⟩
  · rw [deriv_fst_bialyMironovGenFunc hh1, hpsi, hdel, neg_neg, hp]
  · rw [deriv_snd_bialyMironovGenFunc hh1, hpsi, hdel, hp₁]

private lemma periodic_deriv_two_pi {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hper : Periodic h (2 * Real.pi)) : Periodic (deriv h) (2 * Real.pi) := by
  intro x
  have hd : HasDerivAt (fun u : ℝ ↦ h (u + 2 * Real.pi)) (deriv h (x + 2 * Real.pi)) x :=
    (((hh.differentiable one_ne_zero) (x + 2 * Real.pi)).hasDerivAt).comp_add_const x (2 * Real.pi)
  have hfun : (fun u : ℝ ↦ h (u + 2 * Real.pi)) = h := funext hper
  rw [hfun] at hd
  exact hd.unique ((hh.differentiable one_ne_zero) x).hasDerivAt

/-- $2\pi$-periodicity of membership in `Dynamics.billiardPhaseSpace`. -/
theorem mem_billiardPhaseSpace_add_two_pi {h : ℝ → ℝ} (hper : Periodic h (2 * Real.pi))
    (p φ : ℝ) :
    (p, φ + 2 * Real.pi) ∈ billiardPhaseSpace h ↔ (p, φ) ∈ billiardPhaseSpace h := by
  have h1 : h (φ + 2 * Real.pi + Real.pi) = h (φ + Real.pi) := by
    have heq : φ + 2 * Real.pi + Real.pi = (φ + Real.pi) + 2 * Real.pi := by ring
    rw [heq, hper (φ + Real.pi)]
  simp [mem_billiardPhaseSpace_iff, h1, hper φ]

/-- Exact $2\pi$-equivariance of `Dynamics.billiardMap`:
$T_h(p, \varphi + 2\pi) = ((T_h(p, \varphi))_1, (T_h(p, \varphi))_2 + 2\pi)$. -/
theorem billiardMap_add_two_pi {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hper : Periodic h (2 * Real.pi)) (p φ : ℝ) :
    billiardMap h (p, φ + 2 * Real.pi) =
      ((billiardMap h (p, φ)).1, (billiardMap h (p, φ)).2 + 2 * Real.pi) := by
  have hdper : Periodic (deriv h) (2 * Real.pi) := periodic_deriv_two_pi hh hper
  have hpred : (fun δ : ℝ ↦ δ ∈ Ioo 0 Real.pi ∧
      bmMomentumP (h (φ + 2 * Real.pi + δ)) (deriv h (φ + 2 * Real.pi + δ)) δ = p) =
      (fun δ : ℝ ↦ δ ∈ Ioo 0 Real.pi ∧
        bmMomentumP (h (φ + δ)) (deriv h (φ + δ)) δ = p) := by
    ext δ
    have heq : φ + 2 * Real.pi + δ = (φ + δ) + 2 * Real.pi := by ring
    rw [heq, hper (φ + δ), hdper (φ + δ)]
  have hang : angularOfSymplectic h (p, φ + 2 * Real.pi) =
      ((angularOfSymplectic h (p, φ)).1 + 2 * Real.pi, (angularOfSymplectic h (p, φ)).2) := by
    rw [angularOfSymplectic_def, angularOfSymplectic_def]
    dsimp only
    have hcongr : (∃ δ, δ ∈ Ioo 0 Real.pi ∧
        bmMomentumP (h (φ + 2 * Real.pi + δ)) (deriv h (φ + 2 * Real.pi + δ)) δ = p) ↔
        (∃ δ, δ ∈ Ioo 0 Real.pi ∧
          bmMomentumP (h (φ + δ)) (deriv h (φ + δ)) δ = p) := by
      simp_rw [hpred]
    by_cases hex : ∃ δ, δ ∈ Ioo 0 Real.pi ∧
        bmMomentumP (h (φ + δ)) (deriv h (φ + δ)) δ = p
    · have hex' := hcongr.mpr hex
      rw [dite_eq_left_of_eq_true (eq_true hex'), dite_eq_left_of_eq_true (eq_true hex)]
      have hchoose : Classical.choose hex' = Classical.choose hex := by
        simp_rw [hpred]
      rw [hchoose]
      ext
      · dsimp only; ring
      · rfl
    · have hex' : ¬ ∃ δ, δ ∈ Ioo 0 Real.pi ∧
          bmMomentumP (h (φ + 2 * Real.pi + δ)) (deriv h (φ + 2 * Real.pi + δ)) δ = p :=
        fun h1 ↦ hex (hcongr.mp h1)
      rw [dite_eq_right_of_eq_false (eq_false hex'), dite_eq_right_of_eq_false (eq_false hex)]
  rw [billiardMap_apply, hang, angularToNextSymplectic_apply, billiardMap_apply,
    angularToNextSymplectic_apply, hper, hdper]
  ext
  · rfl
  · dsimp only; ring

/-- Exact $2\pi$-equivariance of `Dynamics.billiardMapInv`. -/
theorem billiardMapInv_add_two_pi {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hper : Periodic h (2 * Real.pi)) (p φ : ℝ) :
    billiardMapInv h (p, φ + 2 * Real.pi) =
      ((billiardMapInv h (p, φ)).1, (billiardMapInv h (p, φ)).2 + 2 * Real.pi) := by
  have hdper : Periodic (deriv h) (2 * Real.pi) := periodic_deriv_two_pi hh hper
  have hpred : (fun δ : ℝ ↦ δ ∈ Ioo 0 Real.pi ∧
      bmMomentumPPrime (h (φ + 2 * Real.pi - δ)) (deriv h (φ + 2 * Real.pi - δ)) δ = p) =
      (fun δ : ℝ ↦ δ ∈ Ioo 0 Real.pi ∧
        bmMomentumPPrime (h (φ - δ)) (deriv h (φ - δ)) δ = p) := by
    ext δ
    have heq : φ + 2 * Real.pi - δ = (φ - δ) + 2 * Real.pi := by ring
    rw [heq, hper (φ - δ), hdper (φ - δ)]
  have hang : angularOfNextSymplectic h (p, φ + 2 * Real.pi) =
      ((angularOfNextSymplectic h (p, φ)).1 + 2 * Real.pi,
        (angularOfNextSymplectic h (p, φ)).2) := by
    rw [angularOfNextSymplectic_def, angularOfNextSymplectic_def]
    dsimp only
    have hcongr : (∃ δ, δ ∈ Ioo 0 Real.pi ∧
        bmMomentumPPrime (h (φ + 2 * Real.pi - δ)) (deriv h (φ + 2 * Real.pi - δ)) δ = p) ↔
        (∃ δ, δ ∈ Ioo 0 Real.pi ∧
          bmMomentumPPrime (h (φ - δ)) (deriv h (φ - δ)) δ = p) := by
      simp_rw [hpred]
    by_cases hex : ∃ δ, δ ∈ Ioo 0 Real.pi ∧
        bmMomentumPPrime (h (φ - δ)) (deriv h (φ - δ)) δ = p
    · have hex' := hcongr.mpr hex
      rw [dite_eq_left_of_eq_true (eq_true hex'), dite_eq_left_of_eq_true (eq_true hex)]
      have hchoose : Classical.choose hex' = Classical.choose hex := by
        simp_rw [hpred]
      rw [hchoose]
      ext
      · dsimp only; ring
      · rfl
    · have hex' : ¬ ∃ δ, δ ∈ Ioo 0 Real.pi ∧
          bmMomentumPPrime (h (φ + 2 * Real.pi - δ)) (deriv h (φ + 2 * Real.pi - δ)) δ = p :=
        fun h1 ↦ hex (hcongr.mp h1)
      rw [dite_eq_right_of_eq_false (eq_false hex'), dite_eq_right_of_eq_false (eq_false hex)]
  rw [billiardMapInv_apply, hang, angularToSymplectic_apply, billiardMapInv_apply,
    angularToSymplectic_apply, hper, hdper]
  ext
  · rfl
  · dsimp only; ring

/-- Time-reversal map $I(p, \varphi) = (-p, \varphi + \pi)$ reversing the orientation of an oriented
line on the universal cover $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def billiardTimeReversal (z : ℝ × ℝ) : ℝ × ℝ :=
  (-z.1, z.2 + Real.pi)

lemma billiardTimeReversal_def (z : ℝ × ℝ) :
    billiardTimeReversal z = (-z.1, z.2 + Real.pi) :=
  rfl

@[simp, grind =]
lemma billiardTimeReversal_apply (z : ℝ × ℝ) :
    billiardTimeReversal z = (-z.1, z.2 + Real.pi) :=
  rfl

/-- Time-reversal conjugacy on the universal cover:
$I(T_h(z)) = ((T_h^{-1}(I(z)))_1, (T_h^{-1}(I(z)))_2 + 2\pi)$ for every
$z \in \text{billiardPhaseSpace } h$. -/
theorem billiardTimeReversal_billiardMap {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) :
    billiardTimeReversal (billiardMap h z) =
      ((billiardMapInv h (billiardTimeReversal z)).1,
        (billiardMapInv h (billiardTimeReversal z)).2 + 2 * Real.pi) := by
  set q := angularOfSymplectic h z
  obtain ⟨hq, hqz⟩ := angularToSymplectic_angularOfSymplectic hh hρ hz
  set q' : ℝ × ℝ := (q.1, Real.pi - q.2)
  have hq' : q' ∈ angularStrip := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hpsi_eq : angularToNextSymplectic h q' = billiardTimeReversal z := by
    rw [← hqz]
    ext
    · simp only [angularToNextSymplectic_apply, billiardTimeReversal_apply,
        angularToSymplectic_apply, bmMomentumPPrime_apply, bmMomentumP_apply, q',
        Real.cos_pi_sub, Real.sin_pi_sub]
      ring
    · simp only [angularToNextSymplectic_apply, billiardTimeReversal_apply,
        angularToSymplectic_apply, q']
      ring
  rw [← hpsi_eq, billiardMapInv_apply,
    angularOfNextSymplectic_angularToNextSymplectic hh hper hρ hq', billiardMap_apply]
  ext
  · simp only [billiardTimeReversal_apply, angularToNextSymplectic_apply,
      angularToSymplectic_apply, bmMomentumPPrime_apply, bmMomentumP_apply, q',
      Real.cos_pi_sub, Real.sin_pi_sub]
    ring
  · simp only [billiardTimeReversal_apply, angularToNextSymplectic_apply,
      angularToSymplectic_apply, q', q]
    ring

/-! ### Part 1C: `C¹` diffeomorphism regularity, Jacobian determinants, and area preservation -/

/-- Explicit continuous linear derivative of `Dynamics.angularToSymplectic` at
$q = (\psi, \delta)$. -/
noncomputable def angularToSymplecticFDeriv (h : ℝ → ℝ) (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((deriv h q.1 * Real.cos q.2 - deriv (deriv h) q.1 * Real.sin q.2) • fst ℝ ℝ ℝ +
    (-h q.1 * Real.sin q.2 - deriv h q.1 * Real.cos q.2) • snd ℝ ℝ ℝ).prod
    (fst ℝ ℝ ℝ - snd ℝ ℝ ℝ)

/-- Explicit continuous linear derivative of `Dynamics.angularToNextSymplectic` at
$q = (\psi, \delta)$. -/
noncomputable def angularToNextSymplecticFDeriv (h : ℝ → ℝ) (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((deriv h q.1 * Real.cos q.2 + deriv (deriv h) q.1 * Real.sin q.2) • fst ℝ ℝ ℝ +
    (-h q.1 * Real.sin q.2 + deriv h q.1 * Real.cos q.2) • snd ℝ ℝ ℝ).prod
    (fst ℝ ℝ ℝ + snd ℝ ℝ ℝ)

/-- Global $C^1$ smoothness of `Dynamics.angularToSymplectic` when $h$ is $C^2$. -/
theorem contDiff_angularToSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (angularToSymplectic h) := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hdh1 : ContDiff ℝ 1 (deriv h) := contDiff_one_deriv_of_contDiff_two hh
  have heq : angularToSymplectic h = fun q : ℝ × ℝ ↦
      (h q.1 * Real.cos q.2 - deriv h q.1 * Real.sin q.2, q.1 - q.2) :=
    funext fun q ↦ rfl
  rw [heq]
  fun_prop

/-- Global $C^1$ smoothness of `Dynamics.angularToNextSymplectic` when $h$ is $C^2$. -/
theorem contDiff_angularToNextSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (angularToNextSymplectic h) := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hdh1 : ContDiff ℝ 1 (deriv h) := contDiff_one_deriv_of_contDiff_two hh
  have heq : angularToNextSymplectic h = fun q : ℝ × ℝ ↦
      (h q.1 * Real.cos q.2 + deriv h q.1 * Real.sin q.2, q.1 + q.2) :=
    funext fun q ↦ rfl
  rw [heq]
  fun_prop

/-- Exact Fréchet derivative of `Dynamics.angularToSymplectic` at $q = (\psi, \delta)$. -/
theorem hasFDerivAt_angularToSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (q : ℝ × ℝ) :
    HasFDerivAt (angularToSymplectic h) (angularToSymplecticFDeriv h q) q := by
  obtain ⟨hd0, hd1⟩ := hasDerivAt_deriv_of_contDiff_two hh q.1
  have hh_f : HasFDerivAt (fun w : ℝ × ℝ ↦ h w.1) (deriv h q.1 • fst ℝ ℝ ℝ) q :=
    hd0.comp_hasFDerivAt q hasFDerivAt_fst
  have hdh_f : HasFDerivAt (fun w : ℝ × ℝ ↦ deriv h w.1) (deriv (deriv h) q.1 • fst ℝ ℝ ℝ) q :=
    hd1.comp_hasFDerivAt q hasFDerivAt_fst
  have hcos_f : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.cos w.2) ((-Real.sin q.2) • snd ℝ ℝ ℝ) q :=
    (Real.hasDerivAt_cos q.2).comp_hasFDerivAt q hasFDerivAt_snd
  have hsin_f : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.sin w.2) (Real.cos q.2 • snd ℝ ℝ ℝ) q :=
    (Real.hasDerivAt_sin q.2).comp_hasFDerivAt q hasFDerivAt_snd
  have hp := ((hh_f.mul hcos_f).sub (hdh_f.mul hsin_f)).prodMk (hasFDerivAt_fst.sub hasFDerivAt_snd)
  refine hp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_
  · simp [angularToSymplecticFDeriv]; ring
  · simp [angularToSymplecticFDeriv]

/-- Exact Fréchet derivative of `Dynamics.angularToNextSymplectic` at $q = (\psi, \delta)$. -/
theorem hasFDerivAt_angularToNextSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (q : ℝ × ℝ) :
    HasFDerivAt (angularToNextSymplectic h) (angularToNextSymplecticFDeriv h q) q := by
  obtain ⟨hd0, hd1⟩ := hasDerivAt_deriv_of_contDiff_two hh q.1
  have hh_f : HasFDerivAt (fun w : ℝ × ℝ ↦ h w.1) (deriv h q.1 • fst ℝ ℝ ℝ) q :=
    hd0.comp_hasFDerivAt q hasFDerivAt_fst
  have hdh_f : HasFDerivAt (fun w : ℝ × ℝ ↦ deriv h w.1) (deriv (deriv h) q.1 • fst ℝ ℝ ℝ) q :=
    hd1.comp_hasFDerivAt q hasFDerivAt_fst
  have hcos_f : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.cos w.2) ((-Real.sin q.2) • snd ℝ ℝ ℝ) q :=
    (Real.hasDerivAt_cos q.2).comp_hasFDerivAt q hasFDerivAt_snd
  have hsin_f : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.sin w.2) (Real.cos q.2 • snd ℝ ℝ ℝ) q :=
    (Real.hasDerivAt_sin q.2).comp_hasFDerivAt q hasFDerivAt_snd
  have hp := ((hh_f.mul hcos_f).add (hdh_f.mul hsin_f)).prodMk (hasFDerivAt_fst.add hasFDerivAt_snd)
  refine hp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_
  · simp [angularToNextSymplecticFDeriv]; ring
  · simp [angularToNextSymplecticFDeriv]

private lemma det_prod_clm (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = (1, 0) := by
    simp [b, LinearEquiv.finTwoArrow, Pi.basisFun_apply]
  have hb1 : b 1 = (0, 1) := by
    simp [b, LinearEquiv.finTwoArrow, Pi.basisFun_apply]
  have hrepr : ∀ v : ℝ × ℝ, (b.repr v) 0 = v.1 ∧ (b.repr v) 1 = v.2 := by
    intro v
    constructor <;> simp [b, LinearEquiv.finTwoArrow]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb0, hb1,
    (hrepr (L (1, 0))).1, (hrepr (L (1, 0))).2, (hrepr (L (0, 1))).1, (hrepr (L (0, 1))).2]

/-- Exact Jacobian determinant $\det D\Phi_h(\psi, \delta) = (h(\psi) + h''(\psi)) \sin \delta$ of
`Dynamics.angularToSymplectic`. -/
theorem det_angularToSymplecticFDeriv (h : ℝ → ℝ) (q : ℝ × ℝ) :
    (angularToSymplecticFDeriv h q).det =
      (h q.1 + deriv (deriv h) q.1) * Real.sin q.2 := by
  rw [det_prod_clm]
  simp only [angularToSymplecticFDeriv, ContinuousLinearMap.prod_apply, add_apply, sub_apply,
    smul_apply, coe_fst', coe_snd', smul_eq_mul]
  ring

/-- Exact Jacobian determinant $\det D\Psi_h(\psi, \delta) = (h(\psi) + h''(\psi)) \sin \delta$ of
`Dynamics.angularToNextSymplectic`. -/
theorem det_angularToNextSymplecticFDeriv (h : ℝ → ℝ) (q : ℝ × ℝ) :
    (angularToNextSymplecticFDeriv h q).det =
      (h q.1 + deriv (deriv h) q.1) * Real.sin q.2 := by
  rw [det_prod_clm]
  simp only [angularToNextSymplecticFDeriv, ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, coe_fst', coe_snd', smul_eq_mul]
  ring

/-- Joint $C^1$ regularity of `Dynamics.angularOfSymplectic` on `Dynamics.billiardPhaseSpace` via
`TauCeti`'s joint implicit function theorem. -/
theorem contDiffOn_angularOfSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    ContDiffOn ℝ 1 (angularOfSymplectic h) (billiardPhaseSpace h) := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hdh1 : ContDiff ℝ 1 (deriv h) := contDiff_one_deriv_of_contDiff_two hh
  rw [(isOpen_billiardPhaseSpace hh1.continuous).contDiffOn_iff]
  intro z hz
  obtain ⟨hq, hqz⟩ := angularToSymplectic_angularOfSymplectic hh hρ hz
  set F : ℝ × ℝ → ℝ := fun u ↦ fiberMomIn h u.1 u.2
  have hF1 : ContDiff ℝ 1 F := by
    have heq : F = fun u : ℝ × ℝ ↦
        h (u.1 + u.2) * Real.cos u.2 - deriv h (u.1 + u.2) * Real.sin u.2 :=
      funext fun u ↦ rfl
    rw [heq]
    fun_prop
  set u₀ : ℝ × ℝ := (z.2, (angularOfSymplectic h z).2)
  have hu₀_cd : ContDiffAt ℝ 1 F u₀ := hF1.contDiffAt
  have dfu : HasStrictFDerivAt F (fderiv ℝ F u₀) u₀ := hu₀_cd.hasStrictFDerivAt_fderiv one_ne_zero
  have hslice := TauCeti.hasDerivAt_slice_right (hF1.differentiable one_ne_zero u₀)
  have hval : (fderiv ℝ F u₀ ∘L inr ℝ ℝ ℝ) 1 =
      -(h (u₀.1 + u₀.2) + deriv (deriv h) (u₀.1 + u₀.2)) * Real.sin u₀.2 := by
    have huq := hslice.unique (hasDerivAt_fiberMomIn hh u₀.1 u₀.2)
    simpa using huq
  have hne : (fderiv ℝ F u₀ ∘L inr ℝ ℝ ℝ) 1 ≠ 0 := by
    rw [hval]
    have hsin : 0 < Real.sin u₀.2 := Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2
    have hpos : 0 < (h (u₀.1 + u₀.2) + deriv (deriv h) (u₀.1 + u₀.2)) * Real.sin u₀.2 :=
      mul_pos (hρ _) hsin
    linarith
  have if₂u : (fderiv ℝ F u₀ ∘L inr ℝ ℝ ℝ).IsInvertible :=
    ⟨Units.mk0 _ hne • ContinuousLinearEquiv.refl ℝ ℝ,
      ContinuousLinearMap.ext_ring (by simp)⟩
  have hFu₀ : (u₀.1, F u₀) = (z.2, z.1) := by
    ext
    · rfl
    · have h1 : angularOfSymplectic h z = (z.2 + u₀.2, u₀.2) := by
        have h2 : z.2 = (angularOfSymplectic h z).1 - (angularOfSymplectic h z).2 := by
          simpa [angularToSymplectic_apply] using (congrArg Prod.snd hqz).symm
        ext
        · simp [u₀]; linarith
        · rfl
      have hp := congrArg Prod.fst hqz
      rw [h1, angularToSymplectic_apply] at hp
      exact hp
  have hv_nhds : {v : ℝ × ℝ | v.2 ∈ Ioo 0 Real.pi} ∈ 𝓝 u₀ :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds hq
  have hev_left : ∀ᶠ v in 𝓝 u₀, (angularOfSymplectic h (F v, v.1)).2 = v.2 := by
    filter_upwards [hv_nhds] with v hv
    have hq_v : (v.1 + v.2, v.2) ∈ angularStrip := hv
    have heq_z : angularToSymplectic h (v.1 + v.2, v.2) = (F v, v.1) := by
      ext <;> simp [angularToSymplectic_apply, F, fiberMomIn]
    rw [← heq_z, angularOfSymplectic_angularToSymplectic hh hρ hq_v]
  have hev_imp := dfu.eventuallyEq_jointImplicitFunctionOfProdDomain if₂u
    (φ := fun p : ℝ × ℝ ↦ (angularOfSymplectic h (p.2, p.1)).2) hev_left
  have hcd_imp := dfu.contDiffAt_jointImplicitFunctionOfProdDomain if₂u hu₀_cd
  rw [hFu₀] at hev_imp hcd_imp
  have hcd_δ_swap : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ (angularOfSymplectic h (p.2, p.1)).2)
      (z.2, z.1) := hcd_imp.congr_of_eventuallyEq hev_imp
  have hcd_δ : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ (angularOfSymplectic h w).2) z := by
    have hcomp : ContDiffAt ℝ 1
        ((fun p : ℝ × ℝ ↦ (angularOfSymplectic h (p.2, p.1)).2) ∘ fun w : ℝ × ℝ ↦ (w.2, w.1))
        z :=
      hcd_δ_swap.comp z (contDiff_snd.prodMk contDiff_fst).contDiffAt
    simpa [Function.comp_def] using hcomp
  have hcd_pair : ContDiffAt ℝ 1
      (fun w : ℝ × ℝ ↦ (w.2 + (angularOfSymplectic h w).2, (angularOfSymplectic h w).2)) z :=
    (contDiffAt_snd.add hcd_δ).prodMk hcd_δ
  refine hcd_pair.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_billiardPhaseSpace hh1.continuous).mem_nhds hz] with w hw
  obtain ⟨_, hwz⟩ := angularToSymplectic_angularOfSymplectic hh hρ hw
  have hw2 : w.2 = (angularOfSymplectic h w).1 - (angularOfSymplectic h w).2 := by
    simpa [angularToSymplectic_apply] using (congrArg Prod.snd hwz).symm
  ext
  · simp; linarith
  · rfl

/-- Joint $C^1$ regularity of `Dynamics.angularOfNextSymplectic` on
`Dynamics.billiardPhaseSpace`. -/
theorem contDiffOn_angularOfNextSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    ContDiffOn ℝ 1 (angularOfNextSymplectic h) (billiardPhaseSpace h) := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hdh1 : ContDiff ℝ 1 (deriv h) := contDiff_one_deriv_of_contDiff_two hh
  rw [(isOpen_billiardPhaseSpace hh1.continuous).contDiffOn_iff]
  intro z hz
  obtain ⟨hq, hqz⟩ := angularToNextSymplectic_angularOfNextSymplectic hh hper hρ hz
  set G : ℝ × ℝ → ℝ := fun u ↦ fiberMomOut h u.1 u.2
  have hG1 : ContDiff ℝ 1 G := by
    have heq : G = fun u : ℝ × ℝ ↦
        h (u.1 - u.2) * Real.cos u.2 + deriv h (u.1 - u.2) * Real.sin u.2 :=
      funext fun u ↦ rfl
    rw [heq]
    fun_prop
  set u₀ : ℝ × ℝ := (z.2, (angularOfNextSymplectic h z).2)
  have hu₀_cd : ContDiffAt ℝ 1 G u₀ := hG1.contDiffAt
  have dfu : HasStrictFDerivAt G (fderiv ℝ G u₀) u₀ := hu₀_cd.hasStrictFDerivAt_fderiv one_ne_zero
  have hslice := TauCeti.hasDerivAt_slice_right (hG1.differentiable one_ne_zero u₀)
  have hval : (fderiv ℝ G u₀ ∘L inr ℝ ℝ ℝ) 1 =
      -(h (u₀.1 - u₀.2) + deriv (deriv h) (u₀.1 - u₀.2)) * Real.sin u₀.2 := by
    have huq := hslice.unique (hasDerivAt_fiberMomOut hh u₀.1 u₀.2)
    simpa using huq
  have hne : (fderiv ℝ G u₀ ∘L inr ℝ ℝ ℝ) 1 ≠ 0 := by
    rw [hval]
    have hsin : 0 < Real.sin u₀.2 := Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2
    have hpos : 0 < (h (u₀.1 - u₀.2) + deriv (deriv h) (u₀.1 - u₀.2)) * Real.sin u₀.2 :=
      mul_pos (hρ _) hsin
    linarith
  have if₂u : (fderiv ℝ G u₀ ∘L inr ℝ ℝ ℝ).IsInvertible :=
    ⟨Units.mk0 _ hne • ContinuousLinearEquiv.refl ℝ ℝ,
      ContinuousLinearMap.ext_ring (by simp)⟩
  have hGu₀ : (u₀.1, G u₀) = (z.2, z.1) := by
    ext
    · rfl
    · have h1 : angularOfNextSymplectic h z = (z.2 - u₀.2, u₀.2) := by
        have h2 : z.2 = (angularOfNextSymplectic h z).1 + (angularOfNextSymplectic h z).2 := by
          simpa [angularToNextSymplectic_apply] using (congrArg Prod.snd hqz).symm
        ext
        · simp [u₀]; linarith
        · rfl
      have hp := congrArg Prod.fst hqz
      rw [h1, angularToNextSymplectic_apply] at hp
      exact hp
  have hv_nhds : {v : ℝ × ℝ | v.2 ∈ Ioo 0 Real.pi} ∈ 𝓝 u₀ :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds hq
  have hev_left : ∀ᶠ v in 𝓝 u₀, (angularOfNextSymplectic h (G v, v.1)).2 = v.2 := by
    filter_upwards [hv_nhds] with v hv
    have hq_v : (v.1 - v.2, v.2) ∈ angularStrip := hv
    have heq_z : angularToNextSymplectic h (v.1 - v.2, v.2) = (G v, v.1) := by
      ext <;> simp [angularToNextSymplectic_apply, G, fiberMomOut]
    rw [← heq_z, angularOfNextSymplectic_angularToNextSymplectic hh hper hρ hq_v]
  have hev_imp := dfu.eventuallyEq_jointImplicitFunctionOfProdDomain if₂u
    (φ := fun p : ℝ × ℝ ↦ (angularOfNextSymplectic h (p.2, p.1)).2) hev_left
  have hcd_imp := dfu.contDiffAt_jointImplicitFunctionOfProdDomain if₂u hu₀_cd
  rw [hGu₀] at hev_imp hcd_imp
  have hcd_δ_swap : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ (angularOfNextSymplectic h (p.2, p.1)).2)
      (z.2, z.1) := hcd_imp.congr_of_eventuallyEq hev_imp
  have hcd_δ : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ (angularOfNextSymplectic h w).2) z := by
    have hcomp : ContDiffAt ℝ 1
        ((fun p : ℝ × ℝ ↦ (angularOfNextSymplectic h (p.2, p.1)).2) ∘
          fun w : ℝ × ℝ ↦ (w.2, w.1)) z :=
      hcd_δ_swap.comp z (contDiff_snd.prodMk contDiff_fst).contDiffAt
    simpa [Function.comp_def] using hcomp
  have hcd_pair : ContDiffAt ℝ 1
      (fun w : ℝ × ℝ ↦ (w.2 - (angularOfNextSymplectic h w).2,
        (angularOfNextSymplectic h w).2)) z :=
    (contDiffAt_snd.sub hcd_δ).prodMk hcd_δ
  refine hcd_pair.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_billiardPhaseSpace hh1.continuous).mem_nhds hz] with w hw
  obtain ⟨_, hwz⟩ := angularToNextSymplectic_angularOfNextSymplectic hh hper hρ hw
  have hw2 : w.2 = (angularOfNextSymplectic h w).1 + (angularOfNextSymplectic h w).2 := by
    simpa [angularToNextSymplectic_apply] using (congrArg Prod.snd hwz).symm
  ext
  · simp; linarith
  · rfl

/-- $C^1$ smoothness of `Dynamics.billiardMap` on `Dynamics.billiardPhaseSpace`. -/
theorem contDiffOn_billiardMap {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    ContDiffOn ℝ 1 (billiardMap h) (billiardPhaseSpace h) :=
  (contDiff_angularToNextSymplectic hh).comp_contDiffOn (contDiffOn_angularOfSymplectic hh hρ)

/-- $C^1$ smoothness of `Dynamics.billiardMapInv` on `Dynamics.billiardPhaseSpace`. -/
theorem contDiffOn_billiardMapInv {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    ContDiffOn ℝ 1 (billiardMapInv h) (billiardPhaseSpace h) :=
  (contDiff_angularToSymplectic hh).comp_contDiffOn
    (contDiffOn_angularOfNextSymplectic hh hper hρ)

/-- Unit Jacobian determinant $\det DT_h(z) = 1$ at every point
$z \in \mathrm{billiardPhaseSpace}\, h$. -/
theorem det_fderiv_billiardMap_eq_one {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) :
    (fderiv ℝ (billiardMap h) z).det = 1 := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  set q := angularOfSymplectic h z
  obtain ⟨hq, hqz⟩ := angularToSymplectic_angularOfSymplectic hh hρ hz
  have hdiff_inv : DifferentiableAt ℝ (angularOfSymplectic h) z :=
    ((contDiffOn_angularOfSymplectic hh hρ).contDiffAt
      ((isOpen_billiardPhaseSpace hh1.continuous).mem_nhds hz)).differentiableAt one_ne_zero
  have hΦ := hasFDerivAt_angularToSymplectic hh q
  have hΨ := hasFDerivAt_angularToNextSymplectic hh q
  have hcomp_id : HasFDerivAt (angularToSymplectic h ∘ angularOfSymplectic h)
      ((angularToSymplecticFDeriv h q).comp (fderiv ℝ (angularOfSymplectic h) z)) z :=
    hΦ.comp z hdiff_inv.hasFDerivAt
  have hid_ev : angularToSymplectic h ∘ angularOfSymplectic h =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_billiardPhaseSpace hh1.continuous).mem_nhds hz] with w hw
    exact (angularToSymplectic_angularOfSymplectic hh hρ hw).2
  have hcomp_eq_id : (angularToSymplecticFDeriv h q).comp (fderiv ℝ (angularOfSymplectic h) z) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    hcomp_id.unique ((hasFDerivAt_id z).congr_of_eventuallyEq hid_ev)
  have hdet_mul : (angularToSymplecticFDeriv h q).det * (fderiv ℝ (angularOfSymplectic h) z).det =
      1 := by
    have h1 := congrArg ContinuousLinearMap.det hcomp_eq_id
    simpa [ContinuousLinearMap.det, LinearMap.det_comp] using h1
  have hT_fd : HasFDerivAt (billiardMap h)
      ((angularToNextSymplecticFDeriv h q).comp (fderiv ℝ (angularOfSymplectic h) z)) z :=
    hΨ.comp z hdiff_inv.hasFDerivAt
  rw [hT_fd.fderiv]
  have hdet_T : ((angularToNextSymplecticFDeriv h q).comp (fderiv ℝ (angularOfSymplectic h) z)).det
      = (angularToNextSymplecticFDeriv h q).det * (fderiv ℝ (angularOfSymplectic h) z).det := by
    simp [ContinuousLinearMap.det, LinearMap.det_comp]
  rw [hdet_T, det_angularToNextSymplecticFDeriv, ← det_angularToSymplecticFDeriv, hdet_mul]

/-- Lebesgue measure pullback formula under `Dynamics.angularToSymplectic`: for any measurable
subset $S \subseteq \mathrm{angularStrip}$ and $g : \mathbb{R} \times \mathbb{R} \to [0, \infty]$,
$\int^-_{\Phi_h(S)} g \, d\mathrm{vol} = \int^-_S \rho(\psi) \sin \delta \,
g(\Phi_h(\psi, \delta)) \, d\psi \, d\delta$. -/
theorem lintegral_image_angularToSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS_sub : S ⊆ angularStrip) (g : ℝ × ℝ → ENNReal) :
    ∫⁻ z in angularToSymplectic h '' S, g z =
      ∫⁻ q in S, ENNReal.ofReal ((h q.1 + deriv (deriv h) q.1) * Real.sin q.2) *
        g (angularToSymplectic h q) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hinj : InjOn (angularToSymplectic h) S :=
    (bijOn_angularToSymplectic hh hρ).injOn.mono hS_sub
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun q _ ↦ (hasFDerivAt_angularToSymplectic hh q).hasFDerivWithinAt) hinj g]
  refine setLIntegral_congr_fun hS fun q hq ↦ ?_
  rw [det_angularToSymplecticFDeriv]
  have hsin : 0 < Real.sin q.2 := Real.sin_pos_of_pos_of_lt_pi (hS_sub hq).1 (hS_sub hq).2
  have hpos : 0 < (h q.1 + deriv (deriv h) q.1) * Real.sin q.2 := mul_pos (hρ q.1) hsin
  rw [abs_of_pos hpos]

/-- Bochner integral change-of-variables formula under `Dynamics.angularToSymplectic`: for any
measurable subset $S \subseteq \mathrm{angularStrip}$ and $g : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$, $\int_{\Phi_h(S)} g(z) \, dz = \int_S (h(\psi) + h''(\psi)) \sin \delta \,
g(\Phi_h(\psi, \delta)) \, d\psi \, d\delta$. -/
theorem integral_image_angularToSymplectic {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS_sub : S ⊆ angularStrip) (g : ℝ × ℝ → ℝ) :
    ∫ z in angularToSymplectic h '' S, g z =
      ∫ q in S, ((h q.1 + deriv (deriv h) q.1) * Real.sin q.2) * g (angularToSymplectic h q) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hinj : InjOn (angularToSymplectic h) S :=
    (bijOn_angularToSymplectic hh hρ).injOn.mono hS_sub
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun q _ ↦ (hasFDerivAt_angularToSymplectic hh q).hasFDerivWithinAt) hinj g]
  refine setIntegral_congr_fun hS fun q hq ↦ ?_
  rw [det_angularToSymplecticFDeriv]
  have hsin : 0 < Real.sin q.2 := Real.sin_pos_of_pos_of_lt_pi (hS_sub hq).1 (hS_sub hq).2
  have hpos : 0 < (h q.1 + deriv (deriv h) q.1) * Real.sin q.2 := mul_pos (hρ q.1) hsin
  rw [abs_of_pos hpos, smul_eq_mul]

/-- Area preservation of `Dynamics.billiardMap` on `Dynamics.billiardPhaseSpace`: for every
measurable set $A \subseteq \text{billiardPhaseSpace } h$,
$\mathrm{vol}(T_h(A)) = \mathrm{vol}(A)$ and $\int_{T_h(A)} g(z) \, dz = \int_A g(T_h(z)) \, dz$. -/
theorem volume_image_billiardMap {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hA_sub : A ⊆ billiardPhaseSpace h) :
    volume (billiardMap h '' A) = volume A := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hinj : InjOn (billiardMap h) A := (bijOn_billiardMap hh hper hρ).injOn.mono hA_sub
  have hf' : ∀ z ∈ A, HasFDerivWithinAt (billiardMap h) (fderiv ℝ (billiardMap h) z) A z := by
    intro z hz
    exact (((contDiffOn_billiardMap hh hρ).contDiffAt
      ((isOpen_billiardPhaseSpace hh1.continuous).mem_nhds (hA_sub hz))).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hA hf' hinj]
  have h1 : ∀ z ∈ A, ENNReal.ofReal |(fderiv ℝ (billiardMap h) z).det| = 1 := by
    intro z hz
    rw [det_fderiv_billiardMap_eq_one hh hρ (hA_sub hz), abs_one, ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun hA h1, setLIntegral_one]

/-- Bochner integral preservation under `Dynamics.billiardMap` on `Dynamics.billiardPhaseSpace`:
$\int_{T_h(A)} g(z) \, dz = \int_A g(T_h(z)) \, dz$. -/
theorem integral_image_billiardMap {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hA_sub : A ⊆ billiardPhaseSpace h)
    (g : ℝ × ℝ → ℝ) :
    ∫ z in billiardMap h '' A, g z = ∫ z in A, g (billiardMap h z) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hinj : InjOn (billiardMap h) A := (bijOn_billiardMap hh hper hρ).injOn.mono hA_sub
  have hf' : ∀ z ∈ A, HasFDerivWithinAt (billiardMap h) (fderiv ℝ (billiardMap h) z) A z := by
    intro z hz
    exact (((contDiffOn_billiardMap hh hρ).contDiffAt
      ((isOpen_billiardPhaseSpace hh1.continuous).mem_nhds (hA_sub hz))).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hA hf' hinj g]
  refine setIntegral_congr_fun hA fun z hz ↦ ?_
  rw [det_fderiv_billiardMap_eq_one hh hρ (hA_sub hz), abs_one, one_smul]

/-- Cylinder integral invariance of `Dynamics.billiardMap` on a $2\pi$-periodic measurable subset
$S \subseteq \text{billiardPhaseSpace } h$ for a $2\pi$-periodic integrand $g$: over one horizontal
period strip $S_0 = \{z \in S \mid \varphi \in [0, 2\pi)\}$, if $T_h(S) = S$ then
$\int_{S_0} g(T_h(z)) \, dz = \int_{S_0} g(z) \, dz$. -/
theorem integral_strip_billiardMap_eq {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hS_sub : S ⊆ billiardPhaseSpace h)
    (hS_inv : ∀ z, z ∈ S ↔ billiardMap h z ∈ S)
    (hS_per : ∀ p φ, (p, φ + 2 * Real.pi) ∈ S ↔ (p, φ) ∈ S)
    {g : ℝ × ℝ → ℝ} (hg_per : ∀ p φ, g (p, φ + 2 * Real.pi) = g (p, φ))
    (hg_int : IntegrableOn g {z ∈ S | z.2 ∈ Ico 0 (2 * Real.pi)} volume) :
    ∫ z in {z ∈ S | z.2 ∈ Ico 0 (2 * Real.pi)}, g (billiardMap h z) =
      ∫ z in {z ∈ S | z.2 ∈ Ico 0 (2 * Real.pi)}, g z := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set S₀ : Set (ℝ × ℝ) := {z ∈ S | z.2 ∈ Ico 0 (2 * Real.pi)}
  have hS₀_meas : MeasurableSet S₀ :=
    hS.inter (measurableSet_Ico.preimage continuous_snd.measurable)
  have hS₀_sub : S₀ ⊆ billiardPhaseSpace h := fun z hz ↦ hS_sub hz.1
  rw [← integral_image_billiardMap hh hper hρ hS₀_meas hS₀_sub g]
  set A₁ : Set (ℝ × ℝ) := {w ∈ billiardMap h '' S₀ | w.2 ∈ Ico 0 (2 * Real.pi)}
  set A₂ : Set (ℝ × ℝ) := {w ∈ billiardMap h '' S₀ | w.2 ∈ Ico (2 * Real.pi) (4 * Real.pi)}
  have himg_meas : MeasurableSet (billiardMap h '' S₀) := by
    have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
    refine measurable_image_of_fderivWithin hS₀_meas (f' := fderiv ℝ (billiardMap h))
      (fun z hz ↦ ?_) ((bijOn_billiardMap hh hper hρ).injOn.mono hS₀_sub)
    exact (((contDiffOn_billiardMap hh hρ).contDiffAt
      ((isOpen_billiardPhaseSpace hh1.continuous).mem_nhds (hS₀_sub hz))).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hA₁_meas : MeasurableSet A₁ :=
    himg_meas.inter (measurableSet_Ico.preimage continuous_snd.measurable)
  have hA₂_meas : MeasurableSet A₂ :=
    himg_meas.inter (measurableSet_Ico.preimage continuous_snd.measurable)
  have hunion : billiardMap h '' S₀ = A₁ ∪ A₂ := by
    ext w
    refine ⟨fun hw ↦ ?_, fun hw ↦ hw.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
    rcases hw with ⟨z, hz, rfl⟩
    have hdiff := (billiardMap_generating_relations hh hρ (hS₀_sub hz)).1
    rcases lt_or_ge (billiardMap h z).2 (2 * Real.pi) with hlt | hge
    · left; exact ⟨⟨z, hz, rfl⟩, ⟨by linarith [hz.2.1, hdiff.1], hlt⟩⟩
    · right; exact ⟨⟨z, hz, rfl⟩, ⟨hge, by linarith [hz.2.2, hdiff.2]⟩⟩
  have hdisj : Disjoint A₁ A₂ :=
    disjoint_left.mpr fun w hw1 hw2 ↦ not_lt_of_ge hw2.2.1 hw1.2.2
  let τ : ℝ × ℝ → ℝ × ℝ := fun w ↦ (w.1, w.2 + 2 * Real.pi)
  have hτ_mp : MeasurePreserving τ volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (2 * Real.pi))
  have hτ_emb : MeasurableEmbedding τ :=
    ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.addRight (2 * Real.pi))).measurableEmbedding
  set B₂ : Set (ℝ × ℝ) := τ ⁻¹' A₂
  have hB₂_meas : MeasurableSet B₂ := hA₂_meas.preimage hτ_emb.measurable
  have hA₂_eq : A₂ = τ '' B₂ := by
    ext w
    refine ⟨fun hw ↦ ⟨(w.1, w.2 - 2 * Real.pi), ?_, by ext <;> simp [τ]⟩, ?_⟩
    · change (w.1, w.2 - 2 * Real.pi + 2 * Real.pi) ∈ A₂
      simpa using hw
    · rintro ⟨u, hu, rfl⟩; exact hu
  have hS₀_union : S₀ = A₁ ∪ B₂ := by
    ext u
    have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · have hu_S : u ∈ S := hu.1
      set z₀ := billiardMapInv h u
      have hz₀_mem : z₀ ∈ billiardPhaseSpace h :=
        (bijOn_billiardMapInv hh hper hρ).mapsTo (hS₀_sub hu)
      have hTz₀ : billiardMap h z₀ = u := billiardMap_billiardMapInv hh hper hρ (hS₀_sub hu)
      have hz₀_S : z₀ ∈ S := (hS_inv z₀).mpr (hTz₀.symm ▸ hu_S)
      have hdiff := (billiardMap_generating_relations hh hρ hz₀_mem).1
      rw [hTz₀] at hdiff
      rcases le_or_gt 0 z₀.2 with hge0 | hlt0
      · left
        exact ⟨⟨z₀, ⟨hz₀_S, ⟨hge0, by linarith [hu.2.2, hdiff.1]⟩⟩, hTz₀⟩, hu.2⟩
      · right
        set z₁ : ℝ × ℝ := (z₀.1, z₀.2 + 2 * Real.pi)
        have hz₁_S : z₁ ∈ S := (hS_per z₀.1 z₀.2).mpr hz₀_S
        have hz₁_Ico : z₁.2 ∈ Ico 0 (2 * Real.pi) :=
          ⟨by linarith [hu.2.1, hdiff.2], by linarith [hlt0]⟩
        have hTz₁ : billiardMap h z₁ = τ u := by
          rw [show z₁ = (z₀.1, z₀.2 + 2 * Real.pi) from rfl,
            billiardMap_add_two_pi hh1 hper, hTz₀]
        exact ⟨⟨z₁, ⟨hz₁_S, hz₁_Ico⟩, hTz₁⟩, ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩⟩
    · rcases hu with h1 | h2
      · rcases h1.1 with ⟨z, hz, rfl⟩
        exact ⟨(hS_inv z).mp hz.1, h1.2⟩
      · rcases h2.1 with ⟨z, hz, hTz⟩
        have hu_S : τ u ∈ S := hTz ▸ (hS_inv z).mp hz.1
        exact ⟨(hS_per u.1 u.2).mp hu_S, ⟨by linarith [h2.2.1], by linarith [h2.2.2]⟩⟩
  have hS₀_disj : Disjoint A₁ B₂ := by
    refine disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    rcases hu1.1 with ⟨z₁, hz₁, hTz₁⟩
    rcases hu2.1 with ⟨z₂, hz₂, hTz₂⟩
    have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
    have hz₁' : billiardMap h (z₁.1, z₁.2 + 2 * Real.pi) = τ u := by
      rw [billiardMap_add_two_pi hh1 hper, hTz₁]
    have hinj := (bijOn_billiardMap hh hper hρ).injOn
      ((mem_billiardPhaseSpace_add_two_pi hper z₁.1 z₁.2).mpr (hS₀_sub hz₁))
      (hS₀_sub hz₂) (hz₁'.trans hTz₂.symm)
    have hφeq := congrArg Prod.snd hinj
    dsimp only at hφeq
    linarith [hz₁.2.1, hz₂.2.2]
  have hint_A₁ : IntegrableOn g A₁ volume :=
    hg_int.mono_set (by rw [hS₀_union]; exact subset_union_left)
  have hint_B₂ : IntegrableOn g B₂ volume :=
    hg_int.mono_set (by rw [hS₀_union]; exact subset_union_right)
  have hg_τ : g ∘ τ = g := funext fun u ↦ hg_per u.1 u.2
  have hτ_mp_A₂ : MeasurePreserving τ volume volume := hτ_mp
  have hint_A₂ : IntegrableOn g A₂ volume := by
    rw [← hτ_mp_A₂.integrableOn_comp_preimage hτ_emb]
    change IntegrableOn (g ∘ τ) B₂ volume
    rwa [hg_τ]
  have h_eq_B₂ : ∫ w in A₂, g w = ∫ u in B₂, g u := by
    rw [← hτ_mp_A₂.setIntegral_preimage_emb hτ_emb g A₂]
    change ∫ u in B₂, (g ∘ τ) u = ∫ u in B₂, g u
    rw [hg_τ]
  rw [hunion, setIntegral_union hdisj hA₂_meas hint_A₁ hint_A₂, h_eq_B₂,
    hS₀_union, setIntegral_union hS₀_disj hB₂_meas hint_A₁ hint_B₂]

/-! ### Part 1D: Concrete unit-circle billiard witness -/

/-- For the unit circle ($h \equiv 1$), `Dynamics.angularToSymplectic` sends $(\psi, \delta)$ to
$(\cos \delta, \psi - \delta)$. -/
theorem angularToSymplectic_unitCircle (ψ δ : ℝ) :
    angularToSymplectic (fun _ : ℝ ↦ (1 : ℝ)) (ψ, δ) = (Real.cos δ, ψ - δ) := by
  simp [angularToSymplectic_apply, bmMomentumP_apply]

/-- For the unit circle ($h \equiv 1$), `Dynamics.angularToNextSymplectic` sends $(\psi, \delta)$
to $(\cos \delta, \psi + \delta)$. -/
theorem angularToNextSymplectic_unitCircle (ψ δ : ℝ) :
    angularToNextSymplectic (fun _ : ℝ ↦ (1 : ℝ)) (ψ, δ) = (Real.cos δ, ψ + δ) := by
  simp [angularToNextSymplectic_apply, bmMomentumPPrime_apply]

/-- Concrete unit-circle billiard twist map witness: for $h \equiv 1$ and $\delta \in (0, \pi)$,
$T_1(\cos \delta, \varphi) = (\cos \delta, \varphi + 2\delta)$. -/
theorem billiardMap_unitCircle {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    billiardMap (fun _ : ℝ ↦ (1 : ℝ)) (Real.cos δ, φ) = (Real.cos δ, φ + 2 * δ) := by
  have hh : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
  have hρ : ∀ ψ : ℝ, 0 < (1 : ℝ) + deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) ψ := by
    intro ψ
    simp
  have hq : (φ + δ, δ) ∈ angularStrip := hδ
  have hΦ : angularToSymplectic (fun _ : ℝ ↦ (1 : ℝ)) (φ + δ, δ) = (Real.cos δ, φ) := by
    rw [angularToSymplectic_unitCircle]
    ext
    · rfl
    · ring
  rw [← hΦ, billiardMap_angularToSymplectic hh hρ hq, angularToNextSymplectic_unitCircle]
  ext
  · rfl
  · ring

end BilliardMap

end Dynamics
