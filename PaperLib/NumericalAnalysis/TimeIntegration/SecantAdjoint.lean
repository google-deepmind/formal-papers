module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Secant Linearization, Oblique Projectors, and Piecewise Adjoint Integration by Parts

Banach- and Hilbert-space infrastructure for secant error representations and dual/adjoint
time-stepping analysis: integral-averaged Fréchet secant operators in one and two state variables,
compact-interval perturbation invertibility and dimension-free uniform secant approximation,
non-orthogonal oblique projectors on real Hilbert spaces, space-time $L^2$ pairings with
piecewise-$C^1$ integration by parts, continuous piecewise-linear nodal interpolation, and
sharpness counterexamples.

## Main declarations

- `NumericalAnalysis.secantPoint`, `NumericalAnalysis.secantFDeriv`,
  `NumericalAnalysis.secantFDerivFst`, `NumericalAnalysis.secantFDerivSnd`,
  `NumericalAnalysis.secantFDeriv_apply_sub`,
  `NumericalAnalysis.secantFDeriv_apply_sub_of_contDiff`,
  `NumericalAnalysis.secantFDerivFst_add_secantFDerivSnd_apply_sub`,
  `NumericalAnalysis.secantFDerivFst_add_secantFDerivSnd_apply_sub_of_contDiff`.
- `NumericalAnalysis.isUnit_adjoint_iff`, `NumericalAnalysis.adjoint_ringInverse`,
  `NumericalAnalysis.isUnit_clm_iff_det_ne_zero`,
  `NumericalAnalysis.exists_pos_isUnit_of_norm_sub_lt`,
  `NumericalAnalysis.exists_pos_forall_mem_Icc_isUnit_of_norm_sub_lt`,
  `NumericalAnalysis.exists_pos_forall_mem_Icc_norm_secantFDerivFst_and_secantFDerivSnd_sub_lt`,
  `NumericalAnalysis.exists_pos_forall_mem_Icc_norm_secantFDeriv_sub_lt`.
- `NumericalAnalysis.obliqueProjector`, `NumericalAnalysis.obliqueProjector_comp_right`,
  `NumericalAnalysis.comp_obliqueProjector_left`, `NumericalAnalysis.obliqueProjector_idem`,
  `NumericalAnalysis.adjoint_obliqueProjector`,
  `NumericalAnalysis.adjoint_comp_adjoint_obliqueProjector`,
  `NumericalAnalysis.inner_adjoint_obliqueProjector_apply`.
- `NumericalAnalysis.l2TimeInner`, `NumericalAnalysis.l2TimeInner_adjoint_apply`,
  `NumericalAnalysis.l2TimeInner_neg_deriv_left`,
  `NumericalAnalysis.l2TimeInner_neg_deriv_left_piecewise`, `NumericalAnalysis.uniformNode`,
  `NumericalAnalysis.piecewiseLinearInterp`, `NumericalAnalysis.piecewiseLinearInterp_apply_node`,
  `NumericalAnalysis.continuous_piecewiseLinearInterp`,
  `NumericalAnalysis.hasDerivAt_piecewiseLinearInterp_of_mem_Ioo`,
  `NumericalAnalysis.l2TimeInner_neg_deriv_sub_piecewiseLinearInterp`.
- `NumericalAnalysis.exists_nonlinear_secant_and_nonorthogonal_obliqueProjector`,
  `NumericalAnalysis.exists_piecewise_ibp_jump_counterexample`,
  `NumericalAnalysis.exists_obliqueProjector_singular_counterexample`.

## References

* Jehanzeb H. Chaudhry, Owen L. Lewis, Md Al Amin Molla, *Adjoint-based A Posteriori Error
  Analysis for Semi-explicit Index-1 and Hessenberg Index-2 Differential-Algebraic Equations*,
  arXiv:2507.03712 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace Topology Uniformity

namespace NumericalAnalysis

/-! ### 1. Secant Trajectory Points & Integral-Averaged Fréchet Operators -/

section SecantPointModule
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Affine secant combination `s • y + (1 - s) • Y` joining `Y` at `s = 0` to `y` at `s = 1`. -/
def secantPoint (y Y : E) (s : ℝ) : E := s • y + (1 - s) • Y

/-- Definitional formula for `secantPoint`. -/
theorem secantPoint_def (y Y : E) (s : ℝ) : secantPoint y Y s = s • y + (1 - s) • Y := rfl

@[simp, grind =] theorem secantPoint_zero (y Y : E) : secantPoint y Y 0 = Y := by
  simp [secantPoint_def]

@[simp, grind =] theorem secantPoint_one (y Y : E) : secantPoint y Y 1 = y := by
  simp [secantPoint_def]

@[simp, grind =] theorem secantPoint_self (Y : E) (s : ℝ) : secantPoint Y Y s = Y := by
  rw [secantPoint_def, ← add_smul, add_sub_cancel, one_smul]

@[simp, grind =] theorem secantPoint_sub_right (y Y : E) (s : ℝ) :
    secantPoint y Y s - Y = s • (y - Y) := by
  rw [secantPoint_def, sub_smul, one_smul, smul_sub]; abel
end SecantPointModule

section SecantPointNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- For `s ∈ [0, 1]`, `secantPoint y Y s` lies within distance `‖y - Y‖` of `Y`. -/
theorem norm_secantPoint_sub_right_le (y Y : E) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖secantPoint y Y s - Y‖ ≤ ‖y - Y‖ := by
  rw [secantPoint_sub_right, norm_smul, Real.norm_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

/-- Derivative of `s ↦ secantPoint y Y s` with respect to `s` equals `y - Y`. -/
theorem hasDerivAt_secantPoint (y Y : E) (s : ℝ) : HasDerivAt (secantPoint y Y) (y - Y) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r • y) y s := by simpa using (hasDerivAt_id s).smul_const y
  have h2 : HasDerivAt (fun r : ℝ ↦ (1 - r) • Y) (-Y) s := by
    simpa using ((hasDerivAt_id s).const_sub (1 : ℝ)).smul_const Y
  rw [sub_eq_add_neg]; exact h1.add h2

/-- Continuity of the secant parametrization `s ↦ secantPoint y Y s`. -/
theorem continuous_secantPoint (y Y : E) : Continuous (secantPoint y Y) := by
  rw [show secantPoint y Y = fun s : ℝ ↦ s • y + (1 - s) • Y from rfl]; fun_prop
end SecantPointNormed

section SecantFDeriv
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Integral-averaged Fréchet secant operator `∫ s in 0..1, fderiv ℝ f (secantPoint y Y s)`. -/
noncomputable def secantFDeriv (f : E → F) (y Y : E) : E →L[ℝ] F :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ f (secantPoint y Y s)

/-- Definitional formula for `secantFDeriv`. -/
theorem secantFDeriv_def (f : E → F) (y Y : E) :
    secantFDeriv f y Y = ∫ s in (0 : ℝ)..1, fderiv ℝ f (secantPoint y Y s) := rfl

section CompleteTarget
variable [CompleteSpace F]
@[simp, grind =] theorem secantFDeriv_self (f : E → F) (Y : E) :
    secantFDeriv f Y Y = fderiv ℝ f Y := by simp [secantFDeriv_def]

/-- Exact recovery of the linear part `L` of an affine map `x ↦ L x + c` by `secantFDeriv`. -/
theorem secantFDeriv_affine (L : E →L[ℝ] F) (c : F) (y Y : E) :
    secantFDeriv (fun x ↦ L x + c) y Y = L := by
  simp [secantFDeriv_def, fun x ↦ (L.hasFDerivAt (x := x) |>.add_const c).fderiv]

/-- Localized secant FTC along `s ↦ secantPoint y Y s` for `s ∈ [0, 1]`. -/
theorem secantFDeriv_apply_sub {f : E → F} {y Y : E}
    (hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f (secantPoint y Y s))
    (hcont : ContinuousOn (fun s ↦ fderiv ℝ f (secantPoint y Y s)) (Set.Icc 0 1)) :
    secantFDeriv f y Y (y - Y) = f y - f Y := by
  have hint := hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  let evalCLM : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (y - Y)
  have heval : secantFDeriv f y Y (y - Y) =
      ∫ s in (0 : ℝ)..1, fderiv ℝ f (secantPoint y Y s) (y - Y) :=
    (evalCLM.intervalIntegral_comp_comm hint).symm
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ f (secantPoint y Y r)) (fderiv ℝ f (secantPoint y Y s) (y - Y)) s := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun s hs ↦ (hdiff s hs).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_secantPoint y Y s)
  have hint_ap := (evalCLM.continuous.comp_continuousOn hcont).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  rw [heval, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ap,
    secantPoint_one, secantPoint_zero]

/-- Global `C^1` corollary of the secant fundamental theorem of calculus. -/
theorem secantFDeriv_apply_sub_of_contDiff {f : E → F} (hf : ContDiff ℝ 1 f) (y Y : E) :
    secantFDeriv f y Y (y - Y) = f y - f Y :=
  secantFDeriv_apply_sub (fun s _ ↦ hf.differentiable one_ne_zero (secantPoint y Y s))
    (((hf.continuous_fderiv one_ne_zero).comp (continuous_secantPoint y Y)).continuousOn)
end CompleteTarget
end SecantFDeriv

section PartialSecantFDeriv
variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Partial Fréchet secant operator in the first variable along the joint secant segment. -/
noncomputable def secantFDerivFst (φ : E₁ → E₂ → F) (y Y : E₁) (z Z : E₂) : E₁ →L[ℝ] F :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ (fun u ↦ φ u (secantPoint z Z s)) (secantPoint y Y s)

/-- Definitional formula for `secantFDerivFst`. -/
theorem secantFDerivFst_def (φ : E₁ → E₂ → F) (y Y : E₁) (z Z : E₂) :
    secantFDerivFst φ y Y z Z =
      ∫ s in (0 : ℝ)..1, fderiv ℝ (fun u ↦ φ u (secantPoint z Z s)) (secantPoint y Y s) := rfl

/-- Partial Fréchet secant operator in the second variable along the joint secant segment. -/
noncomputable def secantFDerivSnd (φ : E₁ → E₂ → F) (y Y : E₁) (z Z : E₂) : E₂ →L[ℝ] F :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ (fun v ↦ φ (secantPoint y Y s) v) (secantPoint z Z s)

/-- Definitional formula for `secantFDerivSnd`. -/
theorem secantFDerivSnd_def (φ : E₁ → E₂ → F) (y Y : E₁) (z Z : E₂) :
    secantFDerivSnd φ y Y z Z =
      ∫ s in (0 : ℝ)..1, fderiv ℝ (fun v ↦ φ (secantPoint y Y s) v) (secantPoint z Z s) := rfl

@[simp] theorem secantFDerivFst_const_snd (g : E₁ → F) (y Y : E₁) (z Z : E₂) :
    secantFDerivFst (fun u (_ : E₂) ↦ g u) y Y z Z = secantFDeriv g y Y := rfl

@[simp] theorem secantFDerivSnd_const_snd (g : E₁ → F) (y Y : E₁) (z Z : E₂) :
    secantFDerivSnd (fun u (_ : E₂) ↦ g u) y Y z Z = 0 := by simp [secantFDerivSnd_def]

private theorem fderiv_partial_fst_of_differentiableAt {φ : E₁ → E₂ → F} {u : E₁} {v : E₂}
    (h : DifferentiableAt ℝ (Function.uncurry φ) (u, v)) :
    fderiv ℝ (fun u' ↦ φ u' v) u =
      (fderiv ℝ (Function.uncurry φ) (u, v)).comp (ContinuousLinearMap.inl ℝ E₁ E₂) := by
  have hinl : HasFDerivAt (fun u' : E₁ ↦ (u', v)) (ContinuousLinearMap.inl ℝ E₁ E₂) u :=
    (hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) v u)
  exact (HasFDerivAt.comp (𝕜 := ℝ) u h.hasFDerivAt hinl).fderiv

private theorem fderiv_partial_snd_of_differentiableAt {φ : E₁ → E₂ → F} {u : E₁} {v : E₂}
    (h : DifferentiableAt ℝ (Function.uncurry φ) (u, v)) :
    fderiv ℝ (fun v' ↦ φ u v') v =
      (fderiv ℝ (Function.uncurry φ) (u, v)).comp (ContinuousLinearMap.inr ℝ E₁ E₂) := by
  have hinr : HasFDerivAt (fun v' : E₂ ↦ (u, v')) (ContinuousLinearMap.inr ℝ E₁ E₂) v :=
    (hasFDerivAt_const (𝕜 := ℝ) u v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v)
  exact (HasFDerivAt.comp (𝕜 := ℝ) v h.hasFDerivAt hinr).fderiv

section CompleteTarget
variable [CompleteSpace F]
@[simp, grind =] theorem secantFDerivFst_self (φ : E₁ → E₂ → F) (Y : E₁) (Z : E₂) :
    secantFDerivFst φ Y Y Z Z = fderiv ℝ (fun u ↦ φ u Z) Y := by simp [secantFDerivFst_def]

@[simp, grind =] theorem secantFDerivSnd_self (φ : E₁ → E₂ → F) (Y : E₁) (Z : E₂) :
    secantFDerivSnd φ Y Y Z Z = fderiv ℝ (fun v ↦ φ Y v) Z := by simp [secantFDerivSnd_def]

/-- Exact recovery of `L₁` from a jointly affine map `(u, v) ↦ L₁ u + L₂ v + c`. -/
theorem secantFDerivFst_affine (L₁ : E₁ →L[ℝ] F) (L₂ : E₂ →L[ℝ] F) (c : F)
    (y Y : E₁) (z Z : E₂) : secantFDerivFst (fun u v ↦ L₁ u + L₂ v + c) y Y z Z = L₁ := by
  have hf : ∀ (u : E₁) (v : E₂), fderiv ℝ (fun u' ↦ L₁ u' + L₂ v + c) u = L₁ := fun _ v ↦ by
    simpa only [add_assoc] using (L₁.hasFDerivAt.add_const (L₂ v + c)).fderiv
  simp [secantFDerivFst_def, hf]

/-- Exact recovery of `L₂` from a jointly affine map `(u, v) ↦ L₁ u + L₂ v + c`. -/
theorem secantFDerivSnd_affine (L₁ : E₁ →L[ℝ] F) (L₂ : E₂ →L[ℝ] F) (c : F)
    (y Y : E₁) (z Z : E₂) : secantFDerivSnd (fun u v ↦ L₁ u + L₂ v + c) y Y z Z = L₂ := by
  have hf : ∀ (u : E₁) (v : E₂), fderiv ℝ (fun v' ↦ L₁ u + L₂ v' + c) v = L₂ := fun u _ ↦
    ((L₂.hasFDerivAt.const_add (L₁ u)).add_const c).fderiv
  simp [secantFDerivSnd_def, hf]

/-- Localized two-variable secant fundamental theorem of calculus decomposing `φ y z - φ Y Z`. -/
theorem secantFDerivFst_add_secantFDerivSnd_apply_sub {φ : E₁ → E₂ → F} {y Y : E₁} {z Z : E₂}
    (hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (Function.uncurry φ) (secantPoint y Y s, secantPoint z Z s))
    (hcont : ContinuousOn
      (fun s ↦ fderiv ℝ (Function.uncurry φ) (secantPoint y Y s, secantPoint z Z s))
      (Set.Icc 0 1)) :
    secantFDerivFst φ y Y z Z (y - Y) + secantFDerivSnd φ y Y z Z (z - Z) = φ y z - φ Y Z := by
  let D := fun s ↦ fderiv ℝ (Function.uncurry φ) (secantPoint y Y s, secantPoint z Z s)
  have hpt : ∀ s : ℝ, secantPoint (y, z) (Y, Z) s = (secantPoint y Y s, secantPoint z Z s) :=
    fun _ ↦ Prod.ext rfl rfl
  have hfst : secantFDerivFst φ y Y z Z =
      ∫ s in (0 : ℝ)..1, (D s).comp (ContinuousLinearMap.inl ℝ E₁ E₂) := by
    rw [secantFDerivFst_def]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs; exact fderiv_partial_fst_of_differentiableAt (hdiff s hs)
  have hsnd : secantFDerivSnd φ y Y z Z =
      ∫ s in (0 : ℝ)..1, (D s).comp (ContinuousLinearMap.inr ℝ E₁ E₂) := by
    rw [secantFDerivSnd_def]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs; exact fderiv_partial_snd_of_differentiableAt (hdiff s hs)
  let c₁ := (ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) F).flip (ContinuousLinearMap.inl ℝ E₁ E₂)
  let c₂ := (ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) F).flip (ContinuousLinearMap.inr ℝ E₁ E₂)
  let ev₁ : (E₁ →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (y - Y)
  let ev₂ : (E₂ →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (z - Z)
  let evP : (E₁ × E₂ →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (y - Y, z - Z)
  have hi₁ := (c₁.continuous.comp_continuousOn hcont).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  have hi₂ := (c₂.continuous.comp_continuousOn hcont).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  have hi₁_ev : IntervalIntegrable (fun s ↦ D s (y - Y, 0)) volume 0 1 :=
    (ev₁.continuous.comp_continuousOn
      (c₁.continuous.comp_continuousOn hcont)).intervalIntegrable_of_Icc zero_le_one
  have hi₂_ev : IntervalIntegrable (fun s ↦ D s (0, z - Z)) volume 0 1 :=
    (ev₂.continuous.comp_continuousOn
      (c₂.continuous.comp_continuousOn hcont)).intervalIntegrable_of_Icc zero_le_one
  have h1 : secantFDerivFst φ y Y z Z (y - Y) = ∫ s in (0 : ℝ)..1, D s (y - Y, 0) := by
    rw [hfst]; exact (ev₁.intervalIntegral_comp_comm hi₁).symm
  have h2 : secantFDerivSnd φ y Y z Z (z - Z) = ∫ s in (0 : ℝ)..1, D s (0, z - Z) := by
    rw [hsnd]; exact (ev₂.intervalIntegral_comp_comm hi₂).symm
  have hP : secantFDeriv (Function.uncurry φ) (y, z) (Y, Z) ((y, z) - (Y, Z)) =
      ∫ s in (0 : ℝ)..1, D s (y - Y, z - Z) := by
    simp_rw [secantFDeriv_def, hpt]
    exact (evP.intervalIntegral_comp_comm
      (hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)).symm
  rw [h1, h2, ← intervalIntegral.integral_add hi₁_ev hi₂_ev,
    intervalIntegral.integral_congr (g := fun s ↦ D s (y - Y, z - Z))
      (fun s _ ↦ by rw [← (D s).map_add]; simp), ← hP]
  exact secantFDeriv_apply_sub (fun s hs ↦ by rw [hpt]; exact hdiff s hs)
    (by simp_rw [hpt]; exact hcont)

/-- Global `C^1` corollary of the two-variable secant fundamental theorem of calculus. -/
theorem secantFDerivFst_add_secantFDerivSnd_apply_sub_of_contDiff {φ : E₁ → E₂ → F}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (y Y : E₁) (z Z : E₂) :
    secantFDerivFst φ y Y z Z (y - Y) + secantFDerivSnd φ y Y z Z (z - Z) = φ y z - φ Y Z :=
  secantFDerivFst_add_secantFDerivSnd_apply_sub
    (fun s _ ↦ hφ.differentiable one_ne_zero (secantPoint y Y s, secantPoint z Z s))
    (((hφ.continuous_fderiv one_ne_zero).comp
      ((continuous_secantPoint y Y).prodMk (continuous_secantPoint z Z))).continuousOn)
end CompleteTarget
end PartialSecantFDeriv

/-! ### 2. Hilbert-Space Adjoint, `Ring.inverse`, Determinants, and Small-Error Stability -/

/-- A bounded endomorphism on a real Hilbert space is invertible iff its Hilbert adjoint is. -/
theorem isUnit_adjoint_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : H →L[ℝ] H) : IsUnit (ContinuousLinearMap.adjoint A) ↔ IsUnit A := by
  simpa only [ContinuousLinearMap.star_eq_adjoint] using isUnit_star (a := A)

/-- The Hilbert adjoint commutes with `Ring.inverse` on a real Hilbert space. -/
theorem adjoint_ringInverse {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : H →L[ℝ] H) :
    ContinuousLinearMap.adjoint (Ring.inverse A) =
      Ring.inverse (ContinuousLinearMap.adjoint A) := by
  simpa only [ContinuousLinearMap.star_eq_adjoint] using (Ring.inverse_star A).symm

/-- On a finite-dimensional real normed space, `A : H →L[ℝ] H` is invertible iff `det A ≠ 0`. -/
theorem isUnit_clm_iff_det_ne_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (A : H →L[ℝ] H) : IsUnit A ↔ LinearMap.det A.toLinearMap ≠ 0 := by
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- Openness of invertible bounded operators on a Banach space. -/
theorem exists_pos_isUnit_of_norm_sub_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} (hA : IsUnit A) :
    ∃ δ > 0, ∀ B : E →L[ℝ] E, ‖B - A‖ < δ → IsUnit B := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp Units.isOpen A hA
  exact ⟨δ, hδ, fun B hB ↦ hball (by rwa [Metric.mem_ball, dist_eq_norm])⟩

/-- Uniform small-perturbation invertibility stability along a compact interval `[a, b]`. -/
theorem exists_pos_forall_mem_Icc_isUnit_of_norm_sub_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} {A : ℝ → E →L[ℝ] E}
    (hcont : ContinuousOn A (Set.Icc a b)) (hunit : ∀ t ∈ Set.Icc a b, IsUnit (A t)) :
    ∃ δ > 0, ∀ B : ℝ → E →L[ℝ] E,
      (∀ t ∈ Set.Icc a b, ‖B t - A t‖ < δ) → ∀ t ∈ Set.Icc a b, IsUnit (B t) := by
  have hK : IsCompact (A '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hcont
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open Units.isOpen
    (by rintro _ ⟨t, ht, rfl⟩; exact hunit t ht)
  refine ⟨δ, hδ, fun B hB t ht ↦ hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  exact ⟨A t, Set.mem_image_of_mem A ht, by rw [dist_eq_norm]; exact hB t ht⟩

section UniformSecantApproximation
variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem norm_intervalIntegral_sub_const_lt {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {h : ℝ → G} {c : G} {ε : ℝ} (hε : 0 < ε)
    (hcont : Continuous h) (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h s - c‖ ≤ ε / 2) :
    ‖(∫ s in (0 : ℝ)..1, h s) - c‖ < ε := by
  have heq : (∫ s in (0 : ℝ)..1, h s) - (∫ _ in (0 : ℝ)..1, c) = ∫ s in (0 : ℝ)..1, (h s - c) :=
    (intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) intervalIntegrable_const).symm
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at heq; rw [heq]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := ε / 2)
    fun s hs ↦ by rw [Set.uIoc_of_le zero_le_one] at hs; exact hbound s ⟨hs.1.le, hs.2⟩
  linarith [show |(1 : ℝ) - 0| = 1 by norm_num]

/-- Uniform compact-interval approximation of partial Fréchet secant operators on arbitrary normed
spaces `E₁, E₂` without finite-dimensionality assumptions. -/
theorem exists_pos_forall_mem_Icc_norm_secantFDerivFst_and_secantFDerivSnd_sub_lt
    {a b : ℝ} {G : E₁ → E₂ → ℝ → F}
    (hG : ContDiff ℝ 1 (fun p : E₁ × E₂ × ℝ ↦ G p.1 p.2.1 p.2.2))
    {Y : ℝ → E₁} {Z : ℝ → E₂} (hY : ContinuousOn Y (Set.Icc a b))
    (hZ : ContinuousOn Z (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (y : ℝ → E₁) (z : ℝ → E₂),
      (∀ t ∈ Set.Icc a b, ‖y t - Y t‖ < δ ∧ ‖z t - Z t‖ < δ) →
      ∀ t ∈ Set.Icc a b,
        ‖secantFDerivFst (fun u v ↦ G u v t) (y t) (Y t) (z t) (Z t) -
            fderiv ℝ (fun u ↦ G u (Z t) t) (Y t)‖ < ε ∧
          ‖secantFDerivSnd (fun u v ↦ G u v t) (y t) (Y t) (z t) (Z t) -
              fderiv ℝ (fun v ↦ G (Y t) v t) (Z t)‖ < ε := by
  let Φ : E₁ × E₂ × ℝ → F := fun p ↦ G p.1 p.2.1 p.2.2
  have hΦ_diff : Differentiable ℝ Φ := hG.differentiable one_ne_zero
  have hΦ_cont : Continuous (fderiv ℝ Φ) := hG.continuous_fderiv one_ne_zero
  let ι₁ : E₁ →L[ℝ] E₁ × E₂ × ℝ := (ContinuousLinearMap.id ℝ E₁).prod 0
  let ι₂ : E₂ →L[ℝ] E₁ × E₂ × ℝ :=
    (0 : E₂ →L[ℝ] E₁).prod ((ContinuousLinearMap.id ℝ E₂).prod 0)
  let D₁ : E₁ × E₂ × ℝ → (E₁ →L[ℝ] F) := fun p ↦ (fderiv ℝ Φ p).comp ι₁
  let D₂ : E₁ × E₂ × ℝ → (E₂ →L[ℝ] F) := fun p ↦ (fderiv ℝ Φ p).comp ι₂
  have hD₁_eq : ∀ u v t, fderiv ℝ (fun u' ↦ G u' v t) u = D₁ (u, v, t) := fun u v t ↦ by
    have hin : HasFDerivAt (fun u' : E₁ ↦ (u', v, t)) ι₁ u :=
      (hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) (v, t) u)
    exact (HasFDerivAt.comp (𝕜 := ℝ) u (hΦ_diff (u, v, t)).hasFDerivAt hin).fderiv
  have hD₂_eq : ∀ u v t, fderiv ℝ (fun v' ↦ G u v' t) v = D₂ (u, v, t) := fun u v t ↦ by
    have hin : HasFDerivAt (fun v' : E₂ ↦ (u, v', t)) ι₂ v :=
      (hasFDerivAt_const (𝕜 := ℝ) u v).prodMk
        ((hasFDerivAt_id (𝕜 := ℝ) v).prodMk (hasFDerivAt_const (𝕜 := ℝ) t v))
    exact (HasFDerivAt.comp (𝕜 := ℝ) v (hΦ_diff (u, v, t)).hasFDerivAt hin).fderiv
  have hD₁_cont : Continuous D₁ :=
    (((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂ × ℝ) F).flip ι₁).continuous).comp hΦ_cont
  have hD₂_cont : Continuous D₂ :=
    (((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂ × ℝ) F).flip ι₂).continuous).comp hΦ_cont
  let γ : ℝ → E₁ × E₂ × ℝ := fun t ↦ (Y t, Z t, t)
  have hK : IsCompact (γ '' Set.Icc a b) :=
    isCompact_Icc.image_of_continuousOn (hY.prodMk (hZ.prodMk continuousOn_id))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt (fun p ↦ (D₁ p, D₂ p))
      (fun _ _ ↦ (hD₁_cont.prodMk hD₂_cont).continuousAt)
      (Metric.dist_mem_uniformity (half_pos hε)))
  refine ⟨δ, hδ, fun y z hyz t ht ↦ ?_⟩
  obtain ⟨hy_lt, hz_lt⟩ := hyz t ht
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖D₁ (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) - D₁ (Y t, Z t, t)‖ ≤
        ε / 2 ∧
      ‖D₂ (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) - D₂ (Y t, Z t, t)‖ ≤
        ε / 2 := fun s hs ↦ by
    have hdist : dist (γ t) (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t) < δ := by
      simp only [γ, Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨by rw [dist_comm, dist_eq_norm]
                exact (norm_secantPoint_sub_right_le (y t) (Y t) hs).trans_lt hy_lt,
             by rw [dist_comm, dist_eq_norm]
                exact (norm_secantPoint_sub_right_le (z t) (Z t) hs).trans_lt hz_lt, hδ⟩
    have hd : dist (D₁ (γ t), D₂ (γ t))
        (D₁ (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t),
         D₂ (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t)) < ε / 2 :=
      hδ_prop hdist (Set.mem_image_of_mem γ ht)
    rw [Prod.dist_eq, max_lt_iff] at hd
    have hd1 := hd.1; have hd2 := hd.2
    rw [dist_comm, dist_eq_norm] at hd1 hd2; exact ⟨hd1.le, hd2.le⟩
  have hsec : Continuous (fun s : ℝ ↦ (secantPoint (y t) (Y t) s, secantPoint (z t) (Z t) s, t)) :=
    (continuous_secantPoint (y t) (Y t)).prodMk
      ((continuous_secantPoint (z t) (Z t)).prodMk continuous_const)
  simp_rw [secantFDerivFst_def, secantFDerivSnd_def, hD₁_eq, hD₂_eq]
  exact ⟨norm_intervalIntegral_sub_const_lt hε (hD₁_cont.comp hsec) fun s hs ↦ (hpt s hs).1,
    norm_intervalIntegral_sub_const_lt hε (hD₂_cont.comp hsec) fun s hs ↦ (hpt s hs).2⟩

/-- Single-state uniform compact-interval approximation of `secantFDeriv` on an arbitrary normed
space `E₁`. -/
theorem exists_pos_forall_mem_Icc_norm_secantFDeriv_sub_lt {a b : ℝ} {g : E₁ → ℝ → F}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) {Y : ℝ → E₁} (hY : ContinuousOn Y (Set.Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : ℝ → E₁, (∀ t ∈ Set.Icc a b, ‖y t - Y t‖ < δ) →
      ∀ t ∈ Set.Icc a b,
        ‖secantFDeriv (fun u ↦ g u t) (y t) (Y t) - fderiv ℝ (fun u ↦ g u t) (Y t)‖ < ε := by
  have hG : ContDiff ℝ 1 (fun p : E₁ × ℝ × ℝ ↦ g p.1 p.2.2) :=
    hg.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  obtain ⟨δ, hδ, happrox⟩ :=
    exists_pos_forall_mem_Icc_norm_secantFDerivFst_and_secantFDerivSnd_sub_lt
      (G := fun u (_ : ℝ) t ↦ g u t) hG hY (continuousOn_const (c := (0 : ℝ))) hε
  exact ⟨δ, hδ, fun y hy t ht ↦ by
    simpa only [secantFDerivFst_const_snd] using
      (happrox y (fun _ ↦ 0) (fun s hs ↦ ⟨hy s hs, by simpa using hδ⟩) t ht).1⟩
end UniformSecantApproximation

/-! ### 3. Oblique Projectors on Real Normed and Hilbert Spaces -/

section ObliqueProjectorNormed
variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
/-- Oblique projector `I - B ∘ (A ∘ B)⁻¹ ∘ A` onto `ker A` along `ran B`. -/
noncomputable def obliqueProjector (A : H₁ →L[ℝ] H₂) (B : H₂ →L[ℝ] H₁) : H₁ →L[ℝ] H₁ :=
  ContinuousLinearMap.id ℝ H₁ - B.comp ((Ring.inverse (A.comp B)).comp A)

/-- Definitional formula for `obliqueProjector`. -/
theorem obliqueProjector_def (A : H₁ →L[ℝ] H₂) (B : H₂ →L[ℝ] H₁) :
    obliqueProjector A B =
      ContinuousLinearMap.id ℝ H₁ - B.comp ((Ring.inverse (A.comp B)).comp A) := rfl

@[simp, grind =] theorem obliqueProjector_apply (A : H₁ →L[ℝ] H₂) (B : H₂ →L[ℝ] H₁) (v : H₁) :
    obliqueProjector A B v = v - B (Ring.inverse (A.comp B) (A v)) := rfl

/-- Vectors in `ker A` are fixed pointwise by `obliqueProjector A B`. -/
theorem obliqueProjector_apply_eq_self_of_apply_eq_zero {A : H₁ →L[ℝ] H₂} {B : H₂ →L[ℝ] H₁}
    {v : H₁} (hv : A v = 0) : obliqueProjector A B v = v := by simp [hv]

/-- When `A ∘ B` is invertible, `obliqueProjector A B` annihilates `ran B` (`P ∘ B = 0`). -/
theorem obliqueProjector_comp_right {A : H₁ →L[ℝ] H₂} {B : H₂ →L[ℝ] H₁}
    (hAB : IsUnit (A.comp B)) : (obliqueProjector A B).comp B = 0 := by
  have hinv : (Ring.inverse (A.comp B)).comp (A.comp B) = ContinuousLinearMap.id ℝ H₂ :=
    Ring.inverse_mul_cancel (A.comp B) hAB
  simp only [obliqueProjector_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.comp_id, sub_self]

/-- When `A ∘ B` is invertible, `obliqueProjector A B` maps into `ker A` (`A ∘ P = 0`). -/
theorem comp_obliqueProjector_left {A : H₁ →L[ℝ] H₂} {B : H₂ →L[ℝ] H₁}
    (hAB : IsUnit (A.comp B)) : A.comp (obliqueProjector A B) = 0 := by
  have hinv : (A.comp B).comp (Ring.inverse (A.comp B)) = ContinuousLinearMap.id ℝ H₂ :=
    Ring.mul_inverse_cancel (A.comp B) hAB
  simp only [obliqueProjector_def, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    ← ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.id_comp, sub_self]

/-- Idempotence `P ∘ P = P` of `obliqueProjector A B` when `A ∘ B` is invertible. -/
theorem obliqueProjector_idem {A : H₁ →L[ℝ] H₂} {B : H₂ →L[ℝ] H₁} (hAB : IsUnit (A.comp B)) :
    (obliqueProjector A B).comp (obliqueProjector A B) = obliqueProjector A B := by
  nth_rw 2 [obliqueProjector_def]
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    ← ContinuousLinearMap.comp_assoc, obliqueProjector_comp_right hAB,
    ContinuousLinearMap.zero_comp, sub_zero]
end ObliqueProjectorNormed

section ObliqueProjectorHilbert
variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
/-- Hilbert adjoint of `obliqueProjector A B` as the dual oblique projector. -/
theorem adjoint_obliqueProjector (A : H₁ →L[ℝ] H₂) (B : H₂ →L[ℝ] H₁) :
    ContinuousLinearMap.adjoint (obliqueProjector A B) =
      obliqueProjector (ContinuousLinearMap.adjoint B) (ContinuousLinearMap.adjoint A) := by
  rw [obliqueProjector_def, obliqueProjector_def, map_sub, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, adjoint_ringInverse,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

/-- When `A ∘ B` is invertible, `adjoint B` annihilates `ran (adjoint (obliqueProjector A B))`. -/
theorem adjoint_comp_adjoint_obliqueProjector {A : H₁ →L[ℝ] H₂} {B : H₂ →L[ℝ] H₁}
    (hAB : IsUnit (A.comp B)) :
    (ContinuousLinearMap.adjoint B).comp
        (ContinuousLinearMap.adjoint (obliqueProjector A B)) = 0 := by
  rw [← ContinuousLinearMap.adjoint_comp, obliqueProjector_comp_right hAB, map_zero]

/-- Explicit inner-product pairing formula for `adjoint (obliqueProjector A B)` isolating `A e`. -/
theorem inner_adjoint_obliqueProjector_apply (A : H₁ →L[ℝ] H₂) (B : H₂ →L[ℝ] H₁) (w e : H₁) :
    inner ℝ (ContinuousLinearMap.adjoint (obliqueProjector A B) w) e =
      inner ℝ w e -
        inner ℝ
          (Ring.inverse ((ContinuousLinearMap.adjoint B).comp (ContinuousLinearMap.adjoint A))
            ((ContinuousLinearMap.adjoint B) w)) (A e) := by
  rw [adjoint_obliqueProjector, obliqueProjector_apply, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left]
end ObliqueProjectorHilbert

/-! ### 4. Space-Time $L^2$ Inner Product, Piecewise-$C^1$ Adjoint IBP, and Nodal Interpolation -/

section L2TimeInner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Space-time $L^2(a, b; H)$ pairing `∫ t in a..b, inner ℝ (u t) (v t)`. -/
noncomputable def l2TimeInner (a b : ℝ) (u v : ℝ → H) : ℝ := ∫ t in a..b, inner ℝ (u t) (v t)

/-- Definitional formula for `l2TimeInner`. -/
theorem l2TimeInner_def (a b : ℝ) (u v : ℝ → H) :
    l2TimeInner a b u v = ∫ t in a..b, inner ℝ (u t) (v t) := rfl

/-- Symmetry of `l2TimeInner` over a real inner product space. -/
theorem l2TimeInner_comm (a b : ℝ) (u v : ℝ → H) : l2TimeInner a b u v = l2TimeInner a b v u := by
  simp_rw [l2TimeInner_def, real_inner_comm]

@[simp, grind =] theorem l2TimeInner_zero_left (a b : ℝ) (v : ℝ → H) :
    l2TimeInner a b (fun _ ↦ 0) v = 0 := by simp [l2TimeInner_def]

@[simp, grind =] theorem l2TimeInner_zero_right (a b : ℝ) (u : ℝ → H) :
    l2TimeInner a b u (fun _ ↦ 0) = 0 := by simp [l2TimeInner_def]

/-- Additivity of `l2TimeInner` in its left argument under interval integrability. -/
theorem l2TimeInner_add_left {a b : ℝ} {u₁ u₂ v : ℝ → H}
    (h₁ : IntervalIntegrable (fun t ↦ inner ℝ (u₁ t) (v t)) volume a b)
    (h₂ : IntervalIntegrable (fun t ↦ inner ℝ (u₂ t) (v t)) volume a b) :
    l2TimeInner a b (fun t ↦ u₁ t + u₂ t) v = l2TimeInner a b u₁ v + l2TimeInner a b u₂ v := by
  simp_rw [l2TimeInner_def, inner_add_left]; exact intervalIntegral.integral_add h₁ h₂

/-- Additivity of `l2TimeInner` in its right argument under interval integrability. -/
theorem l2TimeInner_add_right {a b : ℝ} {u v₁ v₂ : ℝ → H}
    (h₁ : IntervalIntegrable (fun t ↦ inner ℝ (u t) (v₁ t)) volume a b)
    (h₂ : IntervalIntegrable (fun t ↦ inner ℝ (u t) (v₂ t)) volume a b) :
    l2TimeInner a b u (fun t ↦ v₁ t + v₂ t) = l2TimeInner a b u v₁ + l2TimeInner a b u v₂ := by
  simp_rw [l2TimeInner_def, inner_add_right]; exact intervalIntegral.integral_add h₁ h₂

/-- Linearity of `l2TimeInner` under subtraction in its left argument. -/
theorem l2TimeInner_sub_left {a b : ℝ} {u₁ u₂ v : ℝ → H}
    (h₁ : IntervalIntegrable (fun t ↦ inner ℝ (u₁ t) (v t)) volume a b)
    (h₂ : IntervalIntegrable (fun t ↦ inner ℝ (u₂ t) (v t)) volume a b) :
    l2TimeInner a b (fun t ↦ u₁ t - u₂ t) v = l2TimeInner a b u₁ v - l2TimeInner a b u₂ v := by
  simp_rw [l2TimeInner_def, inner_sub_left]; exact intervalIntegral.integral_sub h₁ h₂

/-- Linearity of `l2TimeInner` under subtraction in its right argument. -/
theorem l2TimeInner_sub_right {a b : ℝ} {u v₁ v₂ : ℝ → H}
    (h₁ : IntervalIntegrable (fun t ↦ inner ℝ (u t) (v₁ t)) volume a b)
    (h₂ : IntervalIntegrable (fun t ↦ inner ℝ (u t) (v₂ t)) volume a b) :
    l2TimeInner a b u (fun t ↦ v₁ t - v₂ t) = l2TimeInner a b u v₁ - l2TimeInner a b u v₂ := by
  simp_rw [l2TimeInner_def, inner_sub_right]; exact intervalIntegral.integral_sub h₁ h₂

/-- Negation in the left argument of `l2TimeInner`. -/
theorem l2TimeInner_neg_left (a b : ℝ) (u v : ℝ → H) :
    l2TimeInner a b (fun t ↦ -u t) v = -l2TimeInner a b u v := by
  simp_rw [l2TimeInner_def, inner_neg_left, intervalIntegral.integral_neg]

/-- Negation in the right argument of `l2TimeInner`. -/
theorem l2TimeInner_neg_right (a b : ℝ) (u v : ℝ → H) :
    l2TimeInner a b u (fun t ↦ -v t) = -l2TimeInner a b u v := by
  simp_rw [l2TimeInner_def, inner_neg_right, intervalIntegral.integral_neg]

/-- Single-interval adjoint integration by parts on `[a, b]` (`a ≤ b`). -/
theorem l2TimeInner_neg_deriv_left {a b : ℝ} (hab : a ≤ b) {φ e : ℝ → H}
    (hφ_cont : ContinuousOn φ (Set.Icc a b)) (he_cont : ContinuousOn e (Set.Icc a b))
    (hφ_diff : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ φ t)
    (he_diff : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ e t)
    (hint₁ : IntervalIntegrable (fun t ↦ inner ℝ (-deriv φ t) (e t)) volume a b)
    (hint₂ : IntervalIntegrable (fun t ↦ inner ℝ (φ t) (deriv e t)) volume a b) :
    l2TimeInner a b (fun t ↦ -deriv φ t) e =
      inner ℝ (φ a) (e a) - inner ℝ (φ b) (e b) + l2TimeInner a b φ (deriv e) := by
  have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s ↦ inner ℝ (φ s) (e s))
      (inner ℝ (φ t) (deriv e t) - inner ℝ (-deriv φ t) (e t)) t := fun t ht ↦ by
    simpa [inner_neg_left, sub_eq_add_neg] using
      HasDerivAt.inner ℝ (hφ_diff t ht).hasDerivAt (he_diff t ht).hasDerivAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hφ_cont.inner he_cont) hderiv (hint₂.sub hint₁)
  rw [intervalIntegral.integral_sub hint₂ hint₁] at hftc; simp only [l2TimeInner_def]; linarith

private theorem intervalIntegrable_nodes {N : ℕ} (nodes : Fin (N + 1) → ℝ) {g : ℝ → ℝ}
    (hg : ∀ k : Fin N, IntervalIntegrable g volume (nodes k.castSucc) (nodes k.succ)) :
    IntervalIntegrable g volume (nodes 0) (nodes (Fin.last N)) := by
  induction N with
  | zero => simp [Fin.last]
  | succ m ih =>
    refine (ih (nodes ∘ Fin.castSucc) fun j ↦ ?_).trans (hg (Fin.last m))
    dsimp only [Function.comp_apply]; rw [← Fin.succ_castSucc]; exact hg j.castSucc

/-- Piecewise-$C^1$ adjoint integration by parts across an ordered partition
`nodes 0 ≤ nodes 1 ≤ … ≤ nodes N`: interior boundary contributions telescope to zero. -/
theorem l2TimeInner_neg_deriv_left_piecewise {N : ℕ} {nodes : Fin (N + 1) → ℝ}
    (hnodes : ∀ k : Fin N, nodes k.castSucc ≤ nodes k.succ) {φ e : ℝ → H}
    (hφ_cont : ContinuousOn φ (Set.Icc (nodes 0) (nodes (Fin.last N))))
    (he_cont : ContinuousOn e (Set.Icc (nodes 0) (nodes (Fin.last N))))
    (hφ_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ φ t)
    (he_diff : ∀ k : Fin N, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ e t)
    (hint₁ : ∀ k : Fin N, IntervalIntegrable (fun t ↦ inner ℝ (-deriv φ t) (e t)) volume
      (nodes k.castSucc) (nodes k.succ))
    (hint₂ : ∀ k : Fin N, IntervalIntegrable (fun t ↦ inner ℝ (φ t) (deriv e t)) volume
      (nodes k.castSucc) (nodes k.succ)) :
    l2TimeInner (nodes 0) (nodes (Fin.last N)) (fun t ↦ -deriv φ t) e =
      inner ℝ (φ (nodes 0)) (e (nodes 0)) -
        inner ℝ (φ (nodes (Fin.last N))) (e (nodes (Fin.last N))) +
        l2TimeInner (nodes 0) (nodes (Fin.last N)) φ (deriv e) := by
  induction N with
  | zero => simp [Fin.last, l2TimeInner_def]
  | succ m ih =>
    have hmono : Monotone nodes := Fin.monotone_iff_le_succ.mpr hnodes
    let nodes' : Fin (m + 1) → ℝ := nodes ∘ Fin.castSucc
    have h0_mid : nodes 0 ≤ nodes (Fin.last m).castSucc := hmono (Fin.zero_le _)
    have hmid_last : nodes (Fin.last m).castSucc ≤ nodes (Fin.last (m + 1)) := hnodes (Fin.last m)
    have hnodes' : ∀ j : Fin m, nodes' j.castSucc ≤ nodes' j.succ := fun j ↦ by
      dsimp only [nodes', Function.comp_apply]; rw [← Fin.succ_castSucc]; exact hnodes j.castSucc
    have hcast_int : ∀ {g : ℝ → ℝ},
        (∀ k : Fin (m + 1), IntervalIntegrable g volume (nodes k.castSucc) (nodes k.succ)) →
        (∀ j : Fin m, IntervalIntegrable g volume (nodes' j.castSucc) (nodes' j.succ)) :=
      fun hg j ↦ by
        dsimp only [nodes', Function.comp_apply]; rw [← Fin.succ_castSucc]; exact hg j.castSucc
    have hsplit : ∀ {g : ℝ → ℝ},
        (∀ k : Fin (m + 1), IntervalIntegrable g volume (nodes k.castSucc) (nodes k.succ)) →
        (∫ t in (nodes 0)..(nodes (Fin.last (m + 1))), g t) =
          (∫ t in (nodes' 0)..(nodes' (Fin.last m)), g t) +
            (∫ t in (nodes (Fin.last m).castSucc)..(nodes (Fin.last (m + 1))), g t) := fun hg ↦ by
      simp only [nodes', Function.comp_apply, Fin.castSucc_zero, ← Fin.succ_last m]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_nodes nodes' (hcast_int hg)) (hg (Fin.last m))).symm
    have hmem : ∀ (j : Fin m) (t : ℝ), t ∈ Set.Ioo (nodes' j.castSucc) (nodes' j.succ) →
        t ∈ Set.Ioo (nodes j.castSucc.castSucc) (nodes j.castSucc.succ) := fun j t ht ↦ by
      change t ∈ Set.Ioo (nodes j.castSucc.castSucc) (nodes j.succ.castSucc) at ht
      rwa [← Fin.succ_castSucc] at ht
    have hleft := ih hnodes' (hφ_cont.mono (Set.Icc_subset_Icc_right hmid_last))
      (he_cont.mono (Set.Icc_subset_Icc_right hmid_last))
      (fun j t ht ↦ hφ_diff j.castSucc t (hmem j t ht))
      (fun j t ht ↦ he_diff j.castSucc t (hmem j t ht)) (hcast_int hint₁) (hcast_int hint₂)
    have hright := l2TimeInner_neg_deriv_left hmid_last
      (hφ_cont.mono (Set.Icc_subset_Icc_left h0_mid))
      (he_cont.mono (Set.Icc_subset_Icc_left h0_mid))
      (hφ_diff (Fin.last m)) (he_diff (Fin.last m)) (hint₁ (Fin.last m)) (hint₂ (Fin.last m))
    simp only [l2TimeInner_def] at hleft hright ⊢
    rw [hsplit hint₁, hsplit hint₂, hleft, hright]
    simp only [nodes', Function.comp_apply, Fin.castSucc_zero]; linarith
end L2TimeInner

/-- Pointwise Hilbert-adjoint duality inside `l2TimeInner`. -/
theorem l2TimeInner_adjoint_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (a b : ℝ) (L : ℝ → H₁ →L[ℝ] H₂) (u : ℝ → H₂) (v : ℝ → H₁) :
    l2TimeInner a b (fun t ↦ ContinuousLinearMap.adjoint (L t) (u t)) v =
      l2TimeInner a b u (fun t ↦ L t (v t)) := by
  simp_rw [l2TimeInner_def, ContinuousLinearMap.adjoint_inner_left]

/-- Uniform grid node `t₀ + k * ((T - t₀) / N)` partitioning `[t₀, T]` into `N` equal steps. -/
noncomputable def uniformNode (t₀ T : ℝ) (N : ℕ) (k : ℕ) : ℝ := t₀ + (k : ℝ) * ((T - t₀) / (N : ℝ))

/-- Definitional formula for `uniformNode`. -/
theorem uniformNode_def (t₀ T : ℝ) (N k : ℕ) :
    uniformNode t₀ T N k = t₀ + (k : ℝ) * ((T - t₀) / (N : ℝ)) := rfl

@[simp, grind =] theorem uniformNode_zero (t₀ T : ℝ) (N : ℕ) : uniformNode t₀ T N 0 = t₀ := by
  simp [uniformNode_def]

@[simp, grind =] theorem uniformNode_self (t₀ T : ℝ) {N : ℕ} (hN : N ≠ 0) :
    uniformNode t₀ T N N = T := by
  rw [uniformNode_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN), add_sub_cancel]

@[simp, grind =] theorem uniformNode_succ_sub (t₀ T : ℝ) (N k : ℕ) :
    uniformNode t₀ T N (k + 1) - uniformNode t₀ T N k = (T - t₀) / (N : ℝ) := by
  rw [uniformNode_def, uniformNode_def]; push_cast; ring

/-- Strict monotonicity of `k ↦ uniformNode t₀ T N k` on `Fin (N + 1)` when `t₀ < T` and `0 < N`. -/
theorem strictMono_uniformNode {t₀ T : ℝ} {N : ℕ} (ht : t₀ < T) (hN : 0 < N) :
    StrictMono (fun k : Fin (N + 1) ↦ uniformNode t₀ T N k) := fun i j hij ↦ by
  have hstep : 0 < (T - t₀) / (N : ℝ) := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr hN)
  have hmul := mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ).mpr hij) hstep
  dsimp only [uniformNode]; linarith

section PiecewiseLinearModule
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Globally continuous piecewise-linear nodal interpolant through `(nodes k, vals k)`. -/
noncomputable def piecewiseLinearInterp {N : ℕ} (nodes : Fin (N + 1) → ℝ)
    (vals : Fin (N + 1) → E) (t : ℝ) : E :=
  match N with
  | 0 => vals 0
  | m + 1 =>
    if t ≤ nodes (Fin.last m).castSucc then
      piecewiseLinearInterp (nodes ∘ Fin.castSucc) (vals ∘ Fin.castSucc) t
    else vals (Fin.last m).castSucc +
      ((t - nodes (Fin.last m).castSucc) / (nodes (Fin.last (m + 1)) - nodes (Fin.last m).castSucc))
        • (vals (Fin.last (m + 1)) - vals (Fin.last m).castSucc)

@[simp, grind =] theorem piecewiseLinearInterp_zero (nodes : Fin 1 → ℝ) (vals : Fin 1 → E) (t : ℝ) :
    piecewiseLinearInterp nodes vals t = vals 0 := rfl

/-- One-step recursive unfolding of `piecewiseLinearInterp` at `N = m + 1`. -/
theorem piecewiseLinearInterp_succ {m : ℕ} (nodes : Fin (m + 2) → ℝ)
    (vals : Fin (m + 2) → E) (t : ℝ) :
    piecewiseLinearInterp nodes vals t =
      if t ≤ nodes (Fin.last m).castSucc then
        piecewiseLinearInterp (nodes ∘ Fin.castSucc) (vals ∘ Fin.castSucc) t
      else vals (Fin.last m).castSucc +
        ((t - nodes (Fin.last m).castSucc) /
          (nodes (Fin.last (m + 1)) - nodes (Fin.last m).castSucc)) •
          (vals (Fin.last (m + 1)) - vals (Fin.last m).castSucc) := rfl

/-- Exact nodal interpolation property `piecewiseLinearInterp nodes vals (nodes k) = vals k`. -/
theorem piecewiseLinearInterp_apply_node {N : ℕ} {nodes : Fin (N + 1) → ℝ}
    (hmono : StrictMono nodes) (vals : Fin (N + 1) → E) (k : Fin (N + 1)) :
    piecewiseLinearInterp nodes vals (nodes k) = vals k := by
  induction N with
  | zero => rw [Fin.eq_zero k]; rfl
  | succ m ih =>
    rw [piecewiseLinearInterp_succ]; refine Fin.lastCases ?_ ?_ k
    · have hlt := hmono (Fin.castSucc_lt_last (Fin.last m))
      have hnot : ¬ nodes (Fin.last (m + 1)) ≤ nodes (Fin.last m).castSucc := not_le.mpr hlt
      simp only [hnot, ↓reduceIte, div_self (sub_ne_zero.mpr hlt.ne'), one_smul, add_sub_cancel]
    · intro j
      have hle : nodes j.castSucc ≤ nodes (Fin.last m).castSucc :=
        hmono.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
      simp only [hle, ↓reduceIte]
      exact ih (hmono.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h) (vals ∘ Fin.castSucc) j
end PiecewiseLinearModule

section PiecewiseLinearNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Global continuity of `piecewiseLinearInterp` on `ℝ` for strictly increasing `nodes`. -/
theorem continuous_piecewiseLinearInterp {N : ℕ} {nodes : Fin (N + 1) → ℝ}
    (hmono : StrictMono nodes) (vals : Fin (N + 1) → E) :
    Continuous (piecewiseLinearInterp nodes vals) := by
  induction N with
  | zero => exact continuous_const
  | succ m ih =>
    have hmono' : StrictMono (nodes ∘ Fin.castSucc) :=
      hmono.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h
    refine Continuous.if_le (ih hmono' (vals ∘ Fin.castSucc)) (by fun_prop)
      continuous_id continuous_const ?_
    rintro t rfl
    simpa [Function.comp_apply] using
      piecewiseLinearInterp_apply_node hmono' (vals ∘ Fin.castSucc) (Fin.last m)

/-- Constant derivative of `piecewiseLinearInterp` on each open subinterval
`(nodes k.castSucc, nodes k.succ)`. -/
theorem hasDerivAt_piecewiseLinearInterp_of_mem_Ioo {N : ℕ} {nodes : Fin (N + 1) → ℝ}
    (hmono : StrictMono nodes) (vals : Fin (N + 1) → E) (k : Fin N)
    {t : ℝ} (ht : t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ)) :
    HasDerivAt (piecewiseLinearInterp nodes vals)
      ((nodes k.succ - nodes k.castSucc)⁻¹ • (vals k.succ - vals k.castSucc)) t := by
  induction N with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    revert ht; refine Fin.lastCases ?_ ?_ k
    · intro ht
      let a := nodes (Fin.last m).castSucc; let b := nodes (Fin.last (m + 1))
      have hev : piecewiseLinearInterp nodes vals =ᶠ[𝓝 t] fun s : ℝ ↦
          vals (Fin.last m).castSucc +
            ((s - a) / (b - a)) • (vals (Fin.last (m + 1)) - vals (Fin.last m).castSucc) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht.1] with s hs
        have hnot : ¬ s ≤ a := not_le.mpr hs
        simp only [piecewiseLinearInterp_succ, a, b, hnot, ↓reduceIte]
      have hmul : HasDerivAt (fun s : ℝ ↦ (s - a) / (b - a)) ((b - a)⁻¹) t := by
        simp_rw [div_eq_mul_inv]
        simpa [one_mul] using ((hasDerivAt_id t).sub_const a).mul_const (b - a)⁻¹
      have hlin := (hmul.smul_const
        (vals (Fin.last (m + 1)) - vals (Fin.last m).castSucc)).const_add
        (vals (Fin.last m).castSucc)
      rw [Fin.succ_last]; exact hlin.congr_of_eventuallyEq hev
    · intro j ht
      have hsucc_le : nodes j.castSucc.succ ≤ nodes (Fin.last m).castSucc := by
        rw [Fin.succ_castSucc]
        exact hmono.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j.succ))
      have hev : piecewiseLinearInterp nodes vals =ᶠ[𝓝 t]
          piecewiseLinearInterp (nodes ∘ Fin.castSucc) (vals ∘ Fin.castSucc) := by
        filter_upwards [isOpen_Iio.mem_nhds (ht.2.trans_le hsucc_le)] with s hs
        have hle : s ≤ nodes (Fin.last m).castSucc := le_of_lt hs
        simp only [piecewiseLinearInterp_succ, hle, ↓reduceIte]
      have hmono' : StrictMono (nodes ∘ Fin.castSucc) :=
        hmono.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h
      have ht' : t ∈ Set.Ioo ((nodes ∘ Fin.castSucc) j.castSucc)
          ((nodes ∘ Fin.castSucc) j.succ) := by
        dsimp only [Function.comp_apply]; rwa [← Fin.succ_castSucc]
      have hrec := (ih hmono' (vals ∘ Fin.castSucc) j ht').congr_of_eventuallyEq hev
      dsimp only [Function.comp_apply] at hrec; rwa [← Fin.succ_castSucc] at hrec
end PiecewiseLinearNormed

/-- Exact space-time integration by parts for `y - piecewiseLinearInterp nodes vals` against a
`C^1` adjoint trajectory `φ`, requiring no auxiliary integrability hypotheses. -/
theorem l2TimeInner_neg_deriv_sub_piecewiseLinearInterp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} {nodes : Fin (N + 1) → ℝ} (hmono : StrictMono nodes)
    (vals : Fin (N + 1) → H) {φ y : ℝ → H} (hφ : ContDiff ℝ 1 φ) (hy : ContDiff ℝ 1 y) :
    l2TimeInner (nodes 0) (nodes (Fin.last N)) (fun t ↦ -deriv φ t)
        (fun t ↦ y t - piecewiseLinearInterp nodes vals t) =
      inner ℝ (φ (nodes 0)) (y (nodes 0) - piecewiseLinearInterp nodes vals (nodes 0)) -
        inner ℝ (φ (nodes (Fin.last N)))
          (y (nodes (Fin.last N)) - piecewiseLinearInterp nodes vals (nodes (Fin.last N))) +
        l2TimeInner (nodes 0) (nodes (Fin.last N)) φ
          (deriv (fun t ↦ y t - piecewiseLinearInterp nodes vals t)) := by
  have he_cont : Continuous (fun t ↦ y t - piecewiseLinearInterp nodes vals t) :=
    hy.continuous.sub (continuous_piecewiseLinearInterp hmono vals)
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hy_diff : Differentiable ℝ y := hy.differentiable one_ne_zero
  refine l2TimeInner_neg_deriv_left_piecewise (fun k ↦ (hmono k.castSucc_lt_succ).le)
    hφ.continuous.continuousOn he_cont.continuousOn (fun _ t _ ↦ hφ_diff t)
    (fun k t ht ↦ (hy_diff t).sub
      (hasDerivAt_piecewiseLinearInterp_of_mem_Ioo hmono vals k ht).differentiableAt)
    (fun _ ↦ ((hφ.continuous_deriv_one.neg).inner he_cont).intervalIntegrable _ _) (fun k ↦ ?_)
  let slope : H := (nodes k.succ - nodes k.castSucc)⁻¹ • (vals k.succ - vals k.castSucc)
  have hcont_piece : Continuous (fun t ↦ inner ℝ (φ t) (deriv y t - slope)) :=
    hφ.continuous.inner (hy.continuous_deriv_one.sub continuous_const)
  refine (hcont_piece.intervalIntegrable (nodes k.castSucc) (nodes k.succ)).congr_uIoo ?_
  rw [Set.uIoo_of_le (hmono k.castSucc_lt_succ).le]; intro t ht; dsimp only
  have hd : HasDerivAt (fun s ↦ y s - piecewiseLinearInterp nodes vals s)
      (deriv y t - slope) t :=
    (hy_diff t).hasDerivAt.sub (hasDerivAt_piecewiseLinearInterp_of_mem_Ioo hmono vals k ht)
  rw [hd.deriv]

/-! ### 5. Non-Vacuity & Hypothesis-Sharpness Witnesses -/

private noncomputable def witnessE0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private noncomputable def witnessE1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

private noncomputable def witnessU0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` exhibiting (1) a smooth nonlinear `f` and
`y ≠ Y` with `secantFDeriv f y Y ≠ fderiv ℝ f Y` and `secantFDeriv f y Y (y - Y) = f y - f Y`, and
(2) maps `A, B` with `IsUnit (A ∘ B)` whose oblique projector is idempotent yet non-orthogonal. -/
theorem exists_nonlinear_secant_and_nonorthogonal_obliqueProjector :
    (∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (y Y : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 1 f ∧ y ≠ Y ∧ secantFDeriv f y Y ≠ fderiv ℝ f Y ∧
        secantFDeriv f y Y (y - Y) = f y - f Y) ∧
    (∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
        (B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsUnit (A.comp B) ∧
        (obliqueProjector A B).comp (obliqueProjector A B) = obliqueProjector A B ∧
        ContinuousLinearMap.adjoint (obliqueProjector A B) ≠ obliqueProjector A B) := by
  constructor
  · let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ witnessE0
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦ (ℓ v ^ 2) • witnessE0
    have hf_cd : ContDiff ℝ 1 f := (ℓ.contDiff.pow 2).smul contDiff_const
    have he₀_ne : witnessE0 ≠ 0 := fun h ↦ by
      have h0 : (witnessE0 : Fin 2 → ℝ) 0 = 0 := by rw [h]; rfl
      simp [witnessE0] at h0
    have hℓ_e₀ : ℓ witnessE0 = 1 := by simp [ℓ, witnessE0]
    have hf_deriv0 : fderiv ℝ f 0 = 0 := by
      have hpow : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ ℓ v ^ 2) ((2 * ℓ 0) • ℓ) 0 := by
        simpa [pow_one] using (ℓ.hasFDerivAt (x := 0)).pow 2
      simpa [f] using (hpow.smul_const witnessE0).fderiv
    have hsec := secantFDeriv_apply_sub_of_contDiff hf_cd witnessE0 0
    refine ⟨f, witnessE0, 0, hf_cd, he₀_ne, fun h_eq ↦ ?_, hsec⟩
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      L (witnessE0 - 0)) h_eq
    rw [hsec, hf_deriv0] at hval; simp [f, hℓ_e₀, he₀_ne] at hval
  · let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      InnerProductSpace.rankOne ℝ witnessU0 witnessE0
    let B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      InnerProductSpace.rankOne ℝ (witnessE0 + witnessE1) witnessU0
    have hAB_one : A.comp B = 1 := by
      ext z i; fin_cases i
      simp [A, B, witnessE0, witnessE1, witnessU0, InnerProductSpace.rankOne_apply,
        PiLp.inner_apply]
    have hAB_unit : IsUnit (A.comp B) := hAB_one ▸ isUnit_one
    refine ⟨A, B, hAB_unit, obliqueProjector_idem hAB_unit, fun hadj ↦ ?_⟩
    have h01 : inner ℝ (obliqueProjector A B witnessE0) witnessE1 =
        inner ℝ witnessE0 (obliqueProjector A B witnessE1) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
    rw [obliqueProjector_apply, obliqueProjector_apply, hAB_one, Ring.inverse_one] at h01
    simp [A, B, witnessE0, witnessE1, witnessU0, InnerProductSpace.rankOne_apply,
      PiLp.inner_apply] at h01

/-- Sharpness witness for piecewise integration by parts: a jump-discontinuous step function `e`
on `![0, 1/2, 1]` with `deriv e = 0` on `(0, 1/2)` and `(1/2, 1)` violates the integration-by-parts
formula against `φ = 1`. -/
theorem exists_piecewise_ibp_jump_counterexample :
    ∃ (nodes : Fin 3 → ℝ) (φ e : ℝ → ℝ),
      StrictMono nodes ∧ nodes 0 = 0 ∧ nodes (Fin.last 2) = 1 ∧
      ContDiff ℝ 1 φ ∧ ¬ ContinuousOn e (Set.Icc (nodes 0) (nodes (Fin.last 2))) ∧
      (∀ k : Fin 2, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
        DifferentiableAt ℝ e t ∧ deriv e t = 0) ∧
      l2TimeInner 0 1 (fun t ↦ -deriv φ t) e ≠
        φ 0 * e 0 - φ 1 * e 1 + l2TimeInner 0 1 φ (deriv e) := by
  let nodes : Fin 3 → ℝ := ![0, 1 / 2, 1]
  let φ : ℝ → ℝ := fun _ ↦ 1
  let e : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 0 else 1
  have hmono : StrictMono nodes := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [nodes] at hij ⊢; norm_num
  have hsub : ∀ k : Fin 2, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt e 0 t := by
    intro k t ht; fin_cases k
    · have ht_lt : t < 1 / 2 := by simpa [nodes] using ht.2
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds ht_lt] with s hs
      have hle : s ≤ 1 / 2 := le_of_lt hs; simp only [e, hle, ↓reduceIte]
    · have ht_gt : (1 / 2 : ℝ) < t := by simpa [nodes] using ht.1
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht_gt] with s hs
      have hnot : ¬ s ≤ 1 / 2 := not_le.mpr hs; simp only [e, hnot, ↓reduceIte]
  have he0 : e 0 = 0 := by simp [e]
  have he1 : e 1 = 1 := by simp [e]; norm_num
  have hnot_cont : ¬ ContinuousOn e (Set.Icc (nodes 0) (nodes (Fin.last 2))) := fun hcont ↦ by
    have hcont' : ContinuousOn e (Set.Icc 0 1) := by simpa [nodes, Fin.last] using hcont
    obtain ⟨t, _, ht_eq⟩ := intermediate_value_Icc zero_le_one hcont'
      (show (1 / 2 : ℝ) ∈ Set.Icc (e 0) (e 1) by rw [he0, he1]; constructor <;> norm_num)
    dsimp only [e] at ht_eq; split_ifs at ht_eq <;> norm_num at ht_eq
  have hpiece : ∀ k : Fin 2,
      IntervalIntegrable (fun t ↦ inner ℝ (φ t) (deriv e t)) volume
        (nodes k.castSucc) (nodes k.succ) ∧
      (∫ t in (nodes k.castSucc)..(nodes k.succ), inner ℝ (φ t) (deriv e t)) = 0 := fun k ↦ by
    have hle : nodes k.castSucc ≤ nodes k.succ := (hmono k.castSucc_lt_succ).le
    have hzero : ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
        inner ℝ (φ t) (deriv e t) = 0 := fun t ht ↦ by rw [(hsub k t ht).deriv]; simp
    exact ⟨(intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo
        (by rw [Set.uIoo_of_le hle]; exact fun t ht ↦ (hzero t ht).symm),
      by rw [intervalIntegral.integral_congr_Ioo_of_le hle (g := fun _ ↦ 0) hzero]; simp⟩
  have hlhs : l2TimeInner 0 1 (fun t ↦ -deriv φ t) e = 0 := by simp [l2TimeInner_def, φ]
  have hrhs_int : l2TimeInner 0 1 φ (deriv e) = 0 := by
    have h0 := hpiece 0; have h1 := hpiece 1
    simp only [nodes, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    change (∫ t in (0 : ℝ)..1, inner ℝ (φ t) (deriv e t)) = 0
    have h1' : IntervalIntegrable (fun t ↦ inner ℝ (φ t) (deriv e t)) volume (1 / 2) 1 ∧
        (∫ t in (1 / 2 : ℝ)..1, inner ℝ (φ t) (deriv e t)) = 0 := by simpa using h1
    rw [← intervalIntegral.integral_add_adjacent_intervals h0.1 h1'.1, h0.2, h1'.2, add_zero]
  refine ⟨nodes, φ, e, hmono, rfl, rfl, contDiff_const, hnot_cont,
    fun k t ht ↦ ⟨(hsub k t ht).differentiableAt, (hsub k t ht).deriv⟩, ?_⟩
  rw [hlhs, hrhs_int, he0, he1]; norm_num [φ]

/-- Sharpness witness for oblique-projector annihilation: nonzero operators `A, B` with
`ran B ⊆ ker A` satisfy `¬ IsUnit (A ∘ B)` and `(obliqueProjector A B) ∘ B ≠ 0`. -/
theorem exists_obliqueProjector_singular_counterexample :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      A ≠ 0 ∧ B ≠ 0 ∧ ¬ IsUnit (A.comp B) ∧
        (obliqueProjector A B).comp B ≠ 0 ∧ A.comp (obliqueProjector A B) ≠ 0 := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    InnerProductSpace.rankOne ℝ witnessU0 witnessE0
  let B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    InnerProductSpace.rankOne ℝ witnessE1 witnessU0
  have hA_ne : A ≠ 0 := fun h ↦ by
    have h0 : (A witnessE0 : Fin 1 → ℝ) 0 = 0 := by rw [h]; rfl
    simp [A, witnessE0, witnessU0, InnerProductSpace.rankOne_apply] at h0
  have hB_ne : B ≠ 0 := fun h ↦ by
    have h0 : (B witnessU0 : Fin 2 → ℝ) 1 = 0 := by rw [h]; rfl
    simp [B, witnessE1, witnessU0, InnerProductSpace.rankOne_apply] at h0
  have hAB_zero : A.comp B = 0 := by
    ext z i; fin_cases i
    simp [A, B, witnessE0, witnessE1, witnessU0, InnerProductSpace.rankOne_apply, PiLp.inner_apply]
  have hnot_unit : ¬ IsUnit (A.comp B) := by
    rw [hAB_zero]; intro hu
    have h10 : (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) = 0 :=
      (isUnit_zero_iff.mp hu).symm
    have hev : ((1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) witnessU0 :
        Fin 1 → ℝ) 0 = 0 := by rw [h10]; rfl
    simp [witnessU0] at hev
  have hP_id : obliqueProjector A B = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    simp [obliqueProjector_def, hAB_zero]
  exact ⟨A, B, hA_ne, hB_ne, hnot_unit,
    by rw [hP_id, ContinuousLinearMap.id_comp]; exact hB_ne,
    by rw [hP_id, ContinuousLinearMap.comp_id]; exact hA_ne⟩

end NumericalAnalysis
