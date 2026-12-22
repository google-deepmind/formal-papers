/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thermodynamic Entropy Convexity, Metric Matrix, and Harten–Guermond–Popov Theory

General equation-of-state thermodynamic convexity, specific-volume Hessian characterization,
thermodynamic metric dissipation, constant-pressure specific heat, and Harten / Guermond–Popov
2×2 parabolic regularization matrix theory for physical specific entropy $s(\rho, e)$:

1. **Partial derivatives & multivariable chain rule**: `sRho`, `sE`, `sRhoRho`, `sRhoE`, `sERho`,
   `sEE`, `hasFDerivAt_uncurry`, `sRhoE_eq_sERho_of_contDiffAt`, `hasFDerivAt_sRho`,
   `hasFDerivAt_sE`, `hasFDerivAt_comp_space`, `hasFDerivAt_sRho_comp_space`,
   `hasFDerivAt_sE_comp_space`, and `hasDerivAt_comp_time`.
2. **State variables & specific-volume convexity**: `tempOfEntropy`, `pressureOfEntropy`,
   `negEntropyInvVol`, `entropyConvexA`–`entropyConvexDet`, `IsConvexThermoState`,
   `fderiv_fderiv_negEntropyInvVol`, `posDef_hessian_negEntropyInvVol_iff`, and
   `strictConvexOn_negEntropyInvVol_of_open_convex`.
3. **Thermodynamic metric, $c_p$, $(p, T)$ Jacobian & Harten–Guermond–Popov block**:
   `matrix_finTwo_posDef_iff`, `matrix_finTwo_posSemidef_iff`, `thermoMetricMat`, `j1CoeffMat`
   (with inner-product and finite-sum dissipation), `specificHeatCp`, `pressureTempJacobianDet`,
   `temp_mul_fderiv_constPressure_eq_specificHeatCp`, `hartenBlockMat` (with
   `hartenBlockMat_posDef_iff`), `gpErrorMatrix`, `gpErrorMatrix_mulVec_null`,
   `not_posDef_neg_gpErrorMatrix`, and `posSemidef_neg_gpErrorMatrix`.
4. **Concrete EOS instances & witnesses**: `physicalIdealGasEntropy`, `idealGasEntropyPT`,
   `idealGas_gpErrorMatrix_null_witness`, and `covolumeGasEntropy`.

## Main declarations

- `Thermodynamics.sRho`, `Thermodynamics.sE`, `Thermodynamics.sRhoRho`, `Thermodynamics.sRhoE`,
  `Thermodynamics.sERho`, `Thermodynamics.sEE`, `Thermodynamics.hasFDerivAt_uncurry`,
  `Thermodynamics.sRhoE_eq_sERho_of_contDiffAt`, `Thermodynamics.hasFDerivAt_sRho`,
  `Thermodynamics.hasFDerivAt_sE`, `Thermodynamics.hasFDerivAt_comp_space`,
  `Thermodynamics.hasFDerivAt_sRho_comp_space`, `Thermodynamics.hasFDerivAt_sE_comp_space`,
  `Thermodynamics.hasDerivAt_comp_time`
- `Thermodynamics.tempOfEntropy`, `Thermodynamics.pressureOfEntropy`,
  `Thermodynamics.pressure_mul_sE_add_sq_mul_sRho`, `Thermodynamics.negEntropyInvVol`,
  `Thermodynamics.entropyConvexA`, `Thermodynamics.entropyConvexA_eq_deriv`,
  `Thermodynamics.entropyConvexB`, `Thermodynamics.entropyConvexC`,
  `Thermodynamics.entropyConvexDet`, `Thermodynamics.IsConvexThermoState`,
  `Thermodynamics.fderiv_fderiv_negEntropyInvVol`,
  `Thermodynamics.posDef_hessian_negEntropyInvVol_iff`,
  `Thermodynamics.strictConvexOn_negEntropyInvVol_of_open_convex`
- `Thermodynamics.matrix_finTwo_posDef_iff`, `Thermodynamics.matrix_finTwo_posSemidef_iff`,
  `Thermodynamics.thermoMetricMat`, `Thermodynamics.thermoMetricMat_posDef`,
  `Thermodynamics.j1CoeffMat`, `Thermodynamics.neg_j1CoeffMat_posDef`,
  `Thermodynamics.specificHeatCp`, `Thermodynamics.specificHeatCp_pos`,
  `Thermodynamics.specificHeatCp_eq_rho_mul_inv_dot`, `Thermodynamics.pressureTempJacobianDet`,
  `Thermodynamics.temp_mul_fderiv_constPressure_eq_specificHeatCp`,
  `Thermodynamics.hartenBlockMat`, `Thermodynamics.hartenBlockMat_posDef_iff`,
  `Thermodynamics.gpErrorMatrix`, `Thermodynamics.gpErrorMatrix_apply`,
  `Thermodynamics.gpErrorMatrix_mulVec_null`, `Thermodynamics.not_posDef_neg_gpErrorMatrix`,
  `Thermodynamics.posSemidef_neg_gpErrorMatrix`
- `Thermodynamics.physicalIdealGasEntropy`,
  `Thermodynamics.isConvexThermoState_physicalIdealGasEntropy`,
  `Thermodynamics.idealGas_gpErrorMatrix_null_witness`, `Thermodynamics.covolumeGasEntropy`,
  `Thermodynamics.isConvexThermoState_covolumeGasEntropy`

## References

* Tuan Anh Dao, Murtazo Nazarov, *Monolithic parabolic regularization of the MHD equations and
  entropy principles*, arXiv:2206.09568 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Topology InnerProductSpace

namespace Thermodynamics

/-! ### Partial derivatives and multivariable chain rule -/

section PartialDerivatives

/-- First partial derivative $\partial_\rho s(\rho, e)$ of specific entropy $s(\rho, e)$. -/
def sRho (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ := deriv (fun r ↦ s r e) ρ

/-- Definitional unfolding of `sRho`. -/
theorem sRho_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : sRho s ρ e = deriv (fun r ↦ s r e) ρ := rfl

/-- First partial derivative $\partial_e s(\rho, e)$ of specific entropy $s(\rho, e)$. -/
def sE (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ := deriv (fun u ↦ s ρ u) e

/-- Definitional unfolding of `sE`. -/
theorem sE_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : sE s ρ e = deriv (fun u ↦ s ρ u) e := rfl

/-- Second partial derivative $\partial_{\rho\rho} s(\rho, e)$. -/
def sRhoRho (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ := deriv (fun r ↦ sRho s r e) ρ

/-- Definitional unfolding of `sRhoRho`. -/
theorem sRhoRho_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    sRhoRho s ρ e = deriv (fun r ↦ sRho s r e) ρ := rfl

/-- Mixed partial derivative $\partial_e (\partial_\rho s)(\rho, e)$. -/
def sRhoE (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ := deriv (fun u ↦ sRho s ρ u) e

/-- Definitional unfolding of `sRhoE`. -/
theorem sRhoE_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    sRhoE s ρ e = deriv (fun u ↦ sRho s ρ u) e := rfl

/-- Mixed partial derivative $\partial_\rho (\partial_e s)(\rho, e)$. -/
def sERho (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ := deriv (fun r ↦ sE s r e) ρ

/-- Definitional unfolding of `sERho`. -/
theorem sERho_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    sERho s ρ e = deriv (fun r ↦ sE s r e) ρ := rfl

/-- Second partial derivative $\partial_{ee} s(\rho, e)$. -/
def sEE (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ := deriv (fun u ↦ sE s ρ u) e

/-- Definitional unfolding of `sEE`. -/
theorem sEE_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : sEE s ρ e = deriv (fun u ↦ sE s ρ u) e := rfl

private lemma hasDerivAt_slice_rho (ρ e : ℝ) : HasDerivAt (fun r : ℝ ↦ (r, e)) (1, 0) ρ :=
  (hasDerivAt_id ρ).prodMk (hasDerivAt_const ρ e)

private lemma hasDerivAt_slice_e (ρ e : ℝ) : HasDerivAt (fun u : ℝ ↦ (ρ, u)) (0, 1) e :=
  (hasDerivAt_const e ρ).prodMk (hasDerivAt_id e)

/-- Total Fréchet derivative of `Function.uncurry s` at `(ρ, e)` via `sRho` and `sE`. -/
theorem hasFDerivAt_uncurry {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : DifferentiableAt ℝ (Function.uncurry s) (ρ, e)) :
    HasFDerivAt (Function.uncurry s)
      (sRho s ρ e • ContinuousLinearMap.fst ℝ ℝ ℝ +
        sE s ρ e • ContinuousLinearMap.snd ℝ ℝ ℝ) (ρ, e) := by
  have hr := (hs.hasFDerivAt.comp_hasDerivAt ρ (hasDerivAt_slice_rho ρ e)).deriv
  have he := (hs.hasFDerivAt.comp_hasDerivAt e (hasDerivAt_slice_e ρ e)).deriv
  change sRho s ρ e = fderiv ℝ (Function.uncurry s) (ρ, e) (1, 0) at hr
  change sE s ρ e = fderiv ℝ (Function.uncurry s) (ρ, e) (0, 1) at he
  refine hs.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul, ← hr, ← he]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]; ring

private lemma hasFDerivAt_partial_dir {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) (w : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry s) q w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry s)) (ρ, e))) (ρ, e) :=
  (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (ρ, e)
    (((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt)

private lemma sRho_eventually_eq {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) :
    (fun q : ℝ × ℝ ↦ sRho s q.1 q.2) =ᶠ[𝓝 (ρ, e)]
      fun q ↦ fderiv ℝ (Function.uncurry s) q (1, 0) :=
  (hs.eventually (by simp)).mono fun q hq ↦ by
    have h := DFunLike.congr_fun
      (hasFDerivAt_uncurry (hq.differentiableAt (by norm_num))).fderiv (1, 0)
    rw [add_apply, smul_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, smul_eq_mul] at h
    simpa only [mul_one, mul_zero, add_zero] using h.symm

private lemma sE_eventually_eq {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) :
    (fun q : ℝ × ℝ ↦ sE s q.1 q.2) =ᶠ[𝓝 (ρ, e)]
      fun q ↦ fderiv ℝ (Function.uncurry s) q (0, 1) :=
  (hs.eventually (by simp)).mono fun q hq ↦ by
    have h := DFunLike.congr_fun
      (hasFDerivAt_uncurry (hq.differentiableAt (by norm_num))).fderiv (0, 1)
    rw [add_apply, smul_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, smul_eq_mul] at h
    simpa only [mul_one, mul_zero, zero_add] using h.symm

/-- Clairaut symmetry `sRhoE s ρ e = sERho s ρ e` at any `C²` point of `Function.uncurry s`. -/
theorem sRhoE_eq_sERho_of_contDiffAt {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) : sRhoE s ρ e = sERho s ρ e := by
  have hr := (((hasFDerivAt_partial_dir hs (1, 0)).congr_of_eventuallyEq
    (sRho_eventually_eq hs)).comp_hasDerivAt e (hasDerivAt_slice_e ρ e)).deriv
  have he := (((hasFDerivAt_partial_dir hs (0, 1)).congr_of_eventuallyEq
    (sE_eventually_eq hs)).comp_hasDerivAt ρ (hasDerivAt_slice_rho ρ e)).deriv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hr he
  change sRhoE s ρ e = fderiv ℝ (fderiv ℝ (Function.uncurry s)) (ρ, e) (0, 1) (1, 0) at hr
  change sERho s ρ e = fderiv ℝ (fderiv ℝ (Function.uncurry s)) (ρ, e) (1, 0) (0, 1) at he
  exact hr.trans (((hs.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)).trans he.symm)

/-- Total Fréchet derivative of `(ρ, e) ↦ sRho s ρ e` at any `C²` point of `Function.uncurry s`.
-/
theorem hasFDerivAt_sRho {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ sRho s q.1 q.2)
      (sRhoRho s ρ e • ContinuousLinearMap.fst ℝ ℝ ℝ +
        sRhoE s ρ e • ContinuousLinearMap.snd ℝ ℝ ℝ) (ρ, e) := by
  have hfd := (hasFDerivAt_partial_dir hs (1, 0)).congr_of_eventuallyEq (sRho_eventually_eq hs)
  have hrr := (hfd.comp_hasDerivAt ρ (hasDerivAt_slice_rho ρ e)).deriv
  have hre := (hfd.comp_hasDerivAt e (hasDerivAt_slice_e ρ e)).deriv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hrr hre
  change sRhoRho s ρ e = fderiv ℝ (fderiv ℝ (Function.uncurry s)) (ρ, e) (1, 0) (1, 0) at hrr
  change sRhoE s ρ e = fderiv ℝ (fderiv ℝ (Function.uncurry s)) (ρ, e) (0, 1) (1, 0) at hre
  refine hfd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hv, map_add,
    map_smul, map_smul, add_apply, smul_apply, smul_apply, ← hrr, ← hre]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]; ring

/-- Total Fréchet derivative of `(ρ, e) ↦ sE s ρ e` at any `C²` point of `Function.uncurry s`. -/
theorem hasFDerivAt_sE {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ sE s q.1 q.2)
      (sRhoE s ρ e • ContinuousLinearMap.fst ℝ ℝ ℝ +
        sEE s ρ e • ContinuousLinearMap.snd ℝ ℝ ℝ) (ρ, e) := by
  have hfd := (hasFDerivAt_partial_dir hs (0, 1)).congr_of_eventuallyEq (sE_eventually_eq hs)
  have her := (hfd.comp_hasDerivAt ρ (hasDerivAt_slice_rho ρ e)).deriv
  have hee := (hfd.comp_hasDerivAt e (hasDerivAt_slice_e ρ e)).deriv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at her hee
  change sERho s ρ e = fderiv ℝ (fderiv ℝ (Function.uncurry s)) (ρ, e) (1, 0) (0, 1) at her
  change sEE s ρ e = fderiv ℝ (fderiv ℝ (Function.uncurry s)) (ρ, e) (0, 1) (0, 1) at hee
  refine hfd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hv, map_add,
    map_smul, map_smul, add_apply, smul_apply, smul_apply, ← her, ← hee,
    ← sRhoE_eq_sERho_of_contDiffAt hs]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]; ring

/-- Spatial multivariable chain rule for `y ↦ s (ρf y) (ef y)` on a real normed space `E`. -/
theorem hasFDerivAt_comp_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ → ℝ → ℝ} {ρf ef : E → ℝ} {ρ' e' : E →L[ℝ] ℝ} {x : E}
    (hs : DifferentiableAt ℝ (Function.uncurry s) (ρf x, ef x))
    (hρ : HasFDerivAt ρf ρ' x) (he : HasFDerivAt ef e' x) :
    HasFDerivAt (fun y ↦ s (ρf y) (ef y))
      (sRho s (ρf x) (ef x) • ρ' + sE s (ρf x) (ef x) • e') x := by
  refine ((hasFDerivAt_uncurry hs).comp x (hρ.prodMk he)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [smul_eq_mul]

/-- Spatial multivariable chain rule for `y ↦ sRho s (ρf y) (ef y)` on a real normed space `E`. -/
theorem hasFDerivAt_sRho_comp_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ → ℝ → ℝ} {ρf ef : E → ℝ} {ρ' e' : E →L[ℝ] ℝ} {x : E}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρf x, ef x))
    (hρ : HasFDerivAt ρf ρ' x) (he : HasFDerivAt ef e' x) :
    HasFDerivAt (fun y ↦ sRho s (ρf y) (ef y))
      (sRhoRho s (ρf x) (ef x) • ρ' + sRhoE s (ρf x) (ef x) • e') x := by
  refine ((hasFDerivAt_sRho hs).comp x (hρ.prodMk he)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [smul_eq_mul]

/-- Spatial multivariable chain rule for `y ↦ sE s (ρf y) (ef y)` on a real normed space `E`. -/
theorem hasFDerivAt_sE_comp_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ → ℝ → ℝ} {ρf ef : E → ℝ} {ρ' e' : E →L[ℝ] ℝ} {x : E}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρf x, ef x))
    (hρ : HasFDerivAt ρf ρ' x) (he : HasFDerivAt ef e' x) :
    HasFDerivAt (fun y ↦ sE s (ρf y) (ef y))
      (sRhoE s (ρf x) (ef x) • ρ' + sEE s (ρf x) (ef x) • e') x := by
  refine ((hasFDerivAt_sE hs).comp x (hρ.prodMk he)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [smul_eq_mul]

/-- Time-derivative multivariable chain rule for `t ↦ s (ρf t) (ef t)`. -/
theorem hasDerivAt_comp_time {s : ℝ → ℝ → ℝ} {ρf ef : ℝ → ℝ} {ρ' e' t : ℝ}
    (hs : DifferentiableAt ℝ (Function.uncurry s) (ρf t, ef t))
    (hρ : HasDerivAt ρf ρ' t) (he : HasDerivAt ef e' t) :
    HasDerivAt (fun τ ↦ s (ρf τ) (ef τ))
      (sRho s (ρf t) (ef t) * ρ' + sE s (ρf t) (ef t) * e') t := by
  have h := (hasFDerivAt_uncurry hs).comp_hasDerivAt t (hρ.prodMk he)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul] at h
  exact h

end PartialDerivatives

/-! ### Thermodynamic state variables and specific-volume convexity -/

section SpecificVolumeConvexity

/-- Thermodynamic temperature $T(\rho, e) = (\partial_e s(\rho, e))^{-1}$. -/
def tempOfEntropy (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ := (sE s ρ e)⁻¹

/-- Definitional unfolding of `tempOfEntropy`. -/
theorem tempOfEntropy_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : tempOfEntropy s ρ e = (sE s ρ e)⁻¹ := rfl

/-- Thermodynamic pressure
$p(\rho, e) = -\rho^2 \partial_\rho s(\rho, e) / \partial_e s(\rho, e)$. -/
def pressureOfEntropy (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ := -(ρ ^ 2 * sRho s ρ e) / sE s ρ e

/-- Definitional unfolding of `pressureOfEntropy`. -/
theorem pressureOfEntropy_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    pressureOfEntropy s ρ e = -(ρ ^ 2 * sRho s ρ e) / sE s ρ e := rfl

/-- Fundamental Gibbs identity $p \partial_e s + \rho^2 \partial_\rho s = 0$. -/
theorem pressure_mul_sE_add_sq_mul_sRho {s : ℝ → ℝ → ℝ} {ρ e : ℝ} (hsE : sE s ρ e ≠ 0) :
    pressureOfEntropy s ρ e * sE s ρ e + ρ ^ 2 * sRho s ρ e = 0 := by
  rw [pressureOfEntropy_def]; field_simp [hsE]; ring

/-- Negated specific entropy in specific-volume and internal-energy coordinates
$\tilde{s}(\tau, e) = -s(\tau^{-1}, e)$. -/
def negEntropyInvVol (s : ℝ → ℝ → ℝ) (q : ℝ × ℝ) : ℝ := -s q.1⁻¹ q.2

/-- Definitional unfolding of `negEntropyInvVol`. -/
theorem negEntropyInvVol_def (s : ℝ → ℝ → ℝ) (q : ℝ × ℝ) :
    negEntropyInvVol s q = -s q.1⁻¹ q.2 := rfl

/-- First convexity coefficient
$A = 2\rho s_\rho + \rho^2 s_{\rho\rho} = \partial_\rho(\rho^2 s_\rho)$. -/
def entropyConvexA (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ :=
  2 * ρ * sRho s ρ e + ρ ^ 2 * sRhoRho s ρ e

/-- Definitional unfolding of `entropyConvexA`. -/
theorem entropyConvexA_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    entropyConvexA s ρ e = 2 * ρ * sRho s ρ e + ρ ^ 2 * sRhoRho s ρ e := rfl

/-- Derivative identity `entropyConvexA s ρ e = deriv (fun r ↦ r ^ 2 * sRho s r e) ρ`. -/
theorem entropyConvexA_eq_deriv {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) :
    entropyConvexA s ρ e = deriv (fun r : ℝ ↦ r ^ 2 * sRho s r e) ρ := by
  have hsRho : HasDerivAt (fun r : ℝ ↦ sRho s r e) (sRhoRho s ρ e) ρ := by
    have h := (hasFDerivAt_sRho hs).comp_hasDerivAt ρ (hasDerivAt_slice_rho ρ e)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero] at h
    exact h
  rw [entropyConvexA_def, show (fun r : ℝ ↦ r ^ 2 * sRho s r e) =
      (fun r ↦ r ^ 2) * fun r ↦ sRho s r e from rfl, ((hasDerivAt_pow 2 ρ).mul hsRho).deriv]
  ring

/-- Mixed convexity coefficient $B = \rho s_{\rho e}$. -/
def entropyConvexB (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ := ρ * sRhoE s ρ e

/-- Definitional unfolding of `entropyConvexB`. -/
theorem entropyConvexB_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : entropyConvexB s ρ e = ρ * sRhoE s ρ e := rfl

/-- Pure internal-energy convexity coefficient $C = s_{ee}$. -/
def entropyConvexC (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ := sEE s ρ e

/-- Definitional unfolding of `entropyConvexC`. -/
theorem entropyConvexC_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : entropyConvexC s ρ e = sEE s ρ e := rfl

/-- Convexity determinant $A C - B^2$ of $-s(\tau^{-1}, e)$. -/
def entropyConvexDet (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ :=
  entropyConvexA s ρ e * entropyConvexC s ρ e - entropyConvexB s ρ e ^ 2

/-- Definitional unfolding of `entropyConvexDet`. -/
theorem entropyConvexDet_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    entropyConvexDet s ρ e =
      entropyConvexA s ρ e * entropyConvexC s ρ e - entropyConvexB s ρ e ^ 2 := rfl

/-- Admissible convex thermodynamic state: $\rho > 0$, $s$ is $C^2$ at $(\rho, e)$,
$s_e > 0$, $A < 0$, $C < 0$, and $A C - B^2 > 0$. -/
def IsConvexThermoState (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : Prop :=
  0 < ρ ∧ ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e) ∧ 0 < sE s ρ e ∧
    entropyConvexA s ρ e < 0 ∧ entropyConvexC s ρ e < 0 ∧ 0 < entropyConvexDet s ρ e

/-- Equivalence unfolding `IsConvexThermoState`. -/
@[simp, grind =]
theorem isConvexThermoState_iff (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    IsConvexThermoState s ρ e ↔
      0 < ρ ∧ ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e) ∧ 0 < sE s ρ e ∧
        entropyConvexA s ρ e < 0 ∧ entropyConvexC s ρ e < 0 ∧ 0 < entropyConvexDet s ρ e := Iff.rfl

private lemma quad2_pos_iff (a b c : ℝ) :
    (0 < a ∧ 0 < a * c - b ^ 2) ↔
      ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  constructor
  · rintro ⟨ha, hdet⟩ x y hxy
    have hid : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
        (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
    refine pos_of_mul_pos_right (hid ▸ ?_) ha.le
    by_cases hy : y = 0
    · subst hy
      simp only [mul_zero, add_zero, zero_pow two_ne_zero, mul_pow]
      exact mul_pos (sq_pos_of_ne_zero ha.ne')
        (sq_pos_of_ne_zero (hxy.resolve_right (not_not.mpr rfl)))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hy))
  · intro hpos
    have ha : 0 < a := by simpa using hpos 1 0 (Or.inl one_ne_zero)
    have hval := mul_pos ha (hpos (-b / a) 1 (Or.inr one_ne_zero))
    have hid : a * (a * (-b / a) ^ 2 + 2 * b * (-b / a) * 1 + c * 1 ^ 2) = a * c - b ^ 2 := by
      field_simp [ha.ne']; ring
    exact ⟨ha, by linarith⟩

private lemma quad2_nonneg_iff (a b c : ℝ) :
    (0 ≤ a ∧ 0 ≤ c ∧ 0 ≤ a * c - b ^ 2) ↔
      ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  constructor
  · rintro ⟨ha, hc, hdet⟩ x y
    rcases ha.eq_or_lt with rfl | ha'
    · have hb : b = 0 := by nlinarith [sq_nonneg b]
      subst hb; simpa using mul_nonneg hc (sq_nonneg y)
    · have hid : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
          (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
      exact nonneg_of_mul_nonneg_right
        (hid ▸ add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))) ha'
  · intro hnn
    have ha : 0 ≤ a := by simpa using hnn 1 0
    have hc : 0 ≤ c := by simpa using hnn 0 1
    refine ⟨ha, hc, ?_⟩
    rcases ha.eq_or_lt with rfl | ha'
    · by_cases hb : b = 0
      · subst hb; simp
      · exfalso
        have hbad := hnn (-(c + 1) / (2 * b)) 1
        have hid : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) * 1 + c * 1 ^ 2 =
            -1 := by field_simp [hb]; ring
        linarith
    · have hval := hnn (-b) a
      rw [show a * (-b) ^ 2 + 2 * b * (-b) * a + c * a ^ 2 = a * (a * c - b ^ 2) by ring] at hval
      exact nonneg_of_mul_nonneg_right hval ha'

/-- Exact second Fréchet derivative of `negEntropyInvVol s` at `(τ, e)` for `0 < τ`. -/
theorem fderiv_fderiv_negEntropyInvVol {s : ℝ → ℝ → ℝ} {τ e : ℝ} (hτ : 0 < τ)
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (τ⁻¹, e)) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (negEntropyInvVol s)) (τ, e) v w =
      (-τ⁻¹ ^ 2 * entropyConvexA s τ⁻¹ e) * v.1 * w.1 +
        (τ⁻¹ * entropyConvexB s τ⁻¹ e) * (v.1 * w.2 + v.2 * w.1) +
        (-entropyConvexC s τ⁻¹ e) * v.2 * w.2 := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1⁻¹, q.2)
  have hdiff_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 (τ, e),
      q.1 ≠ 0 ∧ DifferentiableAt ℝ (Function.uncurry s) (φ q) :=
    (continuousAt_fst.eventually_ne hτ.ne').and
      (((continuousAt_fst.inv₀ hτ.ne').prodMk continuousAt_snd).eventually
        ((hs.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)))
  have hfd_ev : (fderiv ℝ (negEntropyInvVol s)) =ᶠ[𝓝 (τ, e)]
      fun q : ℝ × ℝ ↦ (q.1⁻¹ ^ 2 * sRho s q.1⁻¹ q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-sE s q.1⁻¹ q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    hdiff_ev.mono fun q hq ↦ by
      have hφq : HasFDerivAt φ
          ((-(q.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
        ((hasDerivAt_inv hq.1).comp_hasFDerivAt q hasFDerivAt_fst).prodMk hasFDerivAt_snd
      refine (((hasFDerivAt_uncurry hq.2).comp q hφq).neg).fderiv.trans
        (ContinuousLinearMap.ext fun u ↦ ?_)
      simp only [neg_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, inv_pow]; ring
  have hinv_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1⁻¹)
      (-(τ ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (τ, e) :=
    (hasDerivAt_inv hτ.ne').comp_hasFDerivAt (τ, e) hasFDerivAt_fst
  have hφ_fd : HasFDerivAt φ ((-(τ ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) (τ, e) := hinv_fd.prodMk hasFDerivAt_snd
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * τ⁻¹) τ⁻¹ :=
    (hasDerivAt_pow 2 τ⁻¹).congr_deriv (by norm_num)
  have hα := (hpow.comp_hasFDerivAt (τ, e) hinv_fd).mul
    ((hasFDerivAt_sRho hs).comp (τ, e) hφ_fd)
  have hβ := ((hasFDerivAt_sE hs).comp (τ, e) hφ_fd).neg
  have hD2_raw := (hα.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (hβ.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  change HasFDerivAt (fun q : ℝ × ℝ ↦
      (q.1⁻¹ ^ 2 * sRho s q.1⁻¹ q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-sE s q.1⁻¹ q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) _ (τ, e) at hD2_raw
  have hD2 := hD2_raw.congr_of_eventuallyEq hfd_ev
  rw [hD2.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, neg_apply, smul_eq_mul, Function.comp_apply, φ,
    entropyConvexA_def, entropyConvexB_def, entropyConvexC_def]
  field_simp [hτ.ne']; ring

/-- Pointwise Hessian positive-definiteness equivalence for `negEntropyInvVol s` at `(τ, e)`
with `0 < τ`. -/
theorem posDef_hessian_negEntropyInvVol_iff {s : ℝ → ℝ → ℝ} {τ e : ℝ} (hτ : 0 < τ)
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (τ⁻¹, e)) :
    (∀ v : ℝ × ℝ, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (negEntropyInvVol s)) (τ, e) v v) ↔
      entropyConvexA s τ⁻¹ e < 0 ∧ entropyConvexC s τ⁻¹ e < 0 ∧
        0 < entropyConvexDet s τ⁻¹ e := by
  have hform : ∀ v : ℝ × ℝ, fderiv ℝ (fderiv ℝ (negEntropyInvVol s)) (τ, e) v v =
      (-entropyConvexA s τ⁻¹ e) * (τ⁻¹ * v.1) ^ 2 +
        2 * entropyConvexB s τ⁻¹ e * (τ⁻¹ * v.1) * v.2 +
        (-entropyConvexC s τ⁻¹ e) * v.2 ^ 2 := fun v ↦ by
    rw [fderiv_fderiv_negEntropyInvVol hτ hs v v]; ring
  have hquad := quad2_pos_iff (-entropyConvexA s τ⁻¹ e) (entropyConvexB s τ⁻¹ e)
    (-entropyConvexC s τ⁻¹ e)
  constructor
  · intro hpos
    obtain ⟨hAneg, hdet⟩ := hquad.mpr fun x y hxy ↦ by
      have hne : (τ * x, y) ≠ 0 := fun h0 ↦ hxy.elim
        (fun hx ↦ hx ((mul_eq_zero.mp (congrArg Prod.fst h0)).resolve_left hτ.ne'))
        (fun hy ↦ hy (congrArg Prod.snd h0))
      have hval := hpos (τ * x, y) hne
      rwa [hform, show τ⁻¹ * (τ * x) = x by field_simp [hτ.ne']] at hval
    have hDet : 0 < entropyConvexDet s τ⁻¹ e := by rw [entropyConvexDet_def]; linarith
    exact ⟨by linarith, by nlinarith [sq_nonneg (entropyConvexB s τ⁻¹ e)], hDet⟩
  · rintro ⟨hA, _, hDet⟩ v hv
    rw [hform]
    exact hquad.mp ⟨by linarith, by rw [entropyConvexDet_def] at hDet; linarith⟩
      (τ⁻¹ * v.1) v.2 (by
        by_cases hv1 : v.1 = 0
        · exact Or.inr fun hv2 ↦ hv (Prod.ext hv1 hv2)
        · exact Or.inl (mul_ne_zero (inv_ne_zero hτ.ne') hv1))

/-- Global strict convexity of `negEntropyInvVol s` on an open convex set `U ⊆ (0, ∞) × ℝ`. -/
theorem strictConvexOn_negEntropyInvVol_of_open_convex {s : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hUconv : Convex ℝ U) (hτ : ∀ q ∈ U, 0 < q.1)
    (hcd : ∀ q ∈ U, ContDiffAt ℝ 2 (Function.uncurry s) (q.1⁻¹, q.2))
    (hA : ∀ q ∈ U, entropyConvexA s q.1⁻¹ q.2 < 0)
    (hC : ∀ q ∈ U, entropyConvexC s q.1⁻¹ q.2 < 0)
    (hDet : ∀ q ∈ U, 0 < entropyConvexDet s q.1⁻¹ q.2) :
    StrictConvexOn ℝ U (negEntropyInvVol s) := by
  have hC2 : ContDiffOn ℝ 2 (negEntropyInvVol s) U := fun q hq ↦
    (((hcd q hq).comp q ((contDiffAt_fst.inv (hτ q hq).ne').prodMk contDiffAt_snd)).neg
      ).contDiffWithinAt
  exact Convex.strictConvexOn_of_hessian_pos hU hUconv hC2 fun q hq v hv ↦
    (posDef_hessian_negEntropyInvVol_iff (hτ q hq) (hcd q hq)).mpr
      ⟨hA q hq, hC q hq, hDet q hq⟩ v hv

end SpecificVolumeConvexity

/-! ### Thermodynamic metric, specific heat `c_p`, `(p, T)` Jacobian, and Harten block -/

section MetricSpecificHeatAndHarten

private lemma matrix_finTwo_isHermitian_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.IsHermitian ↔ M 0 1 = M 1 0 := by
  rw [Matrix.IsHermitian]
  exact ⟨fun h ↦ by simpa using congrFun (congrFun h 1) 0,
    fun h ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [h]⟩

private lemma matrix_finTwo_quad (M : Matrix (Fin 2) (Fin 2) ℝ) (h01 : M 0 1 = M 1 0)
    (x : Fin 2 → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) = M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01, Pi.star_apply, star_trivial]; ring

/-- Characterization of positive-definiteness for real `2×2` matrices via symmetry, positive
`(0, 0)` entry, and positive determinant. -/
theorem matrix_finTwo_posDef_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.PosDef ↔ M 0 1 = M 1 0 ∧ 0 < M 0 0 ∧ 0 < M 0 0 * M 1 1 - M 0 1 ^ 2 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, matrix_finTwo_isHermitian_iff]
  constructor
  · rintro ⟨h01, hpos⟩
    obtain ⟨h00, hdet⟩ := (quad2_pos_iff (M 0 0) (M 0 1) (M 1 1)).mpr fun a b hab ↦ by
      have hne : ![a, b] ≠ (0 : Fin 2 → ℝ) := fun h0 ↦ hab.elim
        (fun ha ↦ ha (by simpa using congrFun h0 0))
        (fun hb ↦ hb (by simpa using congrFun h0 1))
      have hq := hpos hne
      rw [matrix_finTwo_quad M h01 ![a, b]] at hq
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hq
    exact ⟨h01, h00, hdet⟩
  · rintro ⟨h01, h00, hdet⟩
    refine ⟨h01, fun x hx ↦ ?_⟩
    have hxy : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hnot; push Not at hnot; exact hx (funext fun i ↦ by fin_cases i <;> simp [hnot])
    rw [matrix_finTwo_quad M h01]
    exact (quad2_pos_iff (M 0 0) (M 0 1) (M 1 1)).mp ⟨h00, hdet⟩ (x 0) (x 1) hxy

/-- Characterization of positive-semidefiniteness for real `2×2` matrices via symmetry,
nonnegative diagonal entries, and nonnegative determinant. -/
theorem matrix_finTwo_posSemidef_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.PosSemidef ↔
      M 0 1 = M 1 0 ∧ 0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ 0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, matrix_finTwo_isHermitian_iff]
  constructor
  · rintro ⟨h01, hnn⟩
    obtain ⟨h00, h11, hdet⟩ := (quad2_nonneg_iff (M 0 0) (M 0 1) (M 1 1)).mpr fun a b ↦ by
      have hq := hnn ![a, b]
      rw [matrix_finTwo_quad M h01 ![a, b]] at hq
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hq
    exact ⟨h01, h00, h11, hdet⟩
  · rintro ⟨h01, h00, h11, hdet⟩
    refine ⟨h01, fun x ↦ ?_⟩
    rw [matrix_finTwo_quad M h01]
    exact (quad2_nonneg_iff (M 0 0) (M 0 1) (M 1 1)).mp ⟨h00, h11, hdet⟩ (x 0) (x 1)

/-- Symmetric `2×2` thermodynamic metric matrix $K_M(\rho, e)$ in $(\rho, e)$-coordinates. -/
def thermoMetricMat (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-entropyConvexA s ρ e / ρ, -entropyConvexB s ρ e],
    ![-entropyConvexB s ρ e, -ρ * entropyConvexC s ρ e]]

/-- Definitional unfolding of `thermoMetricMat`. -/
theorem thermoMetricMat_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    thermoMetricMat s ρ e =
      Matrix.of ![![-entropyConvexA s ρ e / ρ, -entropyConvexB s ρ e],
        ![-entropyConvexB s ρ e, -ρ * entropyConvexC s ρ e]] := rfl

/-- Symmetry of `thermoMetricMat`. -/
@[simp]
theorem thermoMetricMat_transpose (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    (thermoMetricMat s ρ e)ᵀ = thermoMetricMat s ρ e := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [thermoMetricMat_def]

private lemma thermoMetricMat_det {s : ℝ → ℝ → ℝ} {ρ e : ℝ} (hρ : ρ ≠ 0) :
    (thermoMetricMat s ρ e).det = entropyConvexDet s ρ e := by
  rw [thermoMetricMat_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, entropyConvexDet_def]
  field_simp [hρ]

/-- Positive definiteness of `thermoMetricMat s ρ e` at any convex thermodynamic state. -/
theorem thermoMetricMat_posDef {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : IsConvexThermoState s ρ e) : (thermoMetricMat s ρ e).PosDef := by
  rw [matrix_finTwo_posDef_iff]
  have hdet : (thermoMetricMat s ρ e).det = entropyConvexDet s ρ e := thermoMetricMat_det hs.1.ne'
  rw [Matrix.det_fin_two] at hdet
  simp only [thermoMetricMat_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hdet ⊢
  rw [← sq] at hdet
  exact ⟨trivial, div_pos (neg_pos.mpr hs.2.2.2.1) hs.1, hdet ▸ hs.2.2.2.2.2⟩

/-- Viscous dissipation coefficient matrix
$J_1(\varepsilon, \rho, e) = -\varepsilon K_M(\rho, e)$. -/
def j1CoeffMat (eps : ℝ) (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-eps) • thermoMetricMat s ρ e

/-- Definitional unfolding of `j1CoeffMat`. -/
theorem j1CoeffMat_def (eps : ℝ) (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    j1CoeffMat eps s ρ e = (-eps) • thermoMetricMat s ρ e := rfl

/-- Positive definiteness of `-j1CoeffMat eps s ρ e` for `0 < eps` at a convex thermodynamic
state. -/
theorem neg_j1CoeffMat_posDef {eps : ℝ} {s : ℝ → ℝ → ℝ} {ρ e : ℝ} (heps : 0 < eps)
    (hs : IsConvexThermoState s ρ e) : (-j1CoeffMat eps s ρ e).PosDef := by
  rw [j1CoeffMat_def, neg_smul, neg_neg]
  have hK := (matrix_finTwo_posDef_iff (thermoMetricMat s ρ e)).mp (thermoMetricMat_posDef hs)
  rw [matrix_finTwo_posDef_iff]
  simp only [Matrix.smul_apply, smul_eq_mul]
  refine ⟨congrArg (eps * ·) hK.1, mul_pos heps hK.2.1, ?_⟩
  rw [show eps * thermoMetricMat s ρ e 0 0 * (eps * thermoMetricMat s ρ e 1 1) -
      (eps * thermoMetricMat s ρ e 0 1) ^ 2 =
      eps ^ 2 * (thermoMetricMat s ρ e 0 0 * thermoMetricMat s ρ e 1 1 -
        thermoMetricMat s ρ e 0 1 ^ 2) by ring]
  exact mul_pos (sq_pos_of_pos heps) hK.2.2

private lemma inner_quad_pos_of_posDef {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (u v : E) :
    0 ≤ M 0 0 * ‖u‖ ^ 2 + 2 * M 0 1 * ⟪u, v⟫_ℝ + M 1 1 * ‖v‖ ^ 2 ∧
      ((u ≠ 0 ∨ v ≠ 0) → 0 < M 0 0 * ‖u‖ ^ 2 + 2 * M 0 1 * ⟪u, v⟫_ℝ + M 1 1 * ‖v‖ ^ 2) := by
  obtain ⟨_, h00, hdet⟩ := (matrix_finTwo_posDef_iff M).mp hM
  have hid : M 0 0 * (M 0 0 * ‖u‖ ^ 2 + 2 * M 0 1 * ⟪u, v⟫_ℝ + M 1 1 * ‖v‖ ^ 2) =
      ‖M 0 0 • u + M 0 1 • v‖ ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg h00.le, Real.norm_eq_abs,
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial, mul_pow, sq_abs]; ring
  refine ⟨nonneg_of_mul_nonneg_right
      (hid ▸ add_nonneg (sq_nonneg _) (mul_nonneg hdet.le (sq_nonneg _))) h00, fun huv ↦ ?_⟩
  refine pos_of_mul_pos_right (hid ▸ ?_) h00.le
  by_cases hv : v = 0
  · subst hv
    simp only [smul_zero, add_zero, norm_smul, Real.norm_of_nonneg h00.le, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, mul_pow]
    exact mul_pos (sq_pos_of_pos h00)
      (sq_pos_of_pos (norm_pos_iff.mpr (huv.resolve_right (not_not.mpr rfl))))
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos hdet (sq_pos_of_pos (norm_pos_iff.mpr hv)))

/-- Nonpositivity of the `j1CoeffMat` bilinear form on any real inner product space `E`. -/
theorem j1CoeffMat_inner_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {eps : ℝ} {s : ℝ → ℝ → ℝ} {ρ e : ℝ} (heps : 0 < eps) (hs : IsConvexThermoState s ρ e)
    (u v : E) :
    j1CoeffMat eps s ρ e 0 0 * ‖u‖ ^ 2 + 2 * j1CoeffMat eps s ρ e 0 1 * ⟪u, v⟫_ℝ +
      j1CoeffMat eps s ρ e 1 1 * ‖v‖ ^ 2 ≤ 0 := by
  have h := (inner_quad_pos_of_posDef (neg_j1CoeffMat_posDef heps hs) u v).1
  simp only [Matrix.neg_apply] at h; linarith

/-- Strict negativity of the `j1CoeffMat` bilinear form on `E` for `(u, v) ≠ (0, 0)`. -/
theorem j1CoeffMat_inner_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {eps : ℝ} {s : ℝ → ℝ → ℝ} {ρ e : ℝ} (heps : 0 < eps) (hs : IsConvexThermoState s ρ e)
    {u v : E} (huv : u ≠ 0 ∨ v ≠ 0) :
    j1CoeffMat eps s ρ e 0 0 * ‖u‖ ^ 2 + 2 * j1CoeffMat eps s ρ e 0 1 * ⟪u, v⟫_ℝ +
      j1CoeffMat eps s ρ e 1 1 * ‖v‖ ^ 2 < 0 := by
  have h := (inner_quad_pos_of_posDef (neg_j1CoeffMat_posDef heps hs) u v).2 huv
  simp only [Matrix.neg_apply] at h; linarith

/-- Nonnegativity of `∑ i, x i ⬝ᵥ ((-j1CoeffMat eps s ρ e) *ᵥ x i)`. -/
theorem sum_dotProduct_neg_j1CoeffMat_nonneg {ι : Type*} [Fintype ι] {eps : ℝ}
    {s : ℝ → ℝ → ℝ} {ρ e : ℝ} (heps : 0 < eps) (hs : IsConvexThermoState s ρ e)
    (x : ι → Fin 2 → ℝ) :
    0 ≤ ∑ i : ι, x i ⬝ᵥ ((-j1CoeffMat eps s ρ e) *ᵥ x i) := by
  have hM := neg_j1CoeffMat_posDef heps hs
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hM.posSemidef.dotProduct_mulVec_nonneg (x i)

/-- Strict positivity of `∑ i, x i ⬝ᵥ ((-j1CoeffMat eps s ρ e) *ᵥ x i)` for `x ≠ 0`. -/
theorem sum_dotProduct_neg_j1CoeffMat_pos {ι : Type*} [Fintype ι] {eps : ℝ}
    {s : ℝ → ℝ → ℝ} {ρ e : ℝ} (heps : 0 < eps) (hs : IsConvexThermoState s ρ e)
    {x : ι → Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < ∑ i : ι, x i ⬝ᵥ ((-j1CoeffMat eps s ρ e) *ᵥ x i) := by
  have hM := neg_j1CoeffMat_posDef heps hs
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, x i₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hx (funext h0)
  exact Finset.sum_pos' (fun i _ ↦ by simpa using hM.posSemidef.dotProduct_mulVec_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, by simpa using hM.dotProduct_mulVec_pos hi₀⟩

/-- Nonpositivity and strict negativity of the finite sum of `j1CoeffMat` quadratic forms. -/
theorem sum_j1CoeffMat_inner_nonpos_and_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] {eps : ℝ} {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (heps : 0 < eps) (hs : IsConvexThermoState s ρ e) (u v : ι → E) :
    (∑ k : ι, (j1CoeffMat eps s ρ e 0 0 * ‖u k‖ ^ 2 +
        2 * j1CoeffMat eps s ρ e 0 1 * ⟪u k, v k⟫_ℝ +
        j1CoeffMat eps s ρ e 1 1 * ‖v k‖ ^ 2) ≤ 0) ∧
      ((u ≠ 0 ∨ v ≠ 0) →
        ∑ k : ι, (j1CoeffMat eps s ρ e 0 0 * ‖u k‖ ^ 2 +
          2 * j1CoeffMat eps s ρ e 0 1 * ⟪u k, v k⟫_ℝ +
          j1CoeffMat eps s ρ e 1 1 * ‖v k‖ ^ 2) < 0) := by
  refine ⟨Finset.sum_nonpos fun k _ ↦ j1CoeffMat_inner_nonpos heps hs (u k) (v k), fun huv ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ι, u k₀ ≠ 0 ∨ v k₀ ≠ 0 := by
    by_contra h0; push Not at h0
    exact huv.elim (fun hu ↦ hu (funext fun k ↦ (h0 k).1)) (fun hv ↦ hv (funext fun k ↦ (h0 k).2))
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  exact Finset.sum_pos'
    (fun k _ ↦ neg_nonneg.mpr (j1CoeffMat_inner_nonpos heps hs (u k) (v k)))
    ⟨k₀, Finset.mem_univ k₀, neg_pos.mpr (j1CoeffMat_inner_neg heps hs hk₀)⟩

/-- Specific heat at constant pressure $c_p(\rho, e)$ defined from entropy derivatives. -/
def specificHeatCp (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ :=
  -(entropyConvexA s ρ e * sE s ρ e ^ 2 -
    2 * ρ * sRho s ρ e * sE s ρ e * entropyConvexB s ρ e +
    ρ ^ 2 * sRho s ρ e ^ 2 * entropyConvexC s ρ e) / entropyConvexDet s ρ e

/-- Definitional unfolding of `specificHeatCp`. -/
theorem specificHeatCp_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    specificHeatCp s ρ e =
      -(entropyConvexA s ρ e * sE s ρ e ^ 2 -
        2 * ρ * sRho s ρ e * sE s ρ e * entropyConvexB s ρ e +
        ρ ^ 2 * sRho s ρ e ^ 2 * entropyConvexC s ρ e) / entropyConvexDet s ρ e := rfl

/-- Strict positivity of `specificHeatCp s ρ e` at any convex thermodynamic state. -/
theorem specificHeatCp_pos {s : ℝ → ℝ → ℝ} {ρ e : ℝ} (hs : IsConvexThermoState s ρ e) :
    0 < specificHeatCp s ρ e := by
  have hq := (quad2_pos_iff (-entropyConvexA s ρ e) (entropyConvexB s ρ e)
    (-entropyConvexC s ρ e)).mp
    ⟨by linarith [hs.2.2.2.1], by rw [neg_mul_neg, ← entropyConvexDet_def]; exact hs.2.2.2.2.2⟩
    (sE s ρ e) (ρ * sRho s ρ e) (Or.inl hs.2.2.1.ne')
  rw [specificHeatCp_def, show -(entropyConvexA s ρ e * sE s ρ e ^ 2 -
      2 * ρ * sRho s ρ e * sE s ρ e * entropyConvexB s ρ e +
      ρ ^ 2 * sRho s ρ e ^ 2 * entropyConvexC s ρ e) =
      (-entropyConvexA s ρ e) * sE s ρ e ^ 2 +
        2 * entropyConvexB s ρ e * sE s ρ e * (ρ * sRho s ρ e) +
        (-entropyConvexC s ρ e) * (ρ * sRho s ρ e) ^ 2 by ring]
  exact div_pos hq hs.2.2.2.2.2

/-- Exact bilinear representation `specificHeatCp s ρ e = ρ * (g ⬝ᵥ K_M⁻¹ *ᵥ g)`. -/
theorem specificHeatCp_eq_rho_mul_inv_dot {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : IsConvexThermoState s ρ e) :
    specificHeatCp s ρ e =
      ρ * (![sRho s ρ e, sE s ρ e] ⬝ᵥ
        ((thermoMetricMat s ρ e)⁻¹ *ᵥ ![sRho s ρ e, sE s ρ e])) := by
  rw [Matrix.inv_def, thermoMetricMat_det hs.1.ne', Ring.inverse_eq_inv]
  simp only [Matrix.adjugate_fin_two, thermoMetricMat_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.mulVec, smul_eq_mul, Matrix.cons_val_fin_one]
  rw [specificHeatCp_def]
  field_simp [hs.1.ne', hs.2.2.2.2.2.ne']; ring

private lemma thermoMetricMat_inv_mulVec_grad_spec {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : IsConvexThermoState s ρ e) :
    let K := thermoMetricMat s ρ e
    let g : Fin 2 → ℝ := ![sRho s ρ e, sE s ρ e]
    let w : Fin 2 → ℝ := K⁻¹ *ᵥ g
    K *ᵥ w = g ∧ w ≠ 0 ∧ g ⬝ᵥ w = specificHeatCp s ρ e / ρ := by
  intro K g w
  have hKw : K *ᵥ w = g := by
    rw [show w = K⁻¹ *ᵥ g from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((thermoMetricMat_det hs.1.ne').symm ▸ hs.2.2.2.2.2.ne'.isUnit),
      Matrix.one_mulVec]
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.mulVec_zero] at hKw; exact hs.2.2.1.ne' (by simpa [g] using congrFun hKw.symm 1)
  have hgw : g ⬝ᵥ w = specificHeatCp s ρ e / ρ := by
    have hcp := specificHeatCp_eq_rho_mul_inv_dot hs
    change specificHeatCp s ρ e = ρ * (g ⬝ᵥ w) at hcp
    field_simp [hs.1.ne']; linarith
  exact ⟨hKw, hw_ne, hgw⟩

/-- Jacobian matrix of `(ρ, e) ↦ (pressureOfEntropy s ρ e, tempOfEntropy s ρ e)`. -/
def pressureTempJacobian (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![deriv (fun r ↦ pressureOfEntropy s r e) ρ,
      deriv (fun u ↦ pressureOfEntropy s ρ u) e],
    ![deriv (fun r ↦ tempOfEntropy s r e) ρ, deriv (fun u ↦ tempOfEntropy s ρ u) e]]

/-- Definitional unfolding of `pressureTempJacobian`. -/
theorem pressureTempJacobian_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    pressureTempJacobian s ρ e =
      Matrix.of ![![deriv (fun r ↦ pressureOfEntropy s r e) ρ,
          deriv (fun u ↦ pressureOfEntropy s ρ u) e],
        ![deriv (fun r ↦ tempOfEntropy s r e) ρ, deriv (fun u ↦ tempOfEntropy s ρ u) e]] := rfl

/-- Jacobian determinant of `(ρ, e) ↦ (p, T)`. -/
def pressureTempJacobianDet (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ :=
  (pressureTempJacobian s ρ e).det

/-- Definitional unfolding of `pressureTempJacobianDet`. -/
theorem pressureTempJacobianDet_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    pressureTempJacobianDet s ρ e = (pressureTempJacobian s ρ e).det := rfl

private def ptJacCLM (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((-(entropyConvexA s ρ e * sE s ρ e - ρ * sRho s ρ e * entropyConvexB s ρ e) /
      sE s ρ e ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-(ρ * entropyConvexB s ρ e * sE s ρ e - ρ ^ 2 * sRho s ρ e * entropyConvexC s ρ e) /
      sE s ρ e ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-sRhoE s ρ e / sE s ρ e ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-entropyConvexC s ρ e / sE s ρ e ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_pressure_temp {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) (hsE : sE s ρ e ≠ 0) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ (pressureOfEntropy s q.1 q.2, tempOfEntropy s q.1 q.2))
      (ptJacCLM s ρ e) (ρ, e) := by
  have hT := (hasDerivAt_inv hsE).comp_hasFDerivAt (ρ, e) (hasFDerivAt_sE hs)
  have hsq := (hasDerivAt_pow 2 ρ).comp_hasFDerivAt (ρ, e)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hp_raw := ((hsq.mul (hasFDerivAt_sRho hs)).neg).mul hT
  refine (hp_raw.prodMk hT).congr_fderiv (ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_)
  · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, neg_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.mul_apply, Pi.neg_apply,
      Function.comp_apply, Nat.cast_ofNat, smul_eq_mul, ptJacCLM, entropyConvexA_def,
      entropyConvexB_def, entropyConvexC_def]
    field_simp [hsE]; ring
  · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, neg_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
      smul_eq_mul, ptJacCLM, entropyConvexC_def]
    ring

/-- Exact value `pressureTempJacobianDet s ρ e = entropyConvexDet s ρ e / sE s ρ e ^ 3`. -/
theorem pressureTempJacobianDet_eq {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) (hsE : sE s ρ e ≠ 0) :
    pressureTempJacobianDet s ρ e = entropyConvexDet s ρ e / sE s ρ e ^ 3 := by
  have hfd := hasFDerivAt_pressure_temp hs hsE
  have hfd1 := hfd.comp_hasDerivAt ρ (hasDerivAt_slice_rho ρ e)
  have hfd2 := hfd.comp_hasDerivAt e (hasDerivAt_slice_e ρ e)
  have hpr := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt ρ hfd1).deriv
  have hpu := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt e hfd2).deriv
  have hTr := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt ρ hfd1).deriv
  have hTu := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt e hfd2).deriv
  dsimp only [Function.comp_def, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at hpr hpu hTr hTu
  rw [pressureTempJacobianDet_def, pressureTempJacobian_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hpr, hpu, hTr, hTu,
    ptJacCLM, ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, entropyConvexDet_def, entropyConvexB_def]
  field_simp [hsE]; ring

/-- Positivity of the `(p, T)` Jacobian determinant at any convex thermodynamic state. -/
theorem pressureTempJacobianDet_pos {s : ℝ → ℝ → ℝ} {ρ e : ℝ} (hs : IsConvexThermoState s ρ e) :
    0 < pressureTempJacobianDet s ρ e := by
  rw [pressureTempJacobianDet_eq hs.2.1 hs.2.2.1.ne']
  exact div_pos hs.2.2.2.2.2 (pow_pos hs.2.2.1 3)

/-- Classical thermodynamic identity $T (\partial s / \partial T)_p = c_p$. -/
theorem temp_mul_fderiv_constPressure_eq_specificHeatCp {s : ℝ → ℝ → ℝ} {sPT : ℝ × ℝ → ℝ}
    {ρ e : ℝ} (hs : IsConvexThermoState s ρ e)
    (hsPT_diff : DifferentiableAt ℝ sPT (pressureOfEntropy s ρ e, tempOfEntropy s ρ e))
    (hsPT_eq : ∀ᶠ q in 𝓝 (ρ, e),
      sPT (pressureOfEntropy s q.1 q.2, tempOfEntropy s q.1 q.2) = s q.1 q.2) :
    tempOfEntropy s ρ e *
        fderiv ℝ sPT (pressureOfEntropy s ρ e, tempOfEntropy s ρ e) (0, 1) =
      specificHeatCp s ρ e := by
  have hsE : sE s ρ e ≠ 0 := hs.2.2.1.ne'
  have hDet : entropyConvexDet s ρ e ≠ 0 := hs.2.2.2.2.2.ne'
  have hcomp := (hsPT_diff.hasFDerivAt.comp (ρ, e)
    (hasFDerivAt_pressure_temp hs.2.1 hsE)).congr_of_eventuallyEq (hsPT_eq.mono fun _ h ↦ h.symm)
  have hs_fd := hasFDerivAt_uncurry (hs.2.1.differentiableAt (by norm_num))
  let v : ℝ × ℝ := (-(ptJacCLM s ρ e (0, 1)).1, (ptJacCLM s ρ e (1, 0)).1)
  have hJ : ptJacCLM s ρ e v = (entropyConvexDet s ρ e / sE s ρ e ^ 3) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp only [v, ptJacCLM, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.smul_fst,
      Prod.smul_snd, entropyConvexDet_def, entropyConvexB_def] <;> field_simp [hsE] <;> ring
  have hlin := DFunLike.congr_fun (hcomp.fderiv.symm.trans hs_fd.fderiv) v
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul] at hlin
  rw [hJ, map_smul, smul_eq_mul] at hlin
  have hrhs : sRho s ρ e * v.1 + sE s ρ e * v.2 =
      specificHeatCp s ρ e * (entropyConvexDet s ρ e / sE s ρ e ^ 2) := by
    simp only [v, ptJacCLM, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, specificHeatCp_def]
    field_simp [hsE, hDet]; ring
  rw [hrhs] at hlin
  have hderiv : fderiv ℝ sPT (pressureOfEntropy s ρ e, tempOfEntropy s ρ e) (0, 1) =
      specificHeatCp s ρ e * sE s ρ e := by
    refine mul_left_cancel₀ (div_ne_zero hDet (pow_ne_zero 3 hsE)) (hlin.trans ?_)
    field_simp [hsE]
  rw [hderiv, tempOfEntropy_def]; field_simp [hsE]

/-- Harten block matrix $H(\rho, e, f', f'') = f' K_M(\rho, e) - f'' \rho g g^{\mathsf{T}}$ with
$g = (s_\rho, s_e)^{\mathsf{T}}$. -/
def hartenBlockMat (s : ℝ → ℝ → ℝ) (ρ e df d2f : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  df • thermoMetricMat s ρ e -
    (d2f * ρ) • Matrix.vecMulVec ![sRho s ρ e, sE s ρ e] ![sRho s ρ e, sE s ρ e]

/-- Definitional unfolding of `hartenBlockMat`. -/
theorem hartenBlockMat_def (s : ℝ → ℝ → ℝ) (ρ e df d2f : ℝ) :
    hartenBlockMat s ρ e df d2f =
      df • thermoMetricMat s ρ e -
        (d2f * ρ) • Matrix.vecMulVec ![sRho s ρ e, sE s ρ e] ![sRho s ρ e, sE s ρ e] := rfl

private lemma hartenBlockMat_isSymm (s : ℝ → ℝ → ℝ) (ρ e df d2f : ℝ) :
    (hartenBlockMat s ρ e df d2f).IsHermitian := by
  rw [matrix_finTwo_isHermitian_iff, hartenBlockMat_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    thermoMetricMat_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma hartenBlockMat_diag_basis {s : ℝ → ℝ → ℝ} {ρ e df d2f : ℝ}
    (hs : IsConvexThermoState s ρ e) :
    let K := thermoMetricMat s ρ e
    let g : Fin 2 → ℝ := ![sRho s ρ e, sE s ρ e]
    let w : Fin 2 → ℝ := K⁻¹ *ᵥ g
    let wPerp : Fin 2 → ℝ := ![-sE s ρ e, sRho s ρ e]
    w ≠ 0 ∧ wPerp ≠ 0 ∧ 0 < wPerp ⬝ᵥ (K *ᵥ wPerp) ∧
      star w ⬝ᵥ (hartenBlockMat s ρ e df d2f *ᵥ w) =
        specificHeatCp s ρ e ^ 2 / ρ * (df / specificHeatCp s ρ e - d2f) ∧
      star wPerp ⬝ᵥ (hartenBlockMat s ρ e df d2f *ᵥ wPerp) = wPerp ⬝ᵥ (K *ᵥ wPerp) * df ∧
      ∀ x : Fin 2 → ℝ, ∃ α β : ℝ, (x ≠ 0 ↔ α ≠ 0 ∨ β ≠ 0) ∧
        star x ⬝ᵥ (hartenBlockMat s ρ e df d2f *ᵥ x) =
          α ^ 2 * (specificHeatCp s ρ e ^ 2 / ρ * (df / specificHeatCp s ρ e - d2f)) +
            β ^ 2 * (wPerp ⬝ᵥ (K *ᵥ wPerp) * df) := by
  intro K g w wPerp
  obtain ⟨hKw, hw_ne, hgw⟩ := thermoMetricMat_inv_mulVec_grad_spec hs
  change K *ᵥ w = g at hKw; change w ≠ 0 at hw_ne
  change g ⬝ᵥ w = specificHeatCp s ρ e / ρ at hgw
  have hwPerp_ne : wPerp ≠ 0 := fun h0 ↦
    hs.2.2.1.ne' (neg_eq_zero.mp (by simpa [wPerp] using congrFun h0 0))
  have hwPerp_pos : 0 < wPerp ⬝ᵥ (K *ᵥ wPerp) := by
    simpa using (thermoMetricMat_posDef hs).dotProduct_mulVec_pos hwPerp_ne
  have hcp_pos : 0 < specificHeatCp s ρ e := specificHeatCp_pos hs
  have hgwPerp : g ⬝ᵥ wPerp = 0 := by
    simp only [g, wPerp, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hwKwPerp : w ⬝ᵥ (K *ᵥ wPerp) = 0 := by
    calc w ⬝ᵥ (K *ᵥ wPerp) = (w ᵥ* K) ⬝ᵥ wPerp := Matrix.dotProduct_mulVec w K wPerp
      _ = (Kᵀ *ᵥ w) ⬝ᵥ wPerp := by rw [← Matrix.mulVec_transpose]
      _ = g ⬝ᵥ wPerp := by rw [thermoMetricMat_transpose, hKw]
      _ = 0 := hgwPerp
  have hvw : Matrix.vecMulVec g g *ᵥ w = (specificHeatCp s ρ e / ρ) • g := by
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, hgw]
  have hvp : Matrix.vecMulVec g g *ᵥ wPerp = 0 := by
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, hgwPerp, zero_smul]
  have hwHw : star w ⬝ᵥ (hartenBlockMat s ρ e df d2f *ᵥ w) =
      specificHeatCp s ρ e ^ 2 / ρ * (df / specificHeatCp s ρ e - d2f) := by
    change w ⬝ᵥ _ = _
    rw [hartenBlockMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hKw, hvw,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_comm w g, hgw,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp [hcp_pos.ne', hs.1.ne']
  have hpHp : star wPerp ⬝ᵥ (hartenBlockMat s ρ e df d2f *ᵥ wPerp) =
      wPerp ⬝ᵥ (K *ᵥ wPerp) * df := by
    change wPerp ⬝ᵥ _ = _
    rw [hartenBlockMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hvp,
      smul_zero, sub_zero, dotProduct_smul, smul_eq_mul]; ring
  refine ⟨hw_ne, hwPerp_ne, hwPerp_pos, hwHw, hpHp, fun x ↦ ?_⟩
  let α : ℝ := (g ⬝ᵥ x) / (specificHeatCp s ρ e / ρ)
  let r : Fin 2 → ℝ := x - α • w
  let β : ℝ := -r 0 / sE s ρ e
  have hgr : g ⬝ᵥ r = 0 := by
    simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul, α, hgw]
    field_simp [hcp_pos.ne', hs.1.ne']; ring
  have hr_eq : r = β • wPerp := by
    ext i
    have hg0 : sRho s ρ e * r 0 + sE s ρ e * r 1 = 0 := by
      simpa [g, dotProduct, Fin.sum_univ_two] using hgr
    match i with
    | 0 => dsimp [wPerp, β]; field_simp [hs.2.2.1.ne']
    | 1 => dsimp [wPerp, β]; field_simp [hs.2.2.1.ne']; linarith
  have hx_eq : x = α • w + β • wPerp := by rw [← hr_eq]; simp [r]
  refine ⟨α, β, ?_, ?_⟩
  · refine ⟨fun hx ↦ ?_, ?_⟩
    · by_contra h0
      obtain ⟨hα, hβ⟩ := not_or.mp h0
      push Not at hα hβ
      exact hx (by rw [hx_eq, hα, hβ, zero_smul, zero_smul, add_zero])
    · rintro (hα | hβ) hx
      · have hgx := congrArg (dotProduct g) (hx_eq ▸ hx.symm)
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hgw, hgwPerp, mul_zero, add_zero,
          dotProduct_zero] at hgx
        exact hα ((mul_eq_zero.mp hgx.symm).resolve_right (div_pos hcp_pos hs.1).ne')
      · have hsum : α • w + β • wPerp = 0 := hx_eq.symm.trans hx
        have hgx := congrArg (dotProduct g) hsum
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hgw, hgwPerp, mul_zero, add_zero,
          dotProduct_zero] at hgx
        have hα0 : α = 0 := (mul_eq_zero.mp hgx).resolve_right (div_pos hcp_pos hs.1).ne'
        rw [hα0, zero_smul, zero_add, smul_eq_zero] at hsum
        exact hβ (hsum.resolve_right hwPerp_ne)
  · have hwHp : w ⬝ᵥ (hartenBlockMat s ρ e df d2f *ᵥ wPerp) = 0 := by
      rw [hartenBlockMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hvp,
        smul_zero, sub_zero, dotProduct_smul, hwKwPerp, smul_eq_mul, mul_zero]
    have hpHw : wPerp ⬝ᵥ (hartenBlockMat s ρ e df d2f *ᵥ w) = 0 := by
      rw [hartenBlockMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hKw, hvw,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        dotProduct_comm wPerp g, hgwPerp, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    change x ⬝ᵥ (hartenBlockMat s ρ e df d2f *ᵥ x) = _
    change w ⬝ᵥ (hartenBlockMat s ρ e df d2f *ᵥ w) = _ at hwHw
    change wPerp ⬝ᵥ (hartenBlockMat s ρ e df d2f *ᵥ wPerp) = _ at hpHp
    rw [hx_eq]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hwHw, hpHp, hwHp, hpHw]; ring

/-- Exact positive-definiteness criterion:
`(hartenBlockMat s ρ e df d2f).PosDef ↔ 0 < df ∧ 0 < df / specificHeatCp s ρ e - d2f`. -/
theorem hartenBlockMat_posDef_iff {s : ℝ → ℝ → ℝ} {ρ e df d2f : ℝ}
    (hs : IsConvexThermoState s ρ e) :
    (hartenBlockMat s ρ e df d2f).PosDef ↔ 0 < df ∧ 0 < df / specificHeatCp s ρ e - d2f := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  obtain ⟨hw_ne, hwp_ne, hwp_pos, hwHw, hpHp, hdiag⟩ :=
    hartenBlockMat_diag_basis (df := df) (d2f := d2f) hs
  have hc2ρ : 0 < specificHeatCp s ρ e ^ 2 / ρ :=
    div_pos (sq_pos_of_pos (specificHeatCp_pos hs)) hs.1
  refine ⟨fun ⟨_, hpos⟩ ↦
    ⟨pos_of_mul_pos_right (by rw [← hpHp]; exact hpos hwp_ne) hwp_pos.le,
      pos_of_mul_pos_right (by rw [← hwHw]; exact hpos hw_ne) hc2ρ.le⟩,
    fun ⟨hdf, hschur⟩ ↦ ⟨hartenBlockMat_isSymm s ρ e df d2f, fun x hx ↦ ?_⟩⟩
  obtain ⟨α, β, hne, hval⟩ := hdiag x
  rw [hval]
  rcases hne.mp hx with hα | hβ
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hα) (mul_pos hc2ρ hschur))
      (mul_nonneg (sq_nonneg _) (mul_pos hwp_pos hdf).le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (mul_pos hc2ρ hschur).le)
      (mul_pos (sq_pos_of_ne_zero hβ) (mul_pos hwp_pos hdf))

/-- Exact positive-semidefiniteness criterion for `hartenBlockMat s ρ e df d2f`. -/
theorem hartenBlockMat_posSemidef_iff {s : ℝ → ℝ → ℝ} {ρ e df d2f : ℝ}
    (hs : IsConvexThermoState s ρ e) :
    (hartenBlockMat s ρ e df d2f).PosSemidef ↔ 0 ≤ df ∧ 0 ≤ df / specificHeatCp s ρ e - d2f := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  obtain ⟨_, _, hwp_pos, hwHw, hpHp, hdiag⟩ :=
    hartenBlockMat_diag_basis (df := df) (d2f := d2f) hs
  have hc2ρ : 0 < specificHeatCp s ρ e ^ 2 / ρ :=
    div_pos (sq_pos_of_pos (specificHeatCp_pos hs)) hs.1
  refine ⟨fun ⟨_, hnn⟩ ↦
    ⟨nonneg_of_mul_nonneg_right (by rw [← hpHp]; exact hnn _) hwp_pos,
      nonneg_of_mul_nonneg_right (by rw [← hwHw]; exact hnn _) hc2ρ⟩,
    fun ⟨hdf, hschur⟩ ↦ ⟨hartenBlockMat_isSymm s ρ e df d2f, fun x ↦ ?_⟩⟩
  obtain ⟨α, β, _, hval⟩ := hdiag x
  rw [hval]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hc2ρ.le hschur))
    (mul_nonneg (sq_nonneg _) (mul_nonneg hwp_pos.le hdf))

/-- Rank-1 critical matrix `gpErrorMatrix s ρ e := -hartenBlockMat s ρ e 1 (specificHeatCp s ρ e)⁻¹`
for the borderline entropy choice $f(s) = s$. -/
def gpErrorMatrix (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -hartenBlockMat s ρ e 1 (specificHeatCp s ρ e)⁻¹

/-- Definitional unfolding of `gpErrorMatrix`. -/
theorem gpErrorMatrix_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    gpErrorMatrix s ρ e = -hartenBlockMat s ρ e 1 (specificHeatCp s ρ e)⁻¹ := rfl

/-- Explicit entrywise formula for `gpErrorMatrix s ρ e` matching
$c_p^{-1}\rho s_\rho^2 + \rho^{-1} \partial_\rho(\rho^2 s_\rho)$, etc. -/
theorem gpErrorMatrix_apply {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) :
    gpErrorMatrix s ρ e =
      Matrix.of
        ![![(specificHeatCp s ρ e)⁻¹ * ρ * sRho s ρ e ^ 2 +
              ρ⁻¹ * deriv (fun r : ℝ ↦ r ^ 2 * sRho s r e) ρ,
            (specificHeatCp s ρ e)⁻¹ * ρ * sRho s ρ e * sE s ρ e + ρ * sRhoE s ρ e],
          ![(specificHeatCp s ρ e)⁻¹ * ρ * sE s ρ e * sRho s ρ e + ρ * sRhoE s ρ e,
            (specificHeatCp s ρ e)⁻¹ * ρ * sE s ρ e ^ 2 + ρ * sEE s ρ e]] := by
  ext i j
  rw [gpErrorMatrix_def, hartenBlockMat_def, thermoMetricMat_def, ← entropyConvexA_eq_deriv hs,
    Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.of_apply, Matrix.vecMulVec_apply]
  have hcase : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> decide
  rcases hcase i with rfl | rfl <;> rcases hcase j with rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      entropyConvexB_def, entropyConvexC_def] <;> ring

/-- Explicit nonzero null vector `w = K_M⁻¹ ![sRho s ρ e, sE s ρ e]` of `-gpErrorMatrix s ρ e`. -/
theorem gpErrorMatrix_mulVec_null {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : IsConvexThermoState s ρ e) :
    (thermoMetricMat s ρ e)⁻¹ *ᵥ ![sRho s ρ e, sE s ρ e] ≠ 0 ∧
      (-gpErrorMatrix s ρ e) *ᵥ
        ((thermoMetricMat s ρ e)⁻¹ *ᵥ ![sRho s ρ e, sE s ρ e]) = 0 := by
  obtain ⟨hKw, hw_ne, hgw⟩ := thermoMetricMat_inv_mulVec_grad_spec hs
  refine ⟨hw_ne, ?_⟩
  rw [gpErrorMatrix_def, neg_neg, hartenBlockMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, one_smul, hKw, Matrix.vecMulVec_mulVec, op_smul_eq_smul, hgw, smul_smul,
    show (specificHeatCp s ρ e)⁻¹ * ρ * (specificHeatCp s ρ e / ρ) = 1 by
      field_simp [(specificHeatCp_pos hs).ne', hs.1.ne'], one_smul, sub_self]

/-- `-gpErrorMatrix s ρ e` is never positive definite at any convex thermodynamic state. -/
theorem not_posDef_neg_gpErrorMatrix {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : IsConvexThermoState s ρ e) : ¬ (-gpErrorMatrix s ρ e).PosDef := by
  rw [gpErrorMatrix_def, neg_neg, hartenBlockMat_posDef_iff hs]
  intro h; linarith [h.2, show 1 / specificHeatCp s ρ e - (specificHeatCp s ρ e)⁻¹ = 0 by
    rw [one_div, sub_self]]

/-- Sharp repair: `-gpErrorMatrix s ρ e` is always positive semidefinite at every convex
thermodynamic state. -/
theorem posSemidef_neg_gpErrorMatrix {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : IsConvexThermoState s ρ e) : (-gpErrorMatrix s ρ e).PosSemidef := by
  rw [gpErrorMatrix_def, neg_neg, hartenBlockMat_posSemidef_iff hs]
  exact ⟨zero_le_one, by rw [one_div, sub_self]⟩

end MetricSpecificHeatAndHarten

/-! ### Ideal-gas and covolume EOS instances and witnesses -/

section ConcreteEOS

private lemma separable_eos_partials {s : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ} {ρ e : ℝ}
    (hsep : Function.uncurry s =ᶠ[𝓝 (ρ, e)] fun q : ℝ × ℝ ↦ φ q.1 + ψ q.2)
    (hφ : ContDiffAt ℝ 2 φ ρ) (hψ : ContDiffAt ℝ 2 ψ e) :
    ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e) ∧ sRho s ρ e = deriv φ ρ ∧ sE s ρ e = deriv ψ e ∧
      sRhoE s ρ e = 0 ∧ sEE s ρ e = deriv (deriv ψ) e ∧
      entropyConvexA s ρ e = deriv (fun r : ℝ ↦ r ^ 2 * deriv φ r) ρ := by
  have hcd := ((hφ.comp (ρ, e) contDiffAt_fst).add
    (hψ.comp (ρ, e) contDiffAt_snd)).congr_of_eventuallyEq hsep
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hsep
  have hU' := Filter.Eventually.and hU (eventually_eventually_nhds.mpr hU)
  have hV' := Filter.Eventually.and hV (eventually_eventually_nhds.mpr hV)
  have hsRho_eq : ∀ u ∈ V, ∀ r, (∀ᶠ r' in 𝓝 r, r' ∈ U) → sRho s r u = deriv φ r :=
    fun u hu r hr ↦ by
      have hev : (fun r' ↦ s r' u) =ᶠ[𝓝 r] fun r' ↦ φ r' + ψ u :=
        hr.mono fun r' hr' ↦ hUV (mk_mem_prod hr' hu)
      rw [sRho_def, hev.deriv_eq, deriv_add_const]
  have hsE_eq : ∀ r ∈ U, ∀ u, (∀ᶠ u' in 𝓝 u, u' ∈ V) → sE s r u = deriv ψ u :=
    fun r hr u hu ↦ by
      have hev : (fun u' ↦ s r u') =ᶠ[𝓝 u] fun u' ↦ φ r + ψ u' :=
        hu.mono fun u' hu' ↦ hUV (mk_mem_prod hr hu')
      rw [sE_def, hev.deriv_eq, deriv_const_add]
  obtain ⟨hρU, hρU_ev⟩ := hU'.self_of_nhds
  obtain ⟨heV, heV_ev⟩ := hV'.self_of_nhds
  refine ⟨hcd, hsRho_eq e heV ρ hρU_ev, hsE_eq ρ hρU e heV_ev, ?_, ?_, ?_⟩
  · rw [sRhoE_def,
      Filter.EventuallyEq.deriv_eq (hV'.mono fun u hu ↦ hsRho_eq u hu.1 ρ hρU_ev), deriv_const]
  · rw [sEE_def, Filter.EventuallyEq.deriv_eq (hV'.mono fun u hu ↦ hsE_eq ρ hρU u hu.2)]
  · have hev : (fun r : ℝ ↦ r ^ 2 * sRho s r e) =ᶠ[𝓝 ρ] fun r ↦ r ^ 2 * deriv φ r :=
      hU'.mono fun r hr ↦ by dsimp only; rw [hsRho_eq e heV r hr.2]
    rw [entropyConvexA_eq_deriv hcd, hev.deriv_eq]

private lemma deriv_mul_log_eq {c e : ℝ} (he : 0 < e) :
    ContDiffAt ℝ 2 (fun u : ℝ ↦ c * Real.log u) e ∧
      deriv (fun u : ℝ ↦ c * Real.log u) e = c * e⁻¹ ∧
      deriv (deriv (fun u : ℝ ↦ c * Real.log u)) e = -c / e ^ 2 := by
  have hev : (fun u : ℝ ↦ deriv (fun t : ℝ ↦ c * Real.log t) u) =ᶠ[𝓝 e] fun u ↦ c * u⁻¹ :=
    (eventually_gt_nhds he).mono fun u hu ↦ ((Real.hasDerivAt_log hu.ne').const_mul c).deriv
  have hd2 : HasDerivAt (fun u : ℝ ↦ c * u⁻¹) (-c / e ^ 2) e := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv he.ne').const_mul c
  exact ⟨contDiffAt_const.mul (contDiffAt_id.log he.ne'), hev.self_of_nhds,
    by rw [hev.deriv_eq, hd2.deriv]⟩

/-- Physical specific entropy $s_{\mathrm{ideal}}(c_v, \gamma, \rho, e) =
c_v \log((\gamma - 1) e \rho^{1 - \gamma})$ of a polytropic ideal gas. -/
def physicalIdealGasEntropy (c_v γ ρ e : ℝ) : ℝ :=
  c_v * Real.log ((γ - 1) * e * ρ ^ (1 - γ))

/-- Definitional unfolding of `physicalIdealGasEntropy`. -/
theorem physicalIdealGasEntropy_def (c_v γ ρ e : ℝ) :
    physicalIdealGasEntropy c_v γ ρ e = c_v * Real.log ((γ - 1) * e * ρ ^ (1 - γ)) := rfl

/-- Equivalent pressure-density ratio expression $c_v \log(((\gamma - 1)\rho e) / \rho^\gamma)$. -/
theorem physicalIdealGasEntropy_eq_log_pressure_div_rpow {c_v γ ρ e : ℝ} (hρ : 0 < ρ) :
    physicalIdealGasEntropy c_v γ ρ e = c_v * Real.log (((γ - 1) * ρ * e) / ρ ^ γ) := by
  have hρg : ρ ^ γ ≠ 0 := (Real.rpow_pos_of_pos hρ γ).ne'
  rw [physicalIdealGasEntropy_def, show ((γ - 1) * ρ * e) / ρ ^ γ = (γ - 1) * e * (ρ / ρ ^ γ)
    by field_simp [hρg], Real.rpow_sub hρ, Real.rpow_one]

private lemma idealGas_partials {c_v γ ρ e : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (he : 0 < e) :
    ContDiffAt ℝ 2 (Function.uncurry (physicalIdealGasEntropy c_v γ)) (ρ, e) ∧
      sRho (physicalIdealGasEntropy c_v γ) ρ e = c_v * (1 - γ) * ρ⁻¹ ∧
      sE (physicalIdealGasEntropy c_v γ) ρ e = c_v * e⁻¹ ∧
      entropyConvexA (physicalIdealGasEntropy c_v γ) ρ e = c_v * (1 - γ) ∧
      entropyConvexB (physicalIdealGasEntropy c_v γ) ρ e = 0 ∧
      entropyConvexC (physicalIdealGasEntropy c_v γ) ρ e = -c_v / e ^ 2 ∧
      entropyConvexDet (physicalIdealGasEntropy c_v γ) ρ e = c_v ^ 2 * (γ - 1) / e ^ 2 := by
  let φ : ℝ → ℝ := fun r ↦ c_v * (Real.log (γ - 1) + (1 - γ) * Real.log r)
  have hsep : Function.uncurry (physicalIdealGasEntropy c_v γ) =ᶠ[𝓝 (ρ, e)]
      fun q : ℝ × ℝ ↦ φ q.1 + c_v * Real.log q.2 := by
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hρ,
      (isOpen_Ioi.preimage continuous_snd).mem_nhds he] with q hq1 hq2
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    change c_v * Real.log ((γ - 1) * q.2 * q.1 ^ (1 - γ)) =
      c_v * (Real.log (γ - 1) + (1 - γ) * Real.log q.1) + c_v * Real.log q.2
    rw [Real.log_mul (mul_pos hγ1 hq2).ne' (Real.rpow_pos_of_pos hq1 (1 - γ)).ne',
      Real.log_mul hγ1.ne' hq2.ne', Real.log_rpow hq1]; ring
  have hφ : ContDiffAt ℝ 2 φ ρ :=
    contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.log hρ.ne')))
  obtain ⟨hψ, hdψ, hd2ψ⟩ := deriv_mul_log_eq (c := c_v) he
  obtain ⟨hcd, hsRho, hsE, hsRhoE, hsEE, hA⟩ := separable_eos_partials hsep hφ hψ
  have hdφ_ev : deriv φ =ᶠ[𝓝 ρ] fun r : ℝ ↦ c_v * ((1 - γ) * r⁻¹) :=
    (eventually_gt_nhds hρ).mono fun r hr ↦
      ((((Real.hasDerivAt_log hr.ne').const_mul (1 - γ)).const_add
        (Real.log (γ - 1))).const_mul c_v).deriv
  have hdφ : deriv φ ρ = c_v * (1 - γ) * ρ⁻¹ := by rw [hdφ_ev.self_of_nhds]; ring
  have hA_val : entropyConvexA (physicalIdealGasEntropy c_v γ) ρ e = c_v * (1 - γ) := by
    have hev : (fun r : ℝ ↦ r ^ 2 * deriv φ r) =ᶠ[𝓝 ρ] fun r ↦ c_v * (1 - γ) * r := by
      filter_upwards [hdφ_ev, eventually_gt_nhds hρ] with r hr hrpos
      rw [hr]; field_simp [hrpos.ne']
    rw [hA, hev.deriv_eq]
    exact (((hasDerivAt_id ρ).const_mul (c_v * (1 - γ))).deriv.trans (mul_one _))
  refine ⟨hcd, hsRho.trans hdφ, hsE.trans hdψ, hA_val,
    by rw [entropyConvexB_def, hsRhoE, mul_zero], by rw [entropyConvexC_def, hsEE, hd2ψ], ?_⟩
  rw [entropyConvexDet_def, hA_val, entropyConvexB_def, hsRhoE, mul_zero,
    entropyConvexC_def, hsEE, hd2ψ]; ring

/-- Every ideal-gas state with `0 < c_v, 1 < γ, 0 < ρ, 0 < e` is an admissible convex state. -/
theorem isConvexThermoState_physicalIdealGasEntropy {c_v γ ρ e : ℝ}
    (hcv : 0 < c_v) (hγ : 1 < γ) (hρ : 0 < ρ) (he : 0 < e) :
    IsConvexThermoState (physicalIdealGasEntropy c_v γ) ρ e := by
  obtain ⟨hcd, _, hsE, hA, _, hC, hDet⟩ := idealGas_partials hγ hρ he
  refine ⟨hρ, hcd, hsE ▸ mul_pos hcv (inv_pos.mpr he),
    hA ▸ mul_neg_of_pos_of_neg hcv (sub_neg.mpr hγ),
    hC ▸ div_neg_of_neg_of_pos (neg_neg_of_pos hcv) (sq_pos_of_pos he),
    hDet ▸ div_pos (mul_pos (sq_pos_of_pos hcv) (sub_pos.mpr hγ)) (sq_pos_of_pos he)⟩

/-- Polytropic pressure relation $p = (\gamma - 1)\rho e$ for `physicalIdealGasEntropy`. -/
theorem idealGas_pressureOfEntropy {c_v γ ρ e : ℝ} (hcv : c_v ≠ 0) (hγ : 1 < γ) (hρ : 0 < ρ)
    (he : 0 < e) :
    pressureOfEntropy (physicalIdealGasEntropy c_v γ) ρ e = (γ - 1) * ρ * e := by
  obtain ⟨_, hsRho, hsE, _, _, _, _⟩ := idealGas_partials hγ hρ he
  rw [pressureOfEntropy_def, hsRho, hsE]; field_simp [hcv, hρ.ne', he.ne']; ring

/-- Ideal-gas temperature relation $T = e / c_v$ for `physicalIdealGasEntropy`. -/
theorem idealGas_tempOfEntropy {c_v γ ρ e : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (he : 0 < e) :
    tempOfEntropy (physicalIdealGasEntropy c_v γ) ρ e = e / c_v := by
  obtain ⟨_, _, hsE, _, _, _, _⟩ := idealGas_partials hγ hρ he
  rw [tempOfEntropy_def, hsE]; simp [div_eq_mul_inv]

/-- Ideal-gas Mayer relation $c_p = \gamma c_v$ for `physicalIdealGasEntropy`. -/
theorem idealGas_specificHeatCp {c_v γ ρ e : ℝ} (hcv : 0 < c_v) (hγ : 1 < γ) (hρ : 0 < ρ)
    (he : 0 < e) :
    specificHeatCp (physicalIdealGasEntropy c_v γ) ρ e = γ * c_v := by
  obtain ⟨_, hsRho, hsE, hA, hB, hC, hDet⟩ := idealGas_partials hγ hρ he
  rw [specificHeatCp_def, hsRho, hsE, hA, hB, hC, hDet]
  field_simp [hcv.ne', (sub_pos.mpr hγ).ne', hρ.ne', he.ne']; ring

/-- Physical ideal-gas entropy expressed in pressure–temperature coordinates `(p, T)`. -/
def idealGasEntropyPT (c_v γ : ℝ) (q : ℝ × ℝ) : ℝ :=
  c_v * Real.log (q.1 ^ (1 - γ) * ((γ - 1) * c_v * q.2) ^ γ)

/-- Definitional unfolding of `idealGasEntropyPT`. -/
theorem idealGasEntropyPT_def (c_v γ : ℝ) (q : ℝ × ℝ) :
    idealGasEntropyPT c_v γ q = c_v * Real.log (q.1 ^ (1 - γ) * ((γ - 1) * c_v * q.2) ^ γ) := rfl

/-- Exact agreement `idealGasEntropyPT c_v γ (p(ρ, e), T(ρ, e)) = physicalIdealGasEntropy c_v γ ρ e`
and verification of $T (\partial s/\partial T)_p = \gamma c_v$. -/
theorem idealGasEntropyPT_comp {c_v γ ρ e : ℝ} (hcv : 0 < c_v) (hγ : 1 < γ) (hρ : 0 < ρ)
    (he : 0 < e) :
    (∀ᶠ q in 𝓝 (ρ, e),
      idealGasEntropyPT c_v γ
        (pressureOfEntropy (physicalIdealGasEntropy c_v γ) q.1 q.2,
          tempOfEntropy (physicalIdealGasEntropy c_v γ) q.1 q.2) =
        physicalIdealGasEntropy c_v γ q.1 q.2) ∧
      tempOfEntropy (physicalIdealGasEntropy c_v γ) ρ e *
        fderiv ℝ (idealGasEntropyPT c_v γ)
          (pressureOfEntropy (physicalIdealGasEntropy c_v γ) ρ e,
            tempOfEntropy (physicalIdealGasEntropy c_v γ) ρ e) (0, 1) =
        γ * c_v := by
  let p := pressureOfEntropy (physicalIdealGasEntropy c_v γ)
  let T := tempOfEntropy (physicalIdealGasEntropy c_v γ)
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (ρ, e),
      idealGasEntropyPT c_v γ (p q.1 q.2, T q.1 q.2) = physicalIdealGasEntropy c_v γ q.1 q.2 := by
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hρ,
      (isOpen_Ioi.preimage continuous_snd).mem_nhds he] with q hq1 hq2
    rw [show p q.1 q.2 = (γ - 1) * q.1 * q.2 from idealGas_pressureOfEntropy hcv.ne' hγ hq1 hq2,
      show T q.1 q.2 = q.2 / c_v from idealGas_tempOfEntropy hγ hq1 hq2,
      idealGasEntropyPT_def, physicalIdealGasEntropy_def]
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    have hp : 0 < (γ - 1) * q.1 * q.2 := mul_pos (mul_pos hγ1 hq1) hq2
    have hT : 0 < (γ - 1) * c_v * (q.2 / c_v) := mul_pos (mul_pos hγ1 hcv) (div_pos hq2 hcv)
    have hqr : 0 < q.1 ^ (1 - γ) := Real.rpow_pos_of_pos hq1 (1 - γ)
    rw [Real.log_mul (Real.rpow_pos_of_pos hp _).ne' (Real.rpow_pos_of_pos hT _).ne',
      Real.log_rpow hp, Real.log_rpow hT,
      show (γ - 1) * c_v * (q.2 / c_v) = (γ - 1) * q.2 by field_simp [hcv.ne'],
      Real.log_mul (mul_pos hγ1 hq1).ne' hq2.ne', Real.log_mul hγ1.ne' hq1.ne',
      Real.log_mul hγ1.ne' hq2.ne', Real.log_mul (mul_pos hγ1 hq2).ne' hqr.ne',
      Real.log_mul hγ1.ne' hq2.ne', Real.log_rpow hq1]; ring
  have hp_pos : 0 < p ρ e := by
    dsimp only [p]; rw [idealGas_pressureOfEntropy hcv.ne' hγ hρ he]; positivity
  have hT_pos : 0 < T ρ e := by
    dsimp only [T]; rw [idealGas_tempOfEntropy hγ hρ he]; positivity
  let pt : ℝ × ℝ := (p ρ e, T ρ e)
  have hdiff : DifferentiableAt ℝ (idealGasEntropyPT c_v γ) pt := by
    have hpos2 : 0 < (γ - 1) * c_v * pt.2 := mul_pos (mul_pos (sub_pos.mpr hγ) hcv) hT_pos
    have harg : (pt.1 ^ (1 - γ) * ((γ - 1) * c_v * pt.2) ^ γ) ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hpos2 _)).ne'
    have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ (1 - γ)) pt :=
      (differentiableAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := pt)).rpow_const (Or.inl hp_pos.ne')
    have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ ((γ - 1) * c_v * q.2) ^ γ) pt :=
      ((differentiableAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := pt)).const_mul
        ((γ - 1) * c_v)).rpow_const (Or.inl hpos2.ne')
    exact ((h1.mul h2).log harg).const_mul c_v
  exact ⟨hev, by rw [temp_mul_fderiv_constPressure_eq_specificHeatCp
    (isConvexThermoState_physicalIdealGasEntropy hcv hγ hρ he) hdiff hev,
    idealGas_specificHeatCp hcv hγ hρ he]⟩

/-- Concrete null-mode witness for a monatomic ideal gas (`γ = 5/3`, `c_v = 1`, `ρ = 1`, `e = 1`):
`-gpErrorMatrix` equals `(2 / 5) • ![![1, 1], ![1, 1]]` and annihilates `![1, -1]`. -/
theorem idealGas_gpErrorMatrix_null_witness :
    IsConvexThermoState (physicalIdealGasEntropy 1 (5 / 3)) 1 1 ∧
      -gpErrorMatrix (physicalIdealGasEntropy 1 (5 / 3)) 1 1 =
        (2 / 5 : ℝ) • Matrix.of ![![1, 1], ![1, 1]] ∧
      (-gpErrorMatrix (physicalIdealGasEntropy 1 (5 / 3)) 1 1) *ᵥ (![1, -1] : Fin 2 → ℝ) = 0 ∧
      (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
  have hγ : (1 : ℝ) < 5 / 3 := by norm_num
  obtain ⟨_, hsRho, hsE, hA, hB, hC, _⟩ := idealGas_partials (c_v := 1) hγ one_pos one_pos
  have hcp := idealGas_specificHeatCp one_pos hγ one_pos one_pos
  have hcase : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> decide
  have hmat : -gpErrorMatrix (physicalIdealGasEntropy 1 (5 / 3)) 1 1 =
      (2 / 5 : ℝ) • Matrix.of ![![1, 1], ![1, 1]] := by
    ext i j
    rw [gpErrorMatrix_def, neg_neg, hartenBlockMat_def, thermoMetricMat_def, hsRho, hsE, hA, hB,
      hC, hcp]
    rcases hcase i with rfl | rfl <;> rcases hcase j with rfl | rfl <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;> norm_num
  refine ⟨isConvexThermoState_physicalIdealGasEntropy one_pos hγ one_pos one_pos, hmat, ?_, ?_⟩
  · rw [hmat]; ext i; rcases hcase i with rfl | rfl <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply] <;> norm_num
  · intro h0; have h1 := congrFun h0 0; norm_num at h1

/-- Specific entropy $s_{\mathrm{cov}}(b, c_v, \gamma, \rho, e) =
c_v \log((\gamma - 1) e (\rho^{-1} - b)^{\gamma - 1})$ of a Noble–Abel covolume gas. -/
def covolumeGasEntropy (b c_v γ ρ e : ℝ) : ℝ :=
  c_v * Real.log ((γ - 1) * e * (ρ⁻¹ - b) ^ (γ - 1))

/-- Definitional unfolding of `covolumeGasEntropy`. -/
theorem covolumeGasEntropy_def (b c_v γ ρ e : ℝ) :
    covolumeGasEntropy b c_v γ ρ e = c_v * Real.log ((γ - 1) * e * (ρ⁻¹ - b) ^ (γ - 1)) := rfl

private lemma covolumeGas_partials {b c_v γ ρ e : ℝ} (hρ : 0 < ρ) (hbρ : b * ρ < 1)
    (hγ : 1 < γ) (he : 0 < e) :
    ContDiffAt ℝ 2 (Function.uncurry (covolumeGasEntropy b c_v γ)) (ρ, e) ∧
      sRho (covolumeGasEntropy b c_v γ) ρ e = -c_v * (γ - 1) / (ρ * (1 - b * ρ)) ∧
      sE (covolumeGasEntropy b c_v γ) ρ e = c_v * e⁻¹ ∧
      entropyConvexA (covolumeGasEntropy b c_v γ) ρ e = -c_v * (γ - 1) / (1 - b * ρ) ^ 2 ∧
      entropyConvexB (covolumeGasEntropy b c_v γ) ρ e = 0 ∧
      entropyConvexC (covolumeGasEntropy b c_v γ) ρ e = -c_v / e ^ 2 ∧
      entropyConvexDet (covolumeGasEntropy b c_v γ) ρ e =
        c_v ^ 2 * (γ - 1) / ((1 - b * ρ) ^ 2 * e ^ 2) := by
  let φ : ℝ → ℝ := fun r ↦ c_v * (Real.log (γ - 1) + (γ - 1) * Real.log (r⁻¹ - b))
  have hinvb_pos : ∀ {r : ℝ}, 0 < r → b * r < 1 → 0 < r⁻¹ - b := fun {r} hr hbr ↦ by
    rw [show r⁻¹ - b = (1 - b * r) / r by field_simp [hr.ne']]
    exact div_pos (sub_pos.mpr hbr) hr
  have hsep : Function.uncurry (covolumeGasEntropy b c_v γ) =ᶠ[𝓝 (ρ, e)]
      fun q : ℝ × ℝ ↦ φ q.1 + c_v * Real.log q.2 := by
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hρ,
      (isOpen_Iio.preimage (continuous_const.mul continuous_fst)).mem_nhds hbρ,
      (isOpen_Ioi.preimage continuous_snd).mem_nhds he] with q hq1 hq2 hq3
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    have hqb : 0 < q.1⁻¹ - b := hinvb_pos hq1 hq2
    change c_v * Real.log ((γ - 1) * q.2 * (q.1⁻¹ - b) ^ (γ - 1)) =
      c_v * (Real.log (γ - 1) + (γ - 1) * Real.log (q.1⁻¹ - b)) + c_v * Real.log q.2
    rw [Real.log_mul (mul_pos hγ1 hq3).ne' (Real.rpow_pos_of_pos hqb (γ - 1)).ne',
      Real.log_mul hγ1.ne' hq3.ne', Real.log_rpow hqb]; ring
  have hφ : ContDiffAt ℝ 2 φ ρ := contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul
    (((contDiffAt_id.inv hρ.ne').sub contDiffAt_const).log (hinvb_pos hρ hbρ).ne')))
  obtain ⟨hψ, hdψ, hd2ψ⟩ := deriv_mul_log_eq (c := c_v) he
  obtain ⟨hcd, hsRho, hsE, hsRhoE, hsEE, hA⟩ := separable_eos_partials hsep hφ hψ
  have hdφ_ev : deriv φ =ᶠ[𝓝 ρ] fun r : ℝ ↦ -c_v * (γ - 1) / (r * (1 - b * r)) := by
    filter_upwards [eventually_gt_nhds hρ,
      (isOpen_Iio.preimage (continuous_const.mul continuous_id)).mem_nhds hbρ] with r hr1 hr2
    have hrb : 0 < r⁻¹ - b := hinvb_pos hr1 hr2
    have hlog := ((((hasDerivAt_inv hr1.ne').sub_const b).log hrb.ne').const_mul
      (γ - 1)).const_add (Real.log (γ - 1)) |>.const_mul c_v
    rw [hlog.deriv]; field_simp [hr1.ne', hrb.ne', (sub_ne_zero.mpr hr2.ne')]
  have h1bρ : 1 - b * ρ ≠ 0 := sub_ne_zero.mpr hbρ.ne'
  have hA_val : entropyConvexA (covolumeGasEntropy b c_v γ) ρ e =
      -c_v * (γ - 1) / (1 - b * ρ) ^ 2 := by
    have hev : (fun r : ℝ ↦ r ^ 2 * deriv φ r) =ᶠ[𝓝 ρ]
        fun r ↦ -c_v * (γ - 1) * (r⁻¹ - b)⁻¹ := by
      filter_upwards [hdφ_ev, eventually_gt_nhds hρ,
        (isOpen_Iio.preimage (continuous_const.mul continuous_id)).mem_nhds hbρ] with r hr hrpos hbr
      rw [hr]; field_simp [hrpos.ne', (sub_ne_zero.mpr hbr.ne'), (hinvb_pos hrpos hbr).ne']
    have hinv2 := (((hasDerivAt_inv hρ.ne').sub_const b).inv (hinvb_pos hρ hbρ).ne').const_mul
      (-c_v * (γ - 1))
    rw [hA, hev.deriv_eq, show (fun r : ℝ ↦ -c_v * (γ - 1) * (r⁻¹ - b)⁻¹) =
      fun r : ℝ ↦ -c_v * (γ - 1) * ((fun t ↦ t⁻¹ - b)⁻¹ r) from rfl, hinv2.deriv]
    field_simp [hρ.ne', (hinvb_pos hρ hbρ).ne', h1bρ]
  refine ⟨hcd, hsRho.trans hdφ_ev.self_of_nhds, hsE.trans hdψ, hA_val,
    by rw [entropyConvexB_def, hsRhoE, mul_zero], by rw [entropyConvexC_def, hsEE, hd2ψ], ?_⟩
  rw [entropyConvexDet_def, hA_val, entropyConvexB_def, hsRhoE, mul_zero,
    entropyConvexC_def, hsEE, hd2ψ]
  field_simp [h1bρ, he.ne']; ring

/-- Noble–Abel covolume pressure relation $p = (\gamma - 1)\rho e / (1 - b\rho)$. -/
theorem covolumeGas_pressureOfEntropy {b c_v γ ρ e : ℝ} (hc_v : c_v ≠ 0) (hγ : 1 < γ)
    (hρ : 0 < ρ) (hbρ : b * ρ < 1) (he : 0 < e) :
    pressureOfEntropy (covolumeGasEntropy b c_v γ) ρ e = (γ - 1) * ρ * e / (1 - b * ρ) := by
  obtain ⟨_, hsRho, hsE, _, _, _, _⟩ := covolumeGas_partials hρ hbρ hγ he
  rw [pressureOfEntropy_def, hsRho, hsE]
  field_simp [hc_v, hρ.ne', (sub_ne_zero.mpr hbρ.ne'), he.ne']

/-- Every Noble–Abel covolume gas state with `0 < ρ, b * ρ < 1, 0 < e, 0 < c_v, 1 < γ` is an
admissible convex thermodynamic state. -/
theorem isConvexThermoState_covolumeGasEntropy {b c_v γ ρ e : ℝ} (hρ : 0 < ρ) (hbρ : b * ρ < 1)
    (he : 0 < e) (hcv : 0 < c_v) (hγ : 1 < γ) :
    IsConvexThermoState (covolumeGasEntropy b c_v γ) ρ e := by
  obtain ⟨hcd, _, hsE, hA, _, hC, hDet⟩ := covolumeGas_partials hρ hbρ hγ he
  have h1bρ : 0 < 1 - b * ρ := sub_pos.mpr hbρ
  refine ⟨hρ, hcd, hsE ▸ mul_pos hcv (inv_pos.mpr he),
    hA ▸ div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hcv) (sub_pos.mpr hγ))
      (sq_pos_of_pos h1bρ),
    hC ▸ div_neg_of_neg_of_pos (neg_neg_of_pos hcv) (sq_pos_of_pos he),
    hDet ▸ div_pos (mul_pos (sq_pos_of_pos hcv) (sub_pos.mpr hγ))
      (mul_pos (sq_pos_of_pos h1bρ) (sq_pos_of_pos he))⟩

end ConcreteEOS

end Thermodynamics
