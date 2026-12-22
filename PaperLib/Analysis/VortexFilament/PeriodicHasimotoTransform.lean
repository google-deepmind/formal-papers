module

public import PaperLib.Analysis.VortexFilament.PeriodicCurve
public import PaperLib.Analysis.VortexFilament.PeriodicHasimotoFrame
public import PaperLib.Analysis.VortexFilament.PeriodicHasimotoInit
public import PaperLib.Analysis.VortexFilament.PeriodicSchrodingerGroup
public import PaperLib.Analysis.VortexFilament.PeriodicSobolevTools
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
import TauCeti.Analysis.Sobolev.Circle.Rotation

/-!
# Periodic Zero-Curvature Lax Pair Frame Reconstruction

Zero-curvature Lax pair frame reconstruction and $k \to \infty$ limiting with holonomy
preservation (`exists_periodicHasimoto_frame_evolution`) for $H^2$ periodic cubic NLS curves
approximated by global classical $H^4$ cubic NLS solutions on $\mathbb{T}_L$ ($L > 0$).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Zero-curvature Lax pair frame reconstruction**:
  `VortexFilament.exists_periodicHasimoto_frame_evolution`.
-/

public section

namespace VortexFilament

open Complex Matrix Real TauCeti TauCeti.CircleSobolev

local notation "E₃" => EuclideanSpace ℂ (Fin 3)
local notation "R₃" => EuclideanSpace ℝ (Fin 3)

/-! ### 4. Zero-Curvature Lax Pair Frame Reconstruction and $k \to \infty$ Limit -/

section ZeroCurvatureFrame

private lemma norm_matCLMEquiv_skew_le (a b c : ℝ) :
    ‖matCLMEquiv (Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 1 => a | 0, 2 => b | 1, 0 => -a | 1, 2 => c | 2, 0 => -b | 2, 1 => -c
      | _, _ => 0)‖ ≤ Real.sqrt (a ^ 2 + b ^ 2) + |c| := by
  have hnn : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) + |c| := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun x ↦ ?_
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 1 => a | 0, 2 => b | 1, 0 => -a | 1, 2 => c | 2, 0 => -b | 2, 1 => -c | _, _ => 0
  have hsq : ‖matCLMEquiv M x‖ ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * ‖x‖ ^ 2 := by
    rw [matCLMEquiv_apply_vec, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [M, Fin.sum_univ_three, matMulR3_apply, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (c * x 0 - b * x 1 + a * x 2)]
  have hbound : a ^ 2 + b ^ 2 + c ^ 2 ≤ (Real.sqrt (a ^ 2 + b ^ 2) + |c|) ^ 2 := by
    have h1 : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : 0 ≤ 2 * Real.sqrt (a ^ 2 + b ^ 2) * |c| := by positivity
    nlinarith [sq_abs c]
  have hsq2 : ‖matCLMEquiv M x‖ ^ 2 ≤ ((Real.sqrt (a ^ 2 + b ^ 2) + |c|) * ‖x‖) ^ 2 := by
    rw [mul_pow]; exact hsq.trans (mul_le_mul_of_nonneg_right hbound (sq_nonneg _))
  nlinarith [norm_nonneg (matCLMEquiv M x), mul_nonneg hnn (norm_nonneg x)]

private lemma norm_matCLMEquiv_hasimotoSpaceMat_le (ψ : ℂ) :
    ‖matCLMEquiv (hasimotoSpaceMat ψ)‖ ≤ ‖ψ‖ := by
  have heq : hasimotoSpaceMat ψ = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 1 => -ψ.re | 0, 2 => -ψ.im | 1, 0 => -(-ψ.re) | 1, 2 => 0
      | 2, 0 => -(-ψ.im) | 2, 1 => -(0 : ℝ) | _, _ => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hasimotoSpaceMat_apply]
  rw [heq]
  have h := norm_matCLMEquiv_skew_le (-ψ.re) (-ψ.im) 0
  have hnorm : Real.sqrt ((-ψ.re) ^ 2 + (-ψ.im) ^ 2) = ‖ψ‖ := by
    rw [neg_sq, neg_sq, sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm,
      Real.sqrt_sq (norm_nonneg ψ)]
  rw [hnorm, abs_zero, add_zero] at h; exact h

private lemma norm_matCLMEquiv_hasimotoTimeMat_sub_le (ψ₁ ψs₁ ψ₂ ψs₂ : ℂ) :
    ‖matCLMEquiv (hasimotoTimeMat ψ₁ ψs₁ - hasimotoTimeMat ψ₂ ψs₂)‖ ≤
      ‖ψs₁ - ψs₂‖ + (‖ψ₁‖ + ‖ψ₂‖) * ‖ψ₁ - ψ₂‖ := by
  have heq : hasimotoTimeMat ψ₁ ψs₁ - hasimotoTimeMat ψ₂ ψs₂ =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 1 => (ψs₁ - ψs₂).im | 0, 2 => -(ψs₁ - ψs₂).re | 1, 0 => -(ψs₁ - ψs₂).im
        | 1, 2 => (Complex.normSq ψ₁ - Complex.normSq ψ₂) / 2
        | 2, 0 => -(-(ψs₁ - ψs₂).re)
        | 2, 1 => -((Complex.normSq ψ₁ - Complex.normSq ψ₂) / 2) | _, _ => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hasimotoTimeMat_apply] <;> ring
  rw [heq]
  have h := norm_matCLMEquiv_skew_le (ψs₁ - ψs₂).im (-(ψs₁ - ψs₂).re)
    ((Complex.normSq ψ₁ - Complex.normSq ψ₂) / 2)
  have h1 : Real.sqrt ((ψs₁ - ψs₂).im ^ 2 + (-(ψs₁ - ψs₂).re) ^ 2) = ‖ψs₁ - ψs₂‖ := by
    rw [neg_sq, add_comm, sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm,
      Real.sqrt_sq (norm_nonneg _)]
  have h2 : |(Complex.normSq ψ₁ - Complex.normSq ψ₂) / 2| ≤ (‖ψ₁‖ + ‖ψ₂‖) * ‖ψ₁ - ψ₂‖ := by
    rw [← Complex.sq_norm, ← Complex.sq_norm, sq_sub_sq, abs_div, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg ψ₁) (norm_nonneg ψ₂)),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : (‖ψ₁‖ + ‖ψ₂‖) * |‖ψ₁‖ - ‖ψ₂‖| ≤ (‖ψ₁‖ + ‖ψ₂‖) * ‖ψ₁ - ψ₂‖ :=
      mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ψ₁ ψ₂) (by positivity)
    linarith [mul_nonneg (add_nonneg (norm_nonneg ψ₁) (norm_nonneg ψ₂)) (norm_nonneg (ψ₁ - ψ₂))]
  linarith

private lemma norm_matCLMEquiv_hasimotoTimeMat_le (ψ ψs : ℂ) :
    ‖matCLMEquiv (hasimotoTimeMat ψ ψs)‖ ≤ ‖ψs‖ + ‖ψ‖ ^ 2 := by
  have h0 : hasimotoTimeMat 0 0 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hasimotoTimeMat_apply]
  have h := norm_matCLMEquiv_hasimotoTimeMat_sub_le ψ ψs 0 0
  rw [h0, sub_zero, sub_zero, sub_zero, norm_zero, add_zero, ← sq] at h; exact h

private lemma continuous_hasimotoSpaceMat : Continuous hasimotoSpaceMat := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [hasimotoSpaceMat_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> fun_prop

private lemma continuous_hasimotoTimeMat : Continuous (Function.uncurry hasimotoTimeMat) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hnsq : Continuous fun p : ℂ × ℂ ↦ Complex.normSq p.1 / 2 := by
    have : (fun p : ℂ × ℂ ↦ Complex.normSq p.1 / 2) =
        fun p ↦ (p.1.re * p.1.re + p.1.im * p.1.im) / 2 :=
      funext fun p ↦ by simp [Complex.normSq_apply]
    rw [this]; fun_prop
  fin_cases i <;> fin_cases j <;>
    simp only [Function.uncurry, hasimotoTimeMat_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals first | exact hnsq | exact hnsq.neg | fun_prop

private lemma hasDerivAt_hasimotoTimeMat {ψ ψs : ℝ → ℂ} {ψ' ψs' : ℂ} {s : ℝ}
    (hψ : HasDerivAt ψ ψ' s) (hψs : HasDerivAt ψs ψs' s) :
    HasDerivAt (fun r ↦ hasimotoTimeMat (ψ r) (ψs r))
      (hasimotoTimeMatDeriv (ψ s) ψ' ψs') s := by
  rw [hasDerivAt_mat_iff_entry]
  have hψ_re : HasDerivAt (fun r ↦ (ψ r).re) ψ'.re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hψ
  have hψ_im : HasDerivAt (fun r ↦ (ψ r).im) ψ'.im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hψ
  have hψs_re : HasDerivAt (fun r ↦ (ψs r).re) ψs'.re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hψs
  have hψs_im : HasDerivAt (fun r ↦ (ψs r).im) ψs'.im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hψs
  have hnsq : HasDerivAt (fun r ↦ Complex.normSq (ψ r) / 2)
      ((ψ s).re * ψ'.re + (ψ s).im * ψ'.im) s := by
    convert ((hψ_re.mul hψ_re).add (hψ_im.mul hψ_im)).div_const 2 using 1
    · funext r; simp [Complex.normSq_apply]
    · ring
  intro i j; fin_cases i <;> fin_cases j <;>
    simp only [hasimotoTimeMat_apply, hasimotoTimeMatDeriv_apply]
  all_goals first
    | exact hasDerivAt_const s 0 | exact hψs_im | exact hψs_im.neg
    | exact hψs_re | exact hψs_re.neg | exact hnsq | exact hnsq.neg

private lemma continuous_galileanBoost_curve (L : ℝ) {s : ℝ} (α : ℝ)
    {u : ℝ → CircleSobolev s ℂ} (hu : Continuous u) :
    Continuous fun t ↦ galileanBoost L α t (u t) := by
  have heq : (fun t ↦ galileanBoost L α t (u t)) = fun t : ℝ ↦
      Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ))) •
        CircleSobolev.rotate (((-2 : ℝ) * α * t : ℝ) : AddCircle L) (u t) :=
    funext fun t ↦ galileanBoost_def L α t (u t)
  rw [heq]
  exact (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))).smul
    (CircleSobolev.continuous_rotate.comp
      ((QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id)).prodMk hu))

private lemma hasDerivAt_rotate_comp (L : ℝ) [Fact (0 < L)] (θ : ℝ → ℝ) (θ' : ℝ)
    {v : ℝ → CircleSobolev 2 ℂ} {v' : CircleSobolev 2 ℂ} {t : ℝ}
    (hθ : HasDerivAt θ θ' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ CircleSobolev.rotate (θ τ : AddCircle L)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (v τ)))
      (θ' • CircleSobolev.rotate (θ t : AddCircle L)
          (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) (v t)) +
        CircleSobolev.rotate (θ t : AddCircle L)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) v')) t := by
  let Φ : ℝ × CircleSobolev 2 ℂ → CircleSobolev 1 ℂ := fun p ↦
    CircleSobolev.rotate (p.1 : AddCircle L) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤
      2) p.2)
  set D := fderiv ℝ Φ (θ t, v t)
  have hΦ_fd : HasFDerivAt Φ D (θ t, v t) :=
    ((CircleSobolev.contDiff_rotate (T := L) (r := 1)
      (by norm_num : (1 : ℝ) + (1 : ℕ) ≤ 2)).differentiable
      (by norm_num) (θ t, v t)).hasFDerivAt
  have hD1 : D (1, 0) = CircleSobolev.rotate (θ t : AddCircle L)
      (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) (v t)) := by
    have hcomp := hΦ_fd.comp_hasDerivAt (θ t)
      (HasDerivAt.prodMk (hasDerivAt_id (θ t)) (hasDerivAt_const (θ t) (v t)))
    have heq : (Φ ∘ fun x : ℝ ↦ (id x, v t)) = fun φ : ℝ ↦
        CircleSobolev.rotate (φ : AddCircle L)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (v t)) := rfl
    rw [heq] at hcomp
    exact hcomp.unique
      (CircleSobolev.hasDerivAt_rotate (T := L) (by norm_num : (1 : ℝ) + 1 ≤ 2) (v t) (θ t))
  have hD2 : D (0, v') = CircleSobolev.rotate (θ t : AddCircle L)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) v') := by
    let g : ℝ → CircleSobolev 2 ℂ := fun r ↦ v t + r • v'
    have hg : HasDerivAt g v' 0 := by
      have h1 : HasDerivAt (fun r : ℝ ↦ v t + r • v') (0 + (1 : ℝ) • v') 0 :=
        (hasDerivAt_const (0 : ℝ) (v t)).add ((hasDerivAt_id (0 : ℝ)).smul_const v')
      simpa only [zero_add, one_smul] using h1
    have hΦ_fd0 : HasFDerivAt Φ D (θ t, g 0) := by
      simpa only [g, zero_smul, add_zero] using hΦ_fd
    have hcomp := hΦ_fd0.comp_hasDerivAt (0 : ℝ) (HasDerivAt.prodMk (hasDerivAt_const 0 (θ t)) hg)
    let M : CircleSobolev 2 ℂ →L[ℝ] CircleSobolev 1 ℂ :=
      ((CircleSobolev.rotate (θ t : AddCircle L) :
          CircleSobolev 1 ℂ ≃ₗᵢ[ℂ] CircleSobolev 1 ℂ).toLinearIsometry.toContinuousLinearMap.comp
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2))).restrictScalars ℝ
    have hceq : Φ ∘ (fun r ↦ (θ t, g r)) = M ∘ g := funext fun _ ↦ rfl
    rw [hceq] at hcomp
    exact hcomp.unique (M.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg)
  have hcomp := hΦ_fd.comp_hasDerivAt t (HasDerivAt.prodMk hθ hv)
  have hDeq : D (θ', v') = θ' • D (1, 0) + D (0, v') := by
    have hpair : (θ', v') = θ' • ((1 : ℝ), (0 : CircleSobolev 2 ℂ)) + (0, v') := by ext <;> simp
    rw [hpair, map_add, map_smul]
  rw [hDeq, hD1, hD2] at hcomp; exact hcomp

private lemma hasDerivAt_inclusion_galileanBoost_nls (L : ℝ) [Fact (0 < L)] (α : ℝ)
    {u : ℝ → CircleSobolev 4 ℂ}
    (hu_pde : ∀ t, HasDerivAt
      (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u τ))
      (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u t) +
        cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u t))) t) (t : ℝ) :
    let w : ℝ → CircleSobolev 4 ℂ := fun τ ↦ galileanBoost L α τ (u τ)
    let wt : CircleSobolev 1 ℂ :=
      (-Complex.I * (α : ℂ) ^ 2) • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (w t) +
      (-2 * (α : ℂ)) • CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) (w t) +
      Complex.I • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (w t)) +
      Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ))) •
        CircleSobolev.rotate (((-2 : ℝ) * α * t : ℝ) : AddCircle L)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
            (cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
              (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u t))))
    HasDerivAt (fun τ ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (w τ)) wt t := by
  intro w wt
  have hrot := hasDerivAt_rotate_comp L (fun τ : ℝ ↦ (-2 : ℝ) * α * τ) ((-2 : ℝ) * α)
    (by simpa using (hasDerivAt_id t).const_mul ((-2 : ℝ) * α)) (hu_pde t)
  have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (τ : ℂ))))
      ((-Complex.I * (α : ℂ) ^ 2) * Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ)))) t := by
    simpa [mul_comm, mul_assoc] using
      (((hasDerivAt_id t).ofReal_comp.const_mul ((α : ℂ) ^ 2)).const_mul (-Complex.I)).cexp
  have hfun : (fun τ ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (w τ)) =
      (fun τ : ℝ ↦ Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (τ : ℂ))) •
        CircleSobolev.rotate (((-2 : ℝ) * α * τ : ℝ) : AddCircle L)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u τ)))) := funext fun τ ↦ by
    dsimp only [w]; rw [inclusion_galileanBoost, galileanBoost_def,
      CircleSobolev.inclusion_inclusion]
  rw [hfun]; convert hexp.smul hrot using 1
  have h1 : (-Complex.I * (α : ℂ) ^ 2 * Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ)))) •
      CircleSobolev.rotate (((-2 : ℝ) * α * t : ℝ) : AddCircle L)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u t))) =
      (-Complex.I * (α : ℂ) ^ 2) • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (w t) := by
    rw [mul_smul, ← galileanBoost_def, CircleSobolev.inclusion_inclusion, ← inclusion_galileanBoost]
  have h2 : Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ))) •
      (((-2 : ℝ) * α) • CircleSobolev.rotate (((-2 : ℝ) * α * t : ℝ) : AddCircle L)
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u t)))) =
      (-2 * (α : ℂ)) • CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) (w t) := by
    rw [← Complex.coe_smul, smul_comm, CircleSobolev.derivative_inclusion, ← galileanBoost_def,
      ← derivative_galileanBoost]; push_cast; rfl
  have h3 : Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ))) •
      CircleSobolev.rotate (((-2 : ℝ) * α * t : ℝ) : AddCircle L)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u t))) =
      Complex.I • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (w t)) := by
    rw [map_smul, map_smul, smul_comm, ← galileanBoost_def, ← inclusion_galileanBoost,
      ← derivIter_galileanBoost]
  rw [map_add, map_add, smul_add, smul_add, h1, h2, h3]; dsimp only [wt]; abel

private noncomputable def hPsi (L : ℝ) [Fact (0 < L)] (α : ℝ) (w : CircleSobolev 2 ℂ) (s : ℝ) : ℂ :=
  Complex.exp (Complex.I * (α * s : ℝ)) *
    toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) w (s : AddCircle L)

private noncomputable def hPsiS (L : ℝ) [Fact (0 < L)] (α : ℝ) (w : CircleSobolev 2 ℂ) (s : ℝ) :
    ℂ :=
  Complex.exp (Complex.I * (α * s : ℝ)) *
    (Complex.I * (α : ℂ) * toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) w (s : AddCircle L) +
      toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) w) (s : AddCircle L))

private noncomputable def hFrame (L : ℝ) [Fact (0 < L)] (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (α : ℝ)
    (w : ℝ → CircleSobolev 2 ℂ) (t s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (F₀ * matDyson (fun τ ↦ hasimotoTimeMat (hPsi L α (w τ) 0) (hPsiS L α (w τ) 0)) t) *
    matDyson (fun σ ↦ hasimotoSpaceMat (hPsi L α (w t) σ)) s

private lemma hPsi_sub (L : ℝ) [Fact (0 < L)] (α : ℝ) (w₁ w₂ : CircleSobolev 2 ℂ) (s : ℝ) :
    hPsi L α w₁ s - hPsi L α w₂ s = hPsi L α (w₁ - w₂) s := by
  simp only [hPsi, map_sub, sub_apply, mul_sub]

private lemma hPsiS_sub (L : ℝ) [Fact (0 < L)] (α : ℝ) (w₁ w₂ : CircleSobolev 2 ℂ) (s : ℝ) :
    hPsiS L α w₁ s - hPsiS L α w₂ s = hPsiS L α (w₁ - w₂) s := by
  simp only [hPsiS, map_sub, sub_apply]; ring

private lemma hPsi_add_period (L : ℝ) [Fact (0 < L)] (α : ℝ) (w : CircleSobolev 2 ℂ) (s : ℝ) :
    hPsi L α w (s + L) = Complex.exp (Complex.I * (α * L : ℝ)) * hPsi L α w s := by
  simp only [hPsi, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero, ← mul_assoc,
    ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma hPsiS_add_period (L : ℝ) [Fact (0 < L)] (α : ℝ) (w : CircleSobolev 2 ℂ) (s : ℝ) :
    hPsiS L α w (s + L) = Complex.exp (Complex.I * (α * L : ℝ)) * hPsiS L α w s := by
  simp only [hPsiS, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero, ← mul_assoc,
    ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_toContinuousMap_eval_le (L : ℝ) [Fact (0 < L)] {r : ℝ} (hr : (1 / 2 : ℝ) < r)
    (w : CircleSobolev r ℂ) (x : AddCircle L) :
    ‖toContinuousMap L hr w x‖ ≤ Real.sqrt (∑' n, weight (-(2 * r)) n) * ‖w‖ :=
  (ContinuousMap.norm_coe_le_norm (toContinuousMap L hr w) x).trans
    (CircleSobolev.norm_toContinuousMap_le (T := L) hr w)

private lemma norm_hPsi_le (L : ℝ) [Fact (0 < L)] (α : ℝ) (w : CircleSobolev 2 ℂ) (s : ℝ) :
    ‖hPsi L α w s‖ ≤ Real.sqrt (∑' n, weight (-(2 * (2 : ℝ))) n) * ‖w‖ := by
  simp only [hPsi, norm_mul, norm_exp_I_mul_real, one_mul]
  exact norm_toContinuousMap_eval_le L (by norm_num : (1 / 2 : ℝ) < 2) w ↑s

private lemma norm_hPsiS_le (L : ℝ) [Fact (0 < L)] (α : ℝ) (w : CircleSobolev 2 ℂ) (s : ℝ) :
    ‖hPsiS L α w s‖ ≤
      (|α| * Real.sqrt (∑' n, weight (-(2 * (2 : ℝ))) n) +
        Real.sqrt (∑' n, weight (-(2 * (1 : ℝ))) n) *
          ‖(CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) :
            CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 1 ℂ)‖) * ‖w‖ := by
  simp only [hPsiS, norm_mul, norm_exp_I_mul_real, one_mul]
  have h1 : ‖Complex.I * (α : ℂ) * toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) w ↑s‖ ≤
      |α| * Real.sqrt (∑' n, weight (-(2 * (2 : ℝ))) n) * ‖w‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_toContinuousMap_eval_le L (by norm_num : (1 / 2 : ℝ) < 2) w ↑s) (abs_nonneg α)
  have h2 : ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
      (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) w) ↑s‖ ≤
      Real.sqrt (∑' n, weight (-(2 * (1 : ℝ))) n) *
        ‖(CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) :
          CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 1 ℂ)‖ * ‖w‖ := by
    calc ‖toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
            (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) w) ↑s‖
        ≤ Real.sqrt (∑' n, weight (-(2 * (1 : ℝ))) n) *
            ‖CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) w‖ :=
          norm_toContinuousMap_eval_le L (by norm_num : (1 / 2 : ℝ) < 1) _ ↑s
      _ ≤ Real.sqrt (∑' n, weight (-(2 * (1 : ℝ))) n) *
            (‖(CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) :
              CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 1 ℂ)‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm
              (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)) w) (Real.sqrt_nonneg _)
      _ = _ := by ring
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma continuous_eval_addCircle (L : ℝ) [Fact (0 < L)]
    {f : ℝ → C(AddCircle L, ℂ)} (hf : Continuous f) :
    Continuous fun q : ℝ × ℝ ↦ f q.1 (q.2 : AddCircle L) := by
  rw [continuous_iff_continuousAt]; intro ⟨t, s⟩
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ :=
    Metric.continuousAt_iff.mp (hf.continuousAt (x := t)) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp
    (((f t).continuous.comp QuotientAddGroup.continuous_mk).continuousAt (x := s))
    (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨t', s'⟩ hq ↦ ?_⟩
  have ht : dist t' t < δ₁ := (le_max_left _ _).trans_lt (hq.trans_le (min_le_left _ _))
  have hs : dist s' s < δ₂ := (le_max_right _ _).trans_lt (hq.trans_le (min_le_right _ _))
  have ha : dist (f t' (s' : AddCircle L)) (f t (s' : AddCircle L)) < ε / 2 :=
    (ContinuousMap.dist_apply_le_dist (s' : AddCircle L)).trans_lt (h1 ht)
  dsimp only
  have hb : dist (f t (s' : AddCircle L)) (f t (s : AddCircle L)) < ε / 2 := h2 hs
  exact (dist_triangle _ (f t (s' : AddCircle L)) _).trans_lt (by linarith)

private lemma continuous_hPsi_uncurry (L : ℝ) [Fact (0 < L)] (α : ℝ)
    {w : ℝ → CircleSobolev 2 ℂ} (hw : Continuous w) :
    Continuous (Function.uncurry fun t s ↦ hPsi L α (w t) s) :=
  (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)))).mul
    (continuous_eval_addCircle L
      ((toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2)).continuous.comp hw))

private lemma continuous_hPsiS_uncurry (L : ℝ) [Fact (0 < L)] (α : ℝ)
    {w : ℝ → CircleSobolev 2 ℂ} (hw : Continuous w) :
    Continuous (Function.uncurry fun t s ↦ hPsiS L α (w t) s) := by
  have h1 := continuous_eval_addCircle L
    ((toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2)).continuous.comp hw)
  have h2 := continuous_eval_addCircle L
    ((toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)).continuous.comp
      ((CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)).continuous.comp hw))
  exact (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)))).mul
    ((continuous_const.mul h1).add h2)

private lemma hFrame_basic (L : ℝ) [Fact (0 < L)]
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (α : ℝ) {w : ℝ → CircleSobolev 2 ℂ} (hw : Continuous w) :
    Continuous (Function.uncurry (hFrame L F₀ α w)) ∧
    (∀ t s : ℝ, hFrame L F₀ α w t s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
    (∀ t : ℝ, HasDerivAt (fun τ ↦ hFrame L F₀ α w τ 0)
      (hFrame L F₀ α w t 0 * hasimotoTimeMat (hPsi L α (w t) 0) (hPsiS L α (w t) 0)) t) ∧
    (∀ t s : ℝ, HasDerivAt (fun σ ↦ hFrame L F₀ α w t σ)
      (hFrame L F₀ α w t s * hasimotoSpaceMat (hPsi L α (w t) s)) s) := by
  have hψ_j := continuous_hPsi_uncurry L α hw
  have hψs_j := continuous_hPsiS_uncurry L α hw
  have hB0 : Continuous fun τ ↦ hasimotoTimeMat (hPsi L α (w τ) 0) (hPsiS L α (w τ) 0) :=
    continuous_hasimotoTimeMat.comp
      ((hψ_j.comp (continuous_id.prodMk continuous_const)).prodMk
        (hψs_j.comp (continuous_id.prodMk continuous_const)))
  have hA : ∀ t, Continuous fun σ ↦ hasimotoSpaceMat (hPsi L α (w t) σ) := fun t ↦
    continuous_hasimotoSpaceMat.comp (hψ_j.comp (continuous_const.prodMk continuous_id))
  have hF0_t : ∀ t, HasDerivAt (fun τ ↦ hFrame L F₀ α w τ 0)
      (hFrame L F₀ α w t 0 * hasimotoTimeMat (hPsi L α (w t) 0) (hPsiS L α (w t) 0)) t := fun t ↦ by
    simpa [hFrame, matDyson_zero, Matrix.mul_assoc] using
      hasDerivAt_mat_mul (hasDerivAt_mat_const F₀ t) (hasDerivAt_matDyson hB0 t)
  have hF0_so : ∀ t, hFrame L F₀ α w t 0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun t ↦
    mem_specialOrthogonalGroup_of_hasDerivAt_mul_skew
      (by simpa [hFrame, matDyson_zero] using hF₀) hF0_t (fun _ ↦ hasimotoTimeMat_transpose _ _) t
  have hF_s : ∀ t s, HasDerivAt (fun σ ↦ hFrame L F₀ α w t σ)
      (hFrame L F₀ α w t s * hasimotoSpaceMat (hPsi L α (w t) s)) s := fun t s ↦ by
    simpa [hFrame, Matrix.mul_assoc] using hasDerivAt_mat_mul
      (hasDerivAt_mat_const
        (F₀ * matDyson (fun τ ↦ hasimotoTimeMat (hPsi L α (w τ) 0) (hPsiS L α (w τ) 0)) t) s)
      (hasDerivAt_matDyson (hA t) s)
  have hF_so : ∀ t s, hFrame L F₀ α w t s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun t s ↦
    mem_specialOrthogonalGroup_of_hasDerivAt_mul_skew (hF0_so t) (hF_s t)
      (fun _ ↦ hasimotoSpaceMat_transpose _) s
  have hF_j : Continuous (Function.uncurry (hFrame L F₀ α w)) := by
    have h1 : Continuous fun q : ℝ × ℝ ↦ matCLMEquiv (hFrame L F₀ α w q.1 0) :=
      (matCLMEquiv.continuous.comp (continuous_of_hasDerivAt_mat hF0_t)).comp continuous_fst
    have hA_j : Continuous (Function.uncurry fun t σ ↦ hasimotoSpaceMat (hPsi L α (w t) σ)) :=
      continuous_hasimotoSpaceMat.comp hψ_j
    have h2 : Continuous fun q : ℝ × ℝ ↦
        matCLMEquiv (matDyson (fun σ ↦ hasimotoSpaceMat (hPsi L α (w q.1) σ)) q.2) :=
      matCLMEquiv.continuous.comp
        (continuous_parametric_matDyson (A := fun t σ ↦ hasimotoSpaceMat (hPsi L α (w t) σ)) hA_j)
    have heq : Function.uncurry (hFrame L F₀ α w) = fun q : ℝ × ℝ ↦ matCLMEquiv.symm
        (matCLMEquiv (hFrame L F₀ α w q.1 0) *
          matCLMEquiv (matDyson (fun σ ↦ hasimotoSpaceMat (hPsi L α (w q.1) σ)) q.2)) :=
      funext fun q ↦ by simp [Function.uncurry, hFrame, ← matCLMEquiv_mul, matDyson_zero]
    rw [heq]; exact matCLMEquiv.symm.continuous.comp (h1.mul h2)
  exact ⟨hF_j, hF_so, hF0_t, hF_s⟩

private lemma dyson_diff_bound {F G A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {S M δ₀ δ : ℝ}
    (hS : 0 ≤ S) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hF_so : ∀ r, F r ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hF : ∀ r, HasDerivAt F (F r * A r) r) (hG : ∀ r, HasDerivAt G (G r * B r) r)
    (hA : Continuous A) (hB : Continuous B) (h0 : ‖matCLMEquiv (F 0 - G 0)‖ ≤ δ₀)
    (hBM : ∀ r ∈ Set.Icc (-S) S, ‖matCLMEquiv (B r)‖ ≤ M)
    (hAB : ∀ r ∈ Set.Icc (-S) S, ‖matCLMEquiv (A r - B r)‖ ≤ δ)
    {s : ℝ} (hs : s ∈ Set.Icc (-S) S) :
    ‖matCLMEquiv (F s - G s)‖ ≤ (δ₀ + δ * S) * Real.exp (M * |s|) := by
  let f : ℝ → (R₃ →L[ℝ] R₃) := fun r ↦ matCLMEquiv (F r - G r)
  let f' : ℝ → (R₃ →L[ℝ] R₃) := fun r ↦
    f r * matCLMEquiv (B r) + matCLMEquiv (F r) * matCLMEquiv (A r - B r)
  have hf : ∀ r, HasDerivAt f (f' r) r := fun r ↦ by
    convert (hasDerivAt_mat_iff_clm.mp (hF r)).sub (hasDerivAt_mat_iff_clm.mp (hG r)) using 1
    · funext x; simp [f]
    · dsimp only [f, f']; simp only [map_sub, matCLMEquiv_mul, sub_mul, mul_sub]; abel
  have hf' : Continuous f' := by
    have hFc := matCLMEquiv.continuous.comp (continuous_of_hasDerivAt_mat hF)
    have hGc := matCLMEquiv.continuous.comp (continuous_of_hasDerivAt_mat hG)
    have hAc := matCLMEquiv.continuous.comp hA
    have hBc := matCLMEquiv.continuous.comp hB
    have hfc : Continuous f := by
      rw [show f = fun r ↦ matCLMEquiv (F r) - matCLMEquiv (G r) from funext fun _ ↦ map_sub _ _ _]
      exact hFc.sub hGc
    have hABc : Continuous fun r ↦ matCLMEquiv (A r - B r) := by
      rw [show (fun r ↦ matCLMEquiv (A r - B r)) = fun r ↦ matCLMEquiv (A r) - matCLMEquiv (B r)
        from funext fun _ ↦ map_sub _ _ _]; exact hAc.sub hBc
    exact (hfc.mul hBc).add (hFc.mul hABc)
  refine norm_le_of_hasDerivAt_linear_bound hS hM hδ hf hf' h0 (fun r hr ↦ ?_) hs
  have hF1 : ‖matCLMEquiv (F r)‖ ≤ 1 := norm_matCLMEquiv_le_one_of_mem_orthogonalGroup
    (Matrix.mem_specialOrthogonalGroup_iff.mp (hF_so r)).1
  have h1 : ‖f r * matCLMEquiv (B r)‖ ≤ M * ‖f r‖ :=
    (_root_.norm_mul_le _ _).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hBM r hr) (norm_nonneg _))
  have h2 : ‖matCLMEquiv (F r) * matCLMEquiv (A r - B r)‖ ≤ δ :=
    (_root_.norm_mul_le _ _).trans
      ((mul_le_mul hF1 (hAB r hr) (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma frame_t_quotient_bound (L : ℝ) [Fact (0 < L)] (α t : ℝ)
    {F : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ψ ψs : ℝ → ℝ → ℂ} {ψt : ℝ → ℂ}
    {wC : ℝ → C(AddCircle L, ℂ)} {wtC : C(AddCircle L, ℂ)}
    (hF_so : ∀ τ σ, F τ σ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hF_s : ∀ τ σ, HasDerivAt (fun r ↦ F τ r) (F τ σ * hasimotoSpaceMat (ψ τ σ)) σ)
    (hψ_eq : ∀ τ σ, ψ τ σ = Complex.exp (Complex.I * (α * σ : ℝ)) * wC τ (σ : AddCircle L))
    (hψt_eq : ∀ σ, ψt σ = Complex.exp (Complex.I * (α * σ : ℝ)) * wtC (σ : AddCircle L))
    (hA_cont : ∀ τ, Continuous fun σ ↦ hasimotoSpaceMat (ψ τ σ))
    (hψt_c : Continuous ψt)
    {M_V : ℝ} (hMV_nn : 0 ≤ M_V)
    (hV_le : ∀ σ, ‖matCLMEquiv (F t σ * hasimotoTimeMat (ψ t σ) (ψs t σ))‖ ≤ M_V)
    (hV_deriv : ∀ σ, HasDerivAt (fun r ↦ F t r * hasimotoTimeMat (ψ t r) (ψs t r))
      ((F t σ * hasimotoTimeMat (ψ t σ) (ψs t σ)) * hasimotoSpaceMat (ψ t σ) +
        F t σ * hasimotoSpaceMat (ψt σ)) σ)
    {s h η : ℝ} (hη_pos : 0 < η)
    (hh1 : ‖h⁻¹ • (matCLMEquiv (F (t + h) 0) - matCLMEquiv (F t 0)) -
      matCLMEquiv (F t 0 * hasimotoTimeMat (ψ t 0) (ψs t 0))‖ < η)
    (hh2 : dist (wC (t + h)) (wC t) < min η 1)
    (hh3 : dist (h⁻¹ • (wC (t + h) - wC t)) wtC < η) :
    ‖h⁻¹ • (matCLMEquiv (F (t + h) s) - matCLMEquiv (F t s)) -
      matCLMEquiv (F t s * hasimotoTimeMat (ψ t s) (ψs t s))‖ ≤
      (η + (M_V + 1) * η * (|s| + 1)) * Real.exp ((dist (wC t) 0 + 1) * |s|) := by
  let V : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun σ ↦ F t σ * hasimotoTimeMat (ψ t σ) (ψs t σ)
  let S : ℝ := |s| + 1
  have hS_pos : 0 < S := by positivity
  let M_A : ℝ := dist (wC t) 0 + 1
  have hMA_nn : 0 ≤ M_A := by positivity
  let Q : ℝ → (R₃ →L[ℝ] R₃) := fun σ ↦
    h⁻¹ • (matCLMEquiv (F (t + h) σ) - matCLMEquiv (F t σ)) - matCLMEquiv (V σ)
  let Q' : ℝ → (R₃ →L[ℝ] R₃) := fun σ ↦
    Q σ * matCLMEquiv (hasimotoSpaceMat (ψ (t + h) σ)) +
    matCLMEquiv (V σ) * matCLMEquiv (hasimotoSpaceMat (ψ (t + h) σ - ψ t σ)) +
    matCLMEquiv (F t σ) * matCLMEquiv (hasimotoSpaceMat (h⁻¹ • (ψ (t + h) σ - ψ t σ) - ψt σ))
  have hQ_deriv : ∀ σ, HasDerivAt Q (Q' σ) σ := fun σ ↦ by
    have hd1 := ((hasDerivAt_mat_iff_clm.mp (hF_s (t + h) σ)).sub
      (hasDerivAt_mat_iff_clm.mp (hF_s t σ))).const_smul h⁻¹
    refine (hd1.sub (hasDerivAt_mat_iff_clm.mp (hV_deriv σ))).congr_deriv ?_
    dsimp only [Q, Q', V]
    simp only [hasimotoSpaceMat_sub, hasimotoSpaceMat_smul_real, map_sub, map_add, map_smul,
      matCLMEquiv_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have hQ'_cont : Continuous Q' := by
    have hAth := matCLMEquiv.continuous.comp (hA_cont (t + h))
    have hAt := matCLMEquiv.continuous.comp (hA_cont t)
    have hQ_c : Continuous Q := continuous_iff_continuousAt.mpr fun σ ↦ (hQ_deriv σ).continuousAt
    have hVc := matCLMEquiv.continuous.comp (continuous_of_hasDerivAt_mat hV_deriv)
    have hFtc := matCLMEquiv.continuous.comp (continuous_of_hasDerivAt_mat (hF_s t))
    have hAtd := matCLMEquiv.continuous.comp (continuous_hasimotoSpaceMat.comp hψt_c)
    have hQ'_eq : Q' = fun σ ↦ Q σ * matCLMEquiv (hasimotoSpaceMat (ψ (t + h) σ)) +
        matCLMEquiv (V σ) * (matCLMEquiv (hasimotoSpaceMat (ψ (t + h) σ)) -
          matCLMEquiv (hasimotoSpaceMat (ψ t σ))) +
        matCLMEquiv (F t σ) * (h⁻¹ • (matCLMEquiv (hasimotoSpaceMat (ψ (t + h) σ)) -
          matCLMEquiv (hasimotoSpaceMat (ψ t σ))) - matCLMEquiv (hasimotoSpaceMat (ψt σ))) :=
      funext fun σ ↦ by
        simp only [Q', hasimotoSpaceMat_sub, hasimotoSpaceMat_smul_real, map_sub, map_smul]
    rw [hQ'_eq]
    exact ((hQ_c.mul hAth).add (hVc.mul (hAth.sub hAt))).add
      (hFtc.mul (((hAth.sub hAt).const_smul h⁻¹).sub hAtd))
  have hQ'_bound : ∀ σ ∈ Set.Icc (-S) S, ‖Q' σ‖ ≤ M_A * ‖Q σ‖ + (M_V + 1) * η := fun σ _ ↦ by
    have hw_diff : ‖wC (t + h) (σ : AddCircle L) - wC t (σ : AddCircle L)‖ < min η 1 := by
      rw [← dist_eq_norm]
      exact (ContinuousMap.dist_apply_le_dist (σ : AddCircle L)).trans_lt hh2
    have hAth_le : ‖matCLMEquiv (hasimotoSpaceMat (ψ (t + h) σ))‖ ≤ M_A := by
      refine (norm_matCLMEquiv_hasimotoSpaceMat_le _).trans ?_
      rw [hψ_eq, norm_mul, norm_exp_I_mul_real, one_mul]
      have h1 : ‖wC (t + h) (σ : AddCircle L)‖ ≤
          ‖wC t (σ : AddCircle L)‖ + ‖wC (t + h) (σ : AddCircle L) - wC t (σ : AddCircle L)‖ := by
        linarith [norm_sub_norm_le (wC (t + h) (σ : AddCircle L)) (wC t (σ : AddCircle L))]
      have h2 : ‖wC t (σ : AddCircle L)‖ ≤ dist (wC t) 0 := by
        rw [← dist_zero_right]
        exact ContinuousMap.dist_apply_le_dist (f := wC t) (g := 0) (σ : AddCircle L)
      have h3 : ‖wC (t + h) (σ : AddCircle L) - wC t (σ : AddCircle L)‖ ≤ 1 :=
        le_of_lt (lt_of_lt_of_le hw_diff (min_le_right η 1))
      exact h1.trans (add_le_add h2 h3)
    have hdiff_le : ‖matCLMEquiv (hasimotoSpaceMat (ψ (t + h) σ - ψ t σ))‖ ≤ η := by
      refine (norm_matCLMEquiv_hasimotoSpaceMat_le _).trans ?_
      rw [hψ_eq, hψ_eq, ← mul_sub, norm_mul, norm_exp_I_mul_real, one_mul]
      exact le_of_lt (lt_of_lt_of_le hw_diff (min_le_left η 1))
    have hslope_le : ‖matCLMEquiv (hasimotoSpaceMat (h⁻¹ • (ψ (t + h) σ - ψ t σ) - ψt σ))‖ ≤ η := by
      refine (norm_matCLMEquiv_hasimotoSpaceMat_le _).trans ?_
      have heq : h⁻¹ • (ψ (t + h) σ - ψ t σ) - ψt σ = Complex.exp (Complex.I * (α * σ : ℝ)) *
          ((h⁻¹ • (wC (t + h) - wC t)) (σ : AddCircle L) - wtC (σ : AddCircle L)) := by
        rw [hψ_eq, hψ_eq, hψt_eq, smul_apply, sub_apply,
          Complex.real_smul, Complex.real_smul]; ring
      rw [heq, norm_mul, norm_exp_I_mul_real, one_mul, ← dist_eq_norm]
      exact le_of_lt ((ContinuousMap.dist_apply_le_dist (σ : AddCircle L)).trans_lt hh3)
    have hF1 : ‖matCLMEquiv (F t σ)‖ ≤ 1 := norm_matCLMEquiv_le_one_of_mem_orthogonalGroup
      (Matrix.mem_specialOrthogonalGroup_iff.mp (hF_so t σ)).1
    have h1_le : ‖Q σ * matCLMEquiv (hasimotoSpaceMat (ψ (t + h) σ))‖ ≤ M_A * ‖Q σ‖ :=
      (_root_.norm_mul_le _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hAth_le (norm_nonneg _))
    have h2_le : ‖matCLMEquiv (V σ) *
        matCLMEquiv (hasimotoSpaceMat (ψ (t + h) σ - ψ t σ))‖ ≤ M_V * η :=
      (_root_.norm_mul_le _ _).trans
        (mul_le_mul (hV_le σ) hdiff_le (norm_nonneg _) hMV_nn)
    have h3_le : ‖matCLMEquiv (F t σ) *
        matCLMEquiv (hasimotoSpaceMat (h⁻¹ • (ψ (t + h) σ - ψ t σ) - ψt σ))‖ ≤ η :=
      (_root_.norm_mul_le _ _).trans
        ((mul_le_mul hF1 hslope_le (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
    have htri1 := norm_add_le
      (Q σ * matCLMEquiv (hasimotoSpaceMat (ψ (t + h) σ)) +
        matCLMEquiv (V σ) * matCLMEquiv (hasimotoSpaceMat (ψ (t + h) σ - ψ t σ)))
      (matCLMEquiv (F t σ) *
        matCLMEquiv (hasimotoSpaceMat (h⁻¹ • (ψ (t + h) σ - ψ t σ) - ψt σ)))
    have htri2 := norm_add_le
      (Q σ * matCLMEquiv (hasimotoSpaceMat (ψ (t + h) σ)))
      (matCLMEquiv (V σ) * matCLMEquiv (hasimotoSpaceMat (ψ (t + h) σ - ψ t σ)))
    dsimp only [Q']; linarith
  exact norm_le_of_hasDerivAt_linear_bound (S := S) (M := M_A) (C := η)
    (D := (M_V + 1) * η) hS_pos.le hMA_nn (by positivity) hQ_deriv hQ'_cont (le_of_lt hh1)
    hQ'_bound (s := s) ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩

private lemma frame_t_deriv_of_zero_curvature (L : ℝ) [Fact (0 < L)] (α t : ℝ)
    {F : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ψ ψs : ℝ → ℝ → ℂ} {ψt ψss : ℝ → ℂ}
    {wC : ℝ → C(AddCircle L, ℂ)} {wtC : C(AddCircle L, ℂ)}
    (hF_so : ∀ τ σ, F τ σ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hF_s : ∀ τ σ, HasDerivAt (fun r ↦ F τ r) (F τ σ * hasimotoSpaceMat (ψ τ σ)) σ)
    (hF0_t : HasDerivAt (fun τ ↦ F τ 0) (F t 0 * hasimotoTimeMat (ψ t 0) (ψs t 0)) t)
    (hψ_eq : ∀ τ σ, ψ τ σ = Complex.exp (Complex.I * (α * σ : ℝ)) * wC τ (σ : AddCircle L))
    (hψt_eq : ∀ σ, ψt σ = Complex.exp (Complex.I * (α * σ : ℝ)) * wtC (σ : AddCircle L))
    (hwC_t : HasDerivAt wC wtC t) (hψ_s : ∀ σ, HasDerivAt (ψ t) (ψs t σ) σ)
    (hψs_s : ∀ σ, HasDerivAt (ψs t) (ψss σ) σ)
    (hnls : ∀ σ, Complex.I * ψt σ + ψss σ +
      (1 / 2 : ℂ) * ((Complex.normSq (ψ t σ) : ℝ) : ℂ) * ψ t σ = 0)
    {M_V : ℝ} (hMV_nn : 0 ≤ M_V)
    (hV_le : ∀ σ, ‖matCLMEquiv (F t σ * hasimotoTimeMat (ψ t σ) (ψs t σ))‖ ≤ M_V) (s : ℝ) :
    HasDerivAt (fun τ ↦ F τ s) (F t s * hasimotoTimeMat (ψ t s) (ψs t s)) t := by
  let V : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun σ ↦ F t σ * hasimotoTimeMat (ψ t σ) (ψs t σ)
  have hV_deriv : ∀ σ, HasDerivAt V
      (V σ * hasimotoSpaceMat (ψ t σ) + F t σ * hasimotoSpaceMat (ψt σ)) σ := fun σ ↦ by
    have hzc := hasimoto_zero_curvature (ψs := ψs t σ) (hnls σ)
    convert hasDerivAt_mat_mul (hF_s t σ) (hasDerivAt_hasimotoTimeMat (hψ_s σ) (hψs_s σ)) using 1
    dsimp only [V]
    have hmat : hasimotoTimeMat (ψ t σ) (ψs t σ) * hasimotoSpaceMat (ψ t σ) +
        hasimotoSpaceMat (ψt σ) =
        hasimotoSpaceMat (ψ t σ) * hasimotoTimeMat (ψ t σ) (ψs t σ) +
        hasimotoTimeMatDeriv (ψ t σ) (ψs t σ) (ψss σ) := by
      have h1 : hasimotoTimeMat (ψ t σ) (ψs t σ) * hasimotoSpaceMat (ψ t σ) +
          hasimotoSpaceMat (ψt σ) -
          (hasimotoSpaceMat (ψ t σ) * hasimotoTimeMat (ψ t σ) (ψs t σ) +
            hasimotoTimeMatDeriv (ψ t σ) (ψs t σ) (ψss σ)) = 0 := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hzc
      exact sub_eq_zero.mp h1
    rw [Matrix.mul_assoc, ← Matrix.mul_add, hmat, Matrix.mul_add, Matrix.mul_assoc]
  have hexp_c : Continuous fun σ : ℝ ↦ Complex.exp (Complex.I * (α * σ : ℝ)) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  have hA_cont : ∀ τ, Continuous fun σ ↦ hasimotoSpaceMat (ψ τ σ) := fun τ ↦
    continuous_hasimotoSpaceMat.comp (by
      rw [show ψ τ = fun σ ↦ Complex.exp (Complex.I * (α * σ : ℝ)) * wC τ ↑σ from funext (hψ_eq τ)]
      exact hexp_c.mul ((wC τ).continuous.comp QuotientAddGroup.continuous_mk))
  have hψt_c : Continuous ψt := by
    rw [show ψt = fun σ ↦ Complex.exp (Complex.I * (α * σ : ℝ)) * wtC ↑σ from funext hψt_eq]
    exact hexp_c.mul (wtC.continuous.comp QuotientAddGroup.continuous_mk)
  rw [hasDerivAt_mat_iff_clm, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  let S : ℝ := |s| + 1; have hS_pos : 0 < S := by positivity
  let M_A : ℝ := dist (wC t) 0 + 1; have hMA_nn : 0 ≤ M_A := by positivity
  let η : ℝ := ε / (2 * (1 + (M_V + 1) * S) * Real.exp (M_A * S)); have hη_pos : 0 < η := by
    positivity
  have h1 : ∀ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      ‖h⁻¹ • (matCLMEquiv (F (t + h) 0) - matCLMEquiv (F t 0)) - matCLMEquiv (V 0)‖ < η := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp
      (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_mat_iff_clm.mp hF0_t)) η hη_pos
  have h2 : ∀ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, dist (wC (t + h)) (wC t) < min η 1 := by
    have ht0 : Filter.Tendsto (fun h : ℝ ↦ t + h) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds t) := by
      have hc : ContinuousAt (fun h : ℝ ↦ t + h) (0 : ℝ) :=
        (continuous_const.add continuous_id).continuousAt
      rw [ContinuousAt, add_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    exact Metric.tendsto_nhds.mp (hwC_t.continuousAt.tendsto.comp ht0) (min η 1)
      (lt_min hη_pos one_pos)
  have h3 : ∀ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
      dist (h⁻¹ • (wC (t + h) - wC t)) wtC < η :=
    Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope_zero.mp hwC_t) η hη_pos
  filter_upwards [h1, h2, h3] with h hh1 hh2 hh3
  rw [dist_eq_norm]
  have hgron := frame_t_quotient_bound L α t hF_so hF_s hψ_eq hψt_eq hA_cont hψt_c hMV_nn hV_le
    hV_deriv (s := s) hη_pos hh1 hh2 hh3
  have hfin : (η + (M_V + 1) * η * S) * Real.exp (M_A * |s|) ≤ ε / 2 := by
    rw [show η + (M_V + 1) * η * S = η * (1 + (M_V + 1) * S) by ring]
    calc η * (1 + (M_V + 1) * S) * Real.exp (M_A * |s|)
        ≤ η * (1 + (M_V + 1) * S) * Real.exp (M_A * S) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (by linarith) hMA_nn)) (by positivity)
      _ = ε / 2 := by
          dsimp only [η]
          have hden : 2 * (1 + (M_V + 1) * S) * Real.exp (M_A * S) ≠ 0 := by positivity
          field_simp [hden]
  linarith

private lemma frame_holonomy_of_lax_pair (L α : ℝ)
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {F : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ψ ψs : ℝ → ℝ → ℂ} (hF00 : F 0 0 = F₀)
    (hA_cont : ∀ t, Continuous fun σ ↦ hasimotoSpaceMat (ψ t σ))
    (hB0_cont : Continuous fun τ ↦ hasimotoTimeMat (ψ τ 0) (ψs τ 0))
    (hψ_per : ∀ t s, ψ t (s + L) = Complex.exp (Complex.I * (α * L : ℝ)) * ψ t s)
    (hψs_per : ∀ t s, ψs t (s + L) = Complex.exp (Complex.I * (α * L : ℝ)) * ψs t s)
    (hF_s : ∀ t s, HasDerivAt (fun σ ↦ F t σ) (F t s * hasimotoSpaceMat (ψ t s)) s)
    (hF_t : ∀ t s, HasDerivAt (fun τ ↦ F τ s) (F t s * hasimotoTimeMat (ψ t s) (ψs t s)) t)
    (t s : ℝ) :
    F t (s + L) = (F 0 L * rotFrame (α * L) * F₀ᵀ) * F t s * rotFrame (-α * L) := by
  let C := F 0 L * rotFrame (α * L) * F₀ᵀ
  have hrot1 : rotFrame (-α * L) * rotFrame (α * L) = 1 := by
    rw [show -α * L = -(α * L) by ring, rotFrame_neg_mul]
  have hrot2 : rotFrame (α * L) * rotFrame (-α * L) = 1 := by
    rw [show -α * L = -(α * L) by ring, rotFrame_mul_neg]
  have hB_shift : ∀ τ σ, hasimotoTimeMat (ψ τ (σ + L)) (ψs τ (σ + L)) =
      rotFrame (α * L) * hasimotoTimeMat (ψ τ σ) (ψs τ σ) * rotFrame (-α * L) := fun τ σ ↦ by
    rw [hψ_per, hψs_per, show -α * L = -(α * L) by ring,
      rotFrame_mul_hasimotoTimeMat_mul_rotFrame_neg]
  have hA_shift : ∀ τ σ, hasimotoSpaceMat (ψ τ (σ + L)) =
      rotFrame (α * L) * hasimotoSpaceMat (ψ τ σ) * rotFrame (-α * L) := fun τ σ ↦ by
    rw [hψ_per, show -α * L = -(α * L) by ring, rotFrame_mul_hasimotoSpaceMat_mul_rotFrame_neg]
  have h_s0 : ∀ τ, F τ L = C * F τ 0 * rotFrame (-α * L) := by
    have hB_cont_L : Continuous fun τ ↦ hasimotoTimeMat (ψ τ L) (ψs τ L) := by
      have heq : (fun τ ↦ hasimotoTimeMat (ψ τ L) (ψs τ L)) =
          fun τ ↦ rotFrame (α * L) * hasimotoTimeMat (ψ τ 0) (ψs τ 0) * rotFrame (-α * L) :=
        funext fun τ ↦ by simpa using hB_shift τ 0
      rw [heq]
      have h1 : Continuous fun τ ↦ matCLMEquiv (rotFrame (α * L)) *
          matCLMEquiv (hasimotoTimeMat (ψ τ 0) (ψs τ 0)) * matCLMEquiv (rotFrame (-α * L)) :=
        (continuous_const.mul (matCLMEquiv.continuous.comp hB0_cont)).mul continuous_const
      simpa only [Function.comp_def, ← matCLMEquiv_mul, ContinuousLinearEquiv.symm_apply_apply]
        using matCLMEquiv.symm.continuous.comp h1
    have hH : ∀ τ, HasDerivAt (fun r ↦ C * F r 0 * rotFrame (-α * L))
        ((C * F τ 0 * rotFrame (-α * L)) * hasimotoTimeMat (ψ τ L) (ψs τ L)) τ := fun τ ↦ by
      convert hasDerivAt_mat_mul (hasDerivAt_mat_mul (hasDerivAt_mat_const C τ) (hF_t τ 0))
        (hasDerivAt_mat_const (rotFrame (-α * L)) τ) using 1
      have hsh := hB_shift τ 0; rw [zero_add] at hsh
      rw [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, hsh]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (rotFrame (-α * L)), hrot1,
        Matrix.one_mul]
    have hinit : F 0 L = C * F 0 0 * rotFrame (-α * L) := by
      have hF0tF0 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
        (Matrix.mem_specialOrthogonalGroup_iff.mp hF₀).1
      dsimp only [C]; rw [hF00]
      calc F 0 L = F 0 L * (rotFrame (α * L) * rotFrame (-α * L)) := by rw [hrot2, Matrix.mul_one]
        _ = F 0 L * rotFrame (α * L) * (F₀ᵀ * F₀) * rotFrame (-α * L) := by
            rw [hF0tF0, Matrix.mul_one, Matrix.mul_assoc]
        _ = F 0 L * rotFrame (α * L) * F₀ᵀ * F₀ * rotFrame (-α * L) := by
          simp only [Matrix.mul_assoc]
    exact congrFun (eq_of_hasDerivAt_mul_mat hB_cont_L (fun τ ↦ hF_t τ L) hH hinit)
  have hGs : ∀ σ, HasDerivAt (fun r ↦ F t (r + L))
      (F t (σ + L) * hasimotoSpaceMat (ψ t (σ + L))) σ := fun σ ↦ by
    rw [hasDerivAt_mat_iff_clm]
    simpa [Function.comp_def] using
      (hasDerivAt_mat_iff_clm.mp (hF_s t (σ + L))).scomp σ ((hasDerivAt_id σ).add_const L)
  have hHs : ∀ σ, HasDerivAt (fun r ↦ C * F t r * rotFrame (-α * L))
      ((C * F t σ * rotFrame (-α * L)) * hasimotoSpaceMat (ψ t (σ + L))) σ := fun σ ↦ by
    convert hasDerivAt_mat_mul (hasDerivAt_mat_mul (hasDerivAt_mat_const C σ) (hF_s t σ))
      (hasDerivAt_mat_const (rotFrame (-α * L)) σ) using 1
    rw [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, hA_shift t σ]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (rotFrame (-α * L)), hrot1, Matrix.one_mul]
  exact congrFun (eq_of_hasDerivAt_mul_mat
    ((hA_cont t).comp (continuous_id.add continuous_const)) hGs hHs
    (by rw [zero_add]; exact h_s0 t)) s

private lemma classical_hFrame_evolution (L : ℝ) [Fact (0 < L)]
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (α : ℝ) {u : ℝ → CircleSobolev 4 ℂ} (hu_cont : Continuous u)
    (hu_pde : ∀ t, HasDerivAt
      (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u τ))
      (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (u t) +
        cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u t))) t) :
    let w₂ : ℝ → CircleSobolev 2 ℂ :=
      fun t ↦ galileanBoost L α t (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u t))
    (∀ t s : ℝ, HasDerivAt (fun τ ↦ hFrame L F₀ α w₂ τ s)
      (hFrame L F₀ α w₂ t s * hasimotoTimeMat (hPsi L α (w₂ t) s) (hPsiS L α (w₂ t) s)) t) ∧
    (∀ t s : ℝ, hFrame L F₀ α w₂ t (s + L) =
      (hFrame L F₀ α w₂ 0 L * rotFrame (α * L) * F₀ᵀ) * hFrame L F₀ α w₂ t s *
        rotFrame (-α * L)) := by
  intro w₂
  let w : ℝ → CircleSobolev 4 ℂ := fun t ↦ galileanBoost L α t (u t)
  have hw₂_eq : ∀ t, w₂ t = CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (w t) := fun t ↦
    (inclusion_galileanBoost (L := L) (by norm_num : (2 : ℝ) ≤ 4) α t (u t)).symm
  have hw₂_cont : Continuous w₂ :=
    continuous_galileanBoost_curve L α ((CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤
      4)).continuous.comp hu_cont)
  have ⟨_, hF_so, hF0_t, hF_s⟩ := hFrame_basic L hF₀ α hw₂_cont
  have hF_t : ∀ t s, HasDerivAt (fun τ ↦ hFrame L F₀ α w₂ τ s)
      (hFrame L F₀ α w₂ t s * hasimotoTimeMat (hPsi L α (w₂ t) s) (hPsiS L α (w₂ t) s)) t := by
    intro t
    have hwt_deriv := hasDerivAt_inclusion_galileanBoost_nls L α hu_pde t
    let wt : CircleSobolev 1 ℂ :=
      (-Complex.I * (α : ℂ) ^ 2) • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (w t) +
      (-2 * (α : ℂ)) • CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) (w t) +
      Complex.I • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (w t)) +
      Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ))) •
        CircleSobolev.rotate (((-2 : ℝ) * α * t : ℝ) : AddCircle L)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
            (cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
              (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u t))))
    let wC : ℝ → C(AddCircle L, ℂ) := fun τ ↦
      toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (w τ))
    let wtC : C(AddCircle L, ℂ) := toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) wt
    let ψt : ℝ → ℂ := fun σ ↦ Complex.exp (Complex.I * (α * σ : ℝ)) * wtC ↑σ
    let ψss : ℝ → ℂ := fun σ ↦ Complex.exp (Complex.I * (α * σ : ℝ)) *
      (-((α : ℂ) ^ 2) * toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) (w t) ↑σ +
        2 * Complex.I * (α : ℂ) * toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 3)
          (CircleSobolev.derivative L (by norm_num : (3 : ℝ) + 1 ≤ 4) (w t)) ↑σ +
        toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2)
          (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (w t)) ↑σ)
    have hder13 : CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) (w₂ t) =
        CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3)
          (CircleSobolev.derivative L (by norm_num : (3 : ℝ) + 1 ≤ 4) (w t)) := by
      rw [hw₂_eq t]; ext n; simp [coeff_derivative]
    have hψ_w4 : ∀ τ σ, toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (w₂ τ) ↑σ =
        toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) (w τ) ↑σ := fun τ σ ↦ by
      rw [hw₂_eq τ, toContinuousMap_inclusion]
    have hexp_d : ∀ σ, HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * (α * r : ℝ)))
        (Complex.I * (α : ℂ) * Complex.exp (Complex.I * (α * σ : ℝ))) σ := fun σ ↦ by
      simpa [mul_comm] using (((hasDerivAt_id σ).const_mul α).ofReal_comp.const_mul Complex.I).cexp
    have hψ_s : ∀ σ, HasDerivAt (hPsi L α (w₂ t)) (hPsiS L α (w₂ t) σ) σ := fun σ ↦ by
      refine ((hexp_d σ).mul (CircleSobolev.hasDerivAt_toContinuousMap (T := L)
        (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) + 1 ≤ 2) (w₂ t) σ)).congr_deriv ?_
      dsimp only [hPsiS]; ring
    have hψs_s : ∀ σ, HasDerivAt (hPsiS L α (w₂ t)) (ψss σ) σ := fun σ ↦ by
      have hw_d := CircleSobolev.hasDerivAt_toContinuousMap (T := L)
        (by norm_num : (1 / 2 : ℝ) < 3) (by norm_num : (3 : ℝ) + 1 ≤ 4) (w t) σ
      have hw_d2 := CircleSobolev.hasDerivAt_toContinuousMap (T := L)
        (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (2 : ℝ) + 1 ≤ 3)
        (CircleSobolev.derivative L (by norm_num : (3 : ℝ) + 1 ≤ 4) (w t)) σ
      have hd2 : CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 3)
          (CircleSobolev.derivative L (by norm_num : (3 : ℝ) + 1 ≤ 4) (w t)) =
          derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (w t) := by
        ext n; simp [coeff_derivative, coeff_derivIter]; ring
      rw [hd2] at hw_d2
      have hfun : hPsiS L α (w₂ t) = fun r ↦ Complex.exp (Complex.I * (α * r : ℝ)) *
          (Complex.I * (α : ℂ) * toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) (w t) ↑r +
            toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 3)
              (CircleSobolev.derivative L (by norm_num : (3 : ℝ) + 1 ≤ 4) (w t)) ↑r) :=
        funext fun r ↦ by simp only [hPsiS, hψ_w4, hder13, toContinuousMap_inclusion]
      rw [hfun]
      refine ((hexp_d σ).mul ((hw_d.const_mul (Complex.I * (α : ℂ))).add hw_d2)).congr_deriv ?_
      dsimp only [ψss, Pi.add_apply]
      linear_combination (α : ℂ) ^ 2 * Complex.exp (Complex.I * ↑(α * σ)) *
        toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) (w t) ↑σ * Complex.I_mul_I
    have hnls : ∀ σ, Complex.I * ψt σ + ψss σ +
        (1 / 2 : ℂ) * ((Complex.normSq (hPsi L α (w₂ t) σ) : ℝ) : ℂ) * hPsi L α (w₂ t) σ = 0 :=
      fun σ ↦ by
        have hder14 : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3)
            (CircleSobolev.derivative L (by norm_num : (3 : ℝ) + 1 ≤ 4) (w t)) =
            CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 4) (w t) := by
          ext n; simp [coeff_derivative]
        have hcub : Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ))) *
            toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
              (CircleSobolev.rotate (((-2 : ℝ) * α * t : ℝ) : AddCircle L)
                (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
                  (cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
                    (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (u t))))) ↑σ =
            (Complex.I / 2) * ((Complex.normSq (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4)
              (w t) ↑σ) : ℝ) : ℂ) * toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) (w t) ↑σ := by
          rw [toContinuousMap_rotate, toContinuousMap_inclusion, toContinuousMap_cubicNLSRHS,
            toContinuousMap_inclusion]
          have hwv : toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) (w t) ↑σ =
              Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ))) *
                toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) (u t)
                  ((σ : AddCircle L) + (((-2 : ℝ) * α * t : ℝ) : AddCircle L)) := by
            dsimp only [w]; rw [galileanBoost_def, map_smul, smul_apply, smul_eq_mul,
              toContinuousMap_rotate]
          have hne : Complex.normSq (Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ)))) = 1 := by
            rw [← Complex.sq_norm, Complex.norm_exp,
              show (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ))).re = 0 by simp [Complex.mul_re, sq],
              Real.exp_zero, one_pow]
          rw [hwv, map_mul, hne, one_mul]; ring
        have hwtv : wtC ↑σ = (-Complex.I * (α : ℂ) ^ 2) *
              toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) (w t) ↑σ +
            (-2 * (α : ℂ)) * toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 3)
              (CircleSobolev.derivative L (by norm_num : (3 : ℝ) + 1 ≤ 4) (w t)) ↑σ +
            Complex.I * toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2)
              (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (w t)) ↑σ +
            (Complex.I / 2) * ((Complex.normSq (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4)
              (w t) ↑σ) : ℝ) : ℂ) * toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) (w t) ↑σ := by
          dsimp only [wtC, wt]
          simp only [map_add, map_smul, add_apply, smul_apply,
            smul_eq_mul, ← hder14, toContinuousMap_inclusion, hcub]
        have hnsq : Complex.normSq (hPsi L α (w₂ t) σ) =
            Complex.normSq (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) (w t) ↑σ) := by
          simp only [hPsi, hψ_w4, map_mul, ← Complex.sq_norm (Complex.exp _),
            norm_exp_I_mul_real, one_pow, one_mul]
        rw [hnsq]; dsimp only [ψt, ψss, hPsi]; rw [hwtv, hψ_w4]
        linear_combination Complex.exp (Complex.I * ↑(α * σ)) *
          ((-(α : ℂ) ^ 2) * toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) (w t) ↑σ +
            toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2)
              (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (w t)) ↑σ +
            (1 / 2 : ℂ) * ((Complex.normSq (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4)
              (w t) ↑σ) : ℝ) : ℂ) * toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4) (w t) ↑σ) *
          Complex.I_mul_I
    let C₂ := Real.sqrt (∑' n, weight (-(2 * (2 : ℝ))) n)
    let C₁ := Real.sqrt (∑' n, weight (-(2 * (1 : ℝ))) n)
    let D₁ := ‖(CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) :
        CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 1 ℂ)‖
    have hwC_deriv : HasDerivAt wC wtC t := by
      have hclm := ((toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)).restrictScalars ℝ
        |>.hasFDerivAt (x := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (w t)))
      exact hclm.comp_hasDerivAt t hwt_deriv
    refine frame_t_deriv_of_zero_curvature L α t
      (ψ := fun τ σ ↦ hPsi L α (w₂ τ) σ) (ψs := fun τ σ ↦ hPsiS L α (w₂ τ) σ)
      hF_so hF_s (hF0_t t)
      (fun τ σ ↦ by dsimp only [hPsi, wC]; rw [hψ_w4, toContinuousMap_inclusion]) (fun _ ↦ rfl)
      hwC_deriv hψ_s hψs_s hnls
      (M_V := (|α| * C₂ + C₁ * D₁) * ‖w₂ t‖ + (C₂ * ‖w₂ t‖) ^ 2) (by positivity) fun σ ↦ ?_
    have hBl : ‖matCLMEquiv (hasimotoTimeMat (hPsi L α (w₂ t) σ) (hPsiS L α (w₂ t) σ))‖ ≤
        (|α| * C₂ + C₁ * D₁) * ‖w₂ t‖ + (C₂ * ‖w₂ t‖) ^ 2 := by
      linarith [norm_matCLMEquiv_hasimotoTimeMat_le (hPsi L α (w₂ t) σ) (hPsiS L α (w₂ t) σ),
        norm_hPsiS_le L α (w₂ t) σ, pow_le_pow_left₀ (norm_nonneg _) (norm_hPsi_le L α (w₂ t) σ) 2]
    rw [matCLMEquiv_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
      (norm_matCLMEquiv_le_one_of_mem_orthogonalGroup (Matrix.mem_specialOrthogonalGroup_iff.mp
        (hF_so t σ)).1) hBl (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  have hψ_j := continuous_hPsi_uncurry L α hw₂_cont
  have hψs_j := continuous_hPsiS_uncurry L α hw₂_cont
  have hA_c : ∀ t : ℝ, Continuous fun σ ↦ hasimotoSpaceMat (hPsi L α (w₂ t) σ) := fun t ↦
    continuous_hasimotoSpaceMat.comp (hψ_j.comp (continuous_const.prodMk continuous_id))
  have hB0_c : Continuous fun τ ↦ hasimotoTimeMat (hPsi L α (w₂ τ) 0) (hPsiS L α (w₂ τ) 0) :=
    continuous_hasimotoTimeMat.comp
      ((hψ_j.comp (continuous_id.prodMk continuous_const)).prodMk
        (hψs_j.comp (continuous_id.prodMk continuous_const)))
  have hF_hol := frame_holonomy_of_lax_pair L α hF₀ (by simp [hFrame, matDyson_zero])
    hA_c hB0_c
    (fun t s ↦ hPsi_add_period L α (w₂ t) s) (fun t s ↦ hPsiS_add_period L α (w₂ t) s) hF_s hF_t
  exact ⟨hF_t, hF_hol⟩

private lemma hFrame_uniform_approx (L : ℝ) [Fact (0 < L)]
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (α : ℝ) {w : ℝ → CircleSobolev 2 ℂ} {wk : ℕ → ℝ → CircleSobolev 2 ℂ}
    (hw : Continuous w) (hwk : ∀ k, Continuous (wk k))
    (hconv : ∀ T : ℝ, 0 ≤ T → ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc (-T) T, ‖wk k t - w t‖ < ε)
    {T S : ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc (-T) T, ∀ s ∈ Set.Icc (-S) S,
      ‖matCLMEquiv (hFrame L F₀ α (wk k) t s - hFrame L F₀ α w t s)‖ < ε ∧
      ‖matCLMEquiv (hasimotoTimeMat (hPsi L α (wk k t) s) (hPsiS L α (wk k t) s) -
        hasimotoTimeMat (hPsi L α (w t) s) (hPsiS L α (w t) s))‖ < ε := by
  obtain ⟨Cw, hCw⟩ := isCompact_Icc.exists_bound_of_continuousOn (s :=
    Set.Icc (-T) T) hw.continuousOn
  let Cw0 := max Cw 0
  have hCw0 : ∀ t ∈ Set.Icc (-T) T, ‖w t‖ ≤ Cw0 := fun t ht ↦ (hCw t ht).trans (le_max_left _ _)
  let C₂ := Real.sqrt (∑' n, weight (-(2 * (2 : ℝ))) n)
  let C₁ := Real.sqrt (∑' n, weight (-(2 * (1 : ℝ))) n)
  let D₁ := ‖(CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) :
      CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 1 ℂ)‖
  let M_A : ℝ := C₂ * Cw0
  let M_B : ℝ := (|α| * C₂ + C₁ * D₁) * Cw0 + (C₂ * Cw0) ^ 2
  let K_B : ℝ := (|α| * C₂ + C₁ * D₁) + (2 * C₂ * Cw0 + C₂) * C₂
  have hMA_nn : 0 ≤ M_A := by positivity
  have hMB_nn : 0 ≤ M_B := by positivity
  have hKB_nn : 0 ≤ K_B := by positivity
  have hfact_pos : 0 < (K_B * T * Real.exp (M_B * T) + C₂ * S) * Real.exp (M_A * S) + K_B + 1 := by
    positivity
  let δ : ℝ := min 1 (ε / ((K_B * T * Real.exp (M_B * T) + C₂ * S) * Real.exp (M_A * S) + K_B + 1))
  obtain ⟨N, hN⟩ := hconv T hT δ (lt_min one_pos (div_pos hε hfact_pos))
  have ⟨_, _, hF0_t, hF_s⟩ := hFrame_basic L hF₀ α hw
  have hψ_j := continuous_hPsi_uncurry L α hw
  have hψs_j := continuous_hPsiS_uncurry L α hw
  refine ⟨N, fun k hk t ht s hs ↦ ?_⟩
  have ⟨_, hFk_so, hFk0_t, hFk_s⟩ := hFrame_basic L hF₀ α (hwk k)
  have hψk_j := continuous_hPsi_uncurry L α (hwk k)
  have hψsk_j := continuous_hPsiS_uncurry L α (hwk k)
  have hA_diff : ∀ τ ∈ Set.Icc (-T) T, ∀ σ : ℝ,
      ‖matCLMEquiv (hasimotoSpaceMat (hPsi L α (wk k τ) σ) -
        hasimotoSpaceMat (hPsi L α (w τ) σ))‖ ≤ C₂ * δ := fun τ hτ σ ↦ by
    rw [← hasimotoSpaceMat_sub, hPsi_sub]
    exact (norm_matCLMEquiv_hasimotoSpaceMat_le _).trans ((norm_hPsi_le L α _ σ).trans
      (mul_le_mul_of_nonneg_left (le_of_lt (hN k hk τ hτ)) (Real.sqrt_nonneg _)))
  have hB_diff : ∀ τ ∈ Set.Icc (-T) T, ∀ σ : ℝ,
      ‖matCLMEquiv (hasimotoTimeMat (hPsi L α (wk k τ) σ) (hPsiS L α (wk k τ) σ) -
        hasimotoTimeMat (hPsi L α (w τ) σ) (hPsiS L α (w τ) σ))‖ ≤ K_B * δ := fun τ hτ σ ↦ by
    have hψd : ‖hPsi L α (wk k τ) σ - hPsi L α (w τ) σ‖ ≤ C₂ * δ := by
      rw [hPsi_sub]; exact (norm_hPsi_le L α _ σ).trans
        (mul_le_mul_of_nonneg_left (le_of_lt (hN k hk τ hτ)) (Real.sqrt_nonneg _))
    have hψsd : ‖hPsiS L α (wk k τ) σ - hPsiS L α (w τ) σ‖ ≤ (|α| * C₂ + C₁ * D₁) * δ := by
      rw [hPsiS_sub]; exact (norm_hPsiS_le L α _ σ).trans
        (mul_le_mul_of_nonneg_left (le_of_lt (hN k hk τ hτ)) (by positivity))
    have hψb : ‖hPsi L α (w τ) σ‖ ≤ C₂ * Cw0 :=
      (norm_hPsi_le L α _ σ).trans (mul_le_mul_of_nonneg_left (hCw0 τ hτ) (Real.sqrt_nonneg _))
    have hψkb : ‖hPsi L α (wk k τ) σ‖ ≤ C₂ * Cw0 + C₂ := by
      have h1 := norm_sub_norm_le (hPsi L α (wk k τ) σ) (hPsi L α (w τ) σ)
      have hC₂δ : C₂ * δ ≤ C₂ := by
        simpa [mul_one] using
          mul_le_mul_of_nonneg_left (min_le_left _ _ : δ ≤ 1) (Real.sqrt_nonneg _ : 0 ≤ C₂)
      linarith
    have hmul := mul_le_mul (show ‖hPsi L α (wk k τ) σ‖ + ‖hPsi L α (w τ) σ‖ ≤ 2 * C₂ * Cw0 + C₂
      by linarith) hψd (norm_nonneg _) (by positivity)
    have htri := norm_matCLMEquiv_hasimotoTimeMat_sub_le (hPsi L α (wk k τ) σ)
      (hPsiS L α (wk k τ) σ) (hPsi L α (w τ) σ) (hPsiS L α (w τ) σ)
    dsimp only [K_B]; linarith
  have hB_bd : ∀ τ ∈ Set.Icc (-T) T,
      ‖matCLMEquiv (hasimotoTimeMat (hPsi L α (w τ) 0) (hPsiS L α (w τ) 0))‖ ≤ M_B := fun τ hτ ↦ by
    have h1 := norm_matCLMEquiv_hasimotoTimeMat_le (hPsi L α (w τ) 0) (hPsiS L α (w τ) 0)
    have h2 := (norm_hPsi_le L α (w τ) 0).trans
      (mul_le_mul_of_nonneg_left (hCw0 τ hτ) (Real.sqrt_nonneg _))
    have h3 := (norm_hPsiS_le L α (w τ) 0).trans
      (mul_le_mul_of_nonneg_left (hCw0 τ hτ) (by positivity))
    linarith [pow_le_pow_left₀ (norm_nonneg _) h2 2]
  have hF0_diff : ‖matCLMEquiv (hFrame L F₀ α (wk k) t 0 - hFrame L F₀ α w t 0)‖ ≤
      K_B * δ * T * Real.exp (M_B * T) := by
    have hd := dyson_diff_bound (S := T) (M := M_B) (δ₀ := 0) (δ := K_B * δ) hT hMB_nn
      (by positivity) (fun τ ↦ hFk_so τ 0) hFk0_t hF0_t
      (continuous_hasimotoTimeMat.comp ((hψk_j.comp (continuous_id.prodMk continuous_const)).prodMk
        (hψsk_j.comp (continuous_id.prodMk continuous_const))))
      (continuous_hasimotoTimeMat.comp ((hψ_j.comp (continuous_id.prodMk continuous_const)).prodMk
        (hψs_j.comp (continuous_id.prodMk continuous_const))))
      (by simp [hFrame, matDyson_zero]) hB_bd (fun τ hτ ↦ hB_diff τ hτ 0) ht
    rw [zero_add] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hMB_nn)) (by positivity))
  have hFs_diff : ‖matCLMEquiv (hFrame L F₀ α (wk k) t s - hFrame L F₀ α w t s)‖ ≤
      (K_B * T * Real.exp (M_B * T) + C₂ * S) * Real.exp (M_A * S) * δ := by
    have hd := dyson_diff_bound (S := S) (M := M_A) (δ₀ := K_B * δ * T * Real.exp (M_B * T))
      (δ := C₂ * δ) hS hMA_nn (by positivity) (fun σ ↦ hFk_so t σ) (hFk_s t) (hF_s t)
      (continuous_hasimotoSpaceMat.comp (hψk_j.comp (continuous_const.prodMk continuous_id)))
      (continuous_hasimotoSpaceMat.comp (hψ_j.comp (continuous_const.prodMk continuous_id)))
      hF0_diff (fun σ _ ↦ (norm_matCLMEquiv_hasimotoSpaceMat_le _).trans
        ((norm_hPsi_le L α _ σ).trans (mul_le_mul_of_nonneg_left (hCw0 t ht) (Real.sqrt_nonneg _))))
      (fun σ _ ↦ hA_diff t ht σ) hs
    have hfac : K_B * δ * T * Real.exp (M_B * T) + C₂ * δ * S =
        (K_B * T * Real.exp (M_B * T) + C₂ * S) * δ := by ring
    rw [hfac] at hd
    have hle := hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hMA_nn)) (by positivity))
    linarith
  have hδ_le : δ ≤ ε / ((K_B * T * Real.exp (M_B * T) + C₂ * S) * Real.exp (M_A * S) + K_B + 1) :=
    min_le_right _ _
  have h1lt : (K_B * T * Real.exp (M_B * T) + C₂ * S) * Real.exp (M_A * S) * δ < ε := by
    have hmul := mul_le_mul_of_nonneg_left hδ_le
      (by positivity : 0 ≤ (K_B * T * Real.exp (M_B * T) + C₂ * S) * Real.exp (M_A * S))
    have hlt : (K_B * T * Real.exp (M_B * T) + C₂ * S) * Real.exp (M_A * S) *
        (ε / ((K_B * T * Real.exp (M_B * T) + C₂ * S) * Real.exp (M_A * S) + K_B + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hfact_pos]; nlinarith
    exact hmul.trans_lt hlt
  have h2lt : K_B * δ < ε := by
    have hterm_nn : 0 ≤ (K_B * T * Real.exp (M_B * T) + C₂ * S) * Real.exp (M_A * S) := by
      positivity
    have hlt : K_B * (ε / ((K_B * T * Real.exp (M_B * T) + C₂ * S) * Real.exp (M_A * S) +
        K_B + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hfact_pos]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hδ_le hKB_nn).trans_lt hlt
  exact ⟨hFs_diff.trans_lt h1lt, (hB_diff t ht s).trans_lt h2lt⟩

private lemma hFrame_t_deriv_of_approx (L : ℝ) [Fact (0 < L)]
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (α : ℝ) {w : ℝ → CircleSobolev 2 ℂ} {wk : ℕ → ℝ → CircleSobolev 2 ℂ}
    (hw : Continuous w) (hwk : ∀ k, Continuous (wk k))
    (hFk_t : ∀ k t s, HasDerivAt (fun τ ↦ hFrame L F₀ α (wk k) τ s)
      (hFrame L F₀ α (wk k) t s *
        hasimotoTimeMat (hPsi L α (wk k t) s) (hPsiS L α (wk k t) s)) t)
    (hconv : ∀ T : ℝ, 0 ≤ T → ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc (-T) T, ‖wk k t - w t‖ < ε)
    (t s : ℝ) :
    HasDerivAt (fun τ ↦ hFrame L F₀ α w τ s)
      (hFrame L F₀ α w t s * hasimotoTimeMat (hPsi L α (w t) s) (hPsiS L α (w t) s)) t := by
  have ⟨hF_j, _, _, _⟩ := hFrame_basic L hF₀ α hw
  have hB_c : ∀ {v : ℝ → CircleSobolev 2 ℂ}, Continuous v →
      Continuous fun τ ↦
        matCLMEquiv (hasimotoTimeMat (hPsi L α (v τ) s) (hPsiS L α (v τ) s)) :=
    fun hv ↦ matCLMEquiv.continuous.comp (continuous_hasimotoTimeMat.comp
      (((continuous_hPsi_uncurry L α hv).comp (continuous_id.prodMk continuous_const)).prodMk
        ((continuous_hPsiS_uncurry L α hv).comp (continuous_id.prodMk continuous_const))))
  have hFB_c : Continuous fun τ ↦
      matCLMEquiv (hFrame L F₀ α w τ s *
        hasimotoTimeMat (hPsi L α (w τ) s) (hPsiS L α (w τ) s)) := by
    have h1 : Continuous fun τ ↦ matCLMEquiv (hFrame L F₀ α w τ s) :=
      matCLMEquiv.continuous.comp (hF_j.comp (continuous_id.prodMk continuous_const))
    exact (h1.mul (hB_c hw)).congr fun τ ↦ (matCLMEquiv_mul _ _).symm
  have hFkB_c : ∀ k, Continuous fun τ ↦ matCLMEquiv (hFrame L F₀ α (wk k) τ s *
      hasimotoTimeMat (hPsi L α (wk k τ) s) (hPsiS L α (wk k τ) s)) := fun k ↦ by
    have h1 : Continuous fun τ ↦ matCLMEquiv (hFrame L F₀ α (wk k) τ s) :=
      matCLMEquiv.continuous.comp ((hFrame_basic L hF₀ α (hwk k)).1.comp
        (continuous_id.prodMk continuous_const))
    exact (h1.mul (hB_c (hwk k))).congr fun τ ↦ (matCLMEquiv_mul _ _).symm
  have htend_F : ∀ r, Filter.Tendsto (fun k ↦ matCLMEquiv (hFrame L F₀ α (wk k) r s))
      Filter.atTop (nhds (matCLMEquiv (hFrame L F₀ α w r s))) := fun r ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := hFrame_uniform_approx L hF₀ α hw hwk hconv (T := |r| + 1) (S := |s| + 1)
      (by positivity) (by positivity) hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact (hN k hk r ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩
      s ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩).1
  have hint_eq : ∀ r : ℝ,
      matCLMEquiv (hFrame L F₀ α w r s) - matCLMEquiv (hFrame L F₀ α w 0 s) =
      ∫ τ in (0 : ℝ)..r, matCLMEquiv (hFrame L F₀ α w τ s *
        hasimotoTimeMat (hPsi L α (w τ) s) (hPsiS L α (w τ) s)) := fun r ↦ by
    have hlhs := (htend_F r).sub (htend_F 0)
    have hrhs : Filter.Tendsto (fun k ↦ ∫ τ in (0 : ℝ)..r, matCLMEquiv (hFrame L F₀ α (wk k) τ s *
        hasimotoTimeMat (hPsi L α (wk k τ) s) (hPsiS L α (wk k τ) s))) Filter.atTop
        (nhds (∫ τ in (0 : ℝ)..r, matCLMEquiv (hFrame L F₀ α w τ s *
          hasimotoTimeMat (hPsi L α (w τ) s) (hPsiS L α (w τ) s)))) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let T : ℝ := |r| + 1
      obtain ⟨M_B, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-T) T)
        (hB_c hw).continuousOn
      let MB0 := max M_B 0; let η := ε / ((MB0 + 1) * T + 1)
      have hη_pos : 0 < η := by positivity
      obtain ⟨N, hN⟩ := hFrame_uniform_approx L hF₀ α hw hwk hconv (T := T) (S := |s| + 1)
        (by positivity) (by positivity) hη_pos
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_eq_norm, ← intervalIntegral.integral_sub ((hFkB_c k).intervalIntegrable 0 r)
        (hFB_c.intervalIntegrable 0 r)]
      have hbound : ∀ τ ∈ Set.uIoc (0 : ℝ) r,
          ‖matCLMEquiv (hFrame L F₀ α (wk k) τ s *
              hasimotoTimeMat (hPsi L α (wk k τ) s) (hPsiS L α (wk k τ) s)) -
            matCLMEquiv (hFrame L F₀ α w τ s *
              hasimotoTimeMat (hPsi L α (w τ) s) (hPsiS L α (w τ) s))‖ ≤ (MB0 + 1) * η := by
        intro τ hτ
        have hτT : τ ∈ Set.Icc (-T) T := by
          have h1 := Set.uIoc_subset_uIcc hτ
          have hlow : -T ≤ min 0 r :=
            le_min (by linarith [abs_nonneg r]) (by linarith [neg_abs_le r])
          have hhigh : max 0 r ≤ T :=
            max_le (by linarith [abs_nonneg r]) (by linarith [le_abs_self r])
          exact ⟨hlow.trans h1.1, h1.2.trans hhigh⟩
        have ⟨hFd, hBd⟩ := hN k hk τ hτT s
          ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
        have hdecomp : matCLMEquiv (hFrame L F₀ α (wk k) τ s *
              hasimotoTimeMat (hPsi L α (wk k τ) s) (hPsiS L α (wk k τ) s)) -
            matCLMEquiv (hFrame L F₀ α w τ s *
              hasimotoTimeMat (hPsi L α (w τ) s) (hPsiS L α (w τ) s)) =
            matCLMEquiv (hFrame L F₀ α (wk k) τ s - hFrame L F₀ α w τ s) *
              matCLMEquiv (hasimotoTimeMat (hPsi L α (w τ) s) (hPsiS L α (w τ) s)) +
            matCLMEquiv (hFrame L F₀ α (wk k) τ s) *
              matCLMEquiv (hasimotoTimeMat (hPsi L α (wk k τ) s) (hPsiS L α (wk k τ) s) -
                hasimotoTimeMat (hPsi L α (w τ) s) (hPsiS L α (w τ) s)) := by
          simp only [matCLMEquiv_mul, map_sub, sub_mul, mul_sub]; abel
        rw [hdecomp]
        have hFk1 := norm_matCLMEquiv_le_one_of_mem_orthogonalGroup
          (Matrix.mem_specialOrthogonalGroup_iff.mp ((hFrame_basic L hF₀ α (hwk k)).2.1 τ s)).1
        have h1 : ‖matCLMEquiv (hFrame L F₀ α (wk k) τ s - hFrame L F₀ α w τ s) *
            matCLMEquiv (hasimotoTimeMat (hPsi L α (w τ) s) (hPsiS L α (w τ) s))‖ ≤ η * MB0 :=
          (_root_.norm_mul_le _ _).trans
            (mul_le_mul (le_of_lt hFd) ((hMB τ hτT).trans (le_max_left _ _))
              (norm_nonneg _) hη_pos.le)
        have h2 : ‖matCLMEquiv (hFrame L F₀ α (wk k) τ s) *
            matCLMEquiv (hasimotoTimeMat (hPsi L α (wk k τ) s) (hPsiS L α (wk k τ) s) -
              hasimotoTimeMat (hPsi L α (w τ) s) (hPsiS L α (w τ) s))‖ ≤ η :=
          (_root_.norm_mul_le _ _).trans
            ((mul_le_mul hFk1 (le_of_lt hBd) (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
        have hadd := norm_add_le
          (matCLMEquiv (hFrame L F₀ α (wk k) τ s - hFrame L F₀ α w τ s) *
            matCLMEquiv (hasimotoTimeMat (hPsi L α (w τ) s) (hPsiS L α (w τ) s)))
          (matCLMEquiv (hFrame L F₀ α (wk k) τ s) *
            matCLMEquiv (hasimotoTimeMat (hPsi L α (wk k τ) s) (hPsiS L α (wk k τ) s) -
              hasimotoTimeMat (hPsi L α (w τ) s) (hPsiS L α (w τ) s)))
        linarith
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [sub_zero] at hint_le
      have h1 : (MB0 + 1) * η * |r| ≤ (MB0 + 1) * T * η := by
        have hle := mul_le_mul_of_nonneg_left (show |r| ≤ T by linarith)
          (by positivity : 0 ≤ (MB0 + 1) * η)
        linarith
      have h2 : (MB0 + 1) * T * η < ε := by
        dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    have heq_k : (fun k ↦ matCLMEquiv (hFrame L F₀ α (wk k) r s) -
        matCLMEquiv (hFrame L F₀ α (wk k) 0 s)) =
        fun k ↦ ∫ τ in (0 : ℝ)..r, matCLMEquiv (hFrame L F₀ α (wk k) τ s *
          hasimotoTimeMat (hPsi L α (wk k τ) s) (hPsiS L α (wk k τ) s)) := funext fun k ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ hasDerivAt_mat_iff_clm.mp (hFk_t k τ s))
        ((hFkB_c k).intervalIntegrable 0 r)).symm
    rw [heq_k] at hlhs; exact tendsto_nhds_unique hlhs hrhs
  rw [hasDerivAt_mat_iff_clm]
  have hfun : (fun τ ↦ matCLMEquiv (hFrame L F₀ α w τ s)) = fun τ ↦
      matCLMEquiv (hFrame L F₀ α w 0 s) + ∫ r in (0 : ℝ)..τ,
        matCLMEquiv (hFrame L F₀ α w r s *
          hasimotoTimeMat (hPsi L α (w r) s) (hPsiS L α (w r) s)) :=
    funext fun τ ↦ by rw [← hint_eq τ]; abel
  rw [hfun]
  exact ((hasDerivAt_const t (matCLMEquiv (hFrame L F₀ α w 0 s))).add
    (intervalIntegral.integral_hasDerivAt_right (hFB_c.intervalIntegrable 0 t)
      (hFB_c.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
      hFB_c.continuousAt)).congr_deriv (zero_add _)

/-- Zero-curvature Lax pair frame reconstruction and $k \to \infty$ limit with holonomy
preservation for an $H^2(\mathbb{T}_L; \mathbb{C})$ limit of classical $H^4$ cubic NLS
solutions. -/
theorem exists_periodicHasimoto_frame_evolution (L : ℝ) [hL : Fact (0 < L)]
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (α : ℝ) (u₀ : CircleSobolev 2 ℂ)
    {F_init : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hF_init_zero : F_init 0 = F₀)
    (hF_init_deriv : ∀ s : ℝ, HasDerivAt F_init
      (F_init s * hasimotoSpaceMat (Complex.exp (Complex.I * (α * s : ℝ)) *
        toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u₀ (s : AddCircle L))) s)
    (hF_init_hol : F_init L = F₀ * rotFrame (-α * L))
    {u : ℝ → CircleSobolev 2 ℂ} {uSeq : ℕ → ℝ → CircleSobolev 4 ℂ}
    (hu0 : u 0 = u₀) (hu_cont : Continuous u)
    (huSeq_cont : ∀ k, Continuous (uSeq k))
    (huSeq_pde : ∀ k t, HasDerivAt
      (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uSeq k τ))
      (Complex.I • derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (uSeq k t) +
        cubicNLSRHS (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uSeq k t))) t)
    (huSeq_conv : ∀ T : ℝ, 0 ≤ T → ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc (-T) T,
      ‖CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uSeq k t) - u t‖ < ε) :
    let w : ℝ → CircleSobolev 2 ℂ := fun t ↦ galileanBoost L α t (u t)
    let ψ : ℝ → ℝ → ℂ := fun t s ↦
      Complex.exp (Complex.I * (α * s : ℝ)) *
        toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (w t) (s : AddCircle L)
    let ψs : ℝ → ℝ → ℂ := fun t s ↦
      Complex.exp (Complex.I * (α * s : ℝ)) *
        (Complex.I * (α : ℂ) *
            toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (w t) (s : AddCircle L) +
          toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
            (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) (w t)) (s : AddCircle L))
    ∃ F : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      Continuous (Function.uncurry F) ∧
      (∀ t s : ℝ, F t s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ s : ℝ, F 0 s = F_init s) ∧
      (∀ t s : ℝ, F t (s + L) = F t s * rotFrame (-α * L)) ∧
      (∀ t s : ℝ, HasDerivAt (fun σ ↦ F t σ) (F t s * hasimotoSpaceMat (ψ t s)) s) ∧
      (∀ t s : ℝ, HasDerivAt (fun τ ↦ F τ s) (F t s * hasimotoTimeMat (ψ t s) (ψs t s)) t) := by
  intro w ψ ψs
  let wk : ℕ → ℝ → CircleSobolev 2 ℂ := fun k t ↦
    galileanBoost L α t (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (uSeq k t))
  have hw_cont : Continuous w := continuous_galileanBoost_curve L α hu_cont
  have hwk_cont : ∀ k, Continuous (wk k) := fun k ↦
    continuous_galileanBoost_curve L α
      ((CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)).continuous.comp (huSeq_cont k))
  have hw_conv : ∀ T : ℝ, 0 ≤ T → ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Set.Icc (-T) T,
      ‖wk k t - w t‖ < ε := fun T hT ε hε ↦ by
    obtain ⟨N, hN⟩ := huSeq_conv T hT ε hε
    exact ⟨N, fun k hk t ht ↦ by
      dsimp only [wk, w]; rw [galileanBoost_sub, norm_galileanBoost]; exact hN k hk t ht⟩
  have ⟨hF_j, hF_so, _, hF_s⟩ := hFrame_basic L hF₀ α hw_cont
  have hFk_cl := fun k ↦ classical_hFrame_evolution L hF₀ α (huSeq_cont k) (huSeq_pde k)
  have hF_init_eq : ∀ s, hFrame L F₀ α w 0 s = F_init s := by
    have hψ0 : ∀ s, hPsi L α (w 0) s = Complex.exp (Complex.I * (α * s : ℝ)) *
        toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u₀ (s : AddCircle L) := fun s ↦ by
      simp only [hPsi, w, hu0, galileanBoost_zero_time]
    have hA0_cont : Continuous fun s : ℝ ↦ hasimotoSpaceMat (hPsi L α (w 0) s) :=
      continuous_hasimotoSpaceMat.comp ((continuous_hPsi_uncurry L α hw_cont).comp
        (continuous_const.prodMk continuous_id))
    exact congrFun (eq_of_hasDerivAt_mul_mat (t₀ := 0) hA0_cont
      (hF_s 0) (fun s ↦ by rw [hψ0 s]; exact hF_init_deriv s)
      (by simp [hFrame, matDyson_zero, hF_init_zero]))
  have hF_hol : ∀ t s, hFrame L F₀ α w t (s + L) = hFrame L F₀ α w t s * rotFrame (-α * L) := by
    have htend : ∀ t s, Filter.Tendsto (fun k ↦ matCLMEquiv (hFrame L F₀ α (wk k) t s))
        Filter.atTop (nhds (matCLMEquiv (hFrame L F₀ α w t s))) := fun t s ↦ by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := hFrame_uniform_approx L hF₀ α hw_cont hwk_cont hw_conv
        (T := |t| + 1) (S := |s| + 1) (by positivity) (by positivity) hε
      exact ⟨N, fun k hk ↦ by
        rw [dist_eq_norm, ← map_sub]
        exact (hN k hk t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
          s ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩).1⟩
    intro t s
    have hlim1 := htend t (s + L)
    have hlim2 : Filter.Tendsto (fun k ↦ matCLMEquiv ((hFrame L F₀ α (wk k) 0 L *
        rotFrame (α * L) * F₀ᵀ) * hFrame L F₀ α (wk k) t s * rotFrame (-α * L))) Filter.atTop
        (nhds (matCLMEquiv ((hFrame L F₀ α w 0 L * rotFrame (α * L) * F₀ᵀ) *
          hFrame L F₀ α w t s * rotFrame (-α * L)))) := by
      simp only [matCLMEquiv_mul]
      exact ((((htend 0 L).mul tendsto_const_nhds).mul tendsto_const_nhds).mul
        (htend t s)).mul tendsto_const_nhds
    rw [show (fun k ↦ matCLMEquiv (hFrame L F₀ α (wk k) t (s + L))) = _ from
      funext fun k ↦ congrArg matCLMEquiv ((hFk_cl k).2 t s)] at hlim1
    have hmat := matCLMEquiv.injective (tendsto_nhds_unique hlim1 hlim2)
    have hC1 : hFrame L F₀ α w 0 L * rotFrame (α * L) * F₀ᵀ = 1 := by
      rw [hF_init_eq L, hF_init_hol, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (rotFrame (-α * L)), show -α * L = -(α * L) by ring, rotFrame_neg_mul,
        Matrix.one_mul,
        (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
          (Matrix.mem_specialOrthogonalGroup_iff.mp hF₀).1]
    rw [hC1, Matrix.one_mul] at hmat; exact hmat
  have hF_t := hFrame_t_deriv_of_approx L hF₀ α hw_cont hwk_cont (fun k ↦ (hFk_cl k).1) hw_conv
  exact ⟨hFrame L F₀ α w, hF_j, hF_so, hF_init_eq, hF_hol, hF_s, hF_t⟩

end ZeroCurvatureFrame

end VortexFilament

end
