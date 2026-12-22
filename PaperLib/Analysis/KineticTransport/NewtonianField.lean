/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Hessian
public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
public import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# General-Dimension Newtonian Force Fields, Splitting Bounds, and Divergence Identities

Reusable (under standard Lean axioms) analytical estimates and divergence identities for the
$d$-dimensional repulsive
Newtonian force kernel and field on `EuclideanSpace ℝ (Fin d)` in kinetic transport and
Vlasov--Poisson theory:

1. **General-$d$ repulsive Newtonian kernel and field**: `newtonianForceKernel` and `newtonianField`
   (matching `-∇(TauCeti.newtonianKernel d)` for `d ≠ 2`).
2. **$L^p \cap L^q \to L^\infty$ splitting estimates** (`1 ≤ p < d < q ≤ ∞`): scale-invariant
   bounds `‖newtonianField d ρ x‖ ≤ C ‖ρ‖_p^θ ‖ρ‖_q^{1-θ}` with `θ = p(q - d)/(d(q - p))` for
   finite `q > d`, and `p/d` for `q = ∞`.
3. **Glassey / Beale--Kato--Majda logarithmic gradient bound** (`d ≥ 2`): smooth radial cutoff
   splitting, differentiability of `newtonianField d ρ`, and logarithmic gradient bounds.
4. **Pointwise divergence `div(E_d[ρ]) = ρ` and whole-space integration by parts** (`d ≥ 2`):
   orthonormal sum and `LinearMap.trace` identities, plus `∫ ⟪E_d[ρ], ∇φ⟫ = -∫ ρ φ`.
5. **Dilation covariance and internal witnesses**: dilation covariance `newtonianField_comp_smul`
   and private unit-ball / exponent-sharpness witnesses.

## Main declarations

* `KineticTransport.newtonianForceKernel`, `KineticTransport.newtonianField`,
  `KineticTransport.newtonianForceKernel_smul`,
  `KineticTransport.newtonianForceKernel_eq_neg_gradient_newtonianKernel`,
  `KineticTransport.enorm_newtonianField_le_rieszPotential`
* `KineticTransport.enorm_newtonianField_le_Lp_mul_Lq`,
  `KineticTransport.norm_newtonianField_le_Lp_mul_Lq`,
  `KineticTransport.enorm_newtonianField_le_Lp_mul_Linfty`,
  `KineticTransport.norm_newtonianField_le_Lp_mul_Linfty`,
  `KineticTransport.enorm_newtonianField_le_L1_mul_Linfty`,
  `KineticTransport.norm_newtonianField_le_L1_mul_Linfty`
* `KineticTransport.differentiable_newtonianField`,
  `KineticTransport.norm_fderiv_newtonianField_le_split`,
  `KineticTransport.norm_fderiv_newtonianField_le_log`,
  `KineticTransport.norm_fderiv_newtonianField_le_log_scaleInvariant`
* `KineticTransport.sum_inner_fderiv_newtonianField_eq`,
  `KineticTransport.trace_fderiv_newtonianField_eq`,
  `KineticTransport.integral_inner_newtonianField_gradient_eq_neg_integral_mul`
* `KineticTransport.newtonianField_comp_smul`

## References

* Stephen Pankavich, *Scattering and Asymptotic Behavior of Solutions to the Vlasov-Poisson
  System in High Dimension*, arXiv:2201.09464 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace KineticTransport

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma nontrivial_E {d : ℕ} (hd : 1 ≤ d) : Nontrivial (E d) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private lemma inv_mul_unitBall_nonneg (d : ℕ) :
    0 ≤ ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ :=
  inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg d) measureReal_nonneg)

private lemma inv_mul_unitBall_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ :=
  inv_pos.mpr (mul_pos (by exact_mod_cast hd) (TauCeti.volume_real_unitBall_pos d))

/-! ### 1. General-Dimension Repulsive Newtonian Force Kernel and Field -/

section NewtonianKernel

/-- The $d$-dimensional repulsive Newtonian force kernel `K_d(z) = (d ω_d)⁻¹ ‖z‖⁻ᵈ z`. -/
@[expose] def newtonianForceKernel (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ • (‖z‖ ^ (-(d : ℝ))) • z

/-- Definitional unfolding of `newtonianForceKernel`. -/
theorem newtonianForceKernel_def (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    newtonianForceKernel d z = ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ •
      (‖z‖ ^ (-(d : ℝ))) • z := rfl

@[simp, grind =] theorem newtonianForceKernel_zero (d : ℕ) : newtonianForceKernel d 0 = 0 := by
  simp [newtonianForceKernel_def]

@[simp, grind =] theorem newtonianForceKernel_neg (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    newtonianForceKernel d (-z) = -newtonianForceKernel d z := by simp [newtonianForceKernel_def]

/-- Positive scalar dilation `K_d(r • z) = r^(1 - d) • K_d(z)` (`0 < r`). -/
theorem newtonianForceKernel_smul {d : ℕ} {r : ℝ} (hr : 0 < r) (z : EuclideanSpace ℝ (Fin d)) :
    newtonianForceKernel d (r • z) = r ^ (1 - (d : ℝ)) • newtonianForceKernel d z := by
  rw [newtonianForceKernel_def, newtonianForceKernel_def, norm_smul, Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg z), show (1 : ℝ) - d = -(d : ℝ) + 1 by ring,
    Real.rpow_add hr, Real.rpow_one]; simp only [smul_smul]; congr 1; ring

/-- Exact Euclidean norm `‖K_d(z)‖ = (d ω_d)⁻¹ ‖z‖^(1 - d)` away from the origin. -/
theorem norm_newtonianForceKernel_of_ne_zero {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    ‖newtonianForceKernel d z‖ =
      ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * ‖z‖ ^ (1 - (d : ℝ)) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [newtonianForceKernel_def, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_mul_unitBall_nonneg d),
    Real.norm_of_nonneg (Real.rpow_nonneg hzn.le _)]
  congr 1; rw [show (1 : ℝ) - d = -(d : ℝ) + 1 by ring, Real.rpow_add hzn, Real.rpow_one]

/-- Exact Euclidean norm `‖K_d(z)‖ = (d ω_d)⁻¹ ‖z‖^(1 - d)` for `d ≥ 2` and every `z`. -/
@[simp, grind =] theorem norm_newtonianForceKernel {d : ℕ} (hd : 2 ≤ d)
    (z : EuclideanSpace ℝ (Fin d)) : ‖newtonianForceKernel d z‖ =
      ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * ‖z‖ ^ (1 - (d : ℝ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    simp [Real.zero_rpow (by linarith : (1 : ℝ) - d ≠ 0)]
  · exact norm_newtonianForceKernel_of_ne_zero hz

/-- The $d$-dimensional Newtonian force kernel `newtonianForceKernel d` is Borel measurable. -/
theorem measurable_newtonianForceKernel (d : ℕ) : Measurable (newtonianForceKernel d) := by
  rw [funext (newtonianForceKernel_def d)]; fun_prop

/-- For `d ≠ 2`, `⟪K_d(z), v⟫ = -D G_d(z)(v)` for `G_d = TauCeti.newtonianKernel d`. -/
theorem inner_newtonianForceKernel_eq_neg_fderiv_newtonianKernel {d : ℕ} (hd : d ≠ 2)
    (z v : EuclideanSpace ℝ (Fin d)) :
    ⟪newtonianForceKernel d z, v⟫ = -fderiv ℝ (TauCeti.newtonianKernel d) z v := by
  rw [TauCeti.fderiv_newtonianKernel_apply d hd z v, newtonianForceKernel_def, inner_smul_left,
    inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]; ring

/-- For `d ≠ 2`, `K_d(z) = -∇ G_d(z)` for `G_d = TauCeti.newtonianKernel d`. -/
theorem newtonianForceKernel_eq_neg_gradient_newtonianKernel {d : ℕ} (hd : d ≠ 2)
    (z : EuclideanSpace ℝ (Fin d)) :
    newtonianForceKernel d z = -gradient (TauCeti.newtonianKernel d) z :=
  ext_inner_right ℝ fun v ↦ by
    rw [inner_neg_left, inner_newtonianForceKernel_eq_neg_fderiv_newtonianKernel hd z v, gradient,
      InnerProductSpace.toDual_symm_apply]

private lemma hasFDerivAt_newtonianForceKernel {d : ℕ} {z : E d} (hz : z ≠ 0) :
    HasFDerivAt (newtonianForceKernel d) (((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ •
      (‖z‖ ^ (-(d : ℝ)) • ContinuousLinearMap.id ℝ (E d) +
        ((-(d : ℝ) * ‖z‖ ^ (-(d : ℝ) - 2)) • innerSL ℝ z).smulRight z)) z := by
  rw [funext (newtonianForceKernel_def d)]
  exact ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-(d : ℝ)) hz).smul (hasFDerivAt_id z)).const_smul
    (((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹)

/-- Away from `0`, `newtonianForceKernel d` is differentiable. -/
theorem differentiableAt_newtonianForceKernel {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    DifferentiableAt ℝ (newtonianForceKernel d) z :=
  (hasFDerivAt_newtonianForceKernel hz).differentiableAt

/-- Away from `0`, `‖D(K_d)(z)‖ ≤ (d + 1) (d ω_d)⁻¹ ‖z‖⁻ᵈ`. -/
theorem norm_fderiv_newtonianForceKernel_le {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    ‖fderiv ℝ (newtonianForceKernel d) z‖ ≤ ((d : ℝ) + 1) *
      ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * ‖z‖ ^ (-(d : ℝ)) := by
  have hc0 := inv_mul_unitBall_nonneg d; have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [(hasFDerivAt_newtonianForceKernel hz).fderiv, norm_smul, Real.norm_of_nonneg hc0]
  have h1 : ‖‖z‖ ^ (-(d : ℝ)) • ContinuousLinearMap.id ℝ (E d)‖ ≤ ‖z‖ ^ (-(d : ℝ)) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hzn.le _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hzn.le _) ContinuousLinearMap.norm_id_le
  have h2 : ‖((-(d : ℝ) * ‖z‖ ^ (-(d : ℝ) - 2)) • innerSL ℝ z).smulRight z‖ ≤
      (d : ℝ) * ‖z‖ ^ (-(d : ℝ)) := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg d),
      abs_of_nonneg (Real.rpow_nonneg hzn.le _), show (d : ℝ) * ‖z‖ ^ (-(d : ℝ) - 2) * ‖z‖ * ‖z‖ =
        (d : ℝ) * (‖z‖ ^ (-(d : ℝ) - 2) * (‖z‖ * ‖z‖)) by ring,
      ← sq, ← Real.rpow_two, ← Real.rpow_add hzn]; ring_nf; exact le_rfl
  nlinarith [norm_add_le (‖z‖ ^ (-(d : ℝ)) • ContinuousLinearMap.id ℝ (E d))
    (((-(d : ℝ) * ‖z‖ ^ (-(d : ℝ) - 2)) • innerSL ℝ z).smulRight z)]

/-- The $d$-dimensional repulsive Newtonian force field `E_d[ρ](x) = ∫ ρ(y) K_d(x - y) dy`. -/
@[expose] def newtonianField (d : ℕ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ y, ρ y • newtonianForceKernel d (x - y)

/-- Definitional unfolding of `newtonianField`. -/
theorem newtonianField_def (d : ℕ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    newtonianField d ρ x = ∫ y, ρ y • newtonianForceKernel d (x - y) := rfl

@[simp, grind =] theorem newtonianField_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    newtonianField d (fun _ ↦ 0) x = 0 := by simp [newtonianField_def]

@[simp] theorem newtonianField_const_mul (d : ℕ) (c : ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    newtonianField d (fun y ↦ c * ρ y) x = c • newtonianField d ρ x := by
  simp_rw [newtonianField_def, mul_smul, integral_smul]

/-- Linearity of `newtonianField` under addition of integrable source densities at `x`. -/
theorem newtonianField_add {d : ℕ} {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (h₁ : Integrable (fun y ↦ ρ₁ y • newtonianForceKernel d (x - y)))
    (h₂ : Integrable (fun y ↦ ρ₂ y • newtonianForceKernel d (x - y))) :
    newtonianField d (fun y ↦ ρ₁ y + ρ₂ y) x = newtonianField d ρ₁ x + newtonianField d ρ₂ x := by
  simp_rw [newtonianField_def, add_smul]; exact integral_add h₁ h₂

/-- Pointwise Bochner-integral norm bound for `newtonianField`. -/
theorem norm_newtonianField_le_integral {d : ℕ} (hd : 2 ≤ d) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hint : Integrable (fun y ↦ |ρ y| * ‖x - y‖ ^ (1 - (d : ℝ)))) :
    ‖newtonianField d ρ x‖ ≤ ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
      ∫ y, |ρ y| * ‖x - y‖ ^ (1 - (d : ℝ)) := by
  rw [newtonianField_def, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul _) (ae_of_all _ fun y ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, norm_newtonianForceKernel hd]; ring_nf; exact le_rfl

/-- Pointwise domination of `‖newtonianField d ρ x‖ₑ` by the order-`1` Riesz potential. -/
theorem enorm_newtonianField_le_rieszPotential {d : ℕ} (hd : 2 ≤ d)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ‖newtonianField d ρ x‖ₑ ≤
      ENNReal.ofReal ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        TauCeti.rieszPotential volume 1 ρ x := by
  rw [newtonianField_def, TauCeti.rieszPotential_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  rw [eNorm_smul, finrank_euclideanSpace_fin, ← ofReal_norm (newtonianForceKernel d _),
    norm_newtonianForceKernel hd, ENNReal.ofReal_mul (inv_mul_unitBall_nonneg d), mul_left_comm,
    mul_comm ‖ρ y‖ₑ]; gcongr
  rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
  · have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [← h0, Real.zero_rpow (by linarith : (1 : ℝ) - d ≠ 0), ENNReal.ofReal_zero]; exact zero_le
  · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]

/-- Pointwise extended-norm bound via `∫⁻ ‖x - y‖ₑ^(1 - d) ‖ρ(y)‖ₑ dy`. -/
theorem enorm_newtonianField_le_lintegral {d : ℕ} (hd : 2 ≤ d) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖newtonianField d ρ x‖ₑ ≤
      ENNReal.ofReal ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        ∫⁻ y, ‖x - y‖ₑ ^ (1 - (d : ℝ)) * ‖ρ y‖ₑ := by
  simpa only [TauCeti.rieszPotential_def, finrank_euclideanSpace_fin] using
    enorm_newtonianField_le_rieszPotential hd ρ x

end NewtonianKernel

/-! ### 2. Splitting $L^p \cap L^q \to L^\infty$ Estimates -/

section SplittingBounds

private lemma integral_radial_sub_rpow {d : ℕ} (hd : 1 ≤ d) {s : ℝ} {I : Set ℝ} {S : Set (E d)}
    (x : E d) (hS : MeasurableSet S) (hI : MeasurableSet I)
    (hmem : ∀ y : E d, y ∈ S ↔ ‖x - y‖ ∈ I) : ∫ y in S, ‖x - y‖ ^ s =
      (d : ℝ) * volume.real (ball (0 : E d) 1) * ∫ r in Ioi (0 : ℝ) ∩ I, r ^ ((d : ℝ) - 1 + s) := by
  have := nontrivial_E hd; let f : ℝ → ℝ := I.indicator (fun r ↦ r ^ s)
  have hnorm : S.indicator (fun y : E d ↦ ‖x - y‖ ^ s) = fun y ↦ f ‖x - y‖ := funext fun y ↦ by
    dsimp only [f]; by_cases h : y ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem y).mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hmem y).mpr h)]
  rw [← integral_indicator hS, hnorm, integral_sub_left_eq_self (fun z : E d ↦ f ‖z‖) volume x,
    integral_fun_norm_addHaar (volume : Measure (E d)) f]
  have heq : EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ (E d) - 1) • f r)
      (I.indicator (fun r ↦ r ^ ((d : ℝ) - 1 + s))) (Ioi 0) := fun r hr ↦ by
    simp only [f, finrank_euclideanSpace_fin, smul_eq_mul, Set.indicator]; split_ifs with h
    · rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr]
    · simp
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator hI,
    finrank_euclideanSpace_fin]; simp only [nsmul_eq_mul, smul_eq_mul, mul_assoc]

private lemma setLIntegral_compl_closedBall_enorm_rpow {d : ℕ} (hd : 1 ≤ d) {s R : ℝ}
    (hs : s < -(d : ℝ)) (hR : 0 < R) (x : E d) :
    ∫⁻ y in (closedBall x R)ᶜ, ‖x - y‖ₑ ^ s = ENNReal.ofReal ((d : ℝ) *
      volume.real (ball (0 : E d) 1) * (R ^ ((d : ℝ) + s) / (-((d : ℝ) + s)))) := by
  have hval : ∫ y in (closedBall x R)ᶜ, ‖x - y‖ ^ s =
      (d : ℝ) * volume.real (ball (0 : E d) 1) * (R ^ ((d : ℝ) + s) / (-((d : ℝ) + s))) := by
    rw [integral_radial_sub_rpow hd (I := Ioi R) x
        measurableSet_closedBall.compl measurableSet_Ioi
        (fun y ↦ by simp [mem_closedBall, dist_eq_norm, norm_sub_rev]),
      inter_eq_right.mpr (Ioi_subset_Ioi hR.le), integral_Ioi_rpow_of_lt (by linarith) hR]
    congr 1; rw [show (d : ℝ) - 1 + s + 1 = (d : ℝ) + s by ring]; field_simp
  have hint : IntegrableOn (fun y : E d ↦ ‖x - y‖ ^ s) (closedBall x R)ᶜ volume := by
    by_contra hni; have hmul := inv_pos.mp (inv_mul_unitBall_pos (d := d) hd)
    have hpos : 0 < (d : ℝ) * volume.real (ball (0 : E d) 1) *
        (R ^ ((d : ℝ) + s) / (-((d : ℝ) + s))) :=
      mul_pos hmul (div_pos (Real.rpow_pos_of_pos hR _) (by linarith))
    linarith [integral_undef hni, hval]
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact setLIntegral_congr_fun measurableSet_closedBall.compl fun y hy ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos
      (hR.trans (by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hy))]

private lemma newtonianField_eq_zero_of_eLpNorm_eq_zero {d : ℕ} {ρ : E d → ℝ} {p : ℝ≥0∞}
    (hp : p ≠ 0) (h0 : eLpNorm ρ p volume = 0) (x : E d) : newtonianField d ρ x = 0 :=
  integral_eq_zero_of_ae (((eLpNorm_eq_zero_iff hp).mp h0).mono fun y hy ↦ by simp [hy])

private lemma ennreal_newtonian_optimize_bound {d : ℕ} {ρ : E d → ℝ} {x : E d} {pA pB : ℝ≥0∞}
    {a b α β : ℝ} (hpA : pA ≠ 0) (hpB : pB ≠ 0) (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β)
    (hsplit : ∀ R : ℝ, 0 < R → ‖newtonianField d ρ x‖ₑ ≤ ENNReal.ofReal (a * R ^ α) *
      eLpNorm ρ pB volume + ENNReal.ofReal (b * R ^ (-β)) * eLpNorm ρ pA volume) :
    ‖newtonianField d ρ x‖ₑ ≤ ENNReal.ofReal (a + b) *
      eLpNorm ρ pA volume ^ (α / (α + β)) * eLpNorm ρ pB volume ^ (β / (α + β)) := by
  set A := eLpNorm ρ pA volume; set B := eLpNorm ρ pB volume; have hαβ : 0 < α + β := by linarith
  rcases eq_or_ne A 0 with hA0 | hA0; · simp [newtonianField_eq_zero_of_eLpNorm_eq_zero hpA hA0 x]
  rcases eq_or_ne B 0 with hB0 | hB0; · simp [newtonianField_eq_zero_of_eLpNorm_eq_zero hpB hB0 x]
  rcases eq_or_ne A ⊤ with hAt | hAt
  · rw [hAt, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top (by positivity),
      ENNReal.top_mul (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hB0) (by positivity)).ne']
    exact le_top
  rcases eq_or_ne B ⊤ with hBt | hBt
  · rw [hBt, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top (mul_ne_zero (by positivity)
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hA0) (by positivity)).ne')]; exact le_top
  have hAr : 0 < A.toReal := ENNReal.toReal_pos hA0 hAt
  have hBr : 0 < B.toReal := ENNReal.toReal_pos hB0 hBt
  set θ : ℝ := α / (α + β); set R : ℝ := (A.toReal / B.toReal) ^ ((α + β)⁻¹)
  have h1θ : 1 - θ = β / (α + β) := by dsimp [θ]; field_simp [hαβ.ne']; ring
  have hval : (A.toReal / B.toReal) ^ θ * B.toReal = A.toReal ^ θ * B.toReal ^ (1 - θ) := by
    rw [Real.div_rpow hAr.le hBr.le, Real.rpow_sub hBr, Real.rpow_one]; field_simp
  have h1 : R ^ α * B.toReal = A.toReal ^ θ * B.toReal ^ (1 - θ) := by
    rw [show R ^ α = (A.toReal / B.toReal) ^ θ by
      dsimp [R, θ]; rw [← Real.rpow_mul (by positivity), inv_mul_eq_div], hval]
  have h2 : R ^ (-β) * A.toReal = A.toReal ^ θ * B.toReal ^ (1 - θ) := by
    rw [show R ^ (-β) = (A.toReal / B.toReal) ^ (θ - 1) by
        dsimp [R, θ]; rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp [hαβ.ne']; ring,
      Real.rpow_sub_one (by positivity), ← hval]; field_simp
  refine (hsplit R (by positivity)).trans_eq ?_
  have hprod : ENNReal.ofReal (A.toReal ^ θ * B.toReal ^ (1 - θ)) = A ^ θ * B ^ (β / (α + β)) := by
    rw [h1θ, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hAr.le
      (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hBr.le (by positivity),
      ENNReal.ofReal_toReal hAt, ENNReal.ofReal_toReal hBt]
  conv_lhs => rw [← ENNReal.ofReal_toReal hBt, ← ENNReal.ofReal_toReal hAt,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc a, h1,
    mul_assoc b, h2, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul,
    ENNReal.ofReal_mul (by positivity), hprod, ← mul_assoc]

private lemma enorm_newtonianField_split_of_bounds {d : ℕ} (hd : 2 ≤ d) {ρ : E d → ℝ} {x : E d}
    {R : ℝ} {U V : ℝ≥0∞} (hU : ∫⁻ y in closedBall x R, ‖x - y‖ₑ ^ (1 - (d : ℝ)) * ‖ρ y‖ₑ ≤ U)
    (hV : ∫⁻ y in (closedBall x R)ᶜ, ‖x - y‖ₑ ^ (1 - (d : ℝ)) * ‖ρ y‖ₑ ≤ V) :
    ‖newtonianField d ρ x‖ₑ ≤
      ENNReal.ofReal ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ * (U + V) := by
  refine (enorm_newtonianField_le_lintegral hd ρ x).trans ?_
  rw [← setLIntegral_univ, ← union_compl_self (closedBall x R),
    lintegral_union measurableSet_closedBall.compl disjoint_compl_right]; gcongr

private lemma norm_newtonField_of_enorm_mul_rpow {d : ℕ} {ρ : E d → ℝ} {x : E d} {pA pB : ℝ≥0∞}
    {C α β : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : MemLp ρ pA volume)
    (hB : MemLp ρ pB volume) (hbound : ‖newtonianField d ρ x‖ₑ ≤
      ENNReal.ofReal C * eLpNorm ρ pA volume ^ α * eLpNorm ρ pB volume ^ β) :
    ‖newtonianField d ρ x‖ ≤
      C * (eLpNorm ρ pA volume).toReal ^ α * (eLpNorm ρ pB volume).toReal ^ β := by
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hα hA.eLpNorm_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg hβ hB.eLpNorm_ne_top)) hbound
  rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hreal

private lemma setLIntegral_compl_newtonian_le_L1 {d : ℕ} (hd : 2 ≤ d) (ρ : E d → ℝ) (x : E d)
    {R : ℝ} (hR : 0 < R) : ∫⁻ y in (closedBall x R)ᶜ, ‖x - y‖ₑ ^ (1 - (d : ℝ)) * ‖ρ y‖ₑ ≤
      ENNReal.ofReal (R ^ (1 - (d : ℝ))) * eLpNorm ρ 1 volume := by
  by_cases hρ : AEStronglyMeasurable ρ volume; swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hρ, ENNReal.mul_top (by positivity)]; exact le_top
  rw [eLpNorm_one_eq_lintegral_eNorm hρ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_closedBall.compl fun y hy ↦ ?_).trans
    (setLIntegral_le_lintegral _ _)
  have hgt : R < ‖x - y‖ := by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  gcongr; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hR.trans hgt)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hR hgt.le (by linarith))

private lemma setLIntegral_rpow_mul_le_eLpNorm {d : ℕ} {r c R : ℝ} (hr1 : 1 < r) (hc : 0 < c)
    (hR : 0 < R) {S : Set (E d)} (hS : MeasurableSet S) {x : E d}
    (hk : ∫⁻ y in S, ‖x - y‖ₑ ^ ((1 - (d : ℝ)) * (r / (r - 1))) =
      ENNReal.ofReal (c * R ^ ((d : ℝ) + (1 - (d : ℝ)) * (r / (r - 1))))) (ρ : E d → ℝ) :
    ∫⁻ y in S, ‖x - y‖ₑ ^ (1 - (d : ℝ)) * ‖ρ y‖ₑ ≤
      ENNReal.ofReal (c ^ ((r - 1) / r) * R ^ ((r - d) / r)) *
        eLpNorm ρ (ENNReal.ofReal r) volume := by
  have hr0 : 0 < r := by linarith
  have hrm1 : 0 < r - 1 := by linarith
  set r' : ℝ := r / (r - 1); set s : ℝ := (1 - (d : ℝ)) * r'
  by_cases hρ : AEStronglyMeasurable ρ volume; swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hρ,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  have hrr' : r.HolderConjugate r' := Real.holderConjugate_iff.mpr ⟨hr1, by
    dsimp [r']; field_simp [hr0.ne', hrm1.ne']; ring⟩
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hrr'.symm
    (by fun_prop : AEMeasurable (fun y : E d ↦ ‖x - y‖ₑ ^ (1 - (d : ℝ))) _) hρ.eNorm.restrict
  have hk_pow : (∫⁻ y in S, (‖x - y‖ₑ ^ (1 - (d : ℝ))) ^ r') ^ (1 / r') =
      ENNReal.ofReal (c ^ ((r - 1) / r) * R ^ ((r - d) / r)) := by
    rw [setLIntegral_congr_fun hS (fun y _ ↦ (ENNReal.rpow_mul _ _ _).symm), hk,
      show 1 / r' = (r - 1) / r by dsimp [r']; field_simp [hr0.ne', hrm1.ne'],
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hR.le]
    congr 3; dsimp [s, r']; field_simp [hr0.ne', hrm1.ne']; ring
  have hρ_int : (∫⁻ y in S, ‖ρ y‖ₑ ^ r) ^ (1 / r) ≤ eLpNorm ρ (ENNReal.ofReal r) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
      ENNReal.ofReal_ne_top hρ, ENNReal.toReal_ofReal hr0.le]
    exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
  exact hholder.trans (by rw [hk_pow]; gcongr)

private lemma setLIntegral_compl_newtonian_le_Lp {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp1 : 1 ≤ p)
    (hpd : p < d) : ∃ K > (0 : ℝ), ∀ (ρ : E d → ℝ) (x : E d) {R : ℝ}, 0 < R →
      ∫⁻ y in (closedBall x R)ᶜ, ‖x - y‖ₑ ^ (1 - (d : ℝ)) * ‖ρ y‖ₑ ≤
        ENNReal.ofReal (K * R ^ ((p - d) / p)) * eLpNorm ρ (ENNReal.ofReal p) volume := by
  rcases hp1.eq_or_lt with rfl | hp1_lt
  · refine ⟨1, one_pos, fun ρ x {R} hR ↦ ?_⟩
    simpa [show ((1 : ℝ) - d) / 1 = 1 - d by ring] using
      setLIntegral_compl_newtonian_le_L1 hd ρ x hR
  have hpm1 : 0 < p - 1 := by linarith
  have hmul : 0 < (d : ℝ) * volume.real (ball (0 : E d) 1) :=
    inv_pos.mp (inv_mul_unitBall_pos (by omega))
  set s : ℝ := (1 - (d : ℝ)) * (p / (p - 1))
  have hs_lt : s < -(d : ℝ) := by dsimp [s]; rw [mul_div_assoc', div_lt_iff₀ hpm1]; nlinarith
  have hds_neg : 0 < -((d : ℝ) + s) := by linarith
  set c : ℝ := (d : ℝ) * volume.real (ball (0 : E d) 1) / (-((d : ℝ) + s))
  refine ⟨c ^ ((p - 1) / p), by positivity, fun ρ x {R} hR ↦
    setLIntegral_rpow_mul_le_eLpNorm hp1_lt (by positivity) hR measurableSet_closedBall.compl ?_ ρ⟩
  rw [setLIntegral_compl_closedBall_enorm_rpow (by omega) hs_lt hR x]; congr 1; dsimp [c]; ring

private lemma setLIntegral_closedBall_newtonian_le_Lq {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hdq : (d : ℝ) < q) : ∃ K > (0 : ℝ), ∀ (ρ : E d → ℝ) (x : E d) {R : ℝ}, 0 < R →
      ∫⁻ y in closedBall x R, ‖x - y‖ₑ ^ (1 - (d : ℝ)) * ‖ρ y‖ₑ ≤
        ENNReal.ofReal (K * R ^ ((q - d) / q)) * eLpNorm ρ (ENNReal.ofReal q) volume := by
  have hq1 : 1 < q := by have : (2 : ℝ) ≤ d := (by exact_mod_cast hd); linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hmul : 0 < (d : ℝ) * volume.real (ball (0 : E d) 1) :=
    inv_pos.mp (inv_mul_unitBall_pos (by omega))
  set s : ℝ := (1 - (d : ℝ)) * (q / (q - 1))
  have hs_gt : -(Module.finrank ℝ (E d) : ℝ) < s := by
    rw [finrank_euclideanSpace_fin, ← sub_pos,
      show s - -d = (q - d) / (q - 1) by dsimp [s]; field_simp [hqm1.ne']; ring]
    exact div_pos (by linarith) hqm1
  have hds_pos : 0 < (d : ℝ) + s := by rw [finrank_euclideanSpace_fin] at hs_gt; linarith
  set c : ℝ := (d : ℝ) * volume.real (ball (0 : E d) 1) / ((d : ℝ) + s)
  refine ⟨c ^ ((q - 1) / q), by positivity, fun ρ x {R} hR ↦
    setLIntegral_rpow_mul_le_eLpNorm hq1 (by positivity) hR measurableSet_closedBall ?_ ρ⟩
  rw [TauCeti.setLIntegral_closedBall_enorm_sub_rpow (E := E d) (mu := volume) hs_gt hR.le x,
    finrank_euclideanSpace_fin]; congr 1; dsimp [c]; ring

private lemma setLIntegral_closedBall_newtonian_le_Linfty {d : ℕ} (hd : 2 ≤ d) (ρ : E d → ℝ)
    (x : E d) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in closedBall x R, ‖x - y‖ₑ ^ (1 - (d : ℝ)) * ‖ρ y‖ₑ ≤
      ENNReal.ofReal ((d : ℝ) * volume.real (ball (0 : E d) 1) * R) * eLpNorm ρ ⊤ volume := by
  have hmul : 0 < (d : ℝ) * volume.real (ball (0 : E d) 1) :=
    inv_pos.mp (inv_mul_unitBall_pos (by omega))
  by_cases hρ : AEStronglyMeasurable ρ volume; swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hρ,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  rw [eLpNorm_exponent_top hρ]
  refine (lintegral_mono_ae ((ae_restrict_of_ae (ae_le_eLpNormEssSup (f := ρ) (μ := volume))).mono
    fun _ hy ↦ mul_le_mul_of_nonneg_left hy zero_le)).trans_eq ?_
  rw [lintegral_mul_const _ (by fun_prop), TauCeti.setLIntegral_closedBall_enorm_sub_rpow (E := E d)
    (mu := volume) (by rw [finrank_euclideanSpace_fin]; linarith) hR.le x,
    finrank_euclideanSpace_fin, add_sub_cancel, Real.rpow_one, div_one]

/-- **Splitting $L^p \cap L^q \to L^\infty$ bound for the $d$-dimensional Newtonian field**
(`1 ≤ p < d < q < ∞`). -/
theorem enorm_newtonianField_le_Lp_mul_Lq {d : ℕ} (hd : 2 ≤ d) {p q : ℝ} (hp1 : 1 ≤ p)
    (hpd : p < d) (hdq : (d : ℝ) < q) : ∃ C > (0 : ℝ),
      ∀ (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
        ‖newtonianField d ρ x‖ₑ ≤ ENNReal.ofReal C *
          eLpNorm ρ (ENNReal.ofReal p) volume ^ (p * (q - d) / (d * (q - p))) *
          eLpNorm ρ (ENNReal.ofReal q) volume ^ (q * (d - p) / (d * (q - p))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hqp : 0 < q - p := by linarith
  set cd : ℝ := ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹
  have hcd : 0 < cd := inv_mul_unitBall_pos (by omega)
  obtain ⟨Kq, hKq, hnear⟩ := setLIntegral_closedBall_newtonian_le_Lq hd hdq
  obtain ⟨Kp, hKp, hfar⟩ := setLIntegral_compl_newtonian_le_Lp hd hp1 hpd
  refine ⟨cd * Kq + cd * Kp, by positivity, fun ρ x ↦ ?_⟩
  have hopt := ennreal_newtonian_optimize_bound (ρ := ρ) (x := x) (pA := ENNReal.ofReal p)
    (pB := ENNReal.ofReal q) (a := cd * Kq) (b := cd * Kp) (α := (q - d) / q) (β := (d - p) / p)
    (ENNReal.ofReal_pos.mpr hp0).ne' (ENNReal.ofReal_pos.mpr hq0).ne' (mul_pos hcd hKq)
    (mul_pos hcd hKp) (div_pos (by linarith) hq0) (div_pos (by linarith) hp0) fun R hR ↦ by
      refine (enorm_newtonianField_split_of_bounds hd (hnear ρ x hR) (hfar ρ x hR)).trans_eq ?_
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hcd.le,
        ← ENNReal.ofReal_mul hcd.le, show -((d - p) / p) = (p - d) / p by ring]
      congr 1 <;> (congr 2; ring)
  have hsum : (q - d) / q + (d - p) / p = d * (q - p) / (p * q) := by
    field_simp [hp0.ne', hq0.ne']; ring
  rwa [hsum, show (q - d) / q / (d * (q - p) / (p * q)) = p * (q - d) / (d * (q - p)) by
      field_simp [hp0.ne', hq0.ne', hd_pos.ne', hqp.ne'],
    show (d - p) / p / (d * (q - p) / (p * q)) = q * (d - p) / (d * (q - p)) by
      field_simp [hp0.ne', hq0.ne', hd_pos.ne', hqp.ne']] at hopt

/-- Real-valued $L^p \cap L^q \to L^\infty$ bound for the $d$-dimensional Newtonian field. -/
theorem norm_newtonianField_le_Lp_mul_Lq {d : ℕ} (hd : 2 ≤ d) {p q : ℝ} (hp1 : 1 ≤ p)
    (hpd : p < d) (hdq : (d : ℝ) < q) : ∃ C > (0 : ℝ), ∀ {ρ : EuclideanSpace ℝ (Fin d) → ℝ},
      MemLp ρ (ENNReal.ofReal p) volume → MemLp ρ (ENNReal.ofReal q) volume →
        ∀ x : EuclideanSpace ℝ (Fin d), ‖newtonianField d ρ x‖ ≤
          C * (eLpNorm ρ (ENNReal.ofReal p) volume).toReal ^ (p * (q - d) / (d * (q - p))) *
            (eLpNorm ρ (ENNReal.ofReal q) volume).toReal ^ (q * (d - p) / (d * (q - p))) := by
  obtain ⟨C, hC, hbound⟩ := enorm_newtonianField_le_Lp_mul_Lq hd hp1 hpd hdq
  have hqp : 0 < q - p := by linarith
  exact ⟨C, hC, fun {ρ} hp hq x ↦ norm_newtonField_of_enorm_mul_rpow hC.le
    (div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (Nat.cast_nonneg d) hqp.le))
    (div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (Nat.cast_nonneg d) hqp.le))
    hp hq (hbound ρ x)⟩

private lemma enorm_newtonianField_le_of_far_Linfty {d : ℕ} (hd : 2 ≤ d) {p Kp : ℝ} {pA : ℝ≥0∞}
    (hpA : pA ≠ 0) (hp0 : 0 < p) (hpd : p < d) (hKp : 0 < Kp) {ρ : E d → ℝ} {x : E d}
    (hfar : ∀ {R : ℝ}, 0 < R → ∫⁻ y in (closedBall x R)ᶜ, ‖x - y‖ₑ ^ (1 - (d : ℝ)) * ‖ρ y‖ₑ ≤
      ENNReal.ofReal (Kp * R ^ ((p - d) / p)) * eLpNorm ρ pA volume) :
    ‖newtonianField d ρ x‖ₑ ≤
      ENNReal.ofReal (1 + ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ * Kp) *
        eLpNorm ρ pA volume ^ (p / d) * eLpNorm ρ ⊤ volume ^ (((d : ℝ) - p) / d) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set cd : ℝ := ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹
  have hcd : 0 < cd := inv_mul_unitBall_pos (by omega)
  have hopt := ennreal_newtonian_optimize_bound (ρ := ρ) (x := x) (pA := pA) (pB := ⊤) (a := 1)
    (b := cd * Kp) (α := 1) (β := ((d : ℝ) - p) / p) hpA ENNReal.top_ne_zero one_pos
    (mul_pos hcd hKp) one_pos (div_pos (by linarith) hp0) fun R hR ↦ by
      refine (enorm_newtonianField_split_of_bounds hd
        (setLIntegral_closedBall_newtonian_le_Linfty hd ρ x hR) (hfar hR)).trans_eq ?_
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hcd.le,
        ← ENNReal.ofReal_mul hcd.le, Real.rpow_one, one_mul,
        show -(((d : ℝ) - p) / p) = (p - d) / p by ring]
      congr 1; · (congr 2; rw [← mul_assoc, inv_mul_cancel₀ (inv_pos.mp hcd).ne', one_mul])
      · (congr 2; ring)
  have hsum : 1 + ((d : ℝ) - p) / p = d / p := by field_simp [hp0.ne']; ring
  rwa [hsum, show (1 : ℝ) / (d / p) = p / d by field_simp [hp0.ne', hd_pos.ne'],
    show (((d : ℝ) - p) / p) / (d / p) = ((d : ℝ) - p) / d by
      field_simp [hp0.ne', hd_pos.ne']] at hopt

/-- **Splitting $L^p \cap L^\infty \to L^\infty$ bound for the $d$-dimensional Newtonian field**
(`1 ≤ p < d`). -/
theorem enorm_newtonianField_le_Lp_mul_Linfty {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp1 : 1 ≤ p)
    (hpd : p < d) : ∃ C > (0 : ℝ),
      ∀ (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
        ‖newtonianField d ρ x‖ₑ ≤ ENNReal.ofReal C *
          eLpNorm ρ (ENNReal.ofReal p) volume ^ (p / d) *
          eLpNorm ρ ⊤ volume ^ (((d : ℝ) - p) / d) := by
  have hp0 : 0 < p := by linarith
  have hcd := inv_mul_unitBall_pos (d := d) (by omega)
  obtain ⟨Kp, hKp, hfar⟩ := setLIntegral_compl_newtonian_le_Lp hd hp1 hpd
  exact ⟨1 + ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ * Kp, by positivity, fun ρ x ↦
    enorm_newtonianField_le_of_far_Linfty hd (ENNReal.ofReal_pos.mpr hp0).ne' hp0 hpd hKp
      (hfar ρ x)⟩

/-- Real-valued $L^p \cap L^\infty \to L^\infty$ bound for the $d$-dimensional Newtonian field. -/
theorem norm_newtonianField_le_Lp_mul_Linfty {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp1 : 1 ≤ p)
    (hpd : p < d) : ∃ C > (0 : ℝ), ∀ {ρ : EuclideanSpace ℝ (Fin d) → ℝ},
      MemLp ρ (ENNReal.ofReal p) volume → MemLp ρ ⊤ volume →
        ∀ x : EuclideanSpace ℝ (Fin d), ‖newtonianField d ρ x‖ ≤
          C * (eLpNorm ρ (ENNReal.ofReal p) volume).toReal ^ (p / d) *
            (eLpNorm ρ ⊤ volume).toReal ^ (((d : ℝ) - p) / d) := by
  obtain ⟨C, hC, hbound⟩ := enorm_newtonianField_le_Lp_mul_Linfty hd hp1 hpd
  exact ⟨C, hC, fun {ρ} hp hinf x ↦ norm_newtonField_of_enorm_mul_rpow hC.le
    (by positivity) (div_nonneg (sub_nonneg.mpr hpd.le) (Nat.cast_nonneg d)) hp hinf (hbound ρ x)⟩

/-- **Scale-invariant $L^1 \cap L^\infty \to L^\infty$ bound for `newtonianField`** (`d ≥ 2`). -/
theorem enorm_newtonianField_le_L1_mul_Linfty {d : ℕ} (hd : 2 ≤ d)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ‖newtonianField d ρ x‖ₑ ≤
      ENNReal.ofReal (1 + ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹) *
        eLpNorm ρ 1 volume ^ ((1 : ℝ) / d) * eLpNorm ρ ⊤ volume ^ (((d : ℝ) - 1) / d) := by
  simpa only [mul_one] using enorm_newtonianField_le_of_far_Linfty hd (p := 1) (Kp := 1) (pA := 1)
    one_ne_zero one_pos (by exact_mod_cast (by omega : 1 < d)) one_pos fun {R} hR ↦ by
      simpa [show ((1 : ℝ) - d) / 1 = 1 - d by ring] using
        setLIntegral_compl_newtonian_le_L1 hd ρ x hR

/-- Real-valued $L^1 \cap L^\infty \to L^\infty$ bound for the $d$-dimensional Newtonian field. -/
theorem norm_newtonianField_le_L1_mul_Linfty {d : ℕ} (hd : 2 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (h1 : MemLp ρ 1 volume) (hinf : MemLp ρ ⊤ volume)
    (x : EuclideanSpace ℝ (Fin d)) : ‖newtonianField d ρ x‖ ≤
      (1 + ((d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹) *
        (eLpNorm ρ 1 volume).toReal ^ ((1 : ℝ) / d) *
        (eLpNorm ρ ⊤ volume).toReal ^ (((d : ℝ) - 1) / d) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hcd := inv_mul_unitBall_nonneg d
  exact norm_newtonField_of_enorm_mul_rpow (by positivity) (by positivity)
    (div_nonneg (by linarith) (Nat.cast_nonneg d)) h1 hinf
    (enorm_newtonianField_le_L1_mul_Linfty hd ρ x)

end SplittingBounds

/-! ### 3. Glassey / Beale--Kato--Majda Logarithmic Gradient Bound -/

section LogarithmicGradientBound

/-- Pointwise integrability of `y ↦ ρ y • newtonianForceKernel d (x - y)` for `ρ ∈ L¹ ∩ L^∞`. -/
theorem integrable_smul_newtonianForceKernel {d : ℕ} (hd : 2 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Integrable ρ) {M_inf : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ ρ y • newtonianForceKernel d (x - y)) := by
  set cd : ℝ := ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹
  have hcd := inv_mul_unitBall_nonneg d
  have hmeas : AEStronglyMeasurable (fun y : E d ↦ ρ y • newtonianForceKernel d (x - y)) volume :=
    hρ.aestronglyMeasurable.smul ((measurable_newtonianForceKernel d).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hball : IntegrableOn (fun y : E d ↦ ρ y • newtonianForceKernel d (x - y)) (ball x 1) :=
    ((TauCeti.integrableOn_norm_sub_rpow_ball (E := E d) (mu := volume) (s := 1 - (d : ℝ))
      (by rw [finrank_euclideanSpace_fin]; linarith) x (R := 1)).const_mul
      (max M_inf 0 * cd)).mono' hmeas.restrict (ae_of_all _ fun y ↦ by
        rw [norm_smul, Real.norm_eq_abs, norm_newtonianForceKernel hd, mul_assoc]
        exact mul_le_mul_of_nonneg_right ((hM y).trans (le_max_left _ _))
          (mul_nonneg hcd (Real.rpow_nonneg (norm_nonneg _) _)))
  have hcompl : IntegrableOn (fun y : E d ↦ ρ y • newtonianForceKernel d (x - y)) (ball x 1)ᶜ :=
    (hρ.norm.const_mul cd).integrableOn.mono' hmeas.restrict
      (ae_restrict_of_forall_mem measurableSet_ball.compl fun y hy ↦ by
        have h1 : 1 ≤ ‖x - y‖ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        rw [norm_smul, Real.norm_eq_abs, norm_newtonianForceKernel hd, ← mul_assoc, mul_comm |ρ y|]
        exact mul_le_of_le_one_right (mul_nonneg hcd (abs_nonneg _))
          (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)))
  rw [← integrableOn_univ, ← union_compl_self (ball x 1)]; exact hball.union hcompl

private def glasseyBump (d : ℕ) : ContDiffBump (0 : E d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def glasseyCutoff (d : ℕ) (R₁ : ℝ) (z : E d) : ℝ := (glasseyBump d) (R₁⁻¹ • z)

private def glasseyFarKernel (d : ℕ) (R₁ : ℝ) (z : E d) : E d :=
  (1 - glasseyCutoff d R₁ z) • newtonianForceKernel d z

private lemma glasseyCutoff_zero_of_notMem {d : ℕ} {R₁ : ℝ} (hR₁ : 0 < R₁) {z : E d}
    (hz : z ∉ ball (0 : E d) R₁) : glasseyCutoff d R₁ z = 0 := by
  refine (glasseyBump d).zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR₁, le_inv_mul_iff₀ hR₁]
  change R₁ * 1 ≤ ‖z‖; simpa [mem_ball] using hz

private lemma glasseyCutoff_one_of_lt {d : ℕ} {R₁ : ℝ} (hR₁ : 0 < R₁) {z : E d}
    (hz : ‖z‖ < R₁ / 2) : glasseyCutoff d R₁ z = 1 := by
  refine (glasseyBump d).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR₁,
    inv_mul_le_iff₀ hR₁]; change ‖z‖ ≤ R₁ * (1 / 2); linarith

private lemma glasseyBump_zero (d : ℕ) : (glasseyBump d) 0 = 1 := by
  simpa [glasseyCutoff] using
    glasseyCutoff_one_of_lt (d := d) one_pos (by norm_num : ‖(0 : E d)‖ < 1 / 2)

private lemma measurable_glasseyCutoff (d : ℕ) (R₁ : ℝ) : Measurable (glasseyCutoff d R₁) :=
  (glasseyBump d).continuous.measurable.comp (continuous_const_smul R₁⁻¹).measurable

private lemma integrable_and_integral_glasseyCutoff_kernel_le {d : ℕ} (hd : 2 ≤ d) {R₁ : ℝ}
    (hR₁ : 0 < R₁) : Integrable (fun z : E d ↦ ‖glasseyCutoff d R₁ z • newtonianForceKernel d z‖) ∧
      ∫ z : E d, ‖glasseyCutoff d R₁ z • newtonianForceKernel d z‖ ≤ R₁ := by
  set cd : ℝ := ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹
  have hcd : 0 < cd := inv_mul_unitBall_pos (by omega)
  have hk : Integrable ((ball (0 : E d) R₁).indicator (fun z ↦ cd * ‖z‖ ^ (1 - (d : ℝ)))) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((TauCeti.integrableOn_norm_rpow_ball (E := E d) (mu := volume) (s := 1 - (d : ℝ))
        (by rw [finrank_euclideanSpace_fin]; linarith) (R := R₁)).const_mul cd)
  have hdom (z : E d) : ‖glasseyCutoff d R₁ z • newtonianForceKernel d z‖ ≤
      (ball (0 : E d) R₁).indicator (fun w ↦ cd * ‖w‖ ^ (1 - (d : ℝ))) z := by
    by_cases hz : z ∈ ball (0 : E d) R₁
    · rw [Set.indicator_of_mem hz, norm_smul, Real.norm_eq_abs, glasseyCutoff,
        abs_of_nonneg (glasseyBump d).nonneg, norm_newtonianForceKernel hd]
      exact mul_le_of_le_one_left (mul_nonneg hcd.le (Real.rpow_nonneg (norm_nonneg _) _))
        (glasseyBump d).le_one
    · rw [Set.indicator_of_notMem hz, glasseyCutoff_zero_of_notMem hR₁ hz, zero_smul, norm_zero]
  have hint := hk.mono' (((measurable_glasseyCutoff d R₁).smul (measurable_newtonianForceKernel d)
    ).norm.aestronglyMeasurable) (ae_of_all _ fun z ↦ (Real.norm_of_nonneg (norm_nonneg _)).trans_le
      (hdom z))
  refine ⟨hint, (integral_mono hint hk hdom).trans_eq ?_⟩
  rw [integral_indicator measurableSet_ball, integral_const_mul, TauCeti.integral_norm_rpow_ball
    (E := E d) (mu := volume) (s := 1 - (d : ℝ)) (by rw [finrank_euclideanSpace_fin]; linarith)
    hR₁.le, finrank_euclideanSpace_fin, add_sub_cancel, Real.rpow_one, div_one, ← mul_assoc,
    inv_mul_cancel₀ (inv_pos.mp hcd).ne', one_mul]

private lemma norm_near_glassey_integral_le {d : ℕ} (hd : 2 ≤ d) {ρ : E d → ℝ} {L R₁ : ℝ}
    (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L) (hR₁ : 0 < R₁) (x : E d) :
    ‖∫ z : E d, (fderiv ℝ ρ (x - z)).smulRight
      (glasseyCutoff d R₁ z • newtonianForceKernel d z)‖ ≤ L * R₁ := by
  obtain ⟨hnear_int, hball_int⟩ := integrable_and_integral_glasseyCutoff_kernel_le hd hR₁
  refine (?_ : _ ≤ L * ∫ z : E d, ‖glasseyCutoff d R₁ z • newtonianForceKernel d z‖).trans
    (mul_le_mul_of_nonneg_left hball_int ((norm_nonneg _).trans (hL 0)))
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hnear_int.const_mul L) (ae_of_all _ fun z ↦ by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hL (x - z)) (norm_nonneg _))

private lemma integrable_cutoff_smul_newtonianForceKernel {d : ℕ} (hd : 2 ≤ d) {ρ : E d → ℝ}
    {G : E d → E d} (hρ_int : Integrable ρ) {M_inf : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf)
    (hG_meas : Measurable G) (hG_bdd : ∀ z, ‖G z‖ ≤ ‖newtonianForceKernel d z‖) (x : E d) :
    Integrable (fun y : E d ↦ ρ y • G (x - y)) :=
  (integrable_smul_newtonianForceKernel hd hρ_int hM x).mono
    (hρ_int.aestronglyMeasurable.smul (hG_meas.comp (measurable_const.sub measurable_id)
      ).aestronglyMeasurable) (ae_of_all _ fun y ↦ by
      simp only [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hG_bdd (x - y)) (abs_nonneg _))

private lemma hasFDerivAt_glasseyFarKernel_one {d : ℕ} (u : E d) :
    HasFDerivAt (glasseyFarKernel d 1)
      ((1 - (glasseyBump d) u) • fderiv ℝ (newtonianForceKernel d) u -
        (fderiv ℝ (glasseyBump d) u).smulRight (newtonianForceKernel d u)) u := by
  rw [show glasseyFarKernel d 1 = fun w ↦ (1 - (glasseyBump d) w) • newtonianForceKernel d w from
    funext fun w ↦ by simp [glasseyFarKernel, glasseyCutoff]]
  by_cases hu : ‖u‖ < 1 / 2
  · have hχ1 : (glasseyBump d : E d → ℝ) =ᶠ[𝓝 u] fun _ ↦ 1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hu)] with w hw
      simpa [glasseyCutoff] using glasseyCutoff_one_of_lt one_pos (by simpa using hw)
    refine ((hasFDerivAt_const (0 : E d) u).congr_of_eventuallyEq
      (hχ1.mono fun w hw ↦ by simp [hw])).congr_fderiv ?_
    rw [hχ1.self_of_nhds, hχ1.fderiv_eq, fderiv_const_apply]; ext v; simp [sub_self]
  · have hb := ((glasseyBump d).contDiff (n := 1)).differentiable one_ne_zero u
    refine ((hb.hasFDerivAt.const_sub 1).smul (differentiableAt_newtonianForceKernel
      (fun h ↦ hu (by norm_num [h]))).hasFDerivAt).congr_fderiv ?_
    ext v; simp [sub_eq_add_neg]

private lemma hasFDerivAt_glasseyFarKernel_scale {d : ℕ} {R₁ : ℝ} (hR₁ : 0 < R₁) (z : E d) :
    HasFDerivAt (glasseyFarKernel d R₁)
      (R₁ ^ (-(d : ℝ)) • fderiv ℝ (glasseyFarKernel d 1) (R₁⁻¹ • z)) z := by
  have hscale : glasseyFarKernel d R₁ =
      fun w ↦ R₁ ^ (1 - (d : ℝ)) • glasseyFarKernel d 1 (R₁⁻¹ • w) := funext fun w ↦ by
    have hw : w = R₁ • (R₁⁻¹ • w) := (smul_inv_smul₀ hR₁.ne' w).symm
    conv_lhs => rw [glasseyFarKernel, glasseyCutoff, hw, newtonianForceKernel_smul hR₁]
    simp only [glasseyFarKernel, glasseyCutoff, inv_smul_smul₀ hR₁.ne', inv_one, one_smul]
    rw [smul_comm]
  rw [hscale]
  refine (((hasFDerivAt_glasseyFarKernel_one (R₁⁻¹ • z)).differentiableAt.hasFDerivAt.comp z
    ((hasFDerivAt_id z).const_smul R₁⁻¹)).const_smul (R₁ ^ (1 - (d : ℝ)))).congr_fderiv ?_
  have hpow : R₁ ^ (1 - (d : ℝ)) * R₁⁻¹ = R₁ ^ (-(d : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hR₁]; congr 1; ring
  ext v; simp [smul_smul, hpow]

private lemma norm_fderiv_glasseyFarKernel_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_near > (0 : ℝ), ∀ {R₁ : ℝ}, 0 < R₁ →
      (∀ z : E d, R₁ < ‖z‖ → ‖fderiv ℝ (glasseyFarKernel d R₁) z‖ ≤
        ((d : ℝ) + 1) * ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ * ‖z‖ ^ (-(d : ℝ))) ∧
      (∀ z : E d, ‖fderiv ℝ (glasseyFarKernel d R₁) z‖ ≤ C_near * R₁ ^ (-(d : ℝ))) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set cd : ℝ := ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹
  have hcd : 0 < cd := inv_mul_unitBall_pos (by omega)
  obtain ⟨C₀, hC₀⟩ := (((glasseyBump d).contDiff (n := 1)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support
    ((glasseyBump d).hasCompactSupport.fderiv (𝕜 := ℝ))
  set C_near : ℝ := ((d : ℝ) + 1) * cd * (1 / 2 : ℝ) ^ (-(d : ℝ)) +
    max C₀ 1 * cd * (1 / 2 : ℝ) ^ (1 - (d : ℝ))
  have h1_bdd (u : E d) : ‖fderiv ℝ (glasseyFarKernel d 1) u‖ ≤ C_near := by
    by_cases hu : ‖u‖ < 1 / 2
    · have h0 : glasseyFarKernel d 1 =ᶠ[𝓝 u] 0 := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hu)] with w hw
        simp [glasseyFarKernel, glasseyCutoff_one_of_lt one_pos (by simpa using hw)]
      rw [h0.fderiv_eq, fderiv_zero]; simp only [Pi.zero_apply, norm_zero]; positivity
    have hu_ge : (1 / 2 : ℝ) ≤ ‖u‖ := not_lt.mp hu
    have hu0 : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hu_ge)
    rw [(hasFDerivAt_glasseyFarKernel_one u).fderiv]
    dsimp [C_near]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (glasseyBump d).le_one)]
      have h1 : 1 - (glasseyBump d) u ≤ 1 := by linarith [(glasseyBump d).nonneg (x := u)]
      calc (1 - (glasseyBump d) u) * ‖fderiv ℝ (newtonianForceKernel d) u‖
          ≤ 1 * (((d : ℝ) + 1) * cd * ‖u‖ ^ (-(d : ℝ))) :=
            mul_le_mul h1 (norm_fderiv_newtonianForceKernel_le hu0) (norm_nonneg _) zero_le_one
        _ ≤ ((d : ℝ) + 1) * cd * (1 / 2 : ℝ) ^ (-(d : ℝ)) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by norm_num) hu_ge (by linarith)) (by positivity)
    · rw [ContinuousLinearMap.norm_smulRight_apply, norm_newtonianForceKernel hd]
      calc ‖fderiv ℝ (glasseyBump d) u‖ * (cd * ‖u‖ ^ (1 - (d : ℝ)))
          ≤ max C₀ 1 * (cd * (1 / 2 : ℝ) ^ (1 - (d : ℝ))) :=
            mul_le_mul ((hC₀ u).trans (le_max_left _ _))
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (by norm_num) hu_ge (by linarith)) hcd.le)
              (by positivity) (by positivity)
        _ = max C₀ 1 * cd * (1 / 2 : ℝ) ^ (1 - (d : ℝ)) := by ring
  refine ⟨C_near, by positivity, fun {R₁} hR₁ ↦ ⟨fun w hw ↦ ?_, fun z ↦ ?_⟩⟩
  · have hnhds : glasseyFarKernel d R₁ =ᶠ[𝓝 w] newtonianForceKernel d := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with u hu
      simp [glasseyFarKernel, glasseyCutoff_zero_of_notMem hR₁
        (by simpa [mem_ball] using (hu : R₁ < ‖u‖).le)]
    exact hnhds.fderiv_eq (𝕜 := ℝ) ▸
      norm_fderiv_newtonianForceKernel_le (norm_pos_iff.mp (hR₁.trans hw))
  · rw [(hasFDerivAt_glasseyFarKernel_scale hR₁ z).fderiv, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hR₁.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right (h1_bdd _) (Real.rpow_nonneg hR₁.le _)

private lemma integrable_smul_fderiv_glasseyFarKernel {d : ℕ} (hd : 2 ≤ d) {ρ : E d → ℝ}
    (hρ_int : Integrable ρ) {R₁ : ℝ} (hR₁ : 0 < R₁) (x : E d) :
    Integrable (fun y : E d ↦ ρ y • fderiv ℝ (glasseyFarKernel d R₁) (x - y)) := by
  obtain ⟨C_near, _, hnear⟩ := norm_fderiv_glasseyFarKernel_le hd
  exact (hρ_int.norm.const_mul (C_near * R₁ ^ (-(d : ℝ)))).mono'
    (hρ_int.aestronglyMeasurable.smul ((measurable_fderiv ℝ (glasseyFarKernel d R₁)).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable) (ae_of_all _ fun y ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm _ |ρ y|]
      exact mul_le_mul_of_nonneg_left ((hnear hR₁).2 (x - y)) (abs_nonneg _))

private lemma hasFDerivAt_newtonianField_split {d : ℕ} (hd : 2 ≤ d) {ρ : E d → ℝ}
    (hρ_diff : Differentiable ℝ ρ) (hρ_int : Integrable ρ) {M_inf L R₁ : ℝ}
    (hM : ∀ y, |ρ y| ≤ M_inf) (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L) (hR₁ : 0 < R₁) (x : E d) :
    HasFDerivAt (newtonianField d ρ)
      ((∫ z : E d, (fderiv ℝ ρ (x - z)).smulRight
          (glasseyCutoff d R₁ z • newtonianForceKernel d z)) +
        (∫ y : E d, ρ y • fderiv ℝ (glasseyFarKernel d R₁) (x - y))) x := by
  have hχ_meas := measurable_glasseyCutoff d R₁
  let g : E d → E d := fun z ↦ glasseyCutoff d R₁ z • newtonianForceKernel d z
  have hg_meas : Measurable g := hχ_meas.smul (measurable_newtonianForceKernel d)
  have hnear_int := (integrable_and_integral_glasseyCutoff_kernel_le hd hR₁).1
  have hF_meas (x' : E d) : AEStronglyMeasurable (fun z ↦ ρ (x' - z) • g z) volume :=
    ((hρ_diff.continuous.measurable.comp (measurable_const.sub measurable_id)).smul
      hg_meas).aestronglyMeasurable
  have hnear_fderiv : HasFDerivAt (fun x' : E d ↦ ∫ z : E d, ρ (x' - z) • g z)
      (∫ z : E d, (fderiv ℝ ρ (x - z)).smulRight (g z)) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
      (F := fun x' z ↦ ρ (x' - z) • g z) (F' := fun x' z ↦ (fderiv ℝ ρ (x' - z)).smulRight (g z))
      (bound := fun z ↦ L * ‖g z‖) Filter.univ_mem (Eventually.of_forall hF_meas)
      ((hnear_int.const_mul M_inf).mono' (hF_meas x) (ae_of_all _ fun z ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM (x - z)) (norm_nonneg _)))
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E d) (E d)).aestronglyMeasurable_comp₂
        ((measurable_fderiv ℝ ρ).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        hg_meas.aestronglyMeasurable)
      (ae_of_all _ fun z x' _ ↦ by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_right (hL (x' - z)) (norm_nonneg _))
      (hnear_int.const_mul L) (ae_of_all _ fun z x' _ ↦
        (by simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
          (hρ_diff (x' - z)).hasFDerivAt.comp x' ((hasFDerivAt_id x').sub_const z) :
          HasFDerivAt (fun x'' : E d ↦ ρ (x'' - z)) (fderiv ℝ ρ (x' - z)) x').smul_const _)
  obtain ⟨C_near, _, hnear⟩ := norm_fderiv_glasseyFarKernel_le hd
  have hK_int (x' : E d) : Integrable (fun y : E d ↦ ρ y • glasseyFarKernel d R₁ (x' - y)) :=
    integrable_cutoff_smul_newtonianForceKernel hd (G := glasseyFarKernel d R₁) hρ_int hM
      ((measurable_const.sub hχ_meas).smul (measurable_newtonianForceKernel d)) (fun z ↦ by
        rw [glasseyFarKernel, glasseyCutoff, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (glasseyBump d).le_one)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (by linarith [(glasseyBump d).nonneg (x := R₁⁻¹ • z)])) x'
  have hfar_fderiv : HasFDerivAt (fun x' : E d ↦ ∫ y : E d, ρ y • glasseyFarKernel d R₁ (x' - y))
      (∫ y : E d, ρ y • fderiv ℝ (glasseyFarKernel d R₁) (x - y)) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
      (F := fun x' y ↦ ρ y • glasseyFarKernel d R₁ (x' - y))
      (F' := fun x' y ↦ ρ y • fderiv ℝ (glasseyFarKernel d R₁) (x' - y))
      (bound := fun y ↦ C_near * R₁ ^ (-(d : ℝ)) * |ρ y|) Filter.univ_mem
      (Eventually.of_forall fun x' ↦ (hK_int x').aestronglyMeasurable) (hK_int x)
      (integrable_smul_fderiv_glasseyFarKernel hd hρ_int hR₁ x).aestronglyMeasurable
      (ae_of_all _ fun y x' _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_comm _ |ρ y|]
        exact mul_le_mul_of_nonneg_left ((hnear hR₁).2 (x' - y)) (abs_nonneg _))
      (hρ_int.norm.const_mul _) (ae_of_all _ fun y x' _ ↦
        (((hasFDerivAt_glasseyFarKernel_scale hR₁ (x' - y)).differentiableAt.hasFDerivAt.comp x'
          ((hasFDerivAt_id x').sub_const y)).congr_fderiv
          (ContinuousLinearMap.comp_id _)).const_smul (ρ y))
  have heq : newtonianField d ρ = fun x' : E d ↦ (∫ z : E d, ρ (x' - z) • g z) +
      (∫ y : E d, ρ y • glasseyFarKernel d R₁ (x' - y)) := funext fun x' ↦ by
    have hnear_y := integrable_cutoff_smul_newtonianForceKernel hd (G := g) hρ_int hM hg_meas
      (fun z ↦ by
        rw [norm_smul, Real.norm_eq_abs, glasseyCutoff, abs_of_nonneg (glasseyBump d).nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) (glasseyBump d).le_one) x'
    rw [newtonianField_def, show ∫ z : E d, ρ (x' - z) • g z = ∫ y : E d, ρ y • g (x' - y) by
      simpa only [sub_sub_cancel] using integral_sub_left_eq_self
        (fun y : E d ↦ ρ y • g (x' - y)) volume x', ← integral_add hnear_y (hK_int x')]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      simp only [g, glasseyFarKernel, sub_smul, one_smul, smul_sub, add_sub_cancel])
  rw [heq]; exact hnear_fderiv.add hfar_fderiv

/-- Differentiability of `newtonianField d ρ` for differentiable `ρ ∈ L¹(ℝ^d)` with bounded
`ρ` and `fderiv ℝ ρ` in dimension `d ≥ 2`. -/
theorem differentiable_newtonianField {d : ℕ} (hd : 2 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_diff : Differentiable ℝ ρ) (hρ_int : Integrable ρ)
    {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf) (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L) :
    Differentiable ℝ (newtonianField d ρ) := fun x ↦
  (hasFDerivAt_newtonianField_split hd hρ_diff hρ_int hM hL one_pos x).differentiableAt

private lemma setIntegral_annulus_sub_rpow_neg_dim {d : ℕ} (hd : 2 ≤ d) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) (x : E d) :
    ∫ y in closedBall x R₂ \ closedBall x R₁, ‖x - y‖ ^ (-(d : ℝ)) =
      (d : ℝ) * volume.real (ball (0 : E d) 1) * Real.log (R₂ / R₁) := by
  rw [integral_radial_sub_rpow (I := Ioc R₁ R₂) (by omega) x
      (measurableSet_closedBall.diff measurableSet_closedBall) measurableSet_Ioc
      (fun y ↦ by simp [mem_closedBall, mem_Ioc, dist_eq_norm, norm_sub_rev, not_le, and_comm]),
    inter_eq_right.mpr (fun _ (hr : _ ∈ Ioc R₁ R₂) ↦ hR₁.trans hr.1),
    show (d : ℝ) - 1 + -(d : ℝ) = -1 by ring, ← intervalIntegral.integral_of_le hR₁₂]
  simp_rw [Real.rpow_neg_one]; rw [integral_inv_of_pos hR₁ (lt_of_lt_of_le hR₁ hR₁₂)]

/-- **Two-scale logarithmic splitting bound for `fderiv ℝ (newtonianField d ρ)`** (`d ≥ 2`,
`0 < R₁ ≤ R₂`): `‖D(E_d[ρ])(x)‖ ≤ C (L R₁ + (1 + log(R₂ / R₁)) M_∞ + R₂⁻ᵈ ∫ |ρ|)`. -/
theorem norm_fderiv_newtonianField_le_split {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > (0 : ℝ), ∀ {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M_inf L R₁ R₂ : ℝ},
      0 < R₁ → R₁ ≤ R₂ → Differentiable ℝ ρ → Integrable ρ →
      (∀ y, |ρ y| ≤ M_inf) → (∀ y, ‖fderiv ℝ ρ y‖ ≤ L) → ∀ x : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (newtonianField d ρ) x‖ ≤
          C * (L * R₁ + (1 + Real.log (R₂ / R₁)) * M_inf + R₂ ^ (-(d : ℝ)) * ∫ y, |ρ y|) := by
  have := nontrivial_E (d := d) (by omega)
  set cd : ℝ := ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹
  have hcd : 0 < cd := inv_mul_unitBall_pos (by omega)
  have hω : 0 < volume.real (ball (0 : E d) 1) := TauCeti.volume_real_unitBall_pos d
  obtain ⟨C_near, hCn_pos, hnear_far⟩ := norm_fderiv_glasseyFarKernel_le hd
  set C₁ : ℝ := C_near * volume.real (ball (0 : E d) 1)
  set C : ℝ := 1 + C₁ + ((d : ℝ) + 1) * (1 + cd)
  refine ⟨C, by positivity, fun {ρ M_inf L R₁ R₂} hR₁ hR₁₂ hρ_diff hρ_int hM hL x ↦ ?_⟩
  have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ hR₁₂
  have hM0 : 0 ≤ M_inf := (abs_nonneg (ρ 0)).trans (hM 0)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hlog0 : 0 ≤ Real.log (R₂ / R₁) := Real.log_nonneg ((one_le_div hR₁).mpr hR₁₂)
  obtain ⟨hfar_out, hK_bdd⟩ := hnear_far hR₁
  set F : E d → ℝ := fun y ↦ ‖ρ y • fderiv ℝ (glasseyFarKernel d R₁) (x - y)‖
  have hF_int : Integrable F := (integrable_smul_fderiv_glasseyFarKernel hd hρ_int hR₁ x).norm
  set S₁ : Set (E d) := closedBall x R₁; set S₂ : Set (E d) := closedBall x R₂ \ closedBall x R₁
  set S₃ : Set (E d) := (closedBall x R₂)ᶜ
  have hS₂ : MeasurableSet S₂ := measurableSet_closedBall.diff measurableSet_closedBall
  have hsplit_int : ∫ y, F y = (∫ y in S₁, F y) + (∫ y in S₂, F y) + (∫ y in S₃, F y) := by
    rw [← setIntegral_univ, ← union_compl_self (S₁ ∪ S₂),
      setIntegral_union disjoint_compl_right (measurableSet_closedBall.union hS₂).compl
        hF_int.integrableOn hF_int.integrableOn,
      show (S₁ ∪ S₂)ᶜ = S₃ by rw [union_sdiff_cancel (closedBall_subset_closedBall hR₁₂)],
      setIntegral_union disjoint_sdiff_self_right hS₂ hF_int.integrableOn hF_int.integrableOn]
  have hI₁ : ∫ y in S₁, F y ≤ C₁ * M_inf := by
    refine (setIntegral_mono_on hF_int.integrableOn
      (integrableOn_const (C := M_inf * (C_near * R₁ ^ (-(d : ℝ)))) measure_closedBall_lt_top.ne)
      measurableSet_closedBall fun y _ ↦ (norm_smul _ _).trans_le
        (by rw [Real.norm_eq_abs]; exact mul_le_mul (hM y) (hK_bdd (x - y)) (norm_nonneg _) hM0)
      ).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def,
      Measure.addHaar_closedBall_eq_addHaar_ball volume x R₁, ← Measure.real_def,
      volume.addHaar_real_ball_of_pos x hR₁, finrank_euclideanSpace_fin, ← Real.rpow_natCast]
    calc (R₁ ^ (d : ℝ) * volume.real (ball (0 : E d) 1)) * (M_inf * (C_near * R₁ ^ (-(d : ℝ))))
        = C₁ * M_inf * (R₁ ^ (d : ℝ) * R₁ ^ (-(d : ℝ))) := by dsimp [C₁]; ring
      _ = C₁ * M_inf := by rw [← Real.rpow_add hR₁, add_neg_cancel, Real.rpow_zero, mul_one]
  have hI₂ : ∫ y in S₂, F y ≤ ((d : ℝ) + 1) * Real.log (R₂ / R₁) * M_inf := by
    rcases hR₁₂.eq_or_lt with rfl | hR_lt; · simp [S₂, div_self hR₁.ne']
    have hr_int : IntegrableOn (fun y : E d ↦ ‖x - y‖ ^ (-(d : ℝ))) S₂ := by
      by_contra hni
      have hpos : 0 < (d : ℝ) * volume.real (ball (0 : E d) 1) * Real.log (R₂ / R₁) :=
        mul_pos (inv_pos.mp hcd) (Real.log_pos ((one_lt_div hR₁).mpr hR_lt))
      linarith [integral_undef hni, setIntegral_annulus_sub_rpow_neg_dim hd hR₁ hR_lt.le x]
    set c₂ : ℝ := ((d : ℝ) + 1) * cd * M_inf
    refine (setIntegral_mono_on hF_int.integrableOn (hr_int.const_mul c₂) hS₂ fun y hy ↦ ?_
      ).trans_eq ?_
    · have hgt : R₁ < ‖x - y‖ := by
        simpa [S₂, mem_closedBall, dist_eq_norm, norm_sub_rev] using hy.2
      dsimp [F]; rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hM y) (hfar_out (x - y) hgt) (norm_nonneg _) hM0).trans_eq
        (by dsimp [c₂]; ring)
    · rw [integral_const_mul, setIntegral_annulus_sub_rpow_neg_dim hd hR₁ hR_lt.le x]
      dsimp [c₂]; rw [show ((d : ℝ) + 1) * cd * M_inf *
          ((d : ℝ) * volume.real (ball (0 : E d) 1) * Real.log (R₂ / R₁)) =
        (cd * ((d : ℝ) * volume.real (ball (0 : E d) 1))) *
          (((d : ℝ) + 1) * Real.log (R₂ / R₁) * M_inf) by ring,
        inv_mul_cancel₀ (inv_pos.mp hcd).ne', one_mul]
  have hI₃ : ∫ y in S₃, F y ≤ ((d : ℝ) + 1) * cd * (R₂ ^ (-(d : ℝ)) * ∫ y, |ρ y|) := by
    have hρ_abs : Integrable (fun y : E d ↦ |ρ y|) := by simpa [Real.norm_eq_abs] using hρ_int.norm
    refine (setIntegral_mono_on hF_int.integrableOn
      (hρ_abs.const_mul (((d : ℝ) + 1) * cd * R₂ ^ (-(d : ℝ)))).integrableOn
      measurableSet_closedBall.compl fun y hy ↦ ?_).trans ?_
    · have hgt₂ : R₂ < ‖x - y‖ := by simpa [S₃, mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
      have hrpow := Real.rpow_le_rpow_of_nonpos hR₂ hgt₂.le (by linarith : -(d : ℝ) ≤ 0)
      dsimp [F]; rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ((hfar_out (x - y) (lt_of_le_of_lt hR₁₂ hgt₂)).trans
        (mul_le_mul_of_nonneg_left hrpow (by positivity))) (abs_nonneg _)).trans_eq (by ring)
    · rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hρ_abs (ae_of_all _ fun _ ↦ abs_nonneg _))
        (Real.rpow_nonneg hR₂.le _)) (by positivity)
  have hfar_le := (norm_integral_le_of_norm_le hF_int (ae_of_all _ fun _ ↦ le_rfl)).trans
    (hsplit_int ▸ add_le_add (add_le_add hI₁ hI₂) hI₃)
  rw [(hasFDerivAt_newtonianField_split hd hρ_diff hρ_int hM hL hR₁ x).fderiv]
  refine (norm_add_le _ _).trans ((add_le_add (norm_near_glassey_integral_le hd hL hR₁ x)
    hfar_le).trans ?_)
  have hC1 : 0 < C₁ := by positivity
  have hT₃ : 0 ≤ R₂ ^ (-(d : ℝ)) * ∫ y, |ρ y| := mul_nonneg (Real.rpow_nonneg hR₂.le _)
    (integral_nonneg (μ := volume) fun y : E d ↦ abs_nonneg (ρ y))
  have := mul_le_mul_of_nonneg_right (show 1 ≤ C by dsimp [C]; nlinarith) (mul_nonneg hL0 hR₁.le)
  have := mul_le_mul_of_nonneg_right (show C₁ ≤ C by dsimp [C]; nlinarith) hM0
  have := mul_le_mul_of_nonneg_right (show (d : ℝ) + 1 ≤ C by dsimp [C]; nlinarith)
    (mul_nonneg hlog0 hM0)
  have := mul_le_mul_of_nonneg_right (show ((d : ℝ) + 1) * cd ≤ C by dsimp [C]; nlinarith) hT₃
  linarith

/-- **Scale-invariant Glassey / Beale--Kato--Majda logarithmic gradient bound** (`d ≥ 2`). -/
theorem norm_fderiv_newtonianField_le_log_scaleInvariant {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > (0 : ℝ), ∀ {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M_inf L : ℝ},
      0 ≤ M₁ → 0 < M_inf → 0 < L → Differentiable ℝ ρ → Integrable ρ →
      (∫ y, |ρ y|) ≤ M₁ → (∀ y, |ρ y| ≤ M_inf) → (∀ y, ‖fderiv ℝ ρ y‖ ≤ L) →
      ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (newtonianField d ρ) x‖ ≤
        C * (1 + max 0 (Real.log (L * M₁ ^ ((1 : ℝ) / d) / M_inf ^ (((d : ℝ) + 1) / d)))) *
          M_inf := by
  obtain ⟨C₀, hC₀, hsplit⟩ := norm_fderiv_newtonianField_le_split hd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨3 * C₀, by positivity, fun {ρ M₁ M_inf L} hM₁ hMinf hL hρ_diff hρ_int h1 hM hL_bdd x ↦ ?_⟩
  rcases hM₁.eq_or_lt with rfl | hM₁_pos
  · have hae : (fun y ↦ |ρ y|) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hρ_int.norm).mp
        (le_antisymm h1 (integral_nonneg fun _ ↦ abs_nonneg _))
    rw [show newtonianField d ρ = 0 from funext fun z ↦
      integral_eq_zero_of_ae (hae.mono fun y hy ↦ by simp [abs_eq_zero.mp hy]), fderiv_zero]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (add_nonneg zero_le_one (le_max_left _ _)))
      hMinf.le
  · set R₂ : ℝ := (M₁ / M_inf) ^ ((1 : ℝ) / d)
    have hR₂ : 0 < R₂ := Real.rpow_pos_of_pos (div_pos hM₁_pos hMinf) _
    have hR₂_int : R₂ ^ (-(d : ℝ)) * ∫ y, |ρ y| ≤ M_inf := by
      refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hR₂.le _)).trans_eq ?_
      dsimp [R₂]; rw [← Real.rpow_mul (div_pos hM₁_pos hMinf).le,
        show ((1 : ℝ) / d) * -(d : ℝ) = -1 by field_simp [hd_pos.ne'], Real.rpow_neg_one, inv_div]
      field_simp [hM₁_pos.ne']
    have hratio_eq : R₂ / (M_inf / L) =
        L * M₁ ^ ((1 : ℝ) / d) / M_inf ^ (((d : ℝ) + 1) / d) := by
      dsimp [R₂]; rw [div_div_eq_mul_div, mul_comm _ L, Real.div_rpow hM₁_pos.le hMinf.le,
        mul_div_assoc', div_div, ← Real.rpow_add_one hMinf.ne',
        show (1 : ℝ) / d + 1 = ((d : ℝ) + 1) / d by field_simp [hd_pos.ne']; ring]
    set M_log : ℝ := max 0 (Real.log (L * M₁ ^ ((1 : ℝ) / d) / M_inf ^ (((d : ℝ) + 1) / d)))
    have hmax0 : 0 ≤ M_log := le_max_left _ _
    by_cases hR : M_inf / L ≤ R₂
    · refine (hsplit (div_pos hMinf hL) hR hρ_diff hρ_int hM hL_bdd x).trans ?_
      have hLR₁ : L * (M_inf / L) = M_inf := by field_simp [hL.ne']
      have hlog_le : Real.log (R₂ / (M_inf / L)) ≤ M_log := hratio_eq ▸ le_max_right _ _
      rw [show 3 * C₀ * (1 + M_log) * M_inf = C₀ * (3 * (1 + M_log) * M_inf) by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hC₀.le
    · have hLR₂ : L * R₂ ≤ M_inf := by rw [mul_comm, ← le_div_iff₀ hL]; exact (not_le.mp hR).le
      refine (hsplit hR₂ le_rfl hρ_diff hρ_int hM hL_bdd x).trans ?_
      rw [div_self hR₂.ne', Real.log_one, add_zero, one_mul,
        show 3 * C₀ * (1 + M_log) * M_inf = C₀ * (3 * (1 + M_log) * M_inf) by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hC₀.le

/-- **Glassey / Beale--Kato--Majda logarithmic gradient bound** (`d ≥ 2`). -/
theorem norm_fderiv_newtonianField_le_log {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > (0 : ℝ), ∀ {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M_inf L : ℝ},
      0 ≤ M₁ → 0 < M_inf → 0 < L → Differentiable ℝ ρ → Integrable ρ →
      (∫ y, |ρ y|) ≤ M₁ → (∀ y, |ρ y| ≤ M_inf) → (∀ y, ‖fderiv ℝ ρ y‖ ≤ L) →
      ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (newtonianField d ρ) x‖ ≤
        C * (1 + M₁ + max 0 (Real.log (L / M_inf ^ (((d : ℝ) + 1) / d)))) * M_inf := by
  obtain ⟨C, hC, hscale⟩ := norm_fderiv_newtonianField_le_log_scaleInvariant hd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  refine ⟨C, hC, fun {ρ M₁ M_inf L} hM₁ hMinf hL hρ_diff hρ_int h1 hM hL_bdd x ↦
    (hscale hM₁ hMinf hL hρ_diff hρ_int h1 hM hL_bdd x).trans ?_⟩
  set A : ℝ := L / M_inf ^ (((d : ℝ) + 1) / d); have hA : 0 < A := by positivity
  have hlog : max 0 (Real.log (L * M₁ ^ ((1 : ℝ) / d) / M_inf ^ (((d : ℝ) + 1) / d))) ≤
      M₁ + max 0 (Real.log A) := by
    rw [show L * M₁ ^ ((1 : ℝ) / d) / M_inf ^ (((d : ℝ) + 1) / d) = A * M₁ ^ ((1 : ℝ) / d) by
      dsimp [A]; ring]
    refine max_le (by linarith [le_max_left 0 (Real.log A)]) ?_
    rcases hM₁.eq_or_lt with rfl | hM₁_pos
    · rw [Real.zero_rpow (by positivity), mul_zero, Real.log_zero, zero_add]; exact le_max_left _ _
    · rw [Real.log_mul hA.ne' (by positivity), Real.log_rpow hM₁_pos]
      have hlogM : (1 : ℝ) / d * Real.log M₁ ≤ M₁ := by
        rcases le_or_gt M₁ 1 with hle | hgt
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (Real.log_nonpos hM₁_pos.le hle)).trans hM₁_pos.le
        · exact (mul_le_of_le_one_left (Real.log_nonneg hgt.le)
            (div_le_one_of_le₀ hd1 hd_pos.le)).trans
            ((Real.log_le_sub_one_of_pos hM₁_pos).trans (by linarith))
      linarith [le_max_right 0 (Real.log A)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC.le) hMinf.le

end LogarithmicGradientBound

/-! ### 4. Pointwise Divergence and Whole-Space Integration by Parts -/

section DivergenceAndIntegrationByParts

private lemma sum_inner_fderiv_newtonianForceKernel_eq_zero {d : ℕ} {z : E d} (hz : z ≠ 0) :
    ∑ i : Fin d, ⟪fderiv ℝ (newtonianForceKernel d) z (EuclideanSpace.single i 1),
      EuclideanSpace.single i 1⟫ = 0 := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ; have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpow : ‖z‖ ^ (-(d : ℝ) - 2) * ‖z‖ ^ 2 = ‖z‖ ^ (-(d : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_add hzn]; ring_nf
  have hbi (i : Fin d) : ⟪b i, b i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  have hterm (i : Fin d) : ⟪fderiv ℝ (newtonianForceKernel d) z (EuclideanSpace.single i 1),
      EuclideanSpace.single i 1⟫ = ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ *
        (‖z‖ ^ (-(d : ℝ)) * ⟪b i, b i⟫ -
          (d : ℝ) * ‖z‖ ^ (-(d : ℝ) - 2) * (⟪z, b i⟫ * ⟪b i, z⟫)) := by
    rw [(hasFDerivAt_newtonianForceKernel hz).fderiv, ← EuclideanSpace.basisFun_apply]
    simp only [b, smul_apply, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left, inner_add_left,
      RCLike.conj_to_real, smul_eq_mul]; rw [real_inner_comm (b i) z]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    b.sum_inner_mul_inner z z, real_inner_self_eq_norm_sq z, hbi]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [mul_assoc (d : ℝ), hpow]; ring

private lemma sum_inner_fderiv_glasseyFarKernel_one {d : ℕ} (u : E d) :
    ∑ i : Fin d, ⟪fderiv ℝ (glasseyFarKernel d 1) u (EuclideanSpace.single i 1),
      EuclideanSpace.single i 1⟫ = -fderiv ℝ (glasseyBump d) u (newtonianForceKernel d u) := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hterm (i : Fin d) : ⟪fderiv ℝ (glasseyFarKernel d 1) u (EuclideanSpace.single i 1),
      EuclideanSpace.single i 1⟫ = (1 - (glasseyBump d) u) *
        ⟪fderiv ℝ (newtonianForceKernel d) u (EuclideanSpace.single i 1),
          EuclideanSpace.single i 1⟫ -
        fderiv ℝ (glasseyBump d) u (b i) * ⟪b i, newtonianForceKernel d u⟫ := by
    rw [(hasFDerivAt_glasseyFarKernel_one u).fderiv]; simp only [b, EuclideanSpace.basisFun_apply,
      sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real]; rw [real_inner_comm (newtonianForceKernel d u)]
  have h1 : (1 - (glasseyBump d) u) * ∑ i : Fin d,
      ⟪fderiv ℝ (newtonianForceKernel d) u (EuclideanSpace.single i 1),
        EuclideanSpace.single i 1⟫ = 0 := by
    rcases eq_or_ne u 0 with rfl | hu; · rw [glasseyBump_zero d, sub_self, zero_mul]
    · rw [sum_inner_fderiv_newtonianForceKernel_eq_zero hu, mul_zero]
  have h2 : ∑ i : Fin d, fderiv ℝ (glasseyBump d) u (b i) * ⟪b i, newtonianForceKernel d u⟫ =
      fderiv ℝ (glasseyBump d) u (newtonianForceKernel d u) := by
    conv_rhs => rw [← b.sum_repr' (newtonianForceKernel d u), map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, zero_sub]

private lemma integral_neg_fderiv_glasseyBump_newtonianForceKernel {d : ℕ} (hd : 2 ≤ d) :
    ∫ u : E d, -fderiv ℝ (glasseyBump d) u (newtonianForceKernel d u) = 1 := by
  have := nontrivial_E (d := d) (by omega)
  have hne := (inv_pos.mp (inv_mul_unitBall_pos (d := d) (by omega))).ne'
  have hcongr : (fun u : E d ↦ -fderiv ℝ (glasseyBump d) u (newtonianForceKernel d u)) =
      fun u ↦ -((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ *
        (‖u‖ ^ (-(Module.finrank ℝ (E d) : ℝ)) * fderiv ℝ (glasseyBump d) u u) := funext fun u ↦ by
    rw [newtonianForceKernel_def, finrank_euclideanSpace_fin, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]; ring
  rw [hcongr, integral_const_mul, TauCeti.integral_norm_rpow_neg_finrank_mul_fderiv_apply_self
    (μ := volume) (glasseyBump d).contDiff (glasseyBump d).hasCompactSupport,
    finrank_euclideanSpace_fin, glasseyBump_zero d, neg_mul, mul_one, mul_neg, neg_neg,
    inv_mul_cancel₀ hne]

/-- **Pointwise divergence identity `div(E_d[ρ]) = ρ`** (`d ≥ 2`):
`∑ i : Fin d, ⟪D(E_d[ρ])(x)(e_i), e_i⟫ = ρ(x)`. -/
theorem sum_inner_fderiv_newtonianField_eq {d : ℕ} (hd : 2 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_diff : Differentiable ℝ ρ) (hρ_int : Integrable ρ)
    {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf) (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, ⟪fderiv ℝ (newtonianField d ρ) x (EuclideanSpace.single i 1),
      EuclideanSpace.single i 1⟫ = ρ x := by
  let trCLM : (E d →L[ℝ] E d) →L[ℝ] ℝ := ∑ i : Fin d,
    (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (E d) (EuclideanSpace.single i (1 : ℝ)))
  have htr_apply (T : E d →L[ℝ] E d) :
      trCLM T = ∑ i : Fin d, ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫ := by
    simp only [trCLM, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply]; exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
  rw [← htr_apply (fderiv ℝ (newtonianField d ρ) x)]
  set ψ : E d → ℝ := fun u ↦ -fderiv ℝ (glasseyBump d) u (newtonianForceKernel d u)
  have hψ_eq (u : E d) : trCLM (fderiv ℝ (glasseyFarKernel d 1) u) = ψ u := by
    rw [htr_apply, sum_inner_fderiv_glasseyFarKernel_one u]
  have hψ_int : Integrable ψ volume := by
    by_contra hni
    linarith [integral_undef hni, integral_neg_fderiv_glasseyBump_newtonianForceKernel hd]
  let R : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hR_pos (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hR_tendsto : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let nearSeq : ℕ → ℝ := fun n ↦ trCLM (∫ z : E d, (fderiv ℝ ρ (x - z)).smulRight
    (glasseyCutoff d (R n) z • newtonianForceKernel d z))
  let farSeq : ℕ → ℝ := fun n ↦ ∫ u : E d, ρ (x - R n • u) * ψ u
  have hsplit_n (n : ℕ) : trCLM (fderiv ℝ (newtonianField d ρ) x) = nearSeq n + farSeq n := by
    have hR₁ := hR_pos n
    rw [(hasFDerivAt_newtonianField_split hd hρ_diff hρ_int hM hL hR₁ x).fderiv, map_add]; congr 1
    rw [← trCLM.integral_comp_comm (integrable_smul_fderiv_glasseyFarKernel hd hρ_int hR₁ x),
      ← integral_sub_left_eq_self
        (fun y : E d ↦ trCLM (ρ y • fderiv ℝ (glasseyFarKernel d (R n)) (x - y))) volume x]
    have hscale := Measure.integral_comp_smul_of_nonneg volume
      (fun z : E d ↦ trCLM (ρ (x - z) • fderiv ℝ (glasseyFarKernel d (R n)) z)) (R n) (hR := hR₁.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hscale
    rw [show (∫ z : E d, (fun y ↦ trCLM (ρ y • fderiv ℝ (glasseyFarKernel d (R n)) (x - y)))
          (x - z)) = ∫ z : E d, trCLM (ρ (x - z) • fderiv ℝ (glasseyFarKernel d (R n)) z) from
        integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [sub_sub_cancel]),
      show (∫ z : E d, trCLM (ρ (x - z) • fderiv ℝ (glasseyFarKernel d (R n)) z)) = R n ^ d *
          ∫ u : E d, trCLM (ρ (x - R n • u) • fderiv ℝ (glasseyFarKernel d (R n)) (R n • u)) by
        rw [hscale, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hR₁.ne'), one_mul],
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
    rw [(hasFDerivAt_glasseyFarKernel_scale hR₁ (R n • u)).fderiv, inv_smul_smul₀ hR₁.ne' u,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, hψ_eq u]
    calc R n ^ d * (ρ (x - R n • u) * (R n ^ (-(d : ℝ)) * ψ u))
        = (R n ^ d * R n ^ (-(d : ℝ))) * (ρ (x - R n • u) * ψ u) := by ring
      _ = ρ (x - R n • u) * ψ u := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hR₁, add_neg_cancel, Real.rpow_zero, one_mul]
  have hnear_lim : Tendsto nearSeq atTop (𝓝 0) := squeeze_zero_norm
    (fun n ↦ (trCLM.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      (norm_near_glassey_integral_le hd hL (hR_pos n) x) (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm)) (by simpa [mul_zero] using hR_tendsto.const_mul (‖trCLM‖ * L))
  have hfar_lim : Tendsto farSeq atTop (𝓝 (ρ x)) := by
    have hdct : Tendsto farSeq atTop (𝓝 (∫ u : E d, ρ x * ψ u)) :=
      tendsto_integral_filter_of_dominated_convergence (fun u ↦ M_inf * ‖ψ u‖)
        (Eventually.of_forall fun n ↦ ((hρ_diff.continuous.comp (continuous_const.sub
          (continuous_const_smul (R n)))).aestronglyMeasurable.mul hψ_int.aestronglyMeasurable))
        (Eventually.of_forall fun n ↦ ae_of_all _ fun u ↦ by
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
        (hψ_int.norm.const_mul M_inf) (ae_of_all _ fun u ↦ ((hρ_diff.continuous.tendsto x).comp
          (by simpa using tendsto_const_nhds.sub (hR_tendsto.smul_const u))).mul tendsto_const_nhds)
    rwa [integral_const_mul, integral_neg_fderiv_glasseyBump_newtonianForceKernel hd,
      mul_one] at hdct
  have hconst_lim :
      Tendsto (fun _ : ℕ ↦ trCLM (fderiv ℝ (newtonianField d ρ) x)) atTop (𝓝 (ρ x)) := by
    simpa [funext hsplit_n, zero_add] using hnear_lim.add hfar_lim
  exact tendsto_const_nhds_iff.mp hconst_lim

/-- Coordinate-free trace form of `div(E_d[ρ]) = ρ` (`d ≥ 2`). -/
theorem trace_fderiv_newtonianField_eq {d : ℕ} (hd : 2 ≤ d)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_diff : Differentiable ℝ ρ) (hρ_int : Integrable ρ)
    {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf) (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L)
    (x : EuclideanSpace ℝ (Fin d)) : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (newtonianField d ρ) x).toLinearMap = ρ x := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  exact (Finset.sum_congr rfl fun i _ ↦ by
    rw [EuclideanSpace.basisFun_apply, real_inner_comm]; rfl).trans
    (sum_inner_fderiv_newtonianField_eq hd hρ_diff hρ_int hM hL x)

/-- **Whole-space integration by parts against `newtonianField`** (`d ≥ 2`):
`∫ y, ⟪newtonianField d ρ y, gradient φ y⟫ = -∫ y, ρ y * φ y`. -/
theorem integral_inner_newtonianField_gradient_eq_neg_integral_mul {d : ℕ} (hd : 2 ≤ d)
    {ρ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_diff : Differentiable ℝ ρ) (hρ_int : Integrable ρ)
    {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf) (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L)
    (hφ_diff : Differentiable ℝ φ) (hφ_int : Integrable φ)
    (hφ'_int : Integrable (fun y ↦ ‖fderiv ℝ φ y‖)) :
    ∫ y, ⟪newtonianField d ρ y, gradient φ y⟫ = -∫ y, ρ y * φ y := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hE_diff := differentiable_newtonianField hd hρ_diff hρ_int hM hL
  have hρInf : MemLp ρ ⊤ volume := memLp_top_of_bound hρ_int.aestronglyMeasurable M_inf
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y)
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, ∀ y, ‖newtonianField d ρ y‖ ≤ B₀ :=
    ⟨_, norm_newtonianField_le_L1_mul_Linfty hd (memLp_one_iff_integrable.mpr hρ_int) hρInf⟩
  obtain ⟨C₁, _, hsplit⟩ := norm_fderiv_newtonianField_le_split hd
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, ∀ y, ‖fderiv ℝ (newtonianField d ρ) y‖ ≤ B₁ :=
    ⟨_, hsplit one_pos le_rfl hρ_diff hρ_int hM hL⟩
  let f : Fin d → E d → ℝ := fun i y ↦ innerSL ℝ (b i) (newtonianField d ρ y)
  have hf_fderiv (i : Fin d) (y : E d) :
      HasFDerivAt (f i) ((innerSL ℝ (b i)).comp (fderiv ℝ (newtonianField d ρ) y)) y :=
    (innerSL ℝ (b i)).hasFDerivAt.comp y (hE_diff y).hasFDerivAt
  have hf'_apply (i : Fin d) (y v : E d) :
      fderiv ℝ (f i) y v = ⟪fderiv ℝ (newtonianField d ρ) y v, b i⟫ := by
    rw [(hf_fderiv i y).fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_comm]
  have hf_bdd (i : Fin d) (y : E d) : ‖f i y‖ ≤ B₀ := by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (b i) (newtonianField d ρ y)).trans
      (by rw [b.orthonormal.1 i, one_mul]; exact hB₀ y)
  have hf'_bdd (i : Fin d) (y : E d) : ‖fderiv ℝ (f i) y (b i)‖ ≤ B₁ := by
    rw [Real.norm_eq_abs, hf'_apply]; refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 i, mul_one]; exact ((fderiv ℝ (newtonianField d ρ) y).le_opNorm (b i)
      ).trans (by rw [b.orthonormal.1 i, mul_one]; exact hB₁ y)
  have hf_meas (i : Fin d) : AEStronglyMeasurable (f i) volume :=
    (continuous_const.inner hE_diff.continuous).aestronglyMeasurable
  have hf'g_int (i : Fin d) : Integrable (fun y ↦ fderiv ℝ (f i) y (b i) * φ y) :=
    hφ_int.bdd_mul (((ContinuousLinearMap.apply ℝ ℝ (b i)).measurable.comp
      (measurable_fderiv ℝ (f i))).aestronglyMeasurable) (ae_of_all _ (hf'_bdd i))
  have hfg'_int (i : Fin d) : Integrable (fun y ↦ f i y * fderiv ℝ φ y (b i)) :=
    (hφ'_int.mono' (((ContinuousLinearMap.apply ℝ ℝ (b i)).measurable.comp
      (measurable_fderiv ℝ φ)).aestronglyMeasurable) (ae_of_all _ fun y ↦ by
        simpa [b.orthonormal.1 i] using (fderiv ℝ φ y).le_opNorm (b i))
    ).bdd_mul (hf_meas i) (ae_of_all _ (hf_bdd i))
  have hfg_int (i : Fin d) : Integrable (fun y ↦ f i y * φ y) :=
    hφ_int.bdd_mul (hf_meas i) (ae_of_all _ (hf_bdd i))
  have hlhs : (fun y : E d ↦ ⟪newtonianField d ρ y, gradient φ y⟫) =
      fun y ↦ ∑ i : Fin d, f i y * fderiv ℝ φ y (b i) := funext fun y ↦ by
    rw [← b.sum_inner_mul_inner (newtonianField d ρ y) (gradient φ y)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [f]; rw [innerSL_apply_apply, real_inner_comm (b i),
        real_inner_comm (gradient φ y) (b i), gradient, InnerProductSpace.toDual_symm_apply]
  have hrhs : (fun y : E d ↦ ρ y * φ y) =
      fun y ↦ ∑ i : Fin d, fderiv ℝ (f i) y (b i) * φ y := funext fun y ↦ by
    rw [← Finset.sum_mul, ← sum_inner_fderiv_newtonianField_eq hd hρ_diff hρ_int hM hL y]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hf'_apply, show b i = EuclideanSpace.single i 1 from
        EuclideanSpace.basisFun_apply (Fin d) ℝ i]
  rw [hlhs, integral_finsetSum Finset.univ (fun i _ ↦ hfg'_int i), hrhs,
    integral_finsetSum Finset.univ (fun i _ ↦ hf'g_int i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hf'g_int i) (hfg'_int i) (hfg_int i) (fun y _ ↦ (hf_fderiv i y).differentiableAt)
    (fun y _ ↦ hφ_diff y)

end DivergenceAndIntegrationByParts

/-! ### 5. Non-Vacuity and Scaling-Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness for `newtonianField` in dimension `d ≥ 2`**:
`ρ = 1_{B_1(0)} ∈ L¹(ℝ^d) ∩ L^∞(ℝ^d)` generates `newtonianField d ρ (2 e₀) ≠ 0`. -/
private theorem newtonianField_indicator_unitBall_witness {d : ℕ} (hd : 2 ≤ d) :
    let ρ : EuclideanSpace ℝ (Fin d) → ℝ :=
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℝ))
    MemLp ρ 1 volume ∧ MemLp ρ ⊤ volume ∧
      newtonianField d ρ (EuclideanSpace.single ⟨0, by omega⟩ 2) ≠ 0 := by
  intro ρ; have hcd := inv_mul_unitBall_pos (d := d) (by omega)
  have hmem (q : ℝ≥0∞) : MemLp ρ q volume := memLp_indicator_const q
    measurableSet_ball.nullMeasurableSet (1 : ℝ) (Or.inr measure_ball_lt_top.ne)
  refine ⟨hmem 1, hmem ⊤, fun hzero ↦ ?_⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  set x₀ : E d := EuclideanSpace.single i₀ 2; set e₀ : E d := EuclideanSpace.single i₀ 1
  have hx2 : ‖x₀‖ = 2 := by rw [PiLp.norm_single]; norm_num
  have he1 : ‖e₀‖ = 1 := by rw [PiLp.norm_single]; norm_num
  have hM (y : E d) : |ρ y| ≤ 1 := by by_cases hy : y ∈ ball (0 : E d) 1 <;> simp [ρ, hy]
  have hint := integrable_smul_newtonianForceKernel hd (memLp_one_iff_integrable.mp (hmem 1)) hM x₀
  let g : E d → ℝ := fun y ↦ ⟪e₀, ρ y • newtonianForceKernel d (x₀ - y)⟫
  have hg_pos : ∀ y ∈ ball (0 : E d) 1, 0 < g y := fun y hy ↦ by
    have hy1 : ‖y‖ < 1 := by simpa [mem_ball] using hy
    have hye : |⟪e₀, y⟫| ≤ 1 := (abs_real_inner_le_norm e₀ y).trans (by rw [he1, one_mul]; linarith)
    have hge1 : 1 ≤ ⟪e₀, x₀ - y⟫ := by
      rw [inner_sub_right, show ⟪e₀, x₀⟫ = 2 by simp [x₀, e₀, EuclideanSpace.inner_single_left]]
      linarith [(abs_le.mp hye).2]
    dsimp only [g, ρ]; rw [Set.indicator_of_mem hy, one_smul, newtonianForceKernel_def,
      inner_smul_right, inner_smul_right]
    exact mul_pos hcd (mul_pos (Real.rpow_pos_of_pos (by linarith [norm_sub_norm_le x₀ y]) _)
      (by linarith))
  have hg_nn : 0 ≤ g := fun y ↦ by
    by_cases hy : y ∈ ball (0 : E d) 1; · exact (hg_pos y hy).le
    · simp [g, ρ, Set.indicator_of_notMem hy]
  have hpos : 0 < ∫ y, g y := (integral_pos_iff_support_of_nonneg hg_nn
    ((innerSL ℝ e₀).integrable_comp hint)).mpr ((measure_ball_pos volume (0 : E d)
      one_pos).trans_le (measure_mono fun y hy ↦ (hg_pos y hy).ne'))
  exact hpos.ne' (by rw [show ∫ y, g y = ⟪e₀, newtonianField d ρ x₀⟫ from integral_inner hint e₀,
    hzero, inner_zero_right])

/-- **Dilation covariance of `newtonianField`** (`0 < r`). -/
theorem newtonianField_comp_smul {d : ℕ} {r : ℝ} (hr : 0 < r)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    newtonianField d (fun y ↦ ρ (r • y)) x = r⁻¹ • newtonianField d ρ (r • x) := by
  have hker (y : E d) : newtonianForceKernel d (x - y) =
      r⁻¹ ^ (1 - (d : ℝ)) • newtonianForceKernel d (r • x - r • y) := by
    rw [show x - y = r⁻¹ • (r • x - r • y) by
      rw [smul_sub, inv_smul_smul₀ hr.ne', inv_smul_smul₀ hr.ne'],
      newtonianForceKernel_smul (inv_pos.mpr hr)]
  simp_rw [newtonianField_def, hker, smul_comm (ρ _), integral_smul]
  have hhaar := Measure.integral_comp_smul_of_nonneg volume
    (fun z : E d ↦ ρ z • newtonianForceKernel d (r • x - z)) r (hR := hr.le)
  rw [finrank_euclideanSpace_fin] at hhaar; rw [hhaar, smul_smul]; congr 1
  rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_natCast, ← Real.rpow_neg hr.le,
    ← Real.rpow_add hr, ← Real.rpow_neg_one]; congr 1; ring

/-- **Scaling-sharpness witness for the $L^p \cap L^q \to L^\infty$ Newtonian field bound**. -/
private theorem newtonianField_exponent_sharpness_witness {d : ℕ} (hd : 2 ≤ d) {p q θ : ℝ}
    (hp1 : 1 ≤ p) (hpd : p < d) (hdq : (d : ℝ) < q) (hbound : ∃ C > (0 : ℝ),
      ∀ (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
        MemLp ρ (ENNReal.ofReal p) volume → MemLp ρ (ENNReal.ofReal q) volume →
          ‖newtonianField d ρ x‖ ≤ C * (eLpNorm ρ (ENNReal.ofReal p) volume).toReal ^ θ *
            (eLpNorm ρ (ENNReal.ofReal q) volume).toReal ^ (1 - θ)) :
    θ = p * (q - d) / (d * (q - p)) := by
  obtain ⟨C, hC, hC_bdd⟩ := hbound
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hqp : 0 < q - p := by linarith
  let ρ₀ : E d → ℝ := (ball (0 : E d) 1).indicator (fun _ ↦ (1 : ℝ))
  let x₀ : E d := EuclideanSpace.single ⟨0, by omega⟩ 2
  have hw := newtonianField_indicator_unitBall_witness hd
  have hE0_pos : 0 < ‖newtonianField d ρ₀ x₀‖ := norm_pos_iff.mpr hw.2.2
  have hmem₀ (s : ℝ) : MemLp ρ₀ (ENNReal.ofReal s) volume := memLp_indicator_const _
    measurableSet_ball.nullMeasurableSet (1 : ℝ) (Or.inr measure_ball_lt_top.ne)
  have hnorm_pos {s : ℝ} (hs : 0 < s) : 0 < (eLpNorm ρ₀ (ENNReal.ofReal s) volume).toReal :=
    ENNReal.toReal_pos (fun h0 ↦ hw.2.2 (newtonianField_eq_zero_of_eLpNorm_eq_zero
      (ENNReal.ofReal_pos.mpr hs).ne' h0 x₀)) (hmem₀ s).eLpNorm_ne_top
  have hdil_lp {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
      MemLp (fun y : E d ↦ ρ₀ (r • y)) (ENNReal.ofReal s) volume ∧
        (eLpNorm (fun y : E d ↦ ρ₀ (r • y)) (ENNReal.ofReal s) volume).toReal =
          r ^ (-(d : ℝ) / s) * (eLpNorm ρ₀ (ENNReal.ofReal s) volume).toReal := by
    have hlp := Measure.eLpNorm_comp_inv_smul (μ := volume) ρ₀ (inv_ne_zero hr.ne')
      (ENNReal.ofReal s)
    rw [show (fun x : E d ↦ ρ₀ (r⁻¹⁻¹ • x)) = fun y ↦ ρ₀ (r • y) by simp,
      finrank_euclideanSpace_fin, ENNReal.toReal_ofReal hs.le, abs_inv, abs_of_pos hr,
      Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← neg_div] at hlp
    exact ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hs)).mpr
        (hlp ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hmem₀ s).eLpNorm_lt_top),
      by rw [hlp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]⟩
  set Ap : ℝ := (eLpNorm ρ₀ (ENNReal.ofReal p) volume).toReal; have hAp : 0 < Ap := hnorm_pos hp0
  set Aq : ℝ := (eLpNorm ρ₀ (ENNReal.ofReal q) volume).toReal; have hAq : 0 < Aq := hnorm_pos hq0
  set K : ℝ := C * Ap ^ θ * Aq ^ (1 - θ) / ‖newtonianField d ρ₀ x₀‖
  have hK : 0 < K := by positivity
  set γ : ℝ := 1 - (d : ℝ) / p * θ - (d : ℝ) / q * (1 - θ)
  have hscale_ineq (r : ℝ) (hr : 0 < r) : 1 ≤ K * r ^ γ := by
    obtain ⟨hmp, hvp⟩ := hdil_lp hr hp0; obtain ⟨hmq, hvq⟩ := hdil_lp hr hq0
    have h1 := hC_bdd (fun y ↦ ρ₀ (r • y)) (r⁻¹ • x₀) hmp hmq
    rw [newtonianField_comp_smul hr ρ₀ (r⁻¹ • x₀), smul_inv_smul₀ hr.ne' x₀, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hr, hvp, hvq, Real.mul_rpow (by positivity) hAp.le,
      Real.mul_rpow (by positivity) hAq.le, ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hr.le
    rw [← mul_assoc r r⁻¹, mul_inv_cancel₀ hr.ne', one_mul,
      show r * (C * (r ^ (-(d : ℝ) / p * θ) * Ap ^ θ) *
        (r ^ (-(d : ℝ) / q * (1 - θ)) * Aq ^ (1 - θ))) = (C * Ap ^ θ * Aq ^ (1 - θ)) *
          (r ^ (1 : ℝ) * r ^ (-(d : ℝ) / p * θ) * r ^ (-(d : ℝ) / q * (1 - θ))) by
        rw [Real.rpow_one]; ring, ← Real.rpow_add hr, ← Real.rpow_add hr,
      show (1 : ℝ) + -(d : ℝ) / p * θ + -(d : ℝ) / q * (1 - θ) = γ by dsimp [γ]; ring] at hmul
    rwa [show K * r ^ γ = (C * Ap ^ θ * Aq ^ (1 - θ)) * r ^ γ / ‖newtonianField d ρ₀ x₀‖ by
      dsimp [K]; ring, one_le_div hE0_pos]
  have hγ0 : γ = 0 := by
    by_contra hγ; set r : ℝ := (2 * K) ^ (-γ⁻¹)
    have hrγ : K * r ^ γ = 1 / 2 := by
      dsimp [r]; rw [← Real.rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ hγ,
        Real.rpow_neg_one]; field_simp [hK.ne']
    linarith [hscale_ineq r (Real.rpow_pos_of_pos (by positivity) _)]
  have h0 : (1 - (d : ℝ) / p * θ - (d : ℝ) / q * (1 - θ)) * (p * q) = 0 := by
    rw [show 1 - (d : ℝ) / p * θ - (d : ℝ) / q * (1 - θ) = γ from rfl, hγ0, zero_mul]
  field_simp [hp0.ne', hq0.ne'] at h0; rw [eq_div_iff (mul_ne_zero hd_pos.ne' hqp.ne')]; linarith

end Witnesses

end KineticTransport
