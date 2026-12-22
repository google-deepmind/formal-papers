/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import PaperLib.Analysis.Real.DiniDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Hessian
public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
public import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure

import PaperLib.Analysis.ODE.BihariOsgood
import PaperLib.Analysis.ODE.Halanay
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Three-Dimensional Coulomb Force Field Estimates and Dini–Grönwall Inequalities

Reusable (under standard Lean axioms) analytical estimates for the 3D Coulomb force field on
`EuclideanSpace ℝ (Fin 3)` together with power-root and Dini-derivative Grönwall inequalities
arising in kinetic transport and Vlasov–Poisson theory:

1. **3D Coulomb kernel and field**: `coulombForceKernel z = (4π)⁻¹ ‖z‖⁻³ z` and
   `coulombField ρ x = ∫ y, ρ y • coulombForceKernel (x - y)`.
2. **Hardy–Littlewood–Sobolev $L^s \to L^{3s/(3-s)}$ estimate** (`1 < s < 3`).
3. **Pointwise $L^\infty$ Coulomb field bounds**: $L^1 \cap L^p$ ($p > 3$), $L^1 \cap L^\infty$,
   and $L^2 \cap L^\infty$ splitting and scale-invariant interpolation estimates.
4. **Logarithmic gradient-kernel bound**: Calderón–Zygmund kernel `coulombHessianKernel`, zero
   spherical-annulus cancellation, and Beale–Kato–Majda / Schaeffer logarithmic bound on
   `coulombFieldGradOp` for bounded Lipschitz densities in $L^1 \cap W^{1,\infty}(\mathbb{R}^3)$.
5. **Power-root and Dini-derivative Grönwall inequalities**: sublinear power-root integral bound
   (`0 < θ < 1`) and linear/logarithmic `Real.upperRightDini` Grönwall inequalities.
6. **Non-vacuity and sharpness witnesses**: unit-ball density witness for `coulombField` and
   exact equality witnesses for linear and logarithmic Dini Grönwall bounds.

## Main declarations

* `KineticTransport.coulombForceKernel`, `KineticTransport.coulombField`,
  `KineticTransport.exists_eLpNorm_coulombField_le`
* `KineticTransport.enorm_coulombField_le_L1_add_Lp`,
  `KineticTransport.norm_coulombField_le_L1_add_Lp`,
  `KineticTransport.enorm_coulombField_le_L1_mul_Lp`,
  `KineticTransport.enorm_coulombField_le_L1_mul_Linfty`,
  `KineticTransport.norm_coulombField_le_L1_mul_Linfty`,
  `KineticTransport.enorm_coulombField_le_L2_mul_Linfty`,
  `KineticTransport.norm_coulombField_le_L2_mul_Linfty`
* `KineticTransport.coulombHessianKernel`,
  `KineticTransport.integral_sphere_coulombHessianKernel_eq_zero`,
  `KineticTransport.setIntegral_coulombHessianKernel_annulus_eq_zero`,
  `KineticTransport.coulombFieldGradOp`, `KineticTransport.abs_coulombFieldGradOp_le_split`,
  `KineticTransport.abs_coulombFieldGradOp_le_log`
* `KineticTransport.rpow_one_sub_le_of_le_add_integral_rpow_add_mul`,
  `KineticTransport.le_mul_exp_of_upperRightDini_le_linear`,
  `KineticTransport.log_le_mul_exp_of_upperRightDini_le_mul_log`,
  `KineticTransport.le_rpow_exp_of_upperRightDini_le_mul_log`
* `KineticTransport.coulombField_indicator_unitBall_witness`,
  `KineticTransport.linear_dini_gronwall_equality_witness`,
  `KineticTransport.log_dini_gronwall_equality_witness`
-/

@[expose] public section

noncomputable section

namespace KineticTransport

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Three-Dimensional Coulomb Force Kernel and Operator -/

section CoulombKernel

/-- The 3D Coulomb force kernel `K(z) = (4π)⁻¹ ‖z‖⁻³ z` on `EuclideanSpace ℝ (Fin 3)`. -/
def coulombForceKernel (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (4 * Real.pi)⁻¹ • (‖z‖ ^ (-3 : ℝ)) • z

theorem coulombForceKernel_def (z : EuclideanSpace ℝ (Fin 3)) :
    coulombForceKernel z = (4 * Real.pi)⁻¹ • (‖z‖ ^ (-3 : ℝ)) • z := rfl

@[simp, grind =]
theorem coulombForceKernel_zero : coulombForceKernel 0 = 0 := by simp [coulombForceKernel_def]

@[simp, grind =]
theorem coulombForceKernel_neg (z : EuclideanSpace ℝ (Fin 3)) :
    coulombForceKernel (-z) = -coulombForceKernel z := by simp [coulombForceKernel_def]

/-- Exact Euclidean norm `‖K(z)‖ = (4π)⁻¹ ‖z‖⁻²` for every `z : ℝ³` (including `z = 0`). -/
@[simp, grind =]
theorem norm_coulombForceKernel (z : EuclideanSpace ℝ (Fin 3)) :
    ‖coulombForceKernel z‖ = (4 * Real.pi)⁻¹ * ‖z‖ ^ (-2 : ℝ) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [coulombForceKernel_def, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 4 * Real.pi)),
      Real.norm_of_nonneg (Real.rpow_nonneg hzn.le _)]
    congr 1; rw [show (-2 : ℝ) = (-3 : ℝ) + 1 by norm_num, Real.rpow_add hzn, Real.rpow_one]

/-- Inverse-square formula `‖coulombForceKernel z‖ = (4π)⁻¹ / ‖z‖²`. -/
theorem norm_coulombForceKernel_eq_div_sq (z : EuclideanSpace ℝ (Fin 3)) :
    ‖coulombForceKernel z‖ = (4 * Real.pi)⁻¹ / ‖z‖ ^ 2 := by
  rw [norm_coulombForceKernel, div_eq_mul_inv, Real.rpow_neg (norm_nonneg z), Real.rpow_two]

/-- The 3D Coulomb force kernel `coulombForceKernel` is Borel measurable. -/
theorem measurable_coulombForceKernel : Measurable coulombForceKernel := by
  rw [show coulombForceKernel = fun z : E3 ↦ (4 * Real.pi)⁻¹ • (‖z‖ ^ (-3 : ℝ)) • z from
    funext coulombForceKernel_def]; fun_prop

/-- The 3D Coulomb force field `E(x) = (4π)⁻¹ ∫_{ℝ³} ρ(y) (x - y) / ‖x - y‖³ dy`. -/
def coulombField (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∫ y, ρ y • coulombForceKernel (x - y)

theorem coulombField_def (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    coulombField ρ x = ∫ y, ρ y • coulombForceKernel (x - y) := rfl

@[simp, grind =]
theorem coulombField_zero (x : EuclideanSpace ℝ (Fin 3)) : coulombField (fun _ ↦ 0) x = 0 := by
  simp [coulombField_def]

@[simp]
theorem coulombField_const_mul (c : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    coulombField (fun y ↦ c * ρ y) x = c • coulombField ρ x := by
  simp_rw [coulombField_def, mul_smul, integral_smul]

/-- Linearity of `coulombField` under addition of integrable source densities at `x`. -/
theorem coulombField_add {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h₁ : Integrable (fun y ↦ ρ₁ y • coulombForceKernel (x - y)))
    (h₂ : Integrable (fun y ↦ ρ₂ y • coulombForceKernel (x - y))) :
    coulombField (fun y ↦ ρ₁ y + ρ₂ y) x = coulombField ρ₁ x + coulombField ρ₂ x := by
  simp_rw [coulombField_def, add_smul]; exact integral_add h₁ h₂

/-- Pointwise domination of `‖coulombField ρ x‖ₑ` by the order-`1` Riesz potential. -/
theorem enorm_coulombField_le_rieszPotential (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖coulombField ρ x‖ₑ ≤
      ENNReal.ofReal (4 * Real.pi)⁻¹ * TauCeti.rieszPotential volume 1 ρ x := by
  rw [coulombField_def, TauCeti.rieszPotential_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  rw [eNorm_smul, finrank_euclideanSpace_fin, show (1 : ℝ) - (3 : ℕ) = -2 by norm_num,
    show ‖coulombForceKernel (x - y)‖ₑ =
      ENNReal.ofReal (4 * Real.pi)⁻¹ * ENNReal.ofReal (‖x - y‖ ^ (-2 : ℝ)) by
      rw [← ofReal_norm, norm_coulombForceKernel, ENNReal.ofReal_mul (by positivity)],
    mul_left_comm, mul_comm ‖ρ y‖ₑ]
  gcongr
  rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0), ENNReal.ofReal_zero]; exact zero_le
  · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]

/-- Pointwise Bochner-integral norm bound `‖coulombField ρ x‖ ≤ (4π)⁻¹ ∫ |ρ(y)| / ‖x - y‖² dy`. -/
theorem norm_coulombField_le_integral_abs_div_sq {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hint : Integrable (fun y ↦ |ρ y| / ‖x - y‖ ^ 2)) :
    ‖coulombField ρ x‖ ≤ (4 * Real.pi)⁻¹ * ∫ y, |ρ y| / ‖x - y‖ ^ 2 := by
  rw [coulombField_def, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul _) (ae_of_all _ fun y ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, norm_coulombForceKernel_eq_div_sq]; ring_nf; exact le_rfl

/-- Pointwise extended-norm bound via `∫⁻ ‖x - y‖ₑ⁻² ‖ρ(y)‖ₑ dy`, requiring no integrability. -/
theorem enorm_coulombField_le_lintegral (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖coulombField ρ x‖ₑ ≤
      ENNReal.ofReal (4 * Real.pi)⁻¹ * ∫⁻ y, ‖x - y‖ₑ ^ (-2 : ℝ) * ‖ρ y‖ₑ := by
  simpa only [TauCeti.rieszPotential_def, finrank_euclideanSpace_fin,
    show (1 : ℝ) - (3 : ℕ) = -2 by norm_num] using enorm_coulombField_le_rieszPotential ρ x

private lemma volume_real_unitBall_E3 : volume.real (ball (0 : E3) 1) = 4 * Real.pi / 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
  simp only [one_pow, ENNReal.ofReal_one, one_mul]; rw [ENNReal.toReal_ofReal (by positivity)]; ring

private lemma integral_norm_sub_rpow_ball_E3 {s R : ℝ} (hs : -3 < s) (hR : 0 ≤ R) (x : E3) :
    ∫ y in ball x R, ‖x - y‖ ^ s = 4 * Real.pi * (R ^ (3 + s) / (3 + s)) := by
  have h := TauCeti.integral_norm_sub_rpow_ball (E := E3) (mu := volume)
    (s := s) (by simpa [finrank_euclideanSpace_fin] using hs) hR x
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat, volume_real_unitBall_E3] at h; rw [h]; ring

private lemma setLIntegral_closedBall_enorm_sub_rpow_E3 {s R : ℝ} (hs : -3 < s) (hR : 0 ≤ R)
    (x : E3) :
    ∫⁻ y in closedBall x R, ‖x - y‖ₑ ^ s =
      ENNReal.ofReal (4 * Real.pi * (R ^ (3 + s) / (3 + s))) := by
  have h := TauCeti.setLIntegral_closedBall_enorm_sub_rpow (E := E3) (mu := volume)
    (s := s) (by simpa [finrank_euclideanSpace_fin] using hs) hR x
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat, volume_real_unitBall_E3] at h
  rw [h]; congr 1; ring

private lemma integral_radial_rpow_E3 {s : ℝ} {I : Set ℝ} {S : Set E3}
    (hS : MeasurableSet S) (hI : MeasurableSet I) (hmem : ∀ z : E3, z ∈ S ↔ ‖z‖ ∈ I) :
    ∫ z in S, ‖z‖ ^ s = 4 * Real.pi * ∫ r in Ioi (0 : ℝ) ∩ I, r ^ (2 + s) := by
  let f : ℝ → ℝ := I.indicator (fun r ↦ r ^ s)
  have hnorm : S.indicator (fun z : E3 ↦ ‖z‖ ^ s) = fun z ↦ f ‖z‖ := funext fun z ↦ by
    dsimp only [f]; by_cases h : z ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem z).mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hmem z).mpr h)]
  rw [← integral_indicator hS, hnorm, integral_fun_norm_addHaar (volume : Measure E3) f]
  have heq : EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E3 - 1) • f r)
      (I.indicator (fun r ↦ r ^ (2 + s))) (Ioi 0) := fun r hr ↦ by
    simp only [f, finrank_euclideanSpace_fin, smul_eq_mul, Set.indicator]
    split_ifs with h
    · rw [show (3 : ℕ) - 1 = 2 by rfl, ← Real.rpow_natCast, ← Real.rpow_add hr, Nat.cast_ofNat]
    · simp
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator hI,
    finrank_euclideanSpace_fin, volume_real_unitBall_E3]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]; ring

private lemma coulombField_eq_zero_of_eLpNorm_eq_zero {ρ : E3 → ℝ} {p : ℝ≥0∞}
    (hp : p ≠ 0) (h0 : eLpNorm ρ p volume = 0) (x : E3) : coulombField ρ x = 0 :=
  integral_eq_zero_of_ae (((eLpNorm_eq_zero_iff hp).mp h0).mono fun y hy ↦ by simp [hy])

/-- Optimizes `a R^α B + b R^(-β) A` (`α, β > 0`) at `R = (A/B)^(1/(α+β))`. -/
private lemma ennreal_coulomb_optimize_bound {ρ : E3 → ℝ} {x : E3} {pA pB : ℝ≥0∞}
    {a b α β : ℝ} (hpA : pA ≠ 0) (hpB : pB ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β)
    (hsplit : ∀ R : ℝ, 0 < R →
      ‖coulombField ρ x‖ₑ ≤
        ENNReal.ofReal (a * R ^ α) * eLpNorm ρ pB volume +
          ENNReal.ofReal (b * R ^ (-β)) * eLpNorm ρ pA volume) :
    ‖coulombField ρ x‖ₑ ≤
      ENNReal.ofReal (a + b) *
        eLpNorm ρ pA volume ^ (α / (α + β)) * eLpNorm ρ pB volume ^ (β / (α + β)) := by
  set A := eLpNorm ρ pA volume
  set B := eLpNorm ρ pB volume
  have hαβ : 0 < α + β := by linarith
  rcases eq_or_ne A 0 with hA0 | hA0
  · simp [coulombField_eq_zero_of_eLpNorm_eq_zero hpA hA0 x]
  rcases eq_or_ne B 0 with hB0 | hB0
  · simp [coulombField_eq_zero_of_eLpNorm_eq_zero hpB hB0 x]
  rcases eq_or_ne A ⊤ with hAt | hAt
  · rw [hAt, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top (by positivity),
      ENNReal.top_mul (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hB0) (by positivity)).ne']
    exact le_top
  rcases eq_or_ne B ⊤ with hBt | hBt
  · rw [hBt, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top (mul_ne_zero (by positivity)
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hA0) (by positivity)).ne')]; exact le_top
  have hAr : 0 < A.toReal := ENNReal.toReal_pos hA0 hAt
  have hBr : 0 < B.toReal := ENNReal.toReal_pos hB0 hBt
  set R : ℝ := (A.toReal / B.toReal) ^ ((α + β)⁻¹)
  have h1 : R ^ α * B.toReal = A.toReal ^ (α / (α + β)) * B.toReal ^ (β / (α + β)) := by
    rw [show R ^ α = A.toReal ^ (α / (α + β)) / B.toReal ^ (α / (α + β)) by
        dsimp [R]
        rw [← Real.rpow_mul (by positivity), inv_mul_eq_div, Real.div_rpow hAr.le hBr.le],
      show A.toReal ^ (α / (α + β)) / B.toReal ^ (α / (α + β)) * B.toReal =
        A.toReal ^ (α / (α + β)) * (B.toReal / B.toReal ^ (α / (α + β))) by ring,
      ← Real.rpow_one_sub' hBr.le (sub_ne_zero.mpr (ne_of_gt ((div_lt_one hαβ).mpr (by linarith))))]
    congr 2; field_simp [hαβ.ne']; ring
  have h2 : R ^ (-β) * A.toReal = A.toReal ^ (α / (α + β)) * B.toReal ^ (β / (α + β)) := by
    rw [show R ^ (-β) = B.toReal ^ (β / (α + β)) / A.toReal ^ (β / (α + β)) by
        dsimp [R]; rw [← Real.rpow_mul (by positivity), mul_neg, inv_mul_eq_div,
          Real.rpow_neg (by positivity), Real.div_rpow hAr.le hBr.le, inv_div],
      show B.toReal ^ (β / (α + β)) / A.toReal ^ (β / (α + β)) * A.toReal =
        (A.toReal / A.toReal ^ (β / (α + β))) * B.toReal ^ (β / (α + β)) by ring,
      ← Real.rpow_one_sub' hAr.le (sub_ne_zero.mpr (ne_of_gt ((div_lt_one hαβ).mpr (by linarith))))]
    congr 2; field_simp [hαβ.ne']; ring
  refine (hsplit R (by positivity)).trans_eq ?_
  have hprod : ENNReal.ofReal (A.toReal ^ (α / (α + β)) * B.toReal ^ (β / (α + β))) =
      A ^ (α / (α + β)) * B ^ (β / (α + β)) := by
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hAr.le (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg hBr.le (by positivity),
      ENNReal.ofReal_toReal hAt, ENNReal.ofReal_toReal hBt]
  conv_lhs =>
    rw [← ENNReal.ofReal_toReal hBt, ← ENNReal.ofReal_toReal hAt,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      mul_assoc a, h1, mul_assoc b, h2, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← add_mul, ENNReal.ofReal_mul (by positivity), hprod, ← mul_assoc]

end CoulombKernel

/-! ### 2. Hardy–Littlewood–Sobolev $L^s \to L^{3s/(3-s)}$ Estimate -/

section HLS

/-- **Hardy–Littlewood–Sobolev estimate for the 3D Coulomb field** (`1 < s < 3`). -/
theorem exists_eLpNorm_coulombField_le {s : ℝ} (hs1 : 1 < s) (hs3 : s < 3) :
    ∃ C > (0 : ℝ), ∀ ρ : EuclideanSpace ℝ (Fin 3) → ℝ,
      eLpNorm (coulombField ρ) (ENNReal.ofReal (3 * s / (3 - s))) volume ≤
        ENNReal.ofReal C * eLpNorm ρ (ENNReal.ofReal s) volume := by
  have hs0 : 0 < s := by linarith
  have h3s : 0 < 3 - s := by linarith
  let p : ℝ≥0 := ⟨s, hs0.le⟩
  let q : ℝ≥0 := ⟨3 * s / (3 - s), by positivity⟩
  have hq0 : (0 : ℝ≥0∞) < q := by exact_mod_cast (show (0 : ℝ) < 3 * s / (3 - s) by positivity)
  have hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - (1 : ℝ) / Module.finrank ℝ E3 := by
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat]
    change (3 * s / (3 - s))⁻¹ = s⁻¹ - 1 / 3; field_simp [hs0.ne', h3s.ne']
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (E := E3) (F := ℝ)
    volume (α := 1) one_pos (by exact_mod_cast hs1 : (1 : ℝ≥0) < p) hpq
  refine ⟨(4 * Real.pi)⁻¹ * (C₀ : ℝ) + 1, by positivity, fun ρ ↦ ?_⟩
  rw [show ENNReal.ofReal s = (p : ℝ≥0∞) by rw [← ENNReal.ofReal_coe_nnreal]; rfl,
    show ENNReal.ofReal (3 * s / (3 - s)) = (q : ℝ≥0∞) by rw [← ENNReal.ofReal_coe_nnreal]; rfl]
  by_cases hρ : AEStronglyMeasurable ρ volume
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hρ, ENNReal.mul_top (by positivity)]; exact le_top
  have hE_meas : AEStronglyMeasurable (coulombField ρ) volume :=
    AEStronglyMeasurable.integral_prod_right'
      (f := fun z : E3 × E3 ↦ ρ z.2 • coulombForceKernel (z.1 - z.2))
      (hρ.comp_snd.smul (measurable_coulombForceKernel.comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
  have hC_le : ENNReal.ofReal (4 * Real.pi)⁻¹ * (C₀ : ℝ≥0∞) ≤
      ENNReal.ofReal ((4 * Real.pi)⁻¹ * (C₀ : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc
    eLpNorm (coulombField ρ) q volume
        ≤ eLpNorm (fun x ↦ ENNReal.ofReal (4 * Real.pi)⁻¹ *
            TauCeti.rieszPotential volume 1 ρ x) q volume :=
          eLpNorm_mono_eNorm hE_meas fun x ↦ by
            rw [eNorm_eq_self]; exact enorm_coulombField_le_rieszPotential ρ x
    _ = ENNReal.ofReal (4 * Real.pi)⁻¹ * eLpNorm (TauCeti.rieszPotential volume 1 ρ) q volume :=
          eLpNorm_const_mul_ennreal_of_pos hq0
    _ ≤ ENNReal.ofReal (4 * Real.pi)⁻¹ * ((C₀ : ℝ≥0∞) * eLpNorm ρ p volume) := by
          gcongr; exact hC₀ ρ
    _ = (ENNReal.ofReal (4 * Real.pi)⁻¹ * (C₀ : ℝ≥0∞)) * eLpNorm ρ p volume := by ring
    _ ≤ ENNReal.ofReal ((4 * Real.pi)⁻¹ * (C₀ : ℝ) + 1) * eLpNorm ρ p volume := by gcongr

end HLS

/-! ### 3. Pointwise $L^\infty$ Coulomb Field Splitting Bounds -/

section PointwiseBounds

private lemma enorm_coulombField_split_of_bounds {ρ : E3 → ℝ} {x : E3} {R : ℝ} {U V : ℝ≥0∞}
    (hU : ∫⁻ y in closedBall x R, ‖x - y‖ₑ ^ (-2 : ℝ) * ‖ρ y‖ₑ ≤ U)
    (hV : ∫⁻ y in (closedBall x R)ᶜ, ‖x - y‖ₑ ^ (-2 : ℝ) * ‖ρ y‖ₑ ≤ V) :
    ‖coulombField ρ x‖ₑ ≤ ENNReal.ofReal (4 * Real.pi)⁻¹ * (U + V) := by
  refine (enorm_coulombField_le_lintegral ρ x).trans ?_
  rw [← setLIntegral_univ, ← union_compl_self (closedBall x R),
    lintegral_union measurableSet_closedBall.compl disjoint_compl_right]
  gcongr

private lemma setLIntegral_compl_coulomb_le_L1 (ρ : E3 → ℝ) (x : E3) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in (closedBall x R)ᶜ, ‖x - y‖ₑ ^ (-2 : ℝ) * ‖ρ y‖ₑ ≤
      ENNReal.ofReal (R ^ (-2 : ℝ)) * eLpNorm ρ 1 volume := by
  by_cases hρ : AEStronglyMeasurable ρ volume
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hρ, ENNReal.mul_top (by positivity)]; exact le_top
  rw [eLpNorm_one_eq_lintegral_eNorm hρ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_closedBall.compl fun y hy ↦ ?_).trans
    (setLIntegral_le_lintegral _ _)
  have hgt : R < ‖x - y‖ := by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
  gcongr; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hR.trans hgt)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hR hgt.le (by norm_num))

private lemma setLIntegral_closedBall_coulomb_le_Lp {p : ℝ} (hp : 3 < p)
    {ρ : E3 → ℝ} (x : E3) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in closedBall x R, ‖x - y‖ₑ ^ (-2 : ℝ) * ‖ρ y‖ₑ ≤
      ENNReal.ofReal ((4 * Real.pi * (p - 1) / (p - 3)) ^ ((p - 1) / p) * R ^ ((p - 3) / p)) *
        eLpNorm ρ (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp3 : 0 < p - 3 := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  by_cases hρ : AEStronglyMeasurable ρ volume
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hρ, ENNReal.mul_top (by positivity)]; exact le_top
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨by linarith, by
    dsimp [q]; field_simp [hp0.ne', hpm1.ne']; ring⟩
  have h2q : -3 < -2 * q := by
    have : 2 * q < 3 := by dsimp [q]; rw [mul_div_assoc', div_lt_iff₀ hpm1]; linarith
    linarith
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (closedBall x R)) hpq.symm
    (by fun_prop : AEMeasurable (fun y : E3 ↦ ‖x - y‖ₑ ^ (-2 : ℝ)) _) hρ.eNorm.restrict
  have hk_int : (∫⁻ y in closedBall x R, (‖x - y‖ₑ ^ (-2 : ℝ)) ^ q) ^ (1 / q) =
      ENNReal.ofReal ((4 * Real.pi * (p - 1) / (p - 3)) ^ ((p - 1) / p) * R ^ ((p - 3) / p)) := by
    rw [show (fun y : E3 ↦ (‖x - y‖ₑ ^ (-2 : ℝ)) ^ q) = fun y ↦ ‖x - y‖ₑ ^ (-2 * q) by
        ext y; rw [← ENNReal.rpow_mul],
      setLIntegral_closedBall_enorm_sub_rpow_E3 h2q hR.le x,
      show 3 + -2 * q = (p - 3) / (p - 1) by dsimp [q]; field_simp [hpm1.ne']; ring,
      show 1 / q = (p - 1) / p by dsimp [q]; field_simp [hp0.ne', hpm1.ne'],
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    congr 1; rw [show 4 * Real.pi * (R ^ ((p - 3) / (p - 1)) / ((p - 3) / (p - 1))) =
        (4 * Real.pi * (p - 1) / (p - 3)) * R ^ ((p - 3) / (p - 1)) by
        field_simp [hp3.ne', hpm1.ne'],
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR.le]
    congr 2; field_simp [hp0.ne', hpm1.ne']
  have hρ_int : (∫⁻ y in closedBall x R, ‖ρ y‖ₑ ^ p) ^ (1 / p) ≤
      eLpNorm ρ (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hρ, ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
  exact hholder.trans (by rw [hk_int]; gcongr)

/-- **Radius-splitting pointwise $L^1$–$L^p$ Coulomb field estimate ($p > 3$).** -/
theorem enorm_coulombField_le_split_L1_Lp {p : ℝ} (hp : 3 < p) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    ‖coulombField ρ x‖ₑ ≤
      ENNReal.ofReal (4 * Real.pi)⁻¹ *
        (ENNReal.ofReal ((4 * Real.pi * (p - 1) / (p - 3)) ^ ((p - 1) / p) *
            R ^ ((p - 3) / p)) * eLpNorm ρ (ENNReal.ofReal p) volume +
          ENNReal.ofReal (R ^ (-2 : ℝ)) * eLpNorm ρ 1 volume) :=
  enorm_coulombField_split_of_bounds
    (setLIntegral_closedBall_coulomb_le_Lp hp x hR) (setLIntegral_compl_coulomb_le_L1 ρ x hR)

/-- **Additive $L^1 + L^p$ ($p > 3$) pointwise bound for the 3D Coulomb field.** -/
theorem enorm_coulombField_le_L1_add_Lp {p : ℝ} (hp : 3 < p) :
    ∃ C > (0 : ℝ), ∀ (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      ‖coulombField ρ x‖ₑ ≤
        ENNReal.ofReal C * (eLpNorm ρ 1 volume + eLpNorm ρ (ENNReal.ofReal p) volume) := by
  have hp3 : 0 < p - 3 := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  set A : ℝ := (4 * Real.pi * (p - 1) / (p - 3)) ^ ((p - 1) / p)
  refine ⟨(4 * Real.pi)⁻¹ * max A 1, by positivity, fun ρ x ↦ ?_⟩
  have hsplit := enorm_coulombField_le_split_L1_Lp hp ρ x one_pos
  simp only [Real.one_rpow, mul_one] at hsplit
  refine hsplit.trans ?_
  rw [ENNReal.ofReal_mul (by positivity), add_comm (eLpNorm ρ 1 volume),
    mul_assoc (ENNReal.ofReal (4 * Real.pi)⁻¹), mul_add (ENNReal.ofReal (max A 1))]
  gcongr; exacts [le_max_left A 1, le_max_right A 1]

/-- Real-valued additive $L^1 + L^p$ ($p > 3$) bound for the 3D Coulomb field. -/
theorem norm_coulombField_le_L1_add_Lp {p : ℝ} (hp : 3 < p) :
    ∃ C > (0 : ℝ), ∀ (ρ : EuclideanSpace ℝ (Fin 3) → ℝ),
      MemLp ρ 1 volume → MemLp ρ (ENNReal.ofReal p) volume →
        ∀ x : EuclideanSpace ℝ (Fin 3),
          ‖coulombField ρ x‖ ≤
            C * ((eLpNorm ρ 1 volume).toReal + (eLpNorm ρ (ENNReal.ofReal p) volume).toReal) := by
  obtain ⟨C, hC, hbound⟩ := enorm_coulombField_le_L1_add_Lp hp
  refine ⟨C, hC, fun ρ h1 hp_mem x ↦ ?_⟩
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨h1.eLpNorm_ne_top, hp_mem.eLpNorm_ne_top⟩)) (hbound ρ x)
  rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le,
    ENNReal.toReal_add h1.eLpNorm_ne_top hp_mem.eLpNorm_ne_top] at hreal

/-- **Scale-invariant $L^1$–$L^p$ ($p > 3$) interpolation bound for the 3D Coulomb field.** -/
theorem enorm_coulombField_le_L1_mul_Lp {p : ℝ} (hp : 3 < p) :
    ∃ C > (0 : ℝ), ∀ (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      ‖coulombField ρ x‖ₑ ≤
        ENNReal.ofReal C *
          eLpNorm ρ 1 volume ^ ((p - 3) / (3 * (p - 1))) *
          eLpNorm ρ (ENNReal.ofReal p) volume ^ (2 * p / (3 * (p - 1))) := by
  have hp0 : 0 < p := by linarith
  have hp3 : 0 < p - 3 := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  set a : ℝ := (4 * Real.pi)⁻¹ * (4 * Real.pi * (p - 1) / (p - 3)) ^ ((p - 1) / p)
  refine ⟨a + (4 * Real.pi)⁻¹, by positivity, fun ρ x ↦ ?_⟩
  have hbound := ennreal_coulomb_optimize_bound (ρ := ρ) (x := x) (pA := 1) (pB := ENNReal.ofReal p)
    (a := a) (b := (4 * Real.pi)⁻¹) (α := (p - 3) / p) (β := 2)
    one_ne_zero (ENNReal.ofReal_pos.mpr hp0).ne' (by positivity) (by positivity)
    (by positivity) two_pos fun R hR ↦
      (enorm_coulombField_le_split_L1_Lp hp ρ x hR).trans_eq (by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]; congr 2; dsimp [a]; rw [← mul_assoc])
  rwa [show (p - 3) / p / ((p - 3) / p + 2) = (p - 3) / (3 * (p - 1)) by
        field_simp [hp0.ne', hpm1.ne']; ring,
      show 2 / ((p - 3) / p + 2) = 2 * p / (3 * (p - 1)) by
        field_simp [hp0.ne', hpm1.ne']; ring] at hbound

private lemma setLIntegral_closedBall_coulomb_le_Linfty (ρ : E3 → ℝ) (x : E3)
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in closedBall x R, ‖x - y‖ₑ ^ (-2 : ℝ) * ‖ρ y‖ₑ ≤
      ENNReal.ofReal (4 * Real.pi * R) * eLpNorm ρ ⊤ volume := by
  by_cases hρ : AEStronglyMeasurable ρ volume
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hρ, ENNReal.mul_top (by positivity)]; exact le_top
  rw [eLpNorm_exponent_top hρ]
  calc ∫⁻ y in closedBall x R, ‖x - y‖ₑ ^ (-2 : ℝ) * ‖ρ y‖ₑ
      ≤ ∫⁻ y in closedBall x R, ‖x - y‖ₑ ^ (-2 : ℝ) * eLpNormEssSup ρ volume :=
        lintegral_mono_ae <|
          (ae_restrict_of_ae (ae_le_eLpNormEssSup (f := ρ) (μ := volume))).mono fun y hy ↦ by
            gcongr
    _ = ENNReal.ofReal (4 * Real.pi * R) * eLpNormEssSup ρ volume := by
        rw [lintegral_mul_const _ (by fun_prop),
          setLIntegral_closedBall_enorm_sub_rpow_E3 (by norm_num) hR.le x]
        congr 2; norm_num

/-- **Pointwise $L^1$–$L^\infty$ splitting bound for the 3D Coulomb field.** -/
theorem enorm_coulombField_le_split_L1_Linfty (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    ‖coulombField ρ x‖ₑ ≤
      ENNReal.ofReal R * eLpNorm ρ ⊤ volume +
        ENNReal.ofReal ((4 * Real.pi)⁻¹ * R ^ (-2 : ℝ)) * eLpNorm ρ 1 volume :=
  (enorm_coulombField_split_of_bounds (setLIntegral_closedBall_coulomb_le_Linfty ρ x hR)
    (setLIntegral_compl_coulomb_le_L1 ρ x hR)).trans_eq (by
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]; congr 2; field_simp [Real.pi_ne_zero])

/-- **Scale-invariant $L^1 \cap L^\infty$ Coulomb field bound.** -/
theorem enorm_coulombField_le_L1_mul_Linfty (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖coulombField ρ x‖ₑ ≤
      ENNReal.ofReal (1 + (4 * Real.pi)⁻¹) *
        eLpNorm ρ 1 volume ^ ((1 : ℝ) / 3) * eLpNorm ρ ⊤ volume ^ ((2 : ℝ) / 3) := by
  simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using
    ennreal_coulomb_optimize_bound (ρ := ρ) (x := x) (pA := 1) (pB := ⊤)
      (a := 1) (b := (4 * Real.pi)⁻¹) (α := 1) (β := 2)
      one_ne_zero ENNReal.top_ne_zero one_pos (by positivity) one_pos two_pos fun R hR ↦ by
        simpa only [one_mul, Real.rpow_one] using enorm_coulombField_le_split_L1_Linfty ρ x hR

private lemma setLIntegral_compl_coulomb_le_L2 (ρ : E3 → ℝ) (x : E3) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in (closedBall x R)ᶜ, ‖x - y‖ₑ ^ (-2 : ℝ) * ‖ρ y‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (4 * Real.pi) * R ^ (-(1 : ℝ) / 2)) * eLpNorm ρ 2 volume := by
  by_cases hρ : AEStronglyMeasurable ρ volume
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hρ, ENNReal.mul_top (by positivity)]; exact le_top
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (closedBall x R)ᶜ)
    (by rw [Real.holderConjugate_iff]; norm_num : (2 : ℝ).HolderConjugate 2)
    (by fun_prop : AEMeasurable (fun y : E3 ↦ ‖x - y‖ₑ ^ (-2 : ℝ)) _) hρ.eNorm.restrict
  have hk_int : ∫⁻ y in (closedBall x R)ᶜ, (‖x - y‖ₑ ^ (-2 : ℝ)) ^ (2 : ℝ) =
      ENNReal.ofReal (4 * Real.pi / R) := by
    rw [show (fun y : E3 ↦ (‖x - y‖ₑ ^ (-2 : ℝ)) ^ (2 : ℝ)) = fun y ↦ ‖x - y‖ₑ ^ (-4 : ℝ) by
        ext y; rw [← ENNReal.rpow_mul]; norm_num,
      show ∫⁻ y in (closedBall x R)ᶜ, ‖x - y‖ₑ ^ (-4 : ℝ) =
          ∫⁻ z in (closedBall (0 : E3) R)ᶜ, ‖z‖ₑ ^ (-4 : ℝ) by
        rw [← (MeasureTheory.measurePreserving_add_right (volume : Measure E3) x
          ).setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight x).measurableEmbedding,
          show (fun z : E3 ↦ z + x) ⁻¹' (closedBall x R)ᶜ = (closedBall (0 : E3) R)ᶜ by
            ext z; simp [mem_closedBall]]
        exact setLIntegral_congr_fun measurableSet_closedBall.compl fun z _ ↦ by simp [eNorm_neg]]
    have hint : IntegrableOn (fun z : E3 ↦ ‖z‖ ^ (-4 : ℝ)) (closedBall (0 : E3) R)ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E3) (mu := volume) hR).mpr
        (by rw [finrank_euclideanSpace_fin]; norm_num)
    have hval : ∫ z in (closedBall (0 : E3) R)ᶜ, ‖z‖ ^ (-4 : ℝ) = 4 * Real.pi / R := by
      rw [integral_radial_rpow_E3 (I := Ioi R) measurableSet_closedBall.compl measurableSet_Ioi
        (fun z ↦ by simp [mem_closedBall]), inter_eq_right.mpr (Ioi_subset_Ioi hR.le),
        show (2 : ℝ) + (-4 : ℝ) = -2 by norm_num,
        integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR,
        show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; field_simp [hR.ne']
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg z) _)]
    exact setLIntegral_congr_fun measurableSet_closedBall.compl fun z hz ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hR.trans (by simpa [mem_closedBall] using hz))]
  have hk_sqrt : (∫⁻ y in (closedBall x R)ᶜ, (‖x - y‖ₑ ^ (-2 : ℝ)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      ENNReal.ofReal (Real.sqrt (4 * Real.pi) * R ^ (-(1 : ℝ) / 2)) := by
    rw [hk_int, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 1; rw [Real.div_rpow (by positivity) hR.le, Real.sqrt_eq_rpow, div_eq_mul_inv,
      ← Real.rpow_neg hR.le]; congr 1; ring_nf
  have hρ_le : (∫⁻ y in (closedBall x R)ᶜ, ‖ρ y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      eLpNorm ρ 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hρ, ENNReal.toReal_ofNat]
    exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)
  exact hholder.trans (by rw [hk_sqrt]; gcongr)

/-- **Pointwise $L^2 \cap L^\infty$ splitting bound for the 3D Coulomb field.** -/
theorem enorm_coulombField_le_L2_mul_Linfty (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖coulombField ρ x‖ₑ ≤
      ENNReal.ofReal (1 + (4 * Real.pi)⁻¹ * Real.sqrt (4 * Real.pi)) *
        eLpNorm ρ 2 volume ^ ((2 : ℝ) / 3) * eLpNorm ρ ⊤ volume ^ ((1 : ℝ) / 3) := by
  set b : ℝ := (4 * Real.pi)⁻¹ * Real.sqrt (4 * Real.pi)
  have h := ennreal_coulomb_optimize_bound (ρ := ρ) (x := x) (pA := 2) (pB := ⊤)
    (a := 1) (b := b) (α := 1) (β := (1 : ℝ) / 2)
    (by norm_num) ENNReal.top_ne_zero one_pos (by positivity) one_pos (by norm_num) fun R hR ↦
      (enorm_coulombField_split_of_bounds (setLIntegral_closedBall_coulomb_le_Linfty ρ x hR)
        (setLIntegral_compl_coulomb_le_L2 ρ x hR)).trans_eq (by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), one_mul, Real.rpow_one]
          congr 2; · field_simp [Real.pi_ne_zero]
          · dsimp only [b]; ring_nf)
  rwa [show (1 : ℝ) / (1 + 1 / 2) = 2 / 3 by norm_num,
    show ((1 : ℝ) / 2) / (1 + 1 / 2) = 1 / 3 by norm_num] at h

private lemma norm_coulombField_of_enorm_mul_rpow {ρ : E3 → ℝ} {x : E3} {pA pB : ℝ≥0∞}
    {C α β : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : MemLp ρ pA volume) (hB : MemLp ρ pB volume)
    (hbound : ‖coulombField ρ x‖ₑ ≤
      ENNReal.ofReal C * eLpNorm ρ pA volume ^ α * eLpNorm ρ pB volume ^ β) :
    ‖coulombField ρ x‖ ≤
      C * (eLpNorm ρ pA volume).toReal ^ α * (eLpNorm ρ pB volume).toReal ^ β := by
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hα hA.eLpNorm_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg hβ hB.eLpNorm_ne_top)) hbound
  rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hreal

/-- Real-valued $L^2 \cap L^\infty$ Coulomb field bound for `ρ ∈ L² ∩ L∞(ℝ³)`. -/
theorem norm_coulombField_le_L2_mul_Linfty {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h2 : MemLp ρ 2 volume) (hinf : MemLp ρ ⊤ volume) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖coulombField ρ x‖ ≤
      (1 + (4 * Real.pi)⁻¹ * Real.sqrt (4 * Real.pi)) *
        (eLpNorm ρ 2 volume).toReal ^ ((2 : ℝ) / 3) *
        (eLpNorm ρ ⊤ volume).toReal ^ ((1 : ℝ) / 3) :=
  norm_coulombField_of_enorm_mul_rpow (by positivity) (by norm_num) (by norm_num) h2 hinf
    (enorm_coulombField_le_L2_mul_Linfty ρ x)

/-- Real-valued $L^1 \cap L^\infty$ Coulomb field bound for `ρ ∈ L¹ ∩ L∞(ℝ³)`. -/
theorem norm_coulombField_le_L1_mul_Linfty {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h1 : MemLp ρ 1 volume) (hinf : MemLp ρ ⊤ volume) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖coulombField ρ x‖ ≤
      (1 + (4 * Real.pi)⁻¹) *
        (eLpNorm ρ 1 volume).toReal ^ ((1 : ℝ) / 3) *
        (eLpNorm ρ ⊤ volume).toReal ^ ((2 : ℝ) / 3) :=
  norm_coulombField_of_enorm_mul_rpow (by positivity) (by norm_num) (by norm_num) h1 hinf
    (enorm_coulombField_le_L1_mul_Linfty ρ x)

/-- Mass-augmented $L^2 \cap L^\infty$ bound for the 3D Coulomb field. -/
theorem norm_coulombField_le_L1_add_L2_Linfty {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h2 : MemLp ρ 2 volume) (hinf : MemLp ρ ⊤ volume) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖coulombField ρ x‖ ≤
      (1 + (4 * Real.pi)⁻¹ * Real.sqrt (4 * Real.pi)) *
        ((eLpNorm ρ 1 volume).toReal +
          (eLpNorm ρ 2 volume).toReal ^ ((2 : ℝ) / 3) *
            (eLpNorm ρ ⊤ volume).toReal ^ ((1 : ℝ) / 3)) := by
  nlinarith [norm_coulombField_le_L2_mul_Linfty h2 hinf x,
    show 0 ≤ 1 + (4 * Real.pi)⁻¹ * Real.sqrt (4 * Real.pi) by positivity,
    ENNReal.toReal_nonneg (a := eLpNorm ρ 1 volume)]

end PointwiseBounds

/-! ### 4. Calderón–Zygmund Hessian Kernel and Logarithmic Gradient Estimate -/

section LogGradient

/-- The 3D Coulomb Calderón–Zygmund Hessian kernel
`K(z)(v, w) = (4π)⁻¹ (‖z‖⁻³ ⟪v, w⟫ - 3 ‖z‖⁻⁵ ⟪z, v⟫ ⟪z, w⟫)` on `EuclideanSpace ℝ (Fin 3)`. -/
def coulombHessianKernel (z v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (4 * Real.pi)⁻¹ * (‖z‖ ^ (-3 : ℝ) * ⟪v, w⟫ - 3 * ‖z‖ ^ (-5 : ℝ) * ⟪z, v⟫ * ⟪z, w⟫)

theorem coulombHessianKernel_def (z v w : EuclideanSpace ℝ (Fin 3)) :
    coulombHessianKernel z v w =
      (4 * Real.pi)⁻¹ * (‖z‖ ^ (-3 : ℝ) * ⟪v, w⟫ - 3 * ‖z‖ ^ (-5 : ℝ) * ⟪z, v⟫ * ⟪z, w⟫) := rfl

@[simp, grind =]
theorem coulombHessianKernel_zero (v w : EuclideanSpace ℝ (Fin 3)) :
    coulombHessianKernel 0 v w = 0 := by
  simp [coulombHessianKernel_def, Real.zero_rpow (by norm_num : (-3 : ℝ) ≠ 0)]

/-- Away from `0`, `coulombHessianKernel z v w = -D²G₃(z)(v, w)` for `TauCeti.newtonianKernel 3`. -/
theorem coulombHessianKernel_eq_neg_iteratedFDeriv_newtonianKernel
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) (v w : EuclideanSpace ℝ (Fin 3)) :
    coulombHessianKernel z v w =
      -iteratedFDeriv ℝ 2 (TauCeti.newtonianKernel 3) z ![v, w] := by
  rcases eq_or_ne z 0 with rfl | _
  · exact absurd rfl hz
  rw [TauCeti.iteratedFDeriv_two_newtonianKernel_apply (by decide) z v w,
    coulombHessianKernel_def, volume_real_unitBall_E3]
  norm_num; field_simp [Real.pi_ne_zero]

/-- Pointwise Calderón–Zygmund size bound `|coulombHessianKernel z v w| ≤ π⁻¹ ‖z‖⁻³ ‖v‖ ‖w‖`. -/
theorem abs_coulombHessianKernel_le (z v w : EuclideanSpace ℝ (Fin 3)) :
    |coulombHessianKernel z v w| ≤ Real.pi⁻¹ * ‖z‖ ^ (-3 : ℝ) * ‖v‖ * ‖w‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Real.zero_rpow (by norm_num : (-3 : ℝ) ≠ 0)]
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpow : ‖z‖ ^ (-5 : ℝ) * ‖z‖ * ‖z‖ = ‖z‖ ^ (-3 : ℝ) := by
    rw [mul_assoc, ← sq, ← Real.rpow_two, ← Real.rpow_add hzn]; norm_num
  rw [coulombHessianKernel_def, abs_mul, abs_of_nonneg (by positivity)]
  have h1 : |‖z‖ ^ (-3 : ℝ) * ⟪v, w⟫| ≤ ‖z‖ ^ (-3 : ℝ) * (‖v‖ * ‖w‖) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hzn.le _)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v w) (Real.rpow_nonneg hzn.le _)
  have h2 : |3 * ‖z‖ ^ (-5 : ℝ) * ⟪z, v⟫ * ⟪z, w⟫| ≤ 3 * (‖z‖ ^ (-3 : ℝ) * (‖v‖ * ‖w‖)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_nonneg (Real.rpow_nonneg hzn.le _)]
    calc 3 * ‖z‖ ^ (-5 : ℝ) * |⟪z, v⟫| * |⟪z, w⟫|
        ≤ 3 * ‖z‖ ^ (-5 : ℝ) * (‖z‖ * ‖v‖) * (‖z‖ * ‖w‖) := by
          gcongr; exacts [abs_real_inner_le_norm z v, abs_real_inner_le_norm z w]
      _ = 3 * (‖z‖ ^ (-3 : ℝ) * (‖v‖ * ‖w‖)) := by rw [← hpow]; ring
  have htri := (abs_sub _ _).trans (add_le_add h1 h2)
  have h4 : (4 * Real.pi)⁻¹ * (4 * (‖z‖ ^ (-3 : ℝ) * (‖v‖ * ‖w‖))) =
      Real.pi⁻¹ * ‖z‖ ^ (-3 : ℝ) * ‖v‖ * ‖w‖ := by field_simp [Real.pi_ne_zero]
  nlinarith [inv_nonneg.mpr (show 0 ≤ 4 * Real.pi by positivity)]

/-- **Zero spherical mean of the 3D Coulomb Hessian kernel** on the unit sphere $S^2$. -/
theorem integral_sphere_coulombHessianKernel_eq_zero (v w : EuclideanSpace ℝ (Fin 3)) :
    ∫ u : UnitSphere 3, coulombHessianKernel u.val v w ∂sphereMeasure 3 = 0 := by
  have hcongr : (fun u : UnitSphere 3 ↦ coulombHessianKernel u.val v w) =
      fun u ↦ (4 * Real.pi)⁻¹ * (⟪v, w⟫ - 3 * (⟪u.val, v⟫ * ⟪u.val, w⟫)) := funext fun u ↦ by
    rw [coulombHessianKernel_def, mem_sphere_zero_iff_norm.mp u.property, Real.one_rpow,
        Real.one_rpow]
    ring
  rw [hcongr, integral_const_mul, integral_sub (integrable_const _)
      (((Continuous.mul (continuous_subtypeVal.inner continuous_const)
        (continuous_subtypeVal.inner continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul 3),
    integral_const, integral_const_mul, integral_sphere_inner_mul_inner (by omega) v w,
    sphereArea_def]
  simp only [Measure.real, smul_eq_mul]; ring

/-- **Zero spherical-annulus integral of the 3D Coulomb Hessian kernel** for all `δ, R : ℝ`. -/
theorem setIntegral_coulombHessianKernel_annulus_eq_zero (δ R : ℝ)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    ∫ z in closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ closedBall 0 δ,
        coulombHessianKernel z v w = 0 := by
  let A : Set E3 := closedBall 0 R \ closedBall 0 δ
  let g : E3 → ℝ := A.indicator (fun z ↦ coulombHessianKernel z v w)
  have hae : (({0} : Set E3)ᶜ : Set E3) =ᵐ[volume] univ := by
    rw [ae_eq_univ, compl_compl]; exact measure_singleton (0 : E3)
  rw [← integral_indicator (measurableSet_closedBall.diff measurableSet_closedBall)]
  change ∫ z, g z = 0
  rw [← setIntegral_univ, ← setIntegral_congr_set hae,
    ← integral_subtype_comap (measurableSet_singleton (0 : E3)).compl g,
    show ∫ x : (({0} : Set E3)ᶜ : Set E3), g x.val ∂Measure.comap Subtype.val volume =
        ∫ p : UnitSphere 3 × Ioi (0 : ℝ), g ((homeomorphUnitSphereProd E3).symm p).val
          ∂(volume.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) by
      rw [← (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (homeomorphUnitSphereProd E3).measurableEmbedding
        (fun p : UnitSphere 3 × Ioi (0 : ℝ) ↦ g ((homeomorphUnitSphereProd E3).symm p).val)]
      congr 1; funext x; rw [Homeomorph.symm_apply_apply]]
  have hcomp : ∀ p : UnitSphere 3 × Ioi (0 : ℝ), g ((homeomorphUnitSphereProd E3).symm p).val =
      coulombHessianKernel p.1.val v w * ((Ioc δ R).indicator (fun r : ℝ ↦ r ^
          (-3 : ℝ)) p.2.val) := by
    rintro ⟨u, ⟨r, hr⟩⟩
    have hr0 : 0 < r := hr
    have hu1 : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have hnorm : ‖r • u.val‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0.le, hu1, mul_one]
    have hmem : r • u.val ∈ A ↔ r ∈ Ioc δ R := by
      simp only [A, Set.mem_sdiff, mem_closedBall, dist_zero_right, hnorm, not_le, mem_Ioc,
        and_comm]
    change g (r • u.val) = _
    by_cases h : r ∈ Ioc δ R
    · rw [show g (r • u.val) = coulombHessianKernel (r • u.val) v w from
          Set.indicator_of_mem (hmem.mpr h) _, Set.indicator_of_mem h]
      simp only [coulombHessianKernel_def, hnorm, hu1, Real.one_rpow, one_mul,
        inner_smul_left, RCLike.conj_to_real]
      have hpow : r ^ (-5 : ℝ) * r * r = r ^ (-3 : ℝ) := by
        rw [mul_assoc, ← sq, ← Real.rpow_two, ← Real.rpow_add hr0]; norm_num
      rw [show (4 * Real.pi)⁻¹ * (r ^ (-3 : ℝ) * ⟪v, w⟫ -
          3 * r ^ (-5 : ℝ) * (r * ⟪u.val, v⟫) * (r * ⟪u.val, w⟫)) =
        (4 * Real.pi)⁻¹ * (r ^ (-3 : ℝ) * ⟪v, w⟫ -
          3 * (r ^ (-5 : ℝ) * r * r) * ⟪u.val, v⟫ * ⟪u.val, w⟫) by ring, hpow]; ring
    · rw [show g (r • u.val) = 0 from Set.indicator_of_notMem (mt hmem.mp h) _,
        Set.indicator_of_notMem h, mul_zero]
  simp_rw [hcomp]
  rw [integral_prod_mul (f := fun u : UnitSphere 3 ↦ coulombHessianKernel u.val v w)
      (g := fun r : Ioi (0 : ℝ) ↦ (Ioc δ R).indicator (fun r : ℝ ↦ r ^ (-3 : ℝ)) r.val),
    ← sphereMeasure_def, integral_sphere_coulombHessianKernel_eq_zero v w, zero_mul]

/-- The regularized principal-value gradient operator of the 3D Coulomb field at threshold `δ > 0`,
evaluated on directions `v, w ∈ ℝ³`. -/
def coulombFieldGradOp (δ : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∫ y in closedBall x δ, coulombHessianKernel (x - y) v w * (ρ y - ρ x)) +
    ∫ y in (closedBall x δ)ᶜ, coulombHessianKernel (x - y) v w * ρ y

theorem coulombFieldGradOp_def (δ : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin 3)) :
    coulombFieldGradOp δ ρ x v w =
      (∫ y in closedBall x δ, coulombHessianKernel (x - y) v w * (ρ y - ρ x)) +
        ∫ y in (closedBall x δ)ᶜ, coulombHessianKernel (x - y) v w * ρ y := rfl

private lemma lipschitz_const_nonneg {ρ : E3 → ℝ} {L : ℝ}
    (hL : ∀ x y, |ρ y - ρ x| ≤ L * ‖y - x‖) : 0 ≤ L := by
  by_contra hlt; push Not at hlt
  have h := hL 0 (EuclideanSpace.single 0 1)
  rw [show ‖(EuclideanSpace.single 0 (1 : ℝ) : E3) - 0‖ = 1 by
    rw [sub_zero, PiLp.norm_single]; norm_num, mul_one] at h
  linarith [abs_nonneg (ρ (EuclideanSpace.single 0 1) - ρ 0)]

/-- **Beale–Kato–Majda / Schaeffer splitting bound for the Coulomb field gradient operator.** -/
theorem abs_coulombFieldGradOp_le_split {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {M1 Minf L δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hρ_int : Integrable ρ volume) (hM1 : ∫ y, |ρ y| ≤ M1)
    (hMinf : ∀ y, |ρ y| ≤ Minf) (hL : ∀ x y, |ρ y - ρ x| ≤ L * ‖y - x‖)
    (x v w : EuclideanSpace ℝ (Fin 3)) :
    |coulombFieldGradOp δ ρ x v w| ≤
      (4 * L * δ + 4 * Minf * Real.log (1 / δ) + Real.pi⁻¹ * M1) * ‖v‖ * ‖w‖ := by
  have hL0 : 0 ≤ L := lipschitz_const_nonneg hL
  have hMinf0 : 0 ≤ Minf := (abs_nonneg (ρ x)).trans (hMinf x)
  have hKρ_m : AEStronglyMeasurable (fun y : E3 ↦ coulombHessianKernel (x - y) v w * ρ y) volume :=
    (show Measurable (fun y : E3 ↦ coulombHessianKernel (x - y) v w) by
      rw [show (fun y : E3 ↦ coulombHessianKernel (x - y) v w) =
        fun y ↦ (4 * Real.pi)⁻¹ * (‖x - y‖ ^ (-3 : ℝ) * ⟪v, w⟫ -
          3 * ‖x - y‖ ^ (-5 : ℝ) * ⟪x - y, v⟫ * ⟪x - y, w⟫) from funext fun _ ↦ rfl]
      fun_prop).aestronglyMeasurable.mul hρ_int.aestronglyMeasurable
  have hnear : |∫ y in closedBall x δ, coulombHessianKernel (x - y) v w * (ρ y - ρ x)| ≤
      4 * L * δ * ‖v‖ * ‖w‖ := by
    have hdom : IntegrableOn (fun y : E3 ↦ Real.pi⁻¹ * L * ‖v‖ * ‖w‖ * ‖x - y‖ ^ (-2 : ℝ))
        (closedBall x δ) volume :=
      ((TauCeti.integrableOn_norm_sub_rpow_ball (E := E3) (mu := volume) (s := -2)
        (by rw [finrank_euclideanSpace_fin]; norm_num) x (R := δ)).congr_set_ae
        ((volume : Measure E3).addHaar_closedBall_ae_eq_ball x δ)).const_mul _
    calc |∫ y in closedBall x δ, coulombHessianKernel (x - y) v w * (ρ y - ρ x)|
        ≤ ∫ y in closedBall x δ, Real.pi⁻¹ * L * ‖v‖ * ‖w‖ * ‖x - y‖ ^ (-2 : ℝ) := by
          rw [← Real.norm_eq_abs]; refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hy
          have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy (h ▸ rfl))
          rw [Real.norm_eq_abs, abs_mul]
          refine (mul_le_mul (abs_coulombHessianKernel_le _ v w) (hL x y) (abs_nonneg _)
            (by positivity)).trans_eq ?_
          rw [norm_sub_rev y x,
            show Real.pi⁻¹ * ‖x - y‖ ^ (-3 : ℝ) * ‖v‖ * ‖w‖ * (L * ‖x - y‖) =
              Real.pi⁻¹ * L * ‖v‖ * ‖w‖ * (‖x - y‖ ^ (-3 : ℝ) * ‖x - y‖) by ring,
            show (-2 : ℝ) = (-3 : ℝ) + 1 by norm_num, Real.rpow_add hxy, Real.rpow_one]
      _ = 4 * L * δ * ‖v‖ * ‖w‖ := by
          rw [integral_const_mul,
            setIntegral_congr_set ((volume : Measure E3).addHaar_closedBall_ae_eq_ball x δ),
            integral_norm_sub_rpow_ball_E3 (by norm_num) hδ.le x]
          norm_num; field_simp [Real.pi_ne_zero]
  let Ann : Set E3 := closedBall x 1 \ closedBall x δ
  let Far : Set E3 := (closedBall x 1)ᶜ
  have hAnn_m : MeasurableSet Ann := measurableSet_closedBall.diff measurableSet_closedBall
  have hFar_m : MeasurableSet Far := measurableSet_closedBall.compl
  have hunion : Ann ∪ Far = (closedBall x δ)ᶜ := by
    ext y; simp only [Ann, Far, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]
    refine ⟨fun h ↦ h.elim And.right fun h1 hδy ↦ h1 (closedBall_subset_closedBall hδ1 hδy),
      fun h ↦ by by_cases h1 : y ∈ closedBall x 1 <;> [exact Or.inl ⟨h1, h⟩; exact Or.inr h1]⟩
  have hann_rpow_int : IntegrableOn (fun y : E3 ↦ ‖x - y‖ ^ (-3 : ℝ)) Ann volume := by
    refine IntegrableOn.of_bound (measure_closedBall_lt_top.trans_le' (measure_mono sdiff_subset))
      (by fun_prop : Measurable fun y : E3 ↦ ‖x - y‖ ^ (-3 : ℝ)).aestronglyMeasurable
      (δ ^ (-3 : ℝ)) (ae_restrict_of_forall_mem hAnn_m fun y hy ↦ ?_)
    have hgt : δ < ‖x - y‖ := by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hy.2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow_of_nonpos hδ hgt.le (by norm_num)
  have hann_pw : ∀ y : E3, ‖coulombHessianKernel (x - y) v w * ρ y‖ ≤
      Real.pi⁻¹ * ‖v‖ * ‖w‖ * Minf * ‖x - y‖ ^ (-3 : ℝ) := fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_coulombHessianKernel_le _ v w) (hMinf y)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hann_val : ∫ y in Ann, ‖x - y‖ ^ (-3 : ℝ) = 4 * Real.pi * Real.log (1 / δ) := by
    rw [show ∫ y in Ann, ‖x - y‖ ^ (-3 : ℝ) =
        ∫ z in closedBall (0 : E3) 1 \ closedBall 0 δ, ‖z‖ ^ (-3 : ℝ) by
        rw [← (MeasureTheory.measurePreserving_add_right (volume : Measure E3) x
          ).setIntegral_preimage_emb (MeasurableEquiv.addRight x).measurableEmbedding,
          show (fun z : E3 ↦ z + x) ⁻¹' Ann = closedBall (0 : E3) 1 \ closedBall 0 δ by
            ext z; simp [Ann, mem_closedBall]]
        exact setIntegral_congr_fun (measurableSet_closedBall.diff measurableSet_closedBall)
          fun z _ ↦ by simp [norm_neg],
      integral_radial_rpow_E3 (I := Ioc δ 1)
        (measurableSet_closedBall.diff measurableSet_closedBall) measurableSet_Ioc
        (fun z ↦ by simp [mem_closedBall, not_le, and_comm]),
      inter_eq_right.mpr (fun (r : ℝ) (hr : r ∈ Ioc δ 1) ↦ hδ.trans hr.1),
      show (2 : ℝ) + (-3 : ℝ) = -1 by norm_num,
      setIntegral_congr_fun measurableSet_Ioc (fun r _ ↦ Real.rpow_neg_one r),
      ← intervalIntegral.integral_of_le hδ1, integral_inv_of_pos hδ one_pos]
  have hann_bound : |∫ y in Ann, coulombHessianKernel (x - y) v w * ρ y| ≤
      4 * Minf * Real.log (1 / δ) * ‖v‖ * ‖w‖ :=
    (by rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le (hann_rpow_int.const_mul _) (ae_of_all _ hann_pw) :
      |∫ y in Ann, coulombHessianKernel (x - y) v w * ρ y| ≤
        ∫ y in Ann, Real.pi⁻¹ * ‖v‖ * ‖w‖ * Minf * ‖x - y‖ ^ (-3 : ℝ)).trans_eq
      (by rw [integral_const_mul, hann_val]; field_simp [Real.pi_ne_zero])
  have hfar_pw : ∀ᵐ y ∂volume.restrict Far,
      ‖coulombHessianKernel (x - y) v w * ρ y‖ ≤ Real.pi⁻¹ * ‖v‖ * ‖w‖ * |ρ y| := by
    filter_upwards [ae_restrict_mem hFar_m] with y hy
    have hgt : 1 < ‖x - y‖ := by simpa [Far, mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
    have hpow : ‖x - y‖ ^ (-3 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos one_pos hgt.le (by norm_num : (-3 : ℝ) ≤ 0)
    rw [Real.norm_eq_abs, abs_mul]
    refine ((mul_le_mul_of_nonneg_right (abs_coulombHessianKernel_le _ v w) (abs_nonneg _)).trans
      (show Real.pi⁻¹ * ‖x - y‖ ^ (-3 : ℝ) * ‖v‖ * ‖w‖ * |ρ y| ≤
        Real.pi⁻¹ * 1 * ‖v‖ * ‖w‖ * |ρ y| by gcongr)).trans_eq (by ring)
  have hfar_bound : |∫ y in Far, coulombHessianKernel (x - y) v w * ρ y| ≤
      Real.pi⁻¹ * M1 * ‖v‖ * ‖w‖ := by
    calc |∫ y in Far, coulombHessianKernel (x - y) v w * ρ y|
        ≤ ∫ y in Far, Real.pi⁻¹ * ‖v‖ * ‖w‖ * |ρ y| := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (hρ_int.abs.integrableOn.const_mul _) hfar_pw
      _ = Real.pi⁻¹ * ‖v‖ * ‖w‖ * ∫ y in Far, |ρ y| := integral_const_mul _ _
      _ ≤ Real.pi⁻¹ * ‖v‖ * ‖w‖ * M1 := by
          gcongr
          exact (setIntegral_le_integral hρ_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)).trans hM1
      _ = Real.pi⁻¹ * M1 * ‖v‖ * ‖w‖ := by ring
  have hdisj : Disjoint Ann Far := disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1
  rw [coulombFieldGradOp_def, ← hunion,
    setIntegral_union hdisj hFar_m
      ((hann_rpow_int.const_mul _).mono' hKρ_m.restrict (ae_of_all _ hann_pw))
      ((hρ_int.abs.integrableOn.const_mul _).mono' hKρ_m.restrict hfar_pw)]
  have htri1 := abs_add_le (∫ y in closedBall x δ, coulombHessianKernel (x - y) v w * (ρ y - ρ x))
    ((∫ y in Ann, coulombHessianKernel (x - y) v w * ρ y) +
      ∫ y in Far, coulombHessianKernel (x - y) v w * ρ y)
  have htri2 := abs_add_le (∫ y in Ann, coulombHessianKernel (x - y) v w * ρ y)
    (∫ y in Far, coulombHessianKernel (x - y) v w * ρ y)
  linarith [show (4 * L * δ + 4 * Minf * Real.log (1 / δ) + Real.pi⁻¹ * M1) * ‖v‖ * ‖w‖ =
    4 * L * δ * ‖v‖ * ‖w‖ + 4 * Minf * Real.log (1 / δ) * ‖v‖ * ‖w‖ +
      Real.pi⁻¹ * M1 * ‖v‖ * ‖w‖ by ring]

/-- **Logarithmic Coulomb field gradient bound** at the optimal cutoff `δ = (e + L)⁻¹`. -/
theorem abs_coulombFieldGradOp_le_log {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {M1 Minf L : ℝ} (hρ_int : Integrable ρ volume) (hM1 : ∫ y, |ρ y| ≤ M1)
    (hMinf : ∀ y, |ρ y| ≤ Minf) (hL : ∀ x y, |ρ y - ρ x| ≤ L * ‖y - x‖)
    (x v w : EuclideanSpace ℝ (Fin 3)) :
    |coulombFieldGradOp (Real.exp 1 + L)⁻¹ ρ x v w| ≤
      4 * (1 + M1 + Minf) * (1 + Real.log (Real.exp 1 + L)) * ‖v‖ * ‖w‖ := by
  have hL0 : 0 ≤ L := lipschitz_const_nonneg hL
  have hMinf0 : 0 ≤ Minf := (abs_nonneg (ρ x)).trans (hMinf x)
  have hM10 : 0 ≤ M1 := (integral_nonneg fun y ↦ abs_nonneg (ρ y)).trans hM1
  have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hsplit := abs_coulombFieldGradOp_le_split (δ := (Real.exp 1 + L)⁻¹)
    (inv_pos.mpr (by linarith)) (inv_le_one_of_one_le₀ (by linarith)) hρ_int hM1 hMinf hL x v w
  rw [one_div, inv_inv] at hsplit
  have hlog_ge : 1 ≤ Real.log (Real.exp 1 + L) := by
    simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ Real.exp 1 + L)
  have hLδ : L * (Real.exp 1 + L)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by linarith)]; linarith [Real.exp_pos 1]
  have hpi : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hvw : 0 ≤ ‖v‖ * ‖w‖ := mul_nonneg (norm_nonneg v) (norm_nonneg w)
  nlinarith [show 4 * L * (Real.exp 1 + L)⁻¹ + 4 * Minf * Real.log (Real.exp 1 + L) +
    Real.pi⁻¹ * M1 ≤ 4 * (1 + M1 + Minf) * (1 + Real.log (Real.exp 1 + L)) by nlinarith]

end LogGradient

/-! ### 5. Power-Root Integral Inequalities and Dini-Derivative Grönwall Inequalities -/

section PowerRootAndDiniGronwall

/-- **Sublinear power-root integral inequality** for `0 < θ < 1` and continuous `y, b, c ≥ 0`. -/
theorem rpow_one_sub_le_of_le_add_integral_rpow_add_mul {y b c : ℝ → ℝ} {T y₀ θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hy₀ : 0 ≤ y₀)
    (hyc : ContinuousOn y (Icc 0 T)) (hy0 : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hbc : ContinuousOn b (Icc 0 T)) (hb0 : ∀ t ∈ Icc 0 T, 0 ≤ b t)
    (hcc : ContinuousOn c (Icc 0 T)) (hc0 : ∀ t ∈ Icc 0 T, 0 ≤ c t)
    (hle : ∀ t ∈ Icc 0 T, y t ≤ y₀ + ∫ s in (0 : ℝ)..t, (b s * y s ^ θ + c s * y s)) :
    ∀ t ∈ Icc 0 T,
      y t ^ (1 - θ) ≤
        (y₀ ^ (1 - θ) + (1 - θ) * ∫ s in (0 : ℝ)..t, b s) *
          Real.exp ((1 - θ) * ∫ s in (0 : ℝ)..t, c s) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hprim : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 T) → ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun τ ↦ ∫ τ' in (0 : ℝ)..τ, f τ') (f s) (Ici s) s := fun hf s hs ↦ by
    have hmem : Icc 0 T ∈ 𝓝[>] s := Icc_mem_nhdsGT_of_mem hs
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (hf.integrableOn_Icc.mono_set (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2.le)
        ).intervalIntegrable
      ((hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s).filter_mono
        (nhdsWithin_le_of_mem hmem))
      ((hf s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin hmem)
  have hstep : ∀ ε : ℝ, 0 < ε →
      y t ^ (1 - θ) ≤
        ((y₀ + ε) ^ (1 - θ) + (1 - θ) * ∫ s in (0 : ℝ)..t, b s) *
          Real.exp ((1 - θ) * ∫ s in (0 : ℝ)..t, c s) := fun ε hε ↦ by
    let g : ℝ → ℝ := fun s ↦ b s * y s ^ θ + c s * y s
    have hgc : ContinuousOn g (Icc 0 T) :=
      (hbc.mul (hyc.rpow_const fun _ _ ↦ Or.inr hθ0.le)).add (hcc.mul hyc)
    let V : ℝ → ℝ := fun r ↦ y₀ + ε + ∫ s in (0 : ℝ)..r, g s
    have hV_pos : ∀ r ∈ Icc 0 T, 0 < V r := fun r hr ↦
      (show 0 < y₀ + ε by linarith).trans_le <| le_add_of_nonneg_right <|
        intervalIntegral.integral_nonneg hr.1 fun s hs ↦
          add_nonneg (mul_nonneg (hb0 s ⟨hs.1, hs.2.trans hr.2⟩)
              (Real.rpow_nonneg (hy0 s ⟨hs.1, hs.2.trans hr.2⟩) _))
            (mul_nonneg (hc0 s ⟨hs.1, hs.2.trans hr.2⟩) (hy0 s ⟨hs.1, hs.2.trans hr.2⟩))
    have hy_le_V : ∀ r ∈ Icc 0 T, y r ≤ V r := fun r hr ↦ by linarith [hle r hr]
    have hV_cont : ContinuousOn V (Icc 0 T) := continuousOn_const.add (uIcc_of_le hT ▸
      intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸ hgc.integrableOn_Icc))
    let u : ℝ → ℝ := fun r ↦ V r ^ (1 - θ)
    have hu_cont : ContinuousOn u (Icc 0 T) :=
      hV_cont.rpow_const fun r hr ↦ Or.inl (hV_pos r hr).ne'
    let α : ℝ → ℝ := fun r ↦ (y₀ + ε) ^ (1 - θ) + (1 - θ) * ∫ s in (0 : ℝ)..r, b s
    let β : ℝ → ℝ := fun r ↦ (1 - θ) * c r
    have hα_cont : ContinuousOn α (Icc 0 T) := continuousOn_const.add (continuousOn_const.mul
      (uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le hT ▸ hbc.integrableOn_Icc)))
    have hα_mono : MonotoneOn α (Icc 0 T) := fun r₁ hr₁ r₂ hr₂ hr12 ↦ by
      dsimp only [α]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hbc.mono (uIcc_subset_Icc (left_mem_Icc.mpr hT) hr₁)).intervalIntegrable (μ := volume))
        ((hbc.mono (uIcc_subset_Icc hr₁ hr₂)).intervalIntegrable (μ := volume))
      have hnn : 0 ≤ ∫ s in r₁..r₂, b s :=
        intervalIntegral.integral_nonneg hr12 fun s hs ↦ hb0 s ⟨hr₁.1.trans hs.1, hs.2.trans hr₂.2⟩
      nlinarith
    have hβ_cont : ContinuousOn β (Icc 0 T) := continuousOn_const.mul hcc
    have hβ0 : ∀ r ∈ Icc 0 T, 0 ≤ β r := fun r hr ↦ mul_nonneg h1θ.le (hc0 r hr)
    have hu_le_int : ∀ r ∈ Icc 0 T, u r ≤ α r + ∫ s in (0 : ℝ)..r, β s * u s := fun r hr ↦ by
      let W : ℝ → ℝ := fun s ↦ α s + ∫ τ in (0 : ℝ)..s, β τ * u τ
      have hW_cont : ContinuousOn W (Icc 0 T) := hα_cont.add (uIcc_of_le hT ▸
        intervalIntegral.continuousOn_primitive_interval
          (uIcc_of_le hT ▸ (hβ_cont.mul hu_cont).integrableOn_Icc))
      have hu_deriv : ∀ s ∈ Ico 0 T,
          HasDerivWithinAt u ((1 - θ) * V s ^ (-θ) * g s) (Ici s) s := fun s hs ↦ by
        have hdp := Real.hasDerivAt_rpow_const (p := 1 - θ)
          (Or.inl (hV_pos s (Ico_subset_Icc_self hs)).ne')
        rw [show (1 - θ) - 1 = -θ by ring] at hdp
        exact (hdp.comp_hasDerivWithinAt s ((hprim hgc s hs).const_add (y₀ + ε))).congr_deriv
          (by ring)
      have hW_deriv : ∀ s ∈ Ico 0 T,
          HasDerivWithinAt W ((1 - θ) * b s + β s * u s) (Ici s) s := fun s hs ↦
        (((hprim hbc s hs).const_mul (1 - θ)).const_add _).add (hprim (hβ_cont.mul hu_cont) s hs)
      refine image_le_of_deriv_right_le_deriv_boundary hu_cont hu_deriv (by simp [u, W, α, V])
        hW_cont hW_deriv (fun s hs ↦ ?_) hr
      have hs' := Ico_subset_Icc_self hs; have hVs : 0 < V s := hV_pos s hs'
      have hterm1 : V s ^ (-θ) * y s ^ θ ≤ 1 :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hy0 s hs') (hy_le_V s hs') hθ0.le)
          (Real.rpow_nonneg hVs.le _)).trans_eq
          (by rw [← Real.rpow_add hVs, neg_add_cancel, Real.rpow_zero])
      have hterm2 : V s ^ (-θ) * y s ≤ u s :=
        (mul_le_mul_of_nonneg_left (hy_le_V s hs') (Real.rpow_nonneg hVs.le _)).trans_eq
          (by dsimp [u]; rw [show (1 - θ : ℝ) = -θ + 1 by ring, Real.rpow_add hVs, Real.rpow_one])
      have h1 : b s * (V s ^ (-θ) * y s ^ θ) ≤ b s := by
        simpa using mul_le_mul_of_nonneg_left hterm1 (hb0 s hs')
      have h2 : c s * (V s ^ (-θ) * y s) ≤ c s * u s :=
        mul_le_mul_of_nonneg_left hterm2 (hc0 s hs')
      dsimp only [g, β]; nlinarith
    have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul hu_cont hα_cont hα_mono
      hβ_cont hβ0 hu_le_int t ht
    rw [show ∫ s in (0 : ℝ)..t, β s = (1 - θ) * ∫ s in (0 : ℝ)..t, c s by
      simp only [β, intervalIntegral.integral_const_mul]] at hgron
    exact (Real.rpow_le_rpow (hy0 t ht) (hy_le_V t ht) h1θ.le).trans hgron
  have hadd : Tendsto (fun ε : ℝ ↦ y₀ + ε) (𝓝[>] 0) (𝓝 y₀) := by
    simpa only [id_eq, add_zero] using
      (tendsto_const_nhds (x := y₀) (f := 𝓝[>] (0 : ℝ))).add
        (continuousWithinAt_id.mono (subset_univ _))
  exact ge_of_tendsto
    ((((Real.continuousAt_rpow_const y₀ (1 - θ) (Or.inr h1θ.le)).tendsto.comp hadd).add
      tendsto_const_nhds).mul tendsto_const_nhds)
    (eventually_nhdsWithin_of_forall hstep)

private lemma upperRightDini_le_of_forall_pos_add {f : ℝ → ℝ} {t M : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → Real.upperRightDini f t ≤ ((M + ε : ℝ) : EReal)) :
    Real.upperRightDini f t ≤ (M : EReal) := by
  by_cases hbot : Real.upperRightDini f t = ⊥
  · rw [hbot]; exact bot_le
  have htop : Real.upperRightDini f t ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top _ (le_antisymm le_top (ht ▸ h 1 zero_lt_one))
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
  exact le_of_forall_pos_le_add fun ε hε ↦ by
    have hε' := h ε hε; rwa [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hε'

private lemma eventually_slope_lt_of_upperRightDini_le {f : ℝ → ℝ} {t B B' : ℝ}
    (hB : Real.upperRightDini f t ≤ (B : EReal)) (hBB' : B < B') :
    ∀ᶠ y in 𝓝[>] t, slope f t y < B' :=
  (Filter.eventually_lt_of_limsup_lt (u := fun y ↦ ((slope f t y : ℝ) : EReal))
    (by rw [← Real.upperRightDini_def]; exact hB.trans_lt (EReal.coe_lt_coe_iff.mpr hBB'))).mono
    fun _ hy ↦ EReal.coe_lt_coe_iff.mp hy

private lemma upperRightDini_comp_le_of_hasDerivAt {f g : ℝ → ℝ} {t g' B : ℝ}
    (hg : HasDerivAt g g' (f t)) (hg' : 0 < g') (hf_cont : ContinuousWithinAt f (Ici t) t)
    (hB : Real.upperRightDini f t ≤ (B : EReal)) :
    Real.upperRightDini (fun s ↦ g (f s)) t ≤ ((g' * B : ℝ) : EReal) := by
  refine upperRightDini_le_of_forall_pos_add fun ε hε ↦ ?_
  set B' : ℝ := B + ε / (2 * g'); set δ : ℝ := min (g' / 2) (ε / (2 * (|B'| + 1)))
  have hf_ev := eventually_slope_lt_of_upperRightDini_le hB
    (show B < B' by dsimp [B']; linarith [div_pos hε (by positivity : 0 < 2 * g')])
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hg).eventually (Metric.ball_mem_nhds g' hδ))
  have hgf_ev : ∀ᶠ y in 𝓝[>] t, (f y ≠ f t → |slope g (f t) (f y) - g'| < δ) := by
    filter_upwards [(hf_cont.mono Ioi_subset_Ici_self).eventually
      (Metric.ball_mem_nhds (f t) hr)] with y hy hne; simpa [Real.dist_eq] using hsub ⟨hy, hne⟩
  rw [Real.upperRightDini_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hf_ev, hgf_ev, self_mem_nhdsWithin] with y hyB hyg (hty : t < y)
  rw [EReal.coe_le_coe_iff]
  have hB'eq : g' * B' = g' * B + ε / 2 := by dsimp [B']; field_simp [hg'.ne']
  by_cases hfy : f y = f t
  · simp only [slope_def_field, hfy, sub_self, zero_div] at hyB ⊢; nlinarith [mul_pos hg' hyB]
  · have hprod : slope (fun s ↦ g (f s)) t y = slope g (f t) (f y) * slope f t y := by
      simp only [slope_def_field]; field_simp [sub_ne_zero.mpr hfy, sub_ne_zero.mpr hty.ne']
    have hsg_pos : 0 < slope g (f t) (f y) := by
      linarith [(abs_lt.mp (hyg hfy)).1, min_le_left (g' / 2) (ε / (2 * (|B'| + 1)))]
    have h1 : (slope g (f t) (f y) - g') * B' ≤ δ * |B'| :=
      ((le_abs_self _).trans_eq (abs_mul _ _)).trans
        (mul_le_mul_of_nonneg_right (hyg hfy).le (abs_nonneg _))
    have hδB : δ * |B'| ≤ ε / 2 := by
      have hpos : 0 < |B'| + 1 := by positivity
      calc
        δ * |B'| ≤ (ε / (2 * (|B'| + 1))) * (|B'| + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) (abs_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp [hpos.ne']
    rw [hprod]; nlinarith [mul_le_mul_of_nonneg_left hyB.le hsg_pos.le]

private lemma upperRightDini_mul_le_of_hasDerivAt {f w : ℝ → ℝ} {t w' B : ℝ}
    (hw : HasDerivAt w w' t) (hw_pos : 0 < w t)
    (hB : Real.upperRightDini f t ≤ (B : EReal)) :
    Real.upperRightDini (fun s ↦ w s * f s) t ≤ ((w t * B + w' * f t : ℝ) : EReal) := by
  refine upperRightDini_le_of_forall_pos_add fun ε hε ↦ ?_
  set B' : ℝ := B + ε / (2 * w t)
  have hf_ev := eventually_slope_lt_of_upperRightDini_le hB
    (show B < B' by dsimp [B']; linarith [div_pos hε (by positivity : 0 < 2 * w t)])
  have hw_cont : Tendsto w (𝓝[>] t) (𝓝 (w t)) :=
    hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hw_slope : Tendsto (slope w t) (𝓝[>] t) (𝓝 w') :=
    (hasDerivAt_iff_tendsto_slope.mp hw).mono_left (nhdsWithin_mono t fun _ hy ↦ ne_of_gt hy)
  have hrem_ev : ∀ᶠ y in 𝓝[>] t,
      w y * B' + slope w t y * f t < w t * B' + w' * f t + ε / 2 :=
    ((hw_cont.mul tendsto_const_nhds).add (hw_slope.mul tendsto_const_nhds)).eventually
      (gt_mem_nhds (by linarith))
  rw [Real.upperRightDini_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hf_ev, hrem_ev, hw_cont.eventually (lt_mem_nhds hw_pos),
    self_mem_nhdsWithin] with y hyB hrem hwy (hty : t < y)
  rw [EReal.coe_le_coe_iff,
    show slope (fun s ↦ w s * f s) t y = w y * slope f t y + slope w t y * f t by
      simp only [slope_def_field]; field_simp [sub_ne_zero.mpr hty.ne']; ring]
  have hB'eq : w t * B' = w t * B + ε / 2 := by dsimp [B']; field_simp [hw_pos.ne']
  nlinarith [mul_le_mul_of_nonneg_left hyB.le hwy.le]

/-- **Linear Dini-derivative Grönwall inequality.** -/
theorem le_mul_exp_of_upperRightDini_le_linear {Z : ℝ → ℝ} {T a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hZc : ContinuousOn Z (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, Real.upperRightDini Z t ≤ ((a * Z t + b : ℝ) : EReal)) :
    ∀ t ∈ Icc 0 T, Z t ≤ (Z 0 + b * t) * Real.exp (a * t) := by
  intro t ht
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (-a * s) * Z s - b * s
  have hΦ_anti : AntitoneOn Φ (Icc 0 T) := by
    refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc 0 T)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hZc).sub
        (continuousOn_const.mul continuousOn_id)) (Set.countable_singleton T) fun s hs ↦ ?_
    have hw_deriv : HasDerivAt (fun r ↦ Real.exp (-a * r)) (-a * Real.exp (-a * s)) s := by
      simpa [mul_comm] using (by simpa using (hasDerivAt_id s).const_mul (-a) :
        HasDerivAt (fun r ↦ -a * r) (-a) s).exp
    have hmul_dini := upperRightDini_mul_le_of_hasDerivAt hw_deriv (Real.exp_pos _)
      (hd s ⟨hs.1.1, lt_of_le_of_ne hs.1.2 hs.2⟩)
    have hexp_le : Real.exp (-a * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1.1])
    refine (Real.lowerRightDini_le_upperRightDini Φ s).trans ?_
    rw [Real.upperRightDini_sub_of_hasDerivWithinAt
      (by simpa using ((hasDerivAt_id s).const_mul b).hasDerivWithinAt)]
    have h1 : Real.upperRightDini (fun r ↦ Real.exp (-a * r) * Z r) s ≤ (b : EReal) :=
      hmul_dini.trans (EReal.coe_le_coe_iff.mpr (by nlinarith))
    simpa [← EReal.coe_sub, sub_self] using EReal.sub_le_sub h1 (le_refl (b : EReal))
  have hΦ_le : Φ t ≤ Φ 0 := hΦ_anti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  dsimp only [Φ] at hΦ_le; simp only [mul_zero, Real.exp_zero, one_mul, sub_zero] at hΦ_le
  have hmul := mul_le_mul_of_nonneg_left (show Real.exp (-a * t) * Z t ≤ Z 0 + b * t by linarith)
    (Real.exp_pos (a * t)).le
  rw [← mul_assoc, ← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero, one_mul] at hmul
  linarith

/-- **Logarithmic Dini-derivative Grönwall inequality (logarithmic form).** -/
theorem log_le_mul_exp_of_upperRightDini_le_mul_log {Z : ℝ → ℝ} {T M : ℝ}
    (hM : 0 ≤ M) (hZc : ContinuousOn Z (Icc 0 T))
    (hZ_ge : ∀ t ∈ Icc 0 T, Real.exp 1 ≤ Z t)
    (hd : ∀ t ∈ Ico 0 T, Real.upperRightDini Z t ≤ ((M * Z t * Real.log (Z t) : ℝ) : EReal)) :
    ∀ t ∈ Icc 0 T, Real.log (Z t) ≤ Real.log (Z 0) * Real.exp (M * t) := by
  let L : ℝ → ℝ := fun s ↦ Real.log (Z s)
  have hZ_pos : ∀ s ∈ Icc 0 T, 0 < Z s := fun s hs ↦ (Real.exp_pos 1).trans_le (hZ_ge s hs)
  have hLc : ContinuousOn L (Icc 0 T) :=
    fun s hs ↦ (Real.continuousAt_log (hZ_pos s hs).ne').comp_continuousWithinAt (hZc s hs)
  have hLd : ∀ s ∈ Ico 0 T, Real.upperRightDini L s ≤ ((M * L s + 0 : ℝ) : EReal) := fun s hs ↦ by
    have hs' := Ico_subset_Icc_self hs
    have hcont_s : ContinuousWithinAt Z (Ici s) s :=
      (hZc s hs').mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Iio T, isOpen_Iio, hs.2, fun r ⟨hrT, hrs⟩ ↦ ⟨hs.1.trans hrs, hrT.le⟩⟩)
    refine (upperRightDini_comp_le_of_hasDerivAt (Real.hasDerivAt_log (hZ_pos s hs').ne')
      (inv_pos.mpr (hZ_pos s hs')) hcont_s (hd s hs)).trans_eq ?_
    congr 1; dsimp only [L]; field_simp [(hZ_pos s hs').ne']; ring
  intro t ht
  simpa only [zero_mul, add_zero] using
    le_mul_exp_of_upperRightDini_le_linear hM le_rfl hLc hLd t ht

/-- **Logarithmic Dini-derivative Grönwall inequality (double-exponential power form).** -/
theorem le_rpow_exp_of_upperRightDini_le_mul_log {Z : ℝ → ℝ} {T M : ℝ}
    (hM : 0 ≤ M) (hZc : ContinuousOn Z (Icc 0 T))
    (hZ_ge : ∀ t ∈ Icc 0 T, Real.exp 1 ≤ Z t)
    (hd : ∀ t ∈ Ico 0 T, Real.upperRightDini Z t ≤ ((M * Z t * Real.log (Z t) : ℝ) : EReal)) :
    ∀ t ∈ Icc 0 T, Z t ≤ Z 0 ^ Real.exp (M * t) := fun t ht ↦ by
  have h0 : 0 < Z 0 := (Real.exp_pos 1).trans_le (hZ_ge 0 (left_mem_Icc.mpr (ht.1.trans ht.2)))
  have ht_pos : 0 < Z t := (Real.exp_pos 1).trans_le (hZ_ge t ht)
  rw [Real.rpow_def_of_pos h0, ← Real.exp_log ht_pos]
  exact Real.exp_le_exp.mpr (log_le_mul_exp_of_upperRightDini_le_mul_log hM hZc hZ_ge hd t ht)

/-- **Shifted logarithmic Dini-derivative Grönwall inequality** for nonnegative continuous `Z`. -/
theorem le_double_exp_of_upperRightDini_le_add_mul_log {Z : ℝ → ℝ} {T M : ℝ}
    (hM : 0 ≤ M) (hZc : ContinuousOn Z (Icc 0 T)) (hZ0 : ∀ t ∈ Icc 0 T, 0 ≤ Z t)
    (hd : ∀ t ∈ Ico 0 T,
      Real.upperRightDini Z t ≤ ((M * (1 + Z t) * Real.log (Real.exp 1 + Z t) : ℝ) : EReal)) :
    ∀ t ∈ Icc 0 T, Z t ≤ (Real.exp 1 + Z 0) ^ Real.exp (M * t) - Real.exp 1 := by
  let W : ℝ → ℝ := fun s ↦ Real.exp 1 + Z s
  have hW_ge : ∀ s ∈ Icc 0 T, Real.exp 1 ≤ W s := fun s hs ↦ by dsimp [W]; linarith [hZ0 s hs]
  have hWd : ∀ s ∈ Ico 0 T,
      Real.upperRightDini W s ≤ ((M * W s * Real.log (W s) : ℝ) : EReal) := fun s hs ↦ by
    rw [show Real.upperRightDini W s = Real.upperRightDini Z s by
      simpa only [zero_mul, zero_add, EReal.coe_zero, add_zero, add_comm (Z _)] using
        Real.upperRightDini_add_linear Z 0 (Real.exp 1) s]
    refine (hd s hs).trans (EReal.coe_le_coe_iff.mpr ?_)
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog_nn : 0 ≤ Real.log (W s) := by
      rw [← Real.log_one]
      exact Real.log_le_log zero_lt_one (he1.trans (hW_ge s (Ico_subset_Icc_self hs)))
    dsimp only [W]; nlinarith [mul_nonneg hM hlog_nn]
  intro t ht
  have hW := le_rpow_exp_of_upperRightDini_le_mul_log hM (continuousOn_const.add hZc) hW_ge hWd t ht
  simp only [Pi.add_apply] at hW; linarith

end PowerRootAndDiniGronwall

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness for `coulombField`**: `ρ = 1_{B_1(0)}` lies in
`L¹ ∩ L² ∩ Lᵖ ∩ L∞(ℝ³)` for all `p > 3` and generates a nonzero Coulomb field at `(2, 0, 0)`. -/
theorem coulombField_indicator_unitBall_witness :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := (ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator 1
    MemLp ρ 1 volume ∧ MemLp ρ 2 volume ∧ MemLp ρ ⊤ volume ∧
      (∀ p : ℝ, 3 < p → MemLp ρ (ENNReal.ofReal p) volume) ∧
      coulombField ρ (EuclideanSpace.single 0 2) ≠ 0 := by
  intro ρ
  have hmeas_ball : MeasurableSet (ball (0 : E3) 1) := measurableSet_ball
  have hfin : volume (ball (0 : E3) 1) < ⊤ := measure_ball_lt_top
  have hmemLp_all : ∀ q : ℝ≥0∞, MemLp ρ q volume := fun q ↦
    memLp_indicator_const q hmeas_ball.nullMeasurableSet (1 : ℝ) (Or.inr hfin.ne)
  refine ⟨hmemLp_all 1, hmemLp_all 2, hmemLp_all ⊤, fun p _ ↦ hmemLp_all (ENNReal.ofReal p), ?_⟩
  set x₀ : E3 := EuclideanSpace.single 0 2; set e₀ : E3 := EuclideanSpace.single 0 1
  intro hzero
  have hinner0 : ⟪e₀, coulombField ρ x₀⟫ = 0 := by rw [hzero, inner_zero_right]
  have hx2 : ‖x₀‖ = 2 := by rw [PiLp.norm_single]; norm_num
  have hdist_ge : ∀ y ∈ ball (0 : E3) 1, 1 ≤ ‖x₀ - y‖ := fun y hy ↦ by
    linarith [show ‖y‖ < 1 by simpa [mem_ball] using hy, norm_sub_norm_le x₀ y]
  have hint : Integrable (fun y : E3 ↦ ρ y • coulombForceKernel (x₀ - y)) volume := by
    have hdom : Integrable ((ball (0 : E3) 1).indicator (fun _ : E3 ↦ (4 * Real.pi)⁻¹)) volume :=
      (integrableOn_const (hs := hfin.ne)).integrable_indicator hmeas_ball
    refine hdom.mono'
      (((measurable_const.indicator hmeas_ball : Measurable ρ).aestronglyMeasurable).smul
        (measurable_coulombForceKernel.comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ ball (0 : E3) 1
    · rw [Set.indicator_of_mem hy, norm_smul, norm_coulombForceKernel]
      simp only [ρ, Set.indicator_of_mem hy, Pi.one_apply, norm_one, one_mul]
      have hpow : ‖x₀ - y‖ ^ (-2 : ℝ) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos one_pos (hdist_ge y hy) (by norm_num : (-2 : ℝ) ≤ 0)
      nlinarith [inv_nonneg.mpr (show 0 ≤ 4 * Real.pi by positivity)]
    · simp [ρ, Set.indicator_of_notMem hy]
  have hinner_eq : ⟪e₀, coulombField ρ x₀⟫ =
      ∫ y in ball (0 : E3) 1, (4 * Real.pi)⁻¹ * ‖x₀ - y‖ ^ (-3 : ℝ) * ⟪e₀, x₀ - y⟫ := by
    rw [coulombField_def, ← integral_inner hint e₀, ← integral_indicator hmeas_ball]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ ball (0 : E3) 1
    · simp only [ρ, Set.indicator_of_mem hy, Pi.one_apply, one_smul, coulombForceKernel_def,
        inner_smul_right]; ring
    · simp [ρ, Set.indicator_of_notMem hy]
  have hlow : ∀ y ∈ ball (0 : E3) 1,
      (4 * Real.pi)⁻¹ * (3 : ℝ) ^ (-3 : ℝ) ≤
        (4 * Real.pi)⁻¹ * ‖x₀ - y‖ ^ (-3 : ℝ) * ⟪e₀, x₀ - y⟫ := fun y hy ↦ by
    have hy1 : ‖y‖ < 1 := by simpa [mem_ball] using hy
    have hpow : (3 : ℝ) ^ (-3 : ℝ) ≤ ‖x₀ - y‖ ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hdist_ge y hy])
        ((norm_sub_le x₀ y).trans (by linarith)) (by norm_num)
    have hye : |⟪e₀, y⟫| ≤ 1 := (abs_real_inner_le_norm e₀ y).trans
      (by rw [show ‖e₀‖ = 1 by rw [PiLp.norm_single]; norm_num, one_mul]; exact hy1.le)
    have hge1 : 1 ≤ ⟪e₀, x₀ - y⟫ := by
      rw [inner_sub_right, show ⟪e₀, x₀⟫ = 2 by simp [x₀, e₀, EuclideanSpace.inner_single_left]]
      linarith [(abs_le.mp hye).2]
    calc
      (4 * Real.pi)⁻¹ * (3 : ℝ) ^ (-3 : ℝ) = (4 * Real.pi)⁻¹ * (3 : ℝ) ^ (-3 : ℝ) * 1 := by ring
      _ ≤ (4 * Real.pi)⁻¹ * ‖x₀ - y‖ ^ (-3 : ℝ) * ⟪e₀, x₀ - y⟫ := by gcongr
  have hint_inner : IntegrableOn
      (fun y : E3 ↦ (4 * Real.pi)⁻¹ * ‖x₀ - y‖ ^ (-3 : ℝ) * ⟪e₀, x₀ - y⟫)
      (ball (0 : E3) 1) volume :=
    ((innerSL ℝ e₀).integrable_comp hint).integrableOn.congr_fun (fun y hy ↦ by
      simp only [innerSL_apply_apply, ρ, Set.indicator_of_mem hy, Pi.one_apply, one_smul,
        coulombForceKernel_def, inner_smul_right]; ring) hmeas_ball
  have hpos_int : (4 * Real.pi)⁻¹ * (3 : ℝ) ^ (-3 : ℝ) * volume.real (ball (0 : E3) 1) ≤
      ⟪e₀, coulombField ρ x₀⟫ := by
    rw [hinner_eq]
    refine (Eq.le (by rw [setIntegral_const, smul_eq_mul, mul_comm])).trans
      (setIntegral_mono_on (integrableOn_const (hs := hfin.ne)) hint_inner hmeas_ball hlow)
  have hvol_pos : 0 < volume.real (ball (0 : E3) 1) := by rw [volume_real_unitBall_E3]; positivity
  linarith [show 0 < (4 * Real.pi)⁻¹ * (3 : ℝ) ^ (-3 : ℝ) * volume.real (ball (0 : E3) 1) by
    positivity]

/-- **Sharpness witness for `le_mul_exp_of_upperRightDini_le_linear`**: `Z(t) = c * exp(a * t)`. -/
theorem linear_dini_gronwall_equality_witness (a c T : ℝ) :
    let Z : ℝ → ℝ := fun t ↦ c * Real.exp (a * t)
    ContinuousOn Z (Icc 0 T) ∧
      (∀ t ∈ Ico 0 T, Real.upperRightDini Z t ≤ ((a * Z t + 0 : ℝ) : EReal)) ∧
      (∀ t ∈ Icc 0 T, Z t = (Z 0 + 0 * t) * Real.exp (a * t)) := by
  intro Z
  refine ⟨(continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn, fun t _ ↦ ?_, fun t _ ↦ by simp [Z]⟩
  have hd : HasDerivAt Z (a * Z t) t := by
    have h1 : HasDerivAt (fun s ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
    simpa only [Z, mul_comm, mul_left_comm, mul_assoc] using h1.exp.const_mul c
  rw [Real.upperRightDini_eq_of_hasDerivAt hd, add_zero]

/-- **Sharpness witness for `le_rpow_exp_of_upperRightDini_le_mul_log`**: `Z(t) = e^{e^{Mt}}`. -/
theorem log_dini_gronwall_equality_witness {M : ℝ} (hM : 0 ≤ M) (T : ℝ) :
    let Z : ℝ → ℝ := fun t ↦ Real.exp (Real.exp (M * t))
    ContinuousOn Z (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, Real.exp 1 ≤ Z t) ∧
      (∀ t ∈ Ico 0 T, Real.upperRightDini Z t ≤ ((M * Z t * Real.log (Z t) : ℝ) : EReal)) ∧
      (∀ t ∈ Icc 0 T, Z t = Z 0 ^ Real.exp (M * t)) := by
  intro Z
  refine ⟨(Real.continuous_exp.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn,
    fun t ht ↦ Real.exp_le_exp.mpr (Real.one_le_exp (mul_nonneg hM ht.1)), fun t _ ↦ ?_,
    fun t _ ↦ by
      dsimp only [Z]
      rw [mul_zero, Real.exp_zero, Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]⟩
  have hd : HasDerivAt Z (M * Z t * Real.log (Z t)) t := by
    refine (by simpa using (hasDerivAt_id t).const_mul M :
      HasDerivAt (fun s ↦ M * s) M t).exp.exp.congr_deriv ?_
    dsimp only [Z]; rw [Real.log_exp]; ring
  rw [Real.upperRightDini_eq_of_hasDerivAt hd]

end Witnesses

end KineticTransport
