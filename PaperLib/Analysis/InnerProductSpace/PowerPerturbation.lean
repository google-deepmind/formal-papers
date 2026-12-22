module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison

/-!
# Operator Power Perturbation Bounds on Real Hilbert Spaces

Operator Hölder perturbation bounds for fractional powers `0 < r ≤ 1` and operator Lipschitz
perturbation bounds for superlinear powers `1 ≤ r` of positive bounded operators `A, B : H →L[ℝ] H`
on an arbitrary real Hilbert space `H`, proved via the Balakrishnan--Löwner integral representations
of `CFC.rpow` and positive resolvent estimates.

## Main declarations

* Positive resolvent bounds:
  `ContinuousLinearMap.isUnit_smul_one_add_of_nonneg`,
  `ContinuousLinearMap.ringInverse_smul_one_add_eq_cfc`,
  `ContinuousLinearMap.opNorm_ringInverse_smul_one_add_le`,
  `ContinuousLinearMap.opNorm_smul_ringInverse_smul_one_add_le`,
  `ContinuousLinearMap.opNorm_mul_ringInverse_smul_one_add_le`,
  `ContinuousLinearMap.ringInverse_smul_one_add_sub`.
* Operator Hölder perturbation bound for `0 < r ≤ 1`:
  `ContinuousLinearMap.rpowHolderConst`, `ContinuousLinearMap.rpowHolderConst_def`,
  `ContinuousLinearMap.rpowHolderConst_one`, `ContinuousLinearMap.rpowHolderConst_pos`,
  `ContinuousLinearMap.norm_rpow_sub_rpow_le_of_le_one`.
* Operator Lipschitz perturbation bound for `1 ≤ r`:
  `ContinuousLinearMap.norm_pow_sub_pow_le`,
  `ContinuousLinearMap.norm_rpow_sub_rpow_le_of_mem_Ioo_one_two`,
  `ContinuousLinearMap.norm_rpow_sub_rpow_le_of_one_le`.
* Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`:
  `ContinuousLinearMap.witness_rpow_perturbation_finTwo`,
  `ContinuousLinearMap.not_lipschitz_rpow_half_finTwo`.

## References

* Gilles Germain, *The general regularisation scheme applied to conditional density estimation*,
  arXiv:2605.09717 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace ContinuousLinearMap

/-! ### Positive Resolvent Bounds -/

section PositiveResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma spectrum_add_pos_ne_zero {A : H →L[ℝ] H} (hA : 0 ≤ A) {t : ℝ} (ht : 0 < t) :
    ∀ x ∈ spectrum ℝ A, t + x ≠ 0 := by
  intro x hx
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA hx
  linarith

private lemma continuousOn_inv_add_spectrum {A : H →L[ℝ] H} (hA : 0 ≤ A) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun x : ℝ ↦ (t + x)⁻¹) (spectrum ℝ A) :=
  (continuousOn_const.add continuousOn_id).inv₀ (spectrum_add_pos_ne_zero hA ht)

private lemma cfc_add_eq_smul_one_add {A : H →L[ℝ] H} (hA : 0 ≤ A) (t : ℝ) :
    cfc (fun x : ℝ ↦ t + x) A = t • (1 : H →L[ℝ] H) + A := by
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  rw [cfc_add (R := ℝ) (f := fun _ ↦ t) (g := fun x ↦ x) (a := A)
    continuousOn_const continuousOn_id, cfc_const t A hsa, cfc_id' ℝ A hsa,
    Algebra.algebraMap_eq_smul_one]

/-- For a positive bounded operator `A` on a real Hilbert space and `0 < t`, the shifted operator
`t • 1 + A` is invertible in `H →L[ℝ] H`. -/
theorem isUnit_smul_one_add_of_nonneg {A : H →L[ℝ] H} (hA : 0 ≤ A) {t : ℝ} (ht : 0 < t) :
    IsUnit (t • (1 : H →L[ℝ] H) + A) := by
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have hcont := continuousOn_inv_add_spectrum hA ht
  have hmul : (t • (1 : H →L[ℝ] H) + A) * cfc (fun x : ℝ ↦ (t + x)⁻¹) A = 1 := by
    rw [← cfc_add_eq_smul_one_add hA t,
      ← cfc_mul (R := ℝ) (fun x : ℝ ↦ t + x) (fun x : ℝ ↦ (t + x)⁻¹) A
        (continuousOn_const.add continuousOn_id) hcont,
      ← cfc_one ℝ A hsa]
    exact cfc_congr fun x hx ↦ mul_inv_cancel₀ (spectrum_add_pos_ne_zero hA ht x hx)
  have hmul' : cfc (fun x : ℝ ↦ (t + x)⁻¹) A * (t • (1 : H →L[ℝ] H) + A) = 1 := by
    rw [← cfc_add_eq_smul_one_add hA t,
      ← cfc_mul (R := ℝ) (fun x : ℝ ↦ (t + x)⁻¹) (fun x : ℝ ↦ t + x) A
        hcont (continuousOn_const.add continuousOn_id),
      ← cfc_one ℝ A hsa]
    exact cfc_congr fun x hx ↦ inv_mul_cancel₀ (spectrum_add_pos_ne_zero hA ht x hx)
  exact ⟨⟨t • (1 : H →L[ℝ] H) + A, cfc (fun x : ℝ ↦ (t + x)⁻¹) A, hmul, hmul'⟩, rfl⟩

/-- For a positive bounded operator `A` on a real Hilbert space and `0 < t`, the resolvent
`Ring.inverse (t • 1 + A)` coincides with `cfc (fun x ↦ (t + x)⁻¹) A`. -/
theorem ringInverse_smul_one_add_eq_cfc {A : H →L[ℝ] H} (hA : 0 ≤ A) {t : ℝ} (ht : 0 < t) :
    Ring.inverse (t • (1 : H →L[ℝ] H) + A) = cfc (fun x : ℝ ↦ (t + x)⁻¹) A := by
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have hcont := continuousOn_inv_add_spectrum hA ht
  have hmul : (t • (1 : H →L[ℝ] H) + A) * cfc (fun x : ℝ ↦ (t + x)⁻¹) A = 1 := by
    rw [← cfc_add_eq_smul_one_add hA t,
      ← cfc_mul (R := ℝ) (fun x : ℝ ↦ t + x) (fun x : ℝ ↦ (t + x)⁻¹) A
        (continuousOn_const.add continuousOn_id) hcont,
      ← cfc_one ℝ A hsa]
    exact cfc_congr fun x hx ↦ mul_inv_cancel₀ (spectrum_add_pos_ne_zero hA ht x hx)
  calc Ring.inverse (t • (1 : H →L[ℝ] H) + A)
      = Ring.inverse (t • (1 : H →L[ℝ] H) + A) *
          ((t • (1 : H →L[ℝ] H) + A) * cfc (fun x : ℝ ↦ (t + x)⁻¹) A) := by
          rw [hmul, mul_one]
    _ = (Ring.inverse (t • (1 : H →L[ℝ] H) + A) * (t • (1 : H →L[ℝ] H) + A)) *
          cfc (fun x : ℝ ↦ (t + x)⁻¹) A := (mul_assoc _ _ _).symm
    _ = cfc (fun x : ℝ ↦ (t + x)⁻¹) A := by
          rw [Ring.inverse_mul_cancel _ (isUnit_smul_one_add_of_nonneg hA ht), one_mul]

/-- For a positive bounded operator `A` and `0 < t`, `‖Ring.inverse (t • 1 + A)‖ ≤ t⁻¹`. -/
theorem opNorm_ringInverse_smul_one_add_le {A : H →L[ℝ] H} (hA : 0 ≤ A) {t : ℝ} (ht : 0 < t) :
    ‖Ring.inverse (t • (1 : H →L[ℝ] H) + A)‖ ≤ t⁻¹ := by
  rw [ringInverse_smul_one_add_eq_cfc hA ht]
  refine norm_cfc_le (inv_nonneg.mpr ht.le) fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA hx
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_anti₀ ht (by linarith)

/-- For a positive bounded operator `A` and `0 < t`, `‖t • Ring.inverse (t • 1 + A)‖ ≤ 1`. -/
theorem opNorm_smul_ringInverse_smul_one_add_le {A : H →L[ℝ] H} (hA : 0 ≤ A) {t : ℝ}
    (ht : 0 < t) :
    ‖t • Ring.inverse (t • (1 : H →L[ℝ] H) + A)‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  calc t * ‖Ring.inverse (t • (1 : H →L[ℝ] H) + A)‖
      ≤ t * t⁻¹ := mul_le_mul_of_nonneg_left (opNorm_ringInverse_smul_one_add_le hA ht) ht.le
    _ = 1 := mul_inv_cancel₀ ht.ne'

/-- For a positive bounded operator `A` with `‖A‖ ≤ M` (`0 ≤ M`) and `0 < t`,
`‖A * Ring.inverse (t • 1 + A)‖ ≤ M / (t + M)`. -/
theorem opNorm_mul_ringInverse_smul_one_add_le {A : H →L[ℝ] H} (hA : 0 ≤ A) {t M : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M) (hAM : ‖A‖ ≤ M) :
    ‖A * Ring.inverse (t • (1 : H →L[ℝ] H) + A)‖ ≤ M / (t + M) := by
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have hcont := continuousOn_inv_add_spectrum hA ht
  have heq : A * Ring.inverse (t • (1 : H →L[ℝ] H) + A) =
      cfc (fun x : ℝ ↦ x * (t + x)⁻¹) A := by
    rw [ringInverse_smul_one_add_eq_cfc hA ht,
      cfc_mul (R := ℝ) (fun x : ℝ ↦ x) (fun x : ℝ ↦ (t + x)⁻¹) A continuousOn_id hcont,
      cfc_id' ℝ A hsa]
  rw [heq]
  refine norm_cfc_le (div_nonneg hM (by linarith)) fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA hx
  have hxM : x ≤ M := by
    have hnx : ‖x‖ ≤ ‖A‖ := IsometricContinuousFunctionalCalculus.norm_spectrum_le A hx hsa
    rw [Real.norm_of_nonneg hx0] at hnx
    exact hnx.trans hAM
  rw [Real.norm_of_nonneg (mul_nonneg hx0 (inv_nonneg.mpr (by linarith))), ← div_eq_mul_inv,
    div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Second resolvent identity for positive operators: for `0 ≤ A`, `0 ≤ B`, and `0 < t`,
`Ring.inverse (t • 1 + B) - Ring.inverse (t • 1 + A) =
  Ring.inverse (t • 1 + B) * (A - B) * Ring.inverse (t • 1 + A)`. -/
theorem ringInverse_smul_one_add_sub {A B : H →L[ℝ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) {t : ℝ}
    (ht : 0 < t) :
    Ring.inverse (t • (1 : H →L[ℝ] H) + B) - Ring.inverse (t • (1 : H →L[ℝ] H) + A) =
      Ring.inverse (t • (1 : H →L[ℝ] H) + B) * (A - B) *
        Ring.inverse (t • (1 : H →L[ℝ] H) + A) := by
  set RA := Ring.inverse (t • (1 : H →L[ℝ] H) + A)
  set RB := Ring.inverse (t • (1 : H →L[ℝ] H) + B)
  have hAinv : (t • (1 : H →L[ℝ] H) + A) * RA = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_smul_one_add_of_nonneg hA ht)
  have hBinv : RB * (t • (1 : H →L[ℝ] H) + B) = 1 :=
    Ring.inverse_mul_cancel _ (isUnit_smul_one_add_of_nonneg hB ht)
  have hdiff : A - B = (t • (1 : H →L[ℝ] H) + A) - (t • (1 : H →L[ℝ] H) + B) := by abel
  calc RB - RA
      = RB * ((t • (1 : H →L[ℝ] H) + A) * RA) - (RB * (t • (1 : H →L[ℝ] H) + B)) * RA := by
          rw [hAinv, hBinv, mul_one, one_mul]
    _ = RB * ((t • (1 : H →L[ℝ] H) + A) - (t • (1 : H →L[ℝ] H) + B)) * RA := by
          simp only [mul_sub, sub_mul, mul_assoc]
    _ = RB * (A - B) * RA := by rw [← hdiff]

end PositiveResolvent

/-! ### Operator Hölder Perturbation Bound for `0 < r ≤ 1` -/

section OperatorHolder

/-- Explicit Hölder constant for the operator power perturbation bound
`‖A ^ r - B ^ r‖ ≤ C * ‖A - B‖ ^ r` when `0 < r ≤ 1`. Equals `1` at `r = 1` and
`(∫ t in Set.Ioi 0, Real.rpowIntegrand₀₁ r t 1)⁻¹ * (2 / r + 1 / (1 - r))` for `r ∈ (0, 1)`. -/
def rpowHolderConst (r : ℝ) : ℝ :=
  if r = 1 then 1
  else (∫ t in Set.Ioi (0 : ℝ), Real.rpowIntegrand₀₁ r t 1)⁻¹ * (2 / r + 1 / (1 - r))

/-- Definitional equation for `ContinuousLinearMap.rpowHolderConst`. -/
theorem rpowHolderConst_def (r : ℝ) :
    rpowHolderConst r =
      if r = 1 then 1
      else (∫ t in Set.Ioi (0 : ℝ), Real.rpowIntegrand₀₁ r t 1)⁻¹ * (2 / r + 1 / (1 - r)) := by
  rfl

/-- At `r = 1`, `rpowHolderConst 1 = 1`. -/
@[simp, grind =]
theorem rpowHolderConst_one : rpowHolderConst 1 = 1 := by
  rw [rpowHolderConst_def]
  simp

/-- For `0 < r ≤ 1`, `rpowHolderConst r` is strictly positive. -/
theorem rpowHolderConst_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 < rpowHolderConst r := by
  rw [rpowHolderConst_def]
  split_ifs with h1
  · exact zero_lt_one
  · have hr_lt : r < 1 := lt_of_le_of_ne hr1 h1
    have hI : 0 < ∫ t in Set.Ioi (0 : ℝ), Real.rpowIntegrand₀₁ r t 1 :=
      Real.integral_rpowIntegrand₀₁_one_pos ⟨hr0, hr_lt⟩
    have hsub : 0 < 1 - r := sub_pos.mpr hr_lt
    positivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma rpow_eq_const_mul_integral_cfcₙ_rpowIntegrand₀₁ {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {A : H →L[ℝ] H} (hA : 0 ≤ A) :
    IntegrableOn (fun t : ℝ ↦ cfcₙ (Real.rpowIntegrand₀₁ r t) A) (Ioi 0) ∧
      A ^ r = (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ r t 1)⁻¹ •
        ∫ t in Ioi (0 : ℝ), cfcₙ (Real.rpowIntegrand₀₁ r t) A := by
  nontriviality H →L[ℝ] H
  have hCpos : 0 < (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ r t 1)⁻¹ :=
    inv_pos.mpr (Real.integral_rpowIntegrand₀₁_one_pos hr)
  let C : ℝ≥0 := ⟨(∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ r t 1)⁻¹, hCpos.le⟩
  let μ : Measure ℝ := C • volume
  let maxr : ℝ := sSup (quasispectrum ℝ A)
  have hqspec_nonneg : quasispectrum ℝ A ⊆ Ici 0 := fun z hz ↦
    quasispectrum_nonneg_of_nonneg A hA z hz
  have hmaxr_nonneg : 0 ≤ maxr :=
    le_csSup_of_le (b := 0) (quasispectrum.isCompact ℝ A).bddAbove
      (quasispectrum.zero_mem ℝ A) le_rfl
  let bound : ℝ → ℝ := fun t ↦ ‖Real.rpowIntegrand₀₁ r t maxr‖
  have hf : ContinuousOn (Function.uncurry (Real.rpowIntegrand₀₁ r))
      (Ioi (0 : ℝ) ×ˢ quasispectrum ℝ A) :=
    Real.continuousOn_rpowIntegrand₀₁_uncurry hr (quasispectrum ℝ A) hqspec_nonneg
  have hbound_vol : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ z ∈ quasispectrum ℝ A, ‖Real.rpowIntegrand₀₁ r t z‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    have hz0 : 0 ≤ z := hqspec_nonneg hz
    dsimp only [bound]
    rw [Real.norm_of_nonneg (Real.rpowIntegrand₀₁_nonneg hr.1 ht.le hz0),
      Real.norm_of_nonneg (Real.rpowIntegrand₀₁_nonneg hr.1 ht.le hmaxr_nonneg)]
    exact Real.rpowIntegrand₀₁_monotoneOn hr ht.le hz0 hmaxr_nonneg
      (le_csSup (quasispectrum.isCompact ℝ A).bddAbove hz)
  have hbound_fin_vol : HasFiniteIntegral bound (volume.restrict (Ioi (0 : ℝ))) := by
    rw [hasFiniteIntegral_norm_iff]
    exact (Real.integrableOn_rpowIntegrand₀₁_Ioi hr hmaxr_nonneg).2
  have hmapzero_vol : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), Real.rpowIntegrand₀₁ r t 0 = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    exact Real.rpowIntegrand₀₁_zero_right
  have hint_vol : IntegrableOn (fun t : ℝ ↦ cfcₙ (Real.rpowIntegrand₀₁ r t) A) (Ioi 0) :=
    integrableOn_cfcₙ measurableSet_Ioi (Real.rpowIntegrand₀₁ r) bound A hf hmapzero_vol
      hbound_vol hbound_fin_vol hA.isSelfAdjoint
  have hcfc_int : cfcₙ (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ r t x) A =
      ∫ t in Ioi (0 : ℝ), cfcₙ (Real.rpowIntegrand₀₁ r t) A :=
    cfcₙ_setIntegral measurableSet_Ioi (Real.rpowIntegrand₀₁ r) bound A hf hmapzero_vol
      hbound_vol hbound_fin_vol hA.isSelfAdjoint
  refine ⟨hint_vol, ?_⟩
  let r' : ℝ≥0 := ⟨r, hr.1.le⟩
  have hr' : 0 < r' := hr.1
  calc A ^ r
      = A ^ r' := (CFC.nnrpow_eq_rpow hr').symm
    _ = cfcₙ (fun x : ℝ ↦ x ^ r) A := CFC.nnrpow_eq_cfcₙ_real A r' hA
    _ = cfcₙ (fun x : ℝ ↦ (C : ℝ) * ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ r t x) A := by
          refine cfcₙ_congr fun x hx ↦ ?_
          exact Real.rpow_eq_const_mul_integral hr (hqspec_nonneg hx)
    _ = (C : ℝ) • cfcₙ (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ r t x) A := by
          have hcont_int : ContinuousOn (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ r t x)
              (quasispectrum ℝ A) := by
            refine ContinuousOn.congr (f := fun x : ℝ ↦ x ^ r *
                ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ r t 1) ?_ ?_
            · exact (continuousOn_id.rpow_const fun x _ ↦ Or.inr hr.1.le).mul continuousOn_const
            · intro x hx
              exact Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hr (hqspec_nonneg hx)
          exact cfcₙ_smul (R := ℝ) (C : ℝ) _ A hcont_int (by simp)
    _ = (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ r t 1)⁻¹ •
          ∫ t in Ioi (0 : ℝ), cfcₙ (Real.rpowIntegrand₀₁ r t) A := by
          rw [hcfc_int]; rfl

private lemma cfcₙ_rpowIntegrand₀₁_sub {r t : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (ht : 0 < t)
    {A B : H →L[ℝ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    cfcₙ (Real.rpowIntegrand₀₁ r t) A - cfcₙ (Real.rpowIntegrand₀₁ r t) B =
      t ^ r • (Ring.inverse (t • (1 : H →L[ℝ] H) + B) -
        Ring.inverse (t • (1 : H →L[ℝ] H) + A)) := by
  have heval : ∀ {X : H →L[ℝ] H}, 0 ≤ X →
      cfcₙ (Real.rpowIntegrand₀₁ r t) X =
        t ^ (r - 1) • (1 : H →L[ℝ] H) - t ^ r • Ring.inverse (t • (1 : H →L[ℝ] H) + X) := by
    intro X hX
    have hsa : IsSelfAdjoint X := hX.isSelfAdjoint
    have hcont_inv := continuousOn_inv_add_spectrum hX ht
    have hcont_q : ContinuousOn (Real.rpowIntegrand₀₁ r t) (quasispectrum ℝ X) :=
      (Real.continuousOn_rpowIntegrand₀₁_Ici hr ht).mono fun x hx ↦
        quasispectrum_nonneg_of_nonneg X hX x hx
    rw [cfcₙ_eq_cfc (hf := hcont_q), Real.rpowIntegrand₀₁_eq_sub hr.2.ne ht,
      cfc_sub (R := ℝ) (fun _ : ℝ ↦ t ^ (r - 1)) (fun x : ℝ ↦ t ^ r * (t + x)⁻¹) X
        continuousOn_const (continuousOn_const.mul hcont_inv),
      cfc_const (t ^ (r - 1)) X hsa, Algebra.algebraMap_eq_smul_one,
      cfc_const_mul (t ^ r) (fun x : ℝ ↦ (t + x)⁻¹) X hcont_inv,
      ringInverse_smul_one_add_eq_cfc hX ht]
  rw [heval hA, heval hB, smul_sub]
  abel

private lemma norm_cfcₙ_rpowIntegrand₀₁_le {r t : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (ht : 0 < t)
    {A : H →L[ℝ] H} (hA : 0 ≤ A) :
    ‖cfcₙ (Real.rpowIntegrand₀₁ r t) A‖ ≤ t ^ (r - 1) := by
  refine norm_cfcₙ_le fun x hx ↦ ?_
  have hx0 : 0 ≤ x := quasispectrum_nonneg_of_nonneg A hA x hx
  rw [Real.norm_of_nonneg (Real.rpowIntegrand₀₁_nonneg hr.1 ht.le hx0)]
  exact Real.rpowIntegrand₀₁_le_rpow_sub_one hr ht.le hx0

private lemma integral_Ioc_rpow_sub_one {r δ : ℝ} (hr0 : 0 < r) (hδ : 0 < δ) :
    ∫ t in Ioc (0 : ℝ) δ, t ^ (r - 1) = δ ^ r / r := by
  rw [← intervalIntegral.integral_of_le hδ.le,
    integral_rpow (Or.inl (by linarith))]
  rw [show r - 1 + 1 = r by ring, Real.zero_rpow hr0.ne', sub_zero]

private lemma integral_Ioi_rpow_sub_two {r δ : ℝ} (hr1 : r < 1) (hδ : 0 < δ) :
    ∫ t in Ioi δ, t ^ (r - 2) = δ ^ (r - 1) / (1 - r) := by
  rw [integral_Ioi_rpow_of_lt (by linarith) hδ]
  have h1 : r - 2 + 1 = r - 1 := by ring
  rw [h1, neg_div, ← div_neg, show -(r - 1) = 1 - r by ring]

/-- **Operator Hölder perturbation bound for `0 < r ≤ 1`.** For positive bounded operators `A` and
`B` on a real Hilbert space and `0 < r ≤ 1`,
`‖A ^ r - B ^ r‖ ≤ rpowHolderConst r * ‖A - B‖ ^ r`. -/
theorem norm_rpow_sub_rpow_le_of_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {A B : H →L[ℝ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ‖A ^ r - B ^ r‖ ≤ rpowHolderConst r * ‖A - B‖ ^ r := by
  rcases eq_or_lt_of_le hr1 with rfl | hr_lt
  · rw [CFC.rpow_one A hA, CFC.rpow_one B hB, rpowHolderConst_one, one_mul, Real.rpow_one]
  by_cases hAB : A = B
  · subst hAB
    simp only [sub_self, norm_zero, Real.zero_rpow hr0.ne', mul_zero, le_rfl]
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0, hr_lt⟩
  set δ : ℝ := ‖A - B‖
  have hδ : 0 < δ := norm_sub_pos_iff.mpr hAB
  obtain ⟨hintA, hrepA⟩ := rpow_eq_const_mul_integral_cfcₙ_rpowIntegrand₀₁ hr hA
  obtain ⟨hintB, hrepB⟩ := rpow_eq_const_mul_integral_cfcₙ_rpowIntegrand₀₁ hr hB
  set C : ℝ := (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ r t 1)⁻¹
  have hCpos : 0 < C := inv_pos.mpr (Real.integral_rpowIntegrand₀₁_one_pos hr)
  set F : ℝ → H →L[ℝ] H :=
    fun t ↦ cfcₙ (Real.rpowIntegrand₀₁ r t) A - cfcₙ (Real.rpowIntegrand₀₁ r t) B
  have hintF : IntegrableOn F (Ioi 0) := hintA.sub hintB
  have hdiff : A ^ r - B ^ r = C • ∫ t in Ioi (0 : ℝ), F t := by
    rw [hrepA, hrepB, ← smul_sub, ← integral_sub hintA hintB]
  have hsplit : ∫ t in Ioi (0 : ℝ), F t =
      (∫ t in Ioc (0 : ℝ) δ, F t) + (∫ t in Ioi δ, F t) := by
    rw [← Ioc_union_Ioi_eq_Ioi hδ.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hintF.mono_set Ioc_subset_Ioi_self) (hintF.mono_set (Ioi_subset_Ioi hδ.le))]
  have hIoc_int : IntegrableOn (fun t : ℝ ↦ 2 * t ^ (r - 1)) (Ioc 0 δ) := by
    have hbase : IntegrableOn (fun t : ℝ ↦ t ^ (r - 1)) (Ioc 0 δ) := by
      rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm,
        intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
      linarith
    exact hbase.const_mul 2
  have hIoc_bound : ‖∫ t in Ioc (0 : ℝ) δ, F t‖ ≤ (2 / r) * δ ^ r := by
    calc ‖∫ t in Ioc (0 : ℝ) δ, F t‖
        ≤ ∫ t in Ioc (0 : ℝ) δ, ‖F t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc (0 : ℝ) δ, 2 * t ^ (r - 1) := by
          refine setIntegral_mono_on (hintF.mono_set Ioc_subset_Ioi_self).norm hIoc_int
            measurableSet_Ioc fun t ht ↦ ?_
          calc ‖F t‖
              ≤ ‖cfcₙ (Real.rpowIntegrand₀₁ r t) A‖ + ‖cfcₙ (Real.rpowIntegrand₀₁ r t) B‖ :=
                norm_sub_le _ _
            _ ≤ t ^ (r - 1) + t ^ (r - 1) :=
                add_le_add (norm_cfcₙ_rpowIntegrand₀₁_le hr ht.1 hA)
                  (norm_cfcₙ_rpowIntegrand₀₁_le hr ht.1 hB)
            _ = 2 * t ^ (r - 1) := by ring
      _ = 2 * ∫ t in Ioc (0 : ℝ) δ, t ^ (r - 1) := integral_const_mul 2 _
      _ = 2 * (δ ^ r / r) := by rw [integral_Ioc_rpow_sub_one hr0 hδ]
      _ = (2 / r) * δ ^ r := by ring
  have hIoi_int : IntegrableOn (fun t : ℝ ↦ t ^ (r - 2) * δ) (Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hδ).mul_const δ
  have hIoi_bound : ‖∫ t in Ioi δ, F t‖ ≤ (1 / (1 - r)) * δ ^ r := by
    calc ‖∫ t in Ioi δ, F t‖
        ≤ ∫ t in Ioi δ, ‖F t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi δ, t ^ (r - 2) * δ := by
          refine setIntegral_mono_on (hintF.mono_set (Ioi_subset_Ioi hδ.le)).norm hIoi_int
            measurableSet_Ioi fun t ht ↦ ?_
          have ht0 : 0 < t := hδ.trans ht
          rw [show F t = t ^ r • (Ring.inverse (t • (1 : H →L[ℝ] H) + B) -
              Ring.inverse (t • (1 : H →L[ℝ] H) + A)) from
            cfcₙ_rpowIntegrand₀₁_sub hr ht0 hA hB,
            ringInverse_smul_one_add_sub hA hB ht0, norm_smul,
            Real.norm_of_nonneg (Real.rpow_nonneg ht0.le r)]
          have hmul : ‖Ring.inverse (t • (1 : H →L[ℝ] H) + B) * (A - B) *
              Ring.inverse (t • (1 : H →L[ℝ] H) + A)‖ ≤ t⁻¹ * δ * t⁻¹ := by
            calc ‖Ring.inverse (t • (1 : H →L[ℝ] H) + B) * (A - B) *
                    Ring.inverse (t • (1 : H →L[ℝ] H) + A)‖
                ≤ ‖Ring.inverse (t • (1 : H →L[ℝ] H) + B) * (A - B)‖ *
                    ‖Ring.inverse (t • (1 : H →L[ℝ] H) + A)‖ := norm_mul_le _ _
              _ ≤ (‖Ring.inverse (t • (1 : H →L[ℝ] H) + B)‖ * δ) *
                    ‖Ring.inverse (t • (1 : H →L[ℝ] H) + A)‖ :=
                  mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
              _ ≤ (t⁻¹ * δ) * t⁻¹ := by
                  refine mul_le_mul
                    (mul_le_mul_of_nonneg_right (opNorm_ringInverse_smul_one_add_le hB ht0)
                      (norm_nonneg _))
                    (opNorm_ringInverse_smul_one_add_le hA ht0)
                    (norm_nonneg _) (by positivity)
          have hr2 : t ^ r * (t⁻¹ * δ * t⁻¹) = t ^ (r - 2) * δ := by
            have hpow : t ^ (r - 2) = t ^ r * t⁻¹ * t⁻¹ := by
              rw [show r - 2 = (r - 1) - 1 by ring, Real.rpow_sub_one ht0.ne',
                Real.rpow_sub_one ht0.ne', div_eq_mul_inv, div_eq_mul_inv]
            rw [hpow]; ring
          calc t ^ r * ‖Ring.inverse (t • (1 : H →L[ℝ] H) + B) * (A - B) *
                  Ring.inverse (t • (1 : H →L[ℝ] H) + A)‖
              ≤ t ^ r * (t⁻¹ * δ * t⁻¹) :=
                mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg ht0.le r)
            _ = t ^ (r - 2) * δ := hr2
      _ = (∫ t in Ioi δ, t ^ (r - 2)) * δ := integral_mul_const δ _
      _ = (δ ^ (r - 1) / (1 - r)) * δ := by rw [integral_Ioi_rpow_sub_two hr_lt hδ]
      _ = (1 / (1 - r)) * (δ ^ (r - 1) * δ) := by ring
      _ = (1 / (1 - r)) * δ ^ r := by
          rw [← Real.rpow_add_one hδ.ne', show r - 1 + 1 = r by ring]
  have hconst : rpowHolderConst r = C * (2 / r + 1 / (1 - r)) := by
    rw [rpowHolderConst_def, ite_eq_right]
    intro h1
    exact absurd h1 hr_lt.ne
  rw [hconst, hdiff, norm_smul, Real.norm_of_nonneg hCpos.le, hsplit]
  calc C * ‖(∫ t in Ioc (0 : ℝ) δ, F t) + (∫ t in Ioi δ, F t)‖
      ≤ C * (‖∫ t in Ioc (0 : ℝ) δ, F t‖ + ‖∫ t in Ioi δ, F t‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hCpos.le
    _ ≤ C * ((2 / r) * δ ^ r + (1 / (1 - r)) * δ ^ r) :=
        mul_le_mul_of_nonneg_left (add_le_add hIoc_bound hIoi_bound) hCpos.le
    _ = C * (2 / r + 1 / (1 - r)) * δ ^ r := by ring

end OperatorHolder

/-! ### Operator Lipschitz Perturbation Bound for `1 ≤ r` -/

section NaturalPowers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Operator Lipschitz bound for natural powers: if `‖A‖ ≤ M` and `‖B‖ ≤ M` (`0 ≤ M`), then
`‖A ^ k - B ^ k‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖A - B‖`. -/
theorem norm_pow_sub_pow_le {A B : H →L[ℝ] H} {M : ℝ} (hM : 0 ≤ M)
    (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) (k : ℕ) :
    ‖A ^ k - B ^ k‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖A - B‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have htel : A ^ (m + 2) - B ^ (m + 2) =
          A ^ (m + 1) * (A - B) + (A ^ (m + 1) - B ^ (m + 1)) * B := by
        rw [pow_succ, pow_succ, mul_sub, sub_mul]
        abel
      have hAn : ‖A ^ (m + 1)‖ ≤ M ^ (m + 1) :=
        (norm_pow_le' A (Nat.succ_pos m)).trans (pow_le_pow_left₀ (norm_nonneg A) hA (m + 1))
      calc ‖A ^ (m + 2) - B ^ (m + 2)‖
          = ‖A ^ (m + 1) * (A - B) + (A ^ (m + 1) - B ^ (m + 1)) * B‖ := by rw [htel]
        _ ≤ ‖A ^ (m + 1) * (A - B)‖ + ‖(A ^ (m + 1) - B ^ (m + 1)) * B‖ := norm_add_le _ _
        _ ≤ ‖A ^ (m + 1)‖ * ‖A - B‖ + ‖A ^ (m + 1) - B ^ (m + 1)‖ * ‖B‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ M ^ (m + 1) * ‖A - B‖ + (((m + 1 : ℕ) : ℝ) * M ^ m * ‖A - B‖) * M := by
            refine add_le_add (mul_le_mul_of_nonneg_right hAn (norm_nonneg _)) ?_
            exact mul_le_mul ih hB (norm_nonneg B) (by positivity)
        _ = ((m + 2 : ℕ) : ℝ) * M ^ (m + 1) * ‖A - B‖ := by
            push_cast
            rw [pow_succ]
            ring

end NaturalPowers

section OperatorLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma rpow_eq_const_mul_integral_cfcₙ_rpowIntegrand₁₂ {p : ℝ} (hp : p ∈ Ioo (1 : ℝ) 2)
    {A : H →L[ℝ] H} (hA : 0 ≤ A) :
    IntegrableOn (fun t : ℝ ↦ cfcₙ (Real.rpowIntegrand₁₂ p t) A) (Ioi 0) ∧
      A ^ p = (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (p - 1) t 1)⁻¹ •
        ∫ t in Ioi (0 : ℝ), cfcₙ (Real.rpowIntegrand₁₂ p t) A := by
  nontriviality H →L[ℝ] H
  have hs : p - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hCpos : 0 < (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (p - 1) t 1)⁻¹ :=
    inv_pos.mpr (Real.integral_rpowIntegrand₀₁_one_pos hs)
  let C : ℝ≥0 := ⟨(∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (p - 1) t 1)⁻¹, hCpos.le⟩
  let maxr : ℝ := sSup (quasispectrum ℝ A)
  have hqspec_nonneg : quasispectrum ℝ A ⊆ Ici 0 := fun z hz ↦
    quasispectrum_nonneg_of_nonneg A hA z hz
  have hmaxr_nonneg : 0 ≤ maxr :=
    le_csSup_of_le (b := 0) (quasispectrum.isCompact ℝ A).bddAbove
      (quasispectrum.zero_mem ℝ A) le_rfl
  let bound : ℝ → ℝ := fun t ↦ ‖Real.rpowIntegrand₁₂ p t maxr‖
  have hf : ContinuousOn (Function.uncurry (Real.rpowIntegrand₁₂ p))
      (Ioi (0 : ℝ) ×ˢ quasispectrum ℝ A) :=
    Real.continuousOn_rpowIntegrand₁₂_uncurry (quasispectrum ℝ A) hqspec_nonneg
  have hbound_vol : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ z ∈ quasispectrum ℝ A, ‖Real.rpowIntegrand₁₂ p t z‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    have hz0 : 0 ≤ z := hqspec_nonneg hz
    dsimp only [bound]
    rw [Real.norm_of_nonneg (Real.rpowIntegrand₁₂_nonneg hp.1 ht.le hz0),
      Real.norm_of_nonneg (Real.rpowIntegrand₁₂_nonneg hp.1 ht.le hmaxr_nonneg)]
    exact Real.monotoneOn_rpowIntegrand₁₂ hp ht hz0 hmaxr_nonneg
      (le_csSup (quasispectrum.isCompact ℝ A).bddAbove hz)
  have hbound_fin_vol : HasFiniteIntegral bound (volume.restrict (Ioi (0 : ℝ))) := by
    rw [hasFiniteIntegral_norm_iff]
    exact (Real.integrableOn_rpowIntegrand₁₂ hp hmaxr_nonneg).2
  have hmapzero_vol : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), Real.rpowIntegrand₁₂ p t 0 = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpowIntegrand₁₂_zero ht
  have hint_vol : IntegrableOn (fun t : ℝ ↦ cfcₙ (Real.rpowIntegrand₁₂ p t) A) (Ioi 0) :=
    integrableOn_cfcₙ measurableSet_Ioi (Real.rpowIntegrand₁₂ p) bound A hf hmapzero_vol
      hbound_vol hbound_fin_vol hA.isSelfAdjoint
  have hcfc_int : cfcₙ (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₁₂ p t x) A =
      ∫ t in Ioi (0 : ℝ), cfcₙ (Real.rpowIntegrand₁₂ p t) A :=
    cfcₙ_setIntegral measurableSet_Ioi (Real.rpowIntegrand₁₂ p) bound A hf hmapzero_vol
      hbound_vol hbound_fin_vol hA.isSelfAdjoint
  refine ⟨hint_vol, ?_⟩
  let p' : ℝ≥0 := ⟨p, by linarith [hp.1]⟩
  have hp' : 0 < p' := show (0 : ℝ) < p by linarith [hp.1]
  have hcont_int : ContinuousOn (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₁₂ p t x)
      (quasispectrum ℝ A) := by
    refine ContinuousOn.congr (f := fun x : ℝ ↦ x ^ p *
        ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (p - 1) t 1) ?_ ?_
    · exact (continuousOn_id.rpow_const fun x _ ↦ Or.inr (by linarith [hp.1])).mul
        continuousOn_const
    · intro x hx
      have hpx := Real.rpow_eq_const_mul_integral_rpowIntegrand₁₂ hp (hqspec_nonneg hx)
      have hIpos := Real.integral_rpowIntegrand₀₁_one_pos hs
      have hmul : x ^ p * ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (p - 1) t 1 =
          ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₁₂ p t x := by
        rw [hpx, mul_comm, ← mul_assoc, mul_inv_cancel₀ hIpos.ne', one_mul]
      exact hmul.symm
  have hzero_int : ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₁₂ p t 0 = 0 := by
    have h0 : (fun t : ℝ ↦ Real.rpowIntegrand₁₂ p t 0) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpowIntegrand₁₂_zero ht
    rw [integral_congr_ae h0, integral_zero]
  calc A ^ p
      = A ^ p' := (CFC.nnrpow_eq_rpow hp').symm
    _ = cfcₙ (fun x : ℝ ↦ x ^ p) A := CFC.nnrpow_eq_cfcₙ_real A p' hA
    _ = cfcₙ (fun x : ℝ ↦ (C : ℝ) * ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₁₂ p t x) A := by
          refine cfcₙ_congr fun x hx ↦ ?_
          exact Real.rpow_eq_const_mul_integral_rpowIntegrand₁₂ hp (hqspec_nonneg hx)
    _ = (C : ℝ) • cfcₙ (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₁₂ p t x) A :=
          cfcₙ_smul (R := ℝ) (C : ℝ) _ A hcont_int hzero_int
    _ = (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (p - 1) t 1)⁻¹ •
          ∫ t in Ioi (0 : ℝ), cfcₙ (Real.rpowIntegrand₁₂ p t) A := by
          rw [hcfc_int]; rfl

private lemma cfcₙ_rpowIntegrand₁₂_eq {p t : ℝ} (ht : 0 < t) {A : H →L[ℝ] H} (hA : 0 ≤ A) :
    cfcₙ (Real.rpowIntegrand₁₂ p t) A =
      t ^ (p - 1) • (t⁻¹ • A + t • Ring.inverse (t • (1 : H →L[ℝ] H) + A) - 1) := by
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have hcont_inv := continuousOn_inv_add_spectrum hA ht
  have hcont_inner : ContinuousOn (fun x : ℝ ↦ t⁻¹ * x + t * (t + x)⁻¹ - 1) (spectrum ℝ A) :=
    ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hcont_inv)).sub
      continuousOn_const
  have hcont_q : ContinuousOn (Real.rpowIntegrand₁₂ p t) (quasispectrum ℝ A) :=
    (Real.continuousOn_rpowIntegrand₁₂_uncurry (quasispectrum ℝ A) fun x hx ↦
      quasispectrum_nonneg_of_nonneg A hA x hx).uncurry_left t ht
  rw [cfcₙ_eq_cfc (hf := hcont_q) (hf0 := Real.rpowIntegrand₁₂_zero ht)]
  have hfun : Real.rpowIntegrand₁₂ p t = fun x ↦ t ^ (p - 1) * (t⁻¹ * x + t * (t + x)⁻¹ - 1) :=
    rfl
  rw [hfun, cfc_const_mul (t ^ (p - 1)) _ A hcont_inner,
    cfc_sub (R := ℝ) (fun x : ℝ ↦ t⁻¹ * x + t * (t + x)⁻¹) (fun _ : ℝ ↦ (1 : ℝ)) A
      ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul hcont_inv))
      continuousOn_const,
    cfc_add (R := ℝ) (f := fun x : ℝ ↦ t⁻¹ * x) (g := fun x : ℝ ↦ t * (t + x)⁻¹) (a := A)
      (continuousOn_const.mul continuousOn_id) (continuousOn_const.mul hcont_inv),
    cfc_const_mul t⁻¹ (fun x : ℝ ↦ x) A continuousOn_id, cfc_id' ℝ A hsa,
    cfc_const_mul t (fun x : ℝ ↦ (t + x)⁻¹) A hcont_inv,
    ← ringInverse_smul_one_add_eq_cfc hA ht, cfc_const_one ℝ A hsa]

private lemma cfcₙ_rpowIntegrand₁₂_sub {p t : ℝ} (ht : 0 < t)
    {A B : H →L[ℝ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    cfcₙ (Real.rpowIntegrand₁₂ p t) A - cfcₙ (Real.rpowIntegrand₁₂ p t) B =
      t ^ (p - 2) • (A * Ring.inverse (t • (1 : H →L[ℝ] H) + A) * (A - B) +
        (t • Ring.inverse (t • (1 : H →L[ℝ] H) + A)) * (A - B) *
          (B * Ring.inverse (t • (1 : H →L[ℝ] H) + B))) := by
  set RA := Ring.inverse (t • (1 : H →L[ℝ] H) + A)
  set RB := Ring.inverse (t • (1 : H →L[ℝ] H) + B)
  have hA1 : 1 - t • RA = A * RA := by
    have hmul : (t • (1 : H →L[ℝ] H) + A) * RA = 1 :=
      Ring.mul_inverse_cancel _ (isUnit_smul_one_add_of_nonneg hA ht)
    rw [add_mul, smul_mul_assoc, one_mul] at hmul
    exact (eq_sub_of_add_eq' hmul).symm
  have hB1 : 1 - t • RB = B * RB := by
    have hmul : (t • (1 : H →L[ℝ] H) + B) * RB = 1 :=
      Ring.mul_inverse_cancel _ (isUnit_smul_one_add_of_nonneg hB ht)
    rw [add_mul, smul_mul_assoc, one_mul] at hmul
    exact (eq_sub_of_add_eq' hmul).symm
  have hres : RA - RB = -(RA * (A - B) * RB) := by
    have h := ringInverse_smul_one_add_sub hB hA ht
    rw [show B - A = -(A - B) by abel, mul_neg, neg_mul] at h
    exact h
  have hrpow : t ^ (p - 1) * t⁻¹ = t ^ (p - 2) := by
    rw [show p - 2 = (p - 1) - 1 by ring, Real.rpow_sub_one ht.ne' (p - 1), div_eq_mul_inv]
  have hpow2 : t ^ (p - 1) * t = t ^ (p - 2) * (t * t) := by
    rw [← hrpow, mul_assoc, inv_mul_cancel_left₀ ht.ne']
  have hinner : (A - B) - (t • RA) * (A - B) * (t • RB) =
      (1 - t • RA) * (A - B) + (t • RA) * (A - B) * (1 - t • RB) := by
    rw [sub_mul (1 : H →L[ℝ] H) (t • RA) (A - B), one_mul,
      mul_sub ((t • RA) * (A - B)) (1 : H →L[ℝ] H) (t • RB), mul_one]
    abel
  have htsq : (t * t) • (RA * (A - B) * RB) = (t • RA) * (A - B) * (t • RB) := by
    rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul]
  calc cfcₙ (Real.rpowIntegrand₁₂ p t) A - cfcₙ (Real.rpowIntegrand₁₂ p t) B
      = t ^ (p - 1) • (t⁻¹ • (A - B) + t • (RA - RB)) := by
          rw [cfcₙ_rpowIntegrand₁₂_eq ht hA, cfcₙ_rpowIntegrand₁₂_eq ht hB, ← smul_sub]
          congr 1
          rw [smul_sub, smul_sub]
          abel
    _ = t ^ (p - 1) • (t⁻¹ • (A - B)) - t ^ (p - 1) • (t • (RA * (A - B) * RB)) := by
          rw [hres, smul_neg, ← sub_eq_add_neg, smul_sub]
    _ = t ^ (p - 2) • (A - B) - (t ^ (p - 2) * (t * t)) • (RA * (A - B) * RB) := by
          rw [smul_smul, hrpow, smul_smul, hpow2]
    _ = t ^ (p - 2) • ((A - B) - (t • RA) * (A - B) * (t • RB)) := by
          rw [mul_smul, htsq, ← smul_sub]
    _ = t ^ (p - 2) • (A * RA * (A - B) + (t • RA) * (A - B) * (B * RB)) := by
          rw [hinner, hA1, hB1]

/-- **Operator Lipschitz perturbation bound for `1 < p < 2`.** For positive bounded operators `A`
and `B` on a real Hilbert space with `‖A‖ ≤ M` and `‖B‖ ≤ M` (`0 ≤ M`),
`‖A ^ p - B ^ p‖ ≤ 2 * M ^ (p - 1) * ‖A - B‖`. -/
theorem norm_rpow_sub_rpow_le_of_mem_Ioo_one_two {p M : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hM : 0 ≤ M) {A B : H →L[ℝ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAM : ‖A‖ ≤ M) (hBM : ‖B‖ ≤ M) :
    ‖A ^ p - B ^ p‖ ≤ 2 * M ^ (p - 1) * ‖A - B‖ := by
  have hp : p ∈ Ioo (1 : ℝ) 2 := ⟨hp1, hp2⟩
  have hs : p - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨hintA, hrepA⟩ := rpow_eq_const_mul_integral_cfcₙ_rpowIntegrand₁₂ hp hA
  obtain ⟨hintB, hrepB⟩ := rpow_eq_const_mul_integral_cfcₙ_rpowIntegrand₁₂ hp hB
  set C : ℝ := (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (p - 1) t 1)⁻¹
  have hCpos : 0 < C := inv_pos.mpr (Real.integral_rpowIntegrand₀₁_one_pos hs)
  set F : ℝ → H →L[ℝ] H :=
    fun t ↦ cfcₙ (Real.rpowIntegrand₁₂ p t) A - cfcₙ (Real.rpowIntegrand₁₂ p t) B
  have hintF : IntegrableOn F (Ioi 0) := hintA.sub hintB
  have hdiff : A ^ p - B ^ p = C • ∫ t in Ioi (0 : ℝ), F t := by
    rw [hrepA, hrepB, ← smul_sub, ← integral_sub hintA hintB]
  have hint_maj : IntegrableOn (fun t : ℝ ↦ 2 * Real.rpowIntegrand₀₁ (p - 1) t M * ‖A - B‖)
      (Ioi 0) :=
    ((Real.integrableOn_rpowIntegrand₀₁_Ioi hs hM).const_mul 2).mul_const ‖A - B‖
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ‖F t‖ ≤ 2 * Real.rpowIntegrand₀₁ (p - 1) t M * ‖A - B‖ := by
    intro t ht
    rw [show F t = t ^ (p - 2) • (A * Ring.inverse (t • (1 : H →L[ℝ] H) + A) * (A - B) +
        (t • Ring.inverse (t • (1 : H →L[ℝ] H) + A)) * (A - B) *
          (B * Ring.inverse (t • (1 : H →L[ℝ] H) + B))) from
      cfcₙ_rpowIntegrand₁₂_sub ht hA hB,
      norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le (p - 2))]
    have h1 : ‖A * Ring.inverse (t • (1 : H →L[ℝ] H) + A) * (A - B)‖ ≤
        (M / (t + M)) * ‖A - B‖ :=
      (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (opNorm_mul_ringInverse_smul_one_add_le hA ht hM hAM)
          (norm_nonneg _))
    have h2 : ‖(t • Ring.inverse (t • (1 : H →L[ℝ] H) + A)) * (A - B) *
        (B * Ring.inverse (t • (1 : H →L[ℝ] H) + B))‖ ≤ (M / (t + M)) * ‖A - B‖ := by
      calc ‖(t • Ring.inverse (t • (1 : H →L[ℝ] H) + A)) * (A - B) *
              (B * Ring.inverse (t • (1 : H →L[ℝ] H) + B))‖
          ≤ ‖(t • Ring.inverse (t • (1 : H →L[ℝ] H) + A)) * (A - B)‖ *
              ‖B * Ring.inverse (t • (1 : H →L[ℝ] H) + B)‖ := norm_mul_le _ _
        _ ≤ (‖t • Ring.inverse (t • (1 : H →L[ℝ] H) + A)‖ * ‖A - B‖) *
              ‖B * Ring.inverse (t • (1 : H →L[ℝ] H) + B)‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * ‖A - B‖) * (M / (t + M)) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_right (opNorm_smul_ringInverse_smul_one_add_le hA ht)
                (norm_nonneg _))
              (opNorm_mul_ringInverse_smul_one_add_le hB ht hM hBM)
              (norm_nonneg _) (by positivity)
        _ = (M / (t + M)) * ‖A - B‖ := by ring
    have hsum : ‖A * Ring.inverse (t • (1 : H →L[ℝ] H) + A) * (A - B) +
        (t • Ring.inverse (t • (1 : H →L[ℝ] H) + A)) * (A - B) *
          (B * Ring.inverse (t • (1 : H →L[ℝ] H) + B))‖ ≤
        2 * (M / (t + M)) * ‖A - B‖ := by
      calc _ ≤ _ + _ := norm_add_le _ _
        _ ≤ (M / (t + M)) * ‖A - B‖ + (M / (t + M)) * ‖A - B‖ := add_le_add h1 h2
        _ = 2 * (M / (t + M)) * ‖A - B‖ := by ring
    have hpow : t ^ (p - 2) * (2 * (M / (t + M)) * ‖A - B‖) =
        2 * Real.rpowIntegrand₀₁ (p - 1) t M * ‖A - B‖ := by
      rw [Real.rpowIntegrand₀₁_eq_pow_div hs ht.le hM, show p - 1 - 1 = p - 2 by ring]
      ring
    calc t ^ (p - 2) * ‖A * Ring.inverse (t • (1 : H →L[ℝ] H) + A) * (A - B) +
            (t • Ring.inverse (t • (1 : H →L[ℝ] H) + A)) * (A - B) *
              (B * Ring.inverse (t • (1 : H →L[ℝ] H) + B))‖
        ≤ t ^ (p - 2) * (2 * (M / (t + M)) * ‖A - B‖) :=
          mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg ht.le (p - 2))
      _ = 2 * Real.rpowIntegrand₀₁ (p - 1) t M * ‖A - B‖ := hpow
  rw [hdiff, norm_smul, Real.norm_of_nonneg hCpos.le]
  calc C * ‖∫ t in Ioi (0 : ℝ), F t‖
      ≤ C * ∫ t in Ioi (0 : ℝ), ‖F t‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hCpos.le
    _ ≤ C * ∫ t in Ioi (0 : ℝ), 2 * Real.rpowIntegrand₀₁ (p - 1) t M * ‖A - B‖ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hintF.norm hint_maj measurableSet_Ioi hpt) hCpos.le
    _ = C * (2 * (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (p - 1) t M) * ‖A - B‖) := by
        rw [integral_mul_const, integral_const_mul]
    _ = 2 * (C * ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ (p - 1) t M) * ‖A - B‖ := by ring
    _ = 2 * M ^ (p - 1) * ‖A - B‖ := by
        rw [← Real.rpow_eq_const_mul_integral hs hM]

private lemma rpow_add_of_pos {A : H →L[ℝ] H} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    A ^ (x + y) = A ^ x * A ^ y := by
  let x' : ℝ≥0 := ⟨x, hx.le⟩
  let y' : ℝ≥0 := ⟨y, hy.le⟩
  have hx' : 0 < x' := hx
  have hy' : 0 < y' := hy
  have hxy' : 0 < x' + y' := add_pos hx' hy'
  have hcoe : ((x' + y' : ℝ≥0) : ℝ) = x + y := rfl
  rw [← hcoe, ← CFC.nnrpow_eq_rpow hxy', CFC.nnrpow_add hx' hy',
    CFC.nnrpow_eq_rpow hx', CFC.nnrpow_eq_rpow hy']
  rfl

private lemma norm_rpow_le_of_le {A : H →L[ℝ] H} (hA : 0 ≤ A) {r M : ℝ}
    (hr : 0 < r) (hAM : ‖A‖ ≤ M) :
    ‖A ^ r‖ ≤ M ^ r := by
  rw [CFC.norm_rpow A hr hA]
  exact Real.rpow_le_rpow (norm_nonneg A) hAM hr.le

/-- **Operator Lipschitz perturbation bound for `1 ≤ r`.** For positive bounded operators `A` and
`B` on a real Hilbert space with `‖A‖ ≤ M` and `‖B‖ ≤ M` (`0 ≤ M`),
`‖A ^ r - B ^ r‖ ≤ ((Nat.floor r : ℝ) + 1) * M ^ (r - 1) * ‖A - B‖`. -/
theorem norm_rpow_sub_rpow_le_of_one_le {r M : ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M)
    {A B : H →L[ℝ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAM : ‖A‖ ≤ M) (hBM : ‖B‖ ≤ M) :
    ‖A ^ r - B ^ r‖ ≤ ((Nat.floor r : ℝ) + 1) * M ^ (r - 1) * ‖A - B‖ := by
  set k : ℕ := Nat.floor r
  have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hr)
  have hk_le : (k : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hr_lt : r < (k : ℝ) + 1 := Nat.lt_floor_add_one r
  set s : ℝ := r - (k : ℝ)
  have hs0 : 0 ≤ s := sub_nonneg.mpr hk_le
  have hs1 : s < 1 := by linarith
  rcases eq_or_lt_of_le hs0 with hs_eq | hs_pos
  · have hrk : r = (k : ℝ) := by linarith
    rw [hrk, CFC.rpow_natCast A k hA, CFC.rpow_natCast B k hB]
    have hpow := norm_pow_sub_pow_le hM hAM hBM k
    have hMpow : M ^ (k - 1) = M ^ ((k : ℝ) - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hk1, Nat.cast_one]
    rw [hMpow] at hpow
    calc ‖A ^ k - B ^ k‖
        ≤ (k : ℝ) * M ^ ((k : ℝ) - 1) * ‖A - B‖ := hpow
      _ ≤ ((k : ℝ) + 1) * M ^ ((k : ℝ) - 1) * ‖A - B‖ := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hM _)) (norm_nonneg _)
  · set p : ℝ := 1 + s
    have hp1 : 1 < p := by linarith
    have hp2 : p < 2 := by linarith
    rcases eq_or_lt_of_le hk1 with hk_eq | hk_gt
    · have hrp : r = p := by
        have hk1' : (k : ℝ) = 1 := by exact_mod_cast hk_eq.symm
        linarith
      rw [hrp, ← hk_eq, Nat.cast_one]
      simpa only [one_add_one_eq_two] using
        norm_rpow_sub_rpow_le_of_mem_Ioo_one_two hp1 hp2 hM hA hB hAM hBM
    · set m : ℕ := k - 1
      have hm_pos : 0 < m := Nat.sub_pos_of_lt hk_gt
      have hm_cast : (m : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
      have hrm : r = (m : ℝ) + p := by linarith
      have hAp : A ^ r = A ^ m * A ^ p := by
        rw [hrm, rpow_add_of_pos (Nat.cast_pos.mpr hm_pos) (by linarith),
          CFC.rpow_natCast A m hA]
      have hBp : B ^ r = B ^ m * B ^ p := by
        rw [hrm, rpow_add_of_pos (Nat.cast_pos.mpr hm_pos) (by linarith),
          CFC.rpow_natCast B m hB]
      have htel : A ^ r - B ^ r =
          (A ^ m - B ^ m) * A ^ p + B ^ m * (A ^ p - B ^ p) := by
        rw [hAp, hBp, sub_mul, mul_sub]
        abel
      have hAp_norm : ‖A ^ p‖ ≤ M ^ p := norm_rpow_le_of_le hA (by linarith) hAM
      have hBm_norm : ‖B ^ m‖ ≤ M ^ m :=
        (norm_pow_le' B hm_pos).trans (pow_le_pow_left₀ (norm_nonneg B) hBM m)
      have hpow_m : ‖A ^ m - B ^ m‖ ≤ (m : ℝ) * M ^ (m - 1) * ‖A - B‖ :=
        norm_pow_sub_pow_le hM hAM hBM m
      have hpow_p : ‖A ^ p - B ^ p‖ ≤ 2 * M ^ (p - 1) * ‖A - B‖ :=
        norm_rpow_sub_rpow_le_of_mem_Ioo_one_two hp1 hp2 hM hA hB hAM hBM
      have hM_mul1 : M ^ (m - 1) * M ^ p = M ^ (r - 1) := by
        rcases eq_or_lt_of_le hM with rfl | hMpos
        · rw [Real.zero_rpow (by linarith : p ≠ 0), mul_zero,
            Real.zero_rpow (by linarith : r - 1 ≠ 0)]
        · rw [← Real.rpow_natCast M (m - 1), Nat.cast_sub hm_pos, Nat.cast_one,
            ← Real.rpow_add hMpos]
          congr 1
          linarith
      have hM_mul2 : M ^ m * M ^ (p - 1) = M ^ (r - 1) := by
        rcases eq_or_lt_of_le hM with rfl | hMpos
        · rw [Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero,
            Real.zero_rpow (by linarith : r - 1 ≠ 0)]
        · rw [← Real.rpow_natCast M m, ← Real.rpow_add hMpos]
          congr 1
          linarith
      calc ‖A ^ r - B ^ r‖
          = ‖(A ^ m - B ^ m) * A ^ p + B ^ m * (A ^ p - B ^ p)‖ := by rw [htel]
        _ ≤ ‖(A ^ m - B ^ m) * A ^ p‖ + ‖B ^ m * (A ^ p - B ^ p)‖ := norm_add_le _ _
        _ ≤ ‖A ^ m - B ^ m‖ * ‖A ^ p‖ + ‖B ^ m‖ * ‖A ^ p - B ^ p‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ((m : ℝ) * M ^ (m - 1) * ‖A - B‖) * M ^ p +
              M ^ m * (2 * M ^ (p - 1) * ‖A - B‖) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hpow_m hAp_norm (norm_nonneg _) (by positivity)
            · exact mul_le_mul hBm_norm hpow_p (norm_nonneg _) (by positivity)
        _ = (m : ℝ) * (M ^ (m - 1) * M ^ p) * ‖A - B‖ +
              2 * (M ^ m * M ^ (p - 1)) * ‖A - B‖ := by ring
        _ = ((m : ℝ) + 2) * M ^ (r - 1) * ‖A - B‖ := by rw [hM_mul1, hM_mul2]; ring
        _ = ((k : ℝ) + 1) * M ^ (r - 1) * ‖A - B‖ := by rw [hm_cast]; ring

end OperatorLipschitz

/-! ### Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityAndSharpness

private lemma diagFinTwo_nonneg_of_nonneg {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
    0 ≤ diagFinTwo d₀ d₁ := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [coe_coe, diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [reApplyInnerSelf_apply, RCLike.re_to_real, diagFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma opNorm_diagFinTwo_eq_max {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
    ‖diagFinTwo d₀ d₁‖ = max d₀ d₁ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (le_max_of_le_left hd₀) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [diagFinTwo_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h0 : d₀ ^ 2 ≤ (max d₀ d₁) ^ 2 :=
      pow_le_pow_left₀ hd₀ (le_max_left d₀ d₁) 2
    have h1 : d₁ ^ 2 ≤ (max d₀ d₁) ^ 2 :=
      pow_le_pow_left₀ hd₁ (le_max_right d₀ d₁) 2
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · refine max_le ?_ ?_
    · have hunit : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp
      have hle := le_opNorm (diagFinTwo d₀ d₁) (WithLp.toLp 2 ![1, 0])
      rw [hunit, mul_one] at hle
      have hval : ‖diagFinTwo d₀ d₁ (WithLp.toLp 2 ![1, 0])‖ = d₀ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hd₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [sq_abs]
      rwa [hval] at hle
    · have hunit : ‖WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp
      have hle := le_opNorm (diagFinTwo d₀ d₁) (WithLp.toLp 2 ![0, 1])
      rw [hunit, mul_one] at hle
      have hval : ‖diagFinTwo d₀ d₁ (WithLp.toLp 2 ![0, 1])‖ = d₁ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hd₁, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [sq_abs]
      rwa [hval] at hle

private lemma diagFinTwo_rpow {d₀ d₁ r : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
    (diagFinTwo d₀ d₁) ^ r = diagFinTwo (d₀ ^ r) (d₁ ^ r) := by
  have hD : 0 ≤ diagFinTwo d₀ d₁ := diagFinTwo_nonneg_of_nonneg hd₀ hd₁
  rw [CFC.rpow_eq_cfc_real hD]
  have he0 : diagFinTwo d₀ d₁ (WithLp.toLp 2 ![1, 0]) = d₀ • WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp
  have he1 : diagFinTwo d₀ d₁ (WithLp.toLp 2 ![0, 1]) = d₁ • WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hf0 := cfc_apply_of_apply_eq_smul (fun t : ℝ ↦ t ^ r) he0 hD.isSelfAdjoint
  have hf1 := cfc_apply_of_apply_eq_smul (fun t : ℝ ↦ t ^ r) he1 hD.isSelfAdjoint
  ext x i
  have hx : x = x 0 • WithLp.toLp 2 ![1, 0] + x 1 • WithLp.toLp 2 ![0, 1] := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [hx, map_add, map_smul, map_smul, hf0, hf1]
  fin_cases i <;> simp [mul_comm]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: for the nontrivial positive diagonal
operators `A = diagFinTwo 4 1` and `B = diagFinTwo 9 1`, both the `r = 1/2` operator Hölder bound
and the `r = 3/2` operator Lipschitz bound hold with exact evaluations
`‖A ^ (1/2) - B ^ (1/2)‖ = 1`, `‖A ^ (3/2) - B ^ (3/2)‖ = 19`, and `‖A - B‖ = 5`. -/
theorem witness_rpow_perturbation_finTwo :
    let A := diagFinTwo 4 1
    let B := diagFinTwo 9 1
    0 ≤ A ∧ 0 ≤ B ∧ ‖A‖ ≤ 9 ∧ ‖B‖ ≤ 9 ∧ ‖A - B‖ = 5 ∧
      ‖A ^ (1 / 2 : ℝ) - B ^ (1 / 2 : ℝ)‖ = 1 ∧
      ‖A ^ (3 / 2 : ℝ) - B ^ (3 / 2 : ℝ)‖ = 19 ∧
      ‖A ^ (1 / 2 : ℝ) - B ^ (1 / 2 : ℝ)‖ ≤ rpowHolderConst (1 / 2) * ‖A - B‖ ^ (1 / 2 : ℝ) ∧
      ‖A ^ (3 / 2 : ℝ) - B ^ (3 / 2 : ℝ)‖ ≤
        ((Nat.floor (3 / 2 : ℝ) : ℝ) + 1) * (9 : ℝ) ^ ((3 / 2 : ℝ) - 1) * ‖A - B‖ := by
  intro A B
  have hA : 0 ≤ A := diagFinTwo_nonneg_of_nonneg (by norm_num) zero_le_one
  have hB : 0 ≤ B := diagFinTwo_nonneg_of_nonneg (by norm_num) zero_le_one
  have hAM : ‖A‖ ≤ 9 := by
    rw [opNorm_diagFinTwo_eq_max (by norm_num) zero_le_one]; norm_num
  have hBM : ‖B‖ ≤ 9 := by
    rw [opNorm_diagFinTwo_eq_max (by norm_num) zero_le_one]; norm_num
  have hAB : ‖A - B‖ = 5 := by
    rw [norm_sub_rev, show B - A = diagFinTwo 5 0 by
      ext x i; fin_cases i <;> simp [A, B]; ring,
      opNorm_diagFinTwo_eq_max (by norm_num) le_rfl]
    norm_num
  have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h9half : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4three : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, h4half]
    norm_num
  have h9three : (9 : ℝ) ^ (3 / 2 : ℝ) = 27 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, h9half]
    norm_num
  have hhalf : ‖A ^ (1 / 2 : ℝ) - B ^ (1 / 2 : ℝ)‖ = 1 := by
    rw [diagFinTwo_rpow (by norm_num) zero_le_one,
      diagFinTwo_rpow (by norm_num) zero_le_one,
      h4half, h9half, Real.one_rpow, norm_sub_rev,
      show diagFinTwo 3 1 - diagFinTwo 2 1 = diagFinTwo 1 0 by
        ext x i; fin_cases i <;> simp; ring,
      opNorm_diagFinTwo_eq_max zero_le_one le_rfl]
    norm_num
  have hthree : ‖A ^ (3 / 2 : ℝ) - B ^ (3 / 2 : ℝ)‖ = 19 := by
    rw [diagFinTwo_rpow (by norm_num) zero_le_one,
      diagFinTwo_rpow (by norm_num) zero_le_one,
      h4three, h9three, Real.one_rpow, norm_sub_rev,
      show diagFinTwo 27 1 - diagFinTwo 8 1 = diagFinTwo 19 0 by
        ext x i; fin_cases i <;> simp; ring,
      opNorm_diagFinTwo_eq_max (by norm_num) le_rfl]
    norm_num
  exact ⟨hA, hB, hAM, hBM, hAB, hhalf, hthree,
    norm_rpow_sub_rpow_le_of_le_one (by norm_num) (by norm_num) hA hB,
    norm_rpow_sub_rpow_le_of_one_le (by norm_num) (by norm_num) hA hB hAM hBM⟩

/-- **Sharpness counterexample: `A ↦ A ^ (1/2)` is not globally Lipschitz on the positive cone.**
For every `L > 0`, there exist positive operators `A, B` on `EuclideanSpace ℝ (Fin 2)` such that
`L * ‖A - B‖ < ‖A ^ (1 / 2) - B ^ (1 / 2)‖`. -/
theorem not_lipschitz_rpow_half_finTwo :
    ∀ L : ℝ, 0 < L →
      ∃ A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        0 ≤ A ∧ 0 ≤ B ∧ L * ‖A - B‖ < ‖A ^ (1 / 2 : ℝ) - B ^ (1 / 2 : ℝ)‖ := by
  intro L hL
  set ε : ℝ := (2 * L)⁻¹ ^ 2
  have hε : 0 < ε := by positivity
  refine ⟨diagFinTwo ε 0, 0, diagFinTwo_nonneg_of_nonneg hε.le le_rfl, le_rfl, ?_⟩
  have hzero : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ^ (1 / 2 : ℝ) = 0 := by
    rw [← CFC.rpow_eq_pow]
    exact CFC.zero_rpow (by norm_num)
  rw [sub_zero, hzero, sub_zero,
    diagFinTwo_rpow hε.le le_rfl, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
    opNorm_diagFinTwo_eq_max hε.le le_rfl,
    opNorm_diagFinTwo_eq_max (Real.rpow_nonneg hε.le _) le_rfl,
    max_eq_left hε.le, max_eq_left (Real.rpow_nonneg hε.le _)]
  have hsqrt : ε ^ (1 / 2 : ℝ) = (2 * L)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hmul : L * ε = (4 * L)⁻¹ := by
    dsimp only [ε]
    field_simp
    ring
  rw [hmul]
  exact inv_strictAnti₀ (by positivity) (by linarith)

end NonVacuityAndSharpness

end ContinuousLinearMap
