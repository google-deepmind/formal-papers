module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Multivariate Fourier Boxes, Fourier Coefficients, and Trigonometric Approximation

This module provides reusable foundations for multivariate Fourier analysis on `[-\pi, \pi]^k`,
its bridge to `UnitAddTorus (Fin k)`, tensor-product symbols, and $L^1$ trigonometric polynomial
approximation over `ℂ` and `ℝ`.

## Main declarations

* **Fourier boxes and periodicity (`MeasureTheory`)**: `MeasureTheory.symmPiBox`,
  `MeasureTheory.torusIocBox`, `MeasureTheory.posPiBox`, `MeasureTheory.IsPeriodPi2`,
  `MeasureTheory.periodicExtendBox`, `MeasureTheory.integral_posPiBox_eq_symmPiBox`,
  `MeasureTheory.integrableOn_posPiBox_iff_symmPiBox`, `MeasureTheory.boxToUnitAddTorus`,
  `MeasureTheory.integral_symmPiBox_comp_boxToUnitAddTorus`, and
  `MeasureTheory.integrableOn_symmPiBox_comp_boxToUnitAddTorus_iff`.
* **Fourier coefficients, tensor products, and trigonometric approximation (`MeasureTheory`)**:
  `MeasureTheory.torusFourierCoeff`, `MeasureTheory.torusFourierCoeffPos`,
  `MeasureTheory.fourierCoeff1D`, `MeasureTheory.tensorProdFun`,
  `MeasureTheory.HasRealFourierCoeffs`, `MeasureTheory.boxFreqSet`,
  `MeasureTheory.IsTrigPolyDeg`, `MeasureTheory.ae_eq_of_forall_torusFourierCoeff_eq`, and
  `MeasureTheory.exists_trigPoly_realCoeffs_tendsto_L1`.

## References

* Paola Ferrari, Isabella Furci, Stefano Serra-Capizzano, *Multilevel symmetrized Toeplitz
  structures and spectral distribution results for the related matrix-sequences*,
  arXiv:2011.10835 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal Pointwise

namespace MeasureTheory

/-! ### 1. Multivariate Fourier Boxes, Periodic Extensions, and Torus Bridge -/

section Boxes

/-- The symmetric `k`-dimensional Fourier cube `[-\pi, \pi]^k` in `Fin k → ℝ`. -/
def symmPiBox (k : ℕ) : Set (Fin k → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-Real.pi) Real.pi

theorem symmPiBox_def (k : ℕ) :
    symmPiBox k = Set.univ.pi fun _ ↦ Set.Icc (-Real.pi) Real.pi := rfl

@[simp, grind =]
theorem mem_symmPiBox_iff {k : ℕ} {θ : Fin k → ℝ} :
    θ ∈ symmPiBox k ↔ ∀ i : Fin k, -Real.pi ≤ θ i ∧ θ i ≤ Real.pi := by
  simp only [symmPiBox_def, Set.mem_univ_pi, Set.mem_Icc]

/-- The half-open fundamental cube `(-\pi, \pi]^k` in `Fin k → ℝ`. -/
def torusIocBox (k : ℕ) : Set (Fin k → ℝ) := Set.univ.pi fun _ ↦ Set.Ioc (-Real.pi) Real.pi

theorem torusIocBox_def (k : ℕ) :
    torusIocBox k = Set.univ.pi fun _ ↦ Set.Ioc (-Real.pi) Real.pi := rfl

@[simp, grind =]
theorem mem_torusIocBox_iff {k : ℕ} {θ : Fin k → ℝ} :
    θ ∈ torusIocBox k ↔ ∀ i : Fin k, -Real.pi < θ i ∧ θ i ≤ Real.pi := by
  simp only [torusIocBox_def, Set.mem_univ_pi, Set.mem_Ioc]

/-- The nonnegative `k`-dimensional Fourier cube `[0, 2\pi]^k` in `Fin k → ℝ`. -/
def posPiBox (k : ℕ) : Set (Fin k → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) (2 * Real.pi)

theorem posPiBox_def (k : ℕ) :
    posPiBox k = Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) (2 * Real.pi) := rfl

@[simp, grind =]
theorem mem_posPiBox_iff {k : ℕ} {θ : Fin k → ℝ} :
    θ ∈ posPiBox k ↔ ∀ i : Fin k, 0 ≤ θ i ∧ θ i ≤ 2 * Real.pi := by
  simp only [posPiBox_def, Set.mem_univ_pi, Set.mem_Icc]

theorem measurableSet_symmPiBox (k : ℕ) : MeasurableSet (symmPiBox k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

theorem measurableSet_torusIocBox (k : ℕ) : MeasurableSet (torusIocBox k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

theorem measurableSet_posPiBox (k : ℕ) : MeasurableSet (posPiBox k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

theorem isCompact_symmPiBox (k : ℕ) : IsCompact (symmPiBox k) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem isCompact_posPiBox (k : ℕ) : IsCompact (posPiBox k) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Lebesgue measure of `MeasureTheory.symmPiBox k` is `(2\pi)^k`. -/
theorem volume_symmPiBox (k : ℕ) : volume (symmPiBox k) = ENNReal.ofReal ((2 * Real.pi) ^ k) := by
  rw [symmPiBox_def, volume_pi_pi]
  have hpi : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
  simp only [Real.volume_Icc, hpi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (by positivity) k).symm

/-- Lebesgue measure of `MeasureTheory.torusIocBox k` is `(2\pi)^k`. -/
theorem volume_torusIocBox (k : ℕ) :
    volume (torusIocBox k) = ENNReal.ofReal ((2 * Real.pi) ^ k) := by
  rw [torusIocBox_def, volume_pi_pi]
  have hpi : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
  simp only [Real.volume_Ioc, hpi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (by positivity) k).symm

/-- Lebesgue measure of `MeasureTheory.posPiBox k` is `(2\pi)^k`. -/
theorem volume_posPiBox (k : ℕ) : volume (posPiBox k) = ENNReal.ofReal ((2 * Real.pi) ^ k) := by
  rw [posPiBox_def, volume_pi_pi]
  simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (by positivity) k).symm

/-- Real-valued Lebesgue measure of `MeasureTheory.symmPiBox k` is `(2\pi)^k`. -/
theorem volume_real_symmPiBox (k : ℕ) : volume.real (symmPiBox k) = (2 * Real.pi) ^ k := by
  rw [measureReal_def, volume_symmPiBox, ENNReal.toReal_ofReal (by positivity)]

/-- `MeasureTheory.symmPiBox k` and `MeasureTheory.torusIocBox k` agree up to a null set. -/
theorem symmPiBox_ae_eq_torusIocBox (k : ℕ) :
    (symmPiBox k : Set (Fin k → ℝ)) =ᵐ[volume] torusIocBox k := by
  rw [symmPiBox_def, torusIocBox_def, volume_pi]; exact Measure.pi_Ioc_ae_eq_pi_Icc.symm

/-- `MeasureTheory.symmPiBox k` has strictly positive and finite Lebesgue measure. -/
theorem symmPiBox_pos_ne_top (k : ℕ) :
    0 < volume (symmPiBox k) ∧ volume (symmPiBox k) ≠ ⊤ := by
  rw [volume_symmPiBox]; exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_ne_top⟩

private lemma posPiBox_ae_eq_posIocBox (k : ℕ) :
    (posPiBox k : Set (Fin k → ℝ)) =ᵐ[volume]
      Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) (2 * Real.pi) := by
  rw [posPiBox_def, volume_pi]; exact Measure.pi_Ioc_ae_eq_pi_Icc.symm

end Boxes

section PeriodicAndTorusBridge

/-- Multivariate `(2\pi)`-periodicity in each coordinate for `f : (Fin k → ℝ) → ℂ`. -/
def IsPeriodPi2 {k : ℕ} (f : (Fin k → ℝ) → ℂ) : Prop :=
  ∀ (x : Fin k → ℝ) (m : Fin k → ℤ), f (fun i ↦ x i + 2 * Real.pi * m i) = f x

theorem isPeriodPi2_def {k : ℕ} (f : (Fin k → ℝ) → ℂ) :
    IsPeriodPi2 f ↔ ∀ (x : Fin k → ℝ) (m : Fin k → ℤ),
      f (fun i ↦ x i + 2 * Real.pi * m i) = f x := Iff.rfl

/-- Periodic `(2\pi)`-extension of `f : (Fin k → ℝ) → ℂ` from `(-\pi, \pi]^k` to `Fin k → ℝ`. -/
def periodicExtendBox {k : ℕ} (f : (Fin k → ℝ) → ℂ) (x : Fin k → ℝ) : ℂ :=
  f (fun i ↦ toIocMod Real.two_pi_pos (-Real.pi) (x i))

theorem periodicExtendBox_def {k : ℕ} (f : (Fin k → ℝ) → ℂ) (x : Fin k → ℝ) :
    periodicExtendBox f x = f (fun i ↦ toIocMod Real.two_pi_pos (-Real.pi) (x i)) := rfl

/-- `MeasureTheory.periodicExtendBox f` is `(2\pi)`-periodic in every coordinate. -/
theorem isPeriodPi2_periodicExtendBox {k : ℕ} (f : (Fin k → ℝ) → ℂ) :
    IsPeriodPi2 (periodicExtendBox f) := by
  intro x m; simp only [periodicExtendBox_def]; congr 1 with i
  have hm : (m i : ℝ) * (2 * Real.pi) = m i • (2 * Real.pi) := (zsmul_eq_mul _ _).symm
  rw [show x i + 2 * Real.pi * m i = x i + m i • (2 * Real.pi) by rw [mul_comm, hm],
    toIocMod_add_zsmul]

/-- `MeasureTheory.periodicExtendBox f` agrees with `f` pointwise on `torusIocBox k`. -/
theorem periodicExtendBox_eq_on_torusIocBox {k : ℕ} (f : (Fin k → ℝ) → ℂ) :
    Set.EqOn (periodicExtendBox f) f (torusIocBox k) := by
  intro x hx; rw [periodicExtendBox_def]; congr 1 with i
  refine (toIocMod_eq_self Real.two_pi_pos).mpr ?_
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using (mem_torusIocBox_iff.mp hx) i

/-- `MeasureTheory.periodicExtendBox f` agrees with `f` a.e. on `MeasureTheory.symmPiBox k`. -/
theorem periodicExtendBox_ae_eq_on_symmPiBox {k : ℕ} (f : (Fin k → ℝ) → ℂ) :
    periodicExtendBox f =ᵐ[volume.restrict (symmPiBox k)] f := by
  rw [Measure.restrict_congr_set (symmPiBox_ae_eq_torusIocBox k)]
  exact (ae_restrict_mem (measurableSet_torusIocBox k)).mono fun x hx ↦
    periodicExtendBox_eq_on_torusIocBox f hx

/-- Canonical quotient map from `Fin k → ℝ` to the unit `k`-torus `UnitAddTorus (Fin k)`
sending `x` to `fun i ↦ (x i / (2\pi) : UnitAddCircle)`. -/
def boxToUnitAddTorus (k : ℕ) (x : Fin k → ℝ) : UnitAddTorus (Fin k) :=
  fun i ↦ ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem boxToUnitAddTorus_def (k : ℕ) (x : Fin k → ℝ) :
    boxToUnitAddTorus k x = fun i ↦ ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle) := rfl

@[simp, grind =]
theorem boxToUnitAddTorus_apply (k : ℕ) (x : Fin k → ℝ) (i : Fin k) :
    boxToUnitAddTorus k x i = ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle) := rfl

@[fun_prop]
theorem continuous_boxToUnitAddTorus (k : ℕ) : Continuous (boxToUnitAddTorus k) :=
  continuous_pi fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp
    ((@continuous_apply (Fin k) (fun _ ↦ ℝ) _ i).div_const (2 * Real.pi))

@[fun_prop]
theorem measurable_boxToUnitAddTorus (k : ℕ) : Measurable (boxToUnitAddTorus k) :=
  (continuous_boxToUnitAddTorus k).measurable

private def piIocBox (k : ℕ) (a : ℝ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ioc (2 * Real.pi * a) (2 * Real.pi * (a + 1))

private lemma piIocBox_neg_half (k : ℕ) : piIocBox k (-1 / 2) = torusIocBox k := by
  ext x; simp only [piIocBox, Set.mem_univ_pi, Set.mem_Ioc, mem_torusIocBox_iff]
  exact forall_congr' fun i ↦ by rw [show 2 * Real.pi * (-1 / 2 : ℝ) = -Real.pi by ring,
    show 2 * Real.pi * (-1 / 2 + 1 : ℝ) = Real.pi by ring]

private lemma piIocBox_zero (k : ℕ) :
    piIocBox k 0 = Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) (2 * Real.pi) := by
  ext x; simp only [piIocBox, Set.mem_univ_pi, Set.mem_Ioc, mul_zero, zero_add, mul_one]

private def scaleToUnitEquiv (k : ℕ) : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) where
  toFun θ := (2 * Real.pi)⁻¹ • θ
  invFun y := (2 * Real.pi) • y
  left_inv θ := by ext i; dsimp only [Pi.smul_apply, smul_eq_mul]; field_simp [Real.pi_ne_zero]
  right_inv y := by ext i; dsimp only [Pi.smul_apply, smul_eq_mul]; field_simp [Real.pi_ne_zero]
  measurable_toFun := measurable_const_smul (2 * Real.pi)⁻¹
  measurable_invFun := measurable_const_smul (2 * Real.pi)

private lemma smul_piIocBox (k : ℕ) (a : ℝ) :
    ((2 * Real.pi)⁻¹ : ℝ) • piIocBox k a = {x : Fin k → ℝ | ∀ i, x i ∈ Set.Ioc a (a + 1)} := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero Real.two_pi_pos.ne'), inv_inv]
  simp only [piIocBox, Set.mem_univ_pi, Pi.smul_apply, smul_eq_mul, Set.mem_Ioc,
    Set.mem_ofPred_eq]
  exact forall_congr' fun i ↦
    by rw [mul_lt_mul_iff_right₀ Real.two_pi_pos, mul_le_mul_iff_right₀ Real.two_pi_pos]

private lemma integrableOn_piIocBox_comp_boxToUnitAddTorus_iff {E : Type*} [NormedAddCommGroup E]
    (k : ℕ) (a : ℝ) (g : UnitAddTorus (Fin k) → E) :
    IntegrableOn (fun θ ↦ g (boxToUnitAddTorus k θ)) (piIocBox k a) volume ↔
      Integrable g volume := by
  let S : Set (Fin k → ℝ) := {x : Fin k → ℝ | ∀ i, x i ∈ Set.Ioc a (a + 1)}
  let h : (Fin k → ℝ) → E := fun x ↦ g (fun i ↦ (x i : UnitAddCircle))
  have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
  have hcomp : (fun θ ↦ g (boxToUnitAddTorus k θ)) = h ∘ scaleToUnitEquiv k := by
    ext θ; congr 2; ext i
    simp [scaleToUnitEquiv, div_eq_inv_mul]
  have hpre : (scaleToUnitEquiv k) ⁻¹' S = piIocBox k a := by
    ext θ
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, piIocBox, Set.mem_univ_pi, Set.mem_Ioc,
      scaleToUnitEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Pi.smul_apply, smul_eq_mul]
    refine forall_congr' fun i ↦ ?_
    rw [← mul_lt_mul_iff_right₀ Real.two_pi_pos, ← mul_le_mul_iff_right₀ Real.two_pi_pos]
    simp only [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  have hmap : (volume.restrict (piIocBox k a)).map (scaleToUnitEquiv k) =
      ENNReal.ofReal ((2 * Real.pi) ^ k) • volume.restrict S := by
    have hvol : volume.map (scaleToUnitEquiv k) = ENNReal.ofReal ((2 * Real.pi) ^ k) • volume := by
      change volume.map (fun x : Fin k → ℝ ↦ ((2 * Real.pi)⁻¹ : ℝ) • x) = _
      rw [Measure.map_addHaar_smul volume hc, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
        inv_pow, inv_inv, abs_of_pos (pow_pos Real.two_pi_pos k)]
    rw [← hpre, ← (scaleToUnitEquiv k).restrict_map volume S, hvol, Measure.restrict_smul]
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  have h2 : Integrable h (volume.restrict S) ↔
      Integrable (h ∘ Subtype.val) (Measure.comap (Subtype.val : S → Fin k → ℝ) volume) := by
    rw [← (MeasurableEmbedding.subtypeVal hS_meas).integrable_map_iff,
      map_comap_subtypeVal hS_meas]
  have hmp' : MeasurePreserving (UnitAddTorus.measurableEquivPiIoc (fun _ ↦ a)).symm
      (Measure.comap Subtype.val volume) (volume : Measure (UnitAddTorus (Fin k))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    convert (UnitAddTorus.measurePreserving_equivPiIoc (d := Fin k) (fun _ ↦ a)).symm using 2
  have h3 : Integrable g (volume : Measure (UnitAddTorus (Fin k))) ↔
      Integrable (h ∘ Subtype.val) (Measure.comap (Subtype.val : S → Fin k → ℝ) volume) := by
    rw [← hmp'.integrable_comp_emb
      (UnitAddTorus.measurableEquivPiIoc (fun _ ↦ a)).symm.measurableEmbedding]; rfl
  change Integrable (fun θ ↦ g (boxToUnitAddTorus k θ)) (volume.restrict (piIocBox k a)) ↔
    Integrable g volume
  rw [hcomp, ← (scaleToUnitEquiv k).measurableEmbedding.integrable_map_iff, hmap,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    h2, ← h3]

private lemma integral_piIocBox_comp_boxToUnitAddTorus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) (a : ℝ) (g : UnitAddTorus (Fin k) → E) :
    ∫ θ in piIocBox k a, g (boxToUnitAddTorus k θ) =
      (2 * Real.pi) ^ k • ∫ y : UnitAddTorus (Fin k), g y := by
  let h : (Fin k → ℝ) → E := fun x ↦ g (fun i ↦ (x i : UnitAddCircle))
  have hcomp : (fun θ ↦ g (boxToUnitAddTorus k θ)) = fun θ ↦ h (((2 * Real.pi)⁻¹ : ℝ) • θ) := by
    ext θ; congr 2; ext i; simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hcomp,
    Measure.setIntegral_comp_smul_of_pos volume h (piIocBox k a) (inv_pos.mpr Real.two_pi_pos),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, inv_pow, inv_inv, smul_piIocBox]
  congr 1; rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact (UnitAddTorus.integral_preimage g (fun _ ↦ a)).symm

/-- Change of variables between integration over `MeasureTheory.symmPiBox k` and Haar integration
over `UnitAddTorus (Fin k)` via `MeasureTheory.boxToUnitAddTorus`. -/
theorem integral_symmPiBox_comp_boxToUnitAddTorus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (g : UnitAddTorus (Fin k) → E) :
    ∫ θ in symmPiBox k, g (boxToUnitAddTorus k θ) =
      (2 * Real.pi) ^ k • ∫ y : UnitAddTorus (Fin k), g y := by
  rw [setIntegral_congr_set (symmPiBox_ae_eq_torusIocBox k), ← piIocBox_neg_half]
  exact integral_piIocBox_comp_boxToUnitAddTorus k (-1 / 2) g

/-- Integrability over `MeasureTheory.symmPiBox k` along `MeasureTheory.boxToUnitAddTorus` is
equivalent to integrability on `UnitAddTorus (Fin k)`. -/
theorem integrableOn_symmPiBox_comp_boxToUnitAddTorus_iff {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} (g : UnitAddTorus (Fin k) → E) :
    IntegrableOn (fun θ ↦ g (boxToUnitAddTorus k θ)) (symmPiBox k) volume ↔
      Integrable g volume := by
  rw [integrableOn_congr_set_ae (symmPiBox_ae_eq_torusIocBox k), ← piIocBox_neg_half]
  exact integrableOn_piIocBox_comp_boxToUnitAddTorus_iff k (-1 / 2) g

private lemma factor_through_torus_of_isPeriodPi2 {k : ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IsPeriodPi2 f) :
    ∃ g : UnitAddTorus (Fin k) → ℂ, ∀ θ : Fin k → ℝ, g (boxToUnitAddTorus k θ) = f θ := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  refine ⟨fun z ↦ f (fun i ↦ 2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (z i) : ℝ)),
    fun θ ↦ ?_⟩
  have hdiff : ∀ i : Fin k, ∃ m : ℤ,
      2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2)
        ((θ i / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℝ) = θ i + 2 * Real.pi * (m : ℝ) := by
    intro i
    have hcoe : ((AddCircle.equivIoc (1 : ℝ) (-1 / 2)
          ((θ i / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℝ) : UnitAddCircle) =
        ((θ i / (2 * Real.pi) : ℝ) : UnitAddCircle) := AddCircle.coe_equivIoc
    rw [QuotientAddGroup.eq_iff_sub_mem] at hcoe
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hcoe
    refine ⟨m, ?_⟩
    have hm' : (AddCircle.equivIoc (1 : ℝ) (-1 / 2)
          ((θ i / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℝ) = θ i / (2 * Real.pi) + (m : ℝ) := by
      have := hm; simp only [zsmul_eq_mul, mul_one] at this; linarith
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    rw [hm']; field_simp
  choose m hm using hdiff
  simp only [boxToUnitAddTorus_apply]
  rw [show (fun i ↦ 2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2)
      ((θ i / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℝ)) =
      fun i ↦ θ i + 2 * Real.pi * (m i : ℝ) from funext hm]
  exact hf θ m

/-- A `(2\pi)`-periodic function has the same integral over `MeasureTheory.posPiBox k` and
`MeasureTheory.symmPiBox k`. -/
theorem integral_posPiBox_eq_symmPiBox {k : ℕ} {f : (Fin k → ℝ) → ℂ} (hf : IsPeriodPi2 f) :
    ∫ θ in posPiBox k, f θ = ∫ θ in symmPiBox k, f θ := by
  obtain ⟨g, hg⟩ := factor_through_torus_of_isPeriodPi2 hf
  have hfun : f = fun θ ↦ g (boxToUnitAddTorus k θ) := funext fun θ ↦ (hg θ).symm
  rw [hfun, setIntegral_congr_set (posPiBox_ae_eq_posIocBox k), ← piIocBox_zero,
    integral_piIocBox_comp_boxToUnitAddTorus k 0 g,
    ← integral_symmPiBox_comp_boxToUnitAddTorus g]

/-- A `(2\pi)`-periodic function is integrable on `MeasureTheory.posPiBox k` iff it is integrable
on `MeasureTheory.symmPiBox k`. -/
theorem integrableOn_posPiBox_iff_symmPiBox {k : ℕ} {f : (Fin k → ℝ) → ℂ} (hf : IsPeriodPi2 f) :
    IntegrableOn f (posPiBox k) volume ↔ IntegrableOn f (symmPiBox k) volume := by
  obtain ⟨g, hg⟩ := factor_through_torus_of_isPeriodPi2 hf
  have hfun : f = fun θ ↦ g (boxToUnitAddTorus k θ) := funext fun θ ↦ (hg θ).symm
  rw [hfun, integrableOn_congr_set_ae (posPiBox_ae_eq_posIocBox k), ← piIocBox_zero,
    integrableOn_piIocBox_comp_boxToUnitAddTorus_iff k 0 g,
    ← integrableOn_symmPiBox_comp_boxToUnitAddTorus_iff g]

end PeriodicAndTorusBridge

/-! ### 2. Fourier Coefficients, Tensor Products, Trig Polynomials, and $L^1$ Approximation -/

section FourierCoeffs

/-- Multivariate Fourier coefficient of `f : (Fin k → ℝ) → ℂ` at frequency `j : Fin k → ℤ` over
`MeasureTheory.symmPiBox k`: `(2\pi)^{-k} ∫_{[-\pi,\pi]^k} f(θ) exp(-i ⟨j, θ⟩) dθ`. -/
def torusFourierCoeff {k : ℕ} (f : (Fin k → ℝ) → ℂ) (j : Fin k → ℤ) : ℂ :=
  ((2 * Real.pi) ^ k : ℂ)⁻¹ *
    ∫ θ in symmPiBox k, f θ * Complex.exp (-Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i)

theorem torusFourierCoeff_def {k : ℕ} (f : (Fin k → ℝ) → ℂ) (j : Fin k → ℤ) :
    torusFourierCoeff f j =
      ((2 * Real.pi) ^ k : ℂ)⁻¹ *
        ∫ θ in symmPiBox k, f θ * Complex.exp (-Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i) := rfl

private lemma norm_exp_neg_I_sum (k : ℕ) (j : Fin k → ℤ) (θ : Fin k → ℝ) :
    ‖Complex.exp (-Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i)‖ = 1 := by
  have harg : -Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i =
      ((-(∑ i : Fin k, (j i : ℝ) * θ i) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_cexp_I_sum {k : ℕ} (c : ℂ) (j : Fin k → ℤ) :
    Continuous (fun θ : Fin k → ℝ ↦ Complex.exp (c * ∑ i : Fin k, (j i : ℂ) * θ i)) :=
  Complex.continuous_exp.comp <| continuous_const.mul <|
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (Complex.continuous_ofReal.comp (@continuous_apply (Fin k) _ _ i))

private lemma mFourier_boxToUnitAddTorus {k : ℕ} (j : Fin k → ℤ) (θ : Fin k → ℝ) :
    UnitAddTorus.mFourier j (boxToUnitAddTorus k θ) =
      Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i) := by
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [boxToUnitAddTorus_apply, AddCircle.fourier_coe_apply]; congr 1
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  push_cast; field_simp

private lemma integrableOn_mul_exp_neg_I_sum {k : ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (symmPiBox k) volume) (j : Fin k → ℤ) :
    IntegrableOn (fun θ ↦ f θ * Complex.exp (-Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i))
      (symmPiBox k) volume :=
  hf.norm.mono'
    (hf.aestronglyMeasurable.mul (continuous_cexp_I_sum (-Complex.I) j).aestronglyMeasurable)
    (Eventually.of_forall fun θ ↦ by rw [norm_mul, norm_exp_neg_I_sum, mul_one])

@[simp]
theorem torusFourierCoeff_zero {k : ℕ} (j : Fin k → ℤ) :
    torusFourierCoeff (0 : (Fin k → ℝ) → ℂ) j = 0 := by simp [torusFourierCoeff_def]

theorem torusFourierCoeff_add {k : ℕ} {f g : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (symmPiBox k) volume) (hg : IntegrableOn g (symmPiBox k) volume)
    (j : Fin k → ℤ) :
    torusFourierCoeff (f + g) j = torusFourierCoeff f j + torusFourierCoeff g j := by
  simp only [torusFourierCoeff_def, Pi.add_apply, add_mul]
  rw [integral_add (integrableOn_mul_exp_neg_I_sum hf j) (integrableOn_mul_exp_neg_I_sum hg j),
    mul_add]

theorem torusFourierCoeff_smul {k : ℕ} (c : ℂ) (f : (Fin k → ℝ) → ℂ) (j : Fin k → ℤ) :
    torusFourierCoeff (c • f) j = c * torusFourierCoeff f j := by
  simp only [torusFourierCoeff_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; ring

@[simp]
theorem torusFourierCoeff_neg {k : ℕ} (f : (Fin k → ℝ) → ℂ) (j : Fin k → ℤ) :
    torusFourierCoeff (-f) j = -torusFourierCoeff f j := by
  simp [torusFourierCoeff_def, neg_mul, integral_neg]

theorem torusFourierCoeff_sub {k : ℕ} {f g : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (symmPiBox k) volume) (hg : IntegrableOn g (symmPiBox k) volume)
    (j : Fin k → ℤ) :
    torusFourierCoeff (f - g) j = torusFourierCoeff f j - torusFourierCoeff g j := by
  rw [sub_eq_add_neg, torusFourierCoeff_add hf hg.neg, torusFourierCoeff_neg, sub_eq_add_neg]

theorem torusFourierCoeff_congr_ae {k : ℕ} {f g : (Fin k → ℝ) → ℂ}
    (h : f =ᵐ[volume.restrict (symmPiBox k)] g) (j : Fin k → ℤ) :
    torusFourierCoeff f j = torusFourierCoeff g j := by
  simp only [torusFourierCoeff_def]
  congr 1; exact integral_congr_ae (h.mono fun θ hθ ↦ by dsimp only; rw [hθ])

/-- $L^1$ bound on multivariate Fourier coefficients:
`‖torusFourierCoeff f j‖ ≤ (2\pi)^{-k} ∫_{[-\pi,\pi]^k} ‖f(θ)‖ dθ`. -/
theorem norm_torusFourierCoeff_le {k : ℕ} (f : (Fin k → ℝ) → ℂ) (j : Fin k → ℤ) :
    ‖torusFourierCoeff f j‖ ≤ ((2 * Real.pi) ^ k)⁻¹ * ∫ θ in symmPiBox k, ‖f θ‖ := by
  have hnorm : ‖2 * (Real.pi : ℂ)‖ = 2 * Real.pi := by simp
  rw [torusFourierCoeff_def, norm_mul, norm_inv, norm_pow, hnorm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∫ θ in symmPiBox k, f θ * Complex.exp (-Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i)‖
      ≤ ∫ θ in symmPiBox k, ‖f θ * Complex.exp (-Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ θ in symmPiBox k, ‖f θ‖ := by
        refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
        dsimp only; rw [norm_mul, norm_exp_neg_I_sum, mul_one]

/-- Multivariate Fourier coefficients of `g ∘ boxToUnitAddTorus k` coincide with
`UnitAddTorus.mFourierCoeff g`. -/
theorem torusFourierCoeff_comp_boxToUnitAddTorus {k : ℕ} (g : UnitAddTorus (Fin k) → ℂ)
    (j : Fin k → ℤ) :
    torusFourierCoeff (fun θ ↦ g (boxToUnitAddTorus k θ)) j = UnitAddTorus.mFourierCoeff g j := by
  have hm : ∀ θ : Fin k → ℝ,
      Complex.exp (-Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i) =
        UnitAddTorus.mFourier (-j) (boxToUnitAddTorus k θ) := fun θ ↦ by
    rw [mFourier_boxToUnitAddTorus]; simp [neg_mul]
  rw [torusFourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have heq : (fun θ : Fin k → ℝ ↦
      g (boxToUnitAddTorus k θ) * Complex.exp (-Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i)) =
      fun θ ↦ UnitAddTorus.mFourier (-j) (boxToUnitAddTorus k θ) * g (boxToUnitAddTorus k θ) := by
    ext θ; rw [hm θ, mul_comm]
  rw [heq, integral_symmPiBox_comp_boxToUnitAddTorus
      (fun y : UnitAddTorus (Fin k) ↦ UnitAddTorus.mFourier (-j) y * g y), Complex.real_smul]
  have hpow : (2 * (Real.pi : ℂ)) ^ k ≠ 0 := by simp [Real.pi_ne_zero]
  push_cast; rw [inv_mul_cancel_left₀ hpow]; rfl

/-- Positive-exponent Fourier coefficient of `f : (Fin k → ℝ) → ℂ` at frequency `j : Fin k → ℤ`
over `MeasureTheory.symmPiBox k`. -/
def torusFourierCoeffPos {k : ℕ} (f : (Fin k → ℝ) → ℂ) (j : Fin k → ℤ) : ℂ :=
  ((2 * Real.pi) ^ k : ℂ)⁻¹ *
    ∫ θ in symmPiBox k, f θ * Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i)

theorem torusFourierCoeffPos_def {k : ℕ} (f : (Fin k → ℝ) → ℂ) (j : Fin k → ℤ) :
    torusFourierCoeffPos f j =
      ((2 * Real.pi) ^ k : ℂ)⁻¹ *
        ∫ θ in symmPiBox k, f θ * Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i) := rfl

theorem torusFourierCoeffPos_eq_torusFourierCoeff_neg {k : ℕ} (f : (Fin k → ℝ) → ℂ)
    (j : Fin k → ℤ) :
    torusFourierCoeffPos f j = torusFourierCoeff f (-j) := by
  simp only [torusFourierCoeffPos_def, torusFourierCoeff_def, Pi.neg_apply, Int.cast_neg,
    neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg]

end FourierCoeffs

section TensorProduct

/-- One-dimensional Fourier coefficient of `g : ℝ → ℂ` at frequency `m : ℤ` on `[-\pi, \pi]`. -/
def fourierCoeff1D (g : ℝ → ℂ) (m : ℤ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ t in Set.Icc (-Real.pi) Real.pi, g t * Complex.exp (-Complex.I * (m : ℂ) * t)

theorem fourierCoeff1D_def (g : ℝ → ℂ) (m : ℤ) :
    fourierCoeff1D g m =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in Set.Icc (-Real.pi) Real.pi, g t * Complex.exp (-Complex.I * (m : ℂ) * t) := rfl

theorem norm_fourierCoeff1D_le (g : ℝ → ℂ) (m : ℤ) :
    ‖fourierCoeff1D g m‖ ≤ (2 * Real.pi)⁻¹ * ∫ t in Set.Icc (-Real.pi) Real.pi, ‖g t‖ := by
  have hnorm : ‖2 * (Real.pi : ℂ)‖ = 2 * Real.pi := by simp
  rw [fourierCoeff1D_def, norm_mul, norm_inv, hnorm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∫ t in Set.Icc (-Real.pi) Real.pi, g t * Complex.exp (-Complex.I * (m : ℂ) * t)‖
      ≤ ∫ t in Set.Icc (-Real.pi) Real.pi, ‖g t * Complex.exp (-Complex.I * (m : ℂ) * t)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t in Set.Icc (-Real.pi) Real.pi, ‖g t‖ := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        have harg : -Complex.I * (m : ℂ) * t = ((-(m * t) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Tensor product of `k` one-dimensional complex functions: `θ ↦ ∏ i, fs i (θ i)`. -/
def tensorProdFun {k : ℕ} (fs : ∀ _ : Fin k, ℝ → ℂ) (θ : Fin k → ℝ) : ℂ :=
  ∏ i : Fin k, fs i (θ i)

theorem tensorProdFun_def {k : ℕ} (fs : ∀ _ : Fin k, ℝ → ℂ) :
    tensorProdFun fs = fun θ ↦ ∏ i : Fin k, fs i (θ i) := rfl

@[simp, grind =]
theorem tensorProdFun_apply {k : ℕ} (fs : ∀ _ : Fin k, ℝ → ℂ) (θ : Fin k → ℝ) :
    tensorProdFun fs θ = ∏ i : Fin k, fs i (θ i) := rfl

theorem integrableOn_tensorProdFun_symmPiBox {k : ℕ} (fs : ∀ _ : Fin k, ℝ → ℂ)
    (hfs : ∀ i : Fin k, IntegrableOn (fs i) (Set.Icc (-Real.pi) Real.pi) volume) :
    IntegrableOn (tensorProdFun fs) (symmPiBox k) volume := by
  rw [IntegrableOn, symmPiBox_def, volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fin_nat_prod hfs

/-- Multivariate Fourier coefficients of a tensor product factor as the product of 1D
coefficients. -/
theorem torusFourierCoeff_tensorProdFun {k : ℕ} (fs : ∀ _ : Fin k, ℝ → ℂ) (j : Fin k → ℤ) :
    torusFourierCoeff (tensorProdFun fs) j = ∏ i : Fin k, fourierCoeff1D (fs i) (j i) := by
  rw [torusFourierCoeff_def]
  have heq : (fun θ : Fin k → ℝ ↦
      tensorProdFun fs θ * Complex.exp (-Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i)) =
      fun θ ↦ ∏ i : Fin k, (fs i (θ i) * Complex.exp (-Complex.I * (j i : ℂ) * θ i)) := by
    ext θ
    rw [tensorProdFun_apply, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by ring_nf
  rw [heq, symmPiBox_def, volume_pi, Measure.restrict_pi_pi,
    integral_fin_nat_prod_eq_prod (E := fun _ ↦ ℝ)
      (fun i t ↦ fs i t * Complex.exp (-Complex.I * (j i : ℂ) * t))]
  have hinv : ((2 * Real.pi) ^ k : ℂ)⁻¹ = ∏ _ : Fin k, (2 * Real.pi : ℂ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [hinv, ← Finset.prod_mul_distrib]; rfl

/-- Predicate expressing that every multivariate Fourier coefficient of `f` on
`MeasureTheory.symmPiBox k` is real (has zero imaginary part). -/
def HasRealFourierCoeffs {k : ℕ} (f : (Fin k → ℝ) → ℂ) : Prop :=
  ∀ j : Fin k → ℤ, (torusFourierCoeff f j).im = 0

theorem hasRealFourierCoeffs_def {k : ℕ} (f : (Fin k → ℝ) → ℂ) :
    HasRealFourierCoeffs f ↔ ∀ j : Fin k → ℤ, (torusFourierCoeff f j).im = 0 := Iff.rfl

@[simp, grind =]
theorem hasRealFourierCoeffs_iff {k : ℕ} (f : (Fin k → ℝ) → ℂ) :
    HasRealFourierCoeffs f ↔ ∀ j : Fin k → ℤ, (torusFourierCoeff f j).im = 0 := Iff.rfl

theorem hasRealFourierCoeffs_zero {k : ℕ} :
    HasRealFourierCoeffs (0 : (Fin k → ℝ) → ℂ) := fun _ ↦ by simp

theorem HasRealFourierCoeffs.add {k : ℕ} {f g : (Fin k → ℝ) → ℂ}
    (hf_int : IntegrableOn f (symmPiBox k) volume)
    (hg_int : IntegrableOn g (symmPiBox k) volume)
    (hf : HasRealFourierCoeffs f) (hg : HasRealFourierCoeffs g) :
    HasRealFourierCoeffs (f + g) := fun j ↦ by
  rw [torusFourierCoeff_add hf_int hg_int, Complex.add_im, hf j, hg j, add_zero]

theorem HasRealFourierCoeffs.neg {k : ℕ} {f : (Fin k → ℝ) → ℂ} (hf : HasRealFourierCoeffs f) :
    HasRealFourierCoeffs (-f) := fun j ↦ by
  rw [torusFourierCoeff_neg, Complex.neg_im, hf j, neg_zero]

theorem HasRealFourierCoeffs.sub {k : ℕ} {f g : (Fin k → ℝ) → ℂ}
    (hf_int : IntegrableOn f (symmPiBox k) volume)
    (hg_int : IntegrableOn g (symmPiBox k) volume)
    (hf : HasRealFourierCoeffs f) (hg : HasRealFourierCoeffs g) :
    HasRealFourierCoeffs (f - g) := fun j ↦ by
  rw [torusFourierCoeff_sub hf_int hg_int, Complex.sub_im, hf j, hg j, sub_zero]

theorem HasRealFourierCoeffs.smul_real {k : ℕ} (r : ℝ) {f : (Fin k → ℝ) → ℂ}
    (hf : HasRealFourierCoeffs f) :
    HasRealFourierCoeffs ((r : ℂ) • f) := fun j ↦ by
  rw [torusFourierCoeff_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, hf j, mul_zero]

theorem HasRealFourierCoeffs.congr_ae {k : ℕ} {f g : (Fin k → ℝ) → ℂ}
    (h : f =ᵐ[volume.restrict (symmPiBox k)] g) (hf : HasRealFourierCoeffs f) :
    HasRealFourierCoeffs g := fun j ↦ by rw [← torusFourierCoeff_congr_ae h j]; exact hf j

/-- A tensor product of 1D functions with real Fourier coefficients has real multivariate Fourier
coefficients. -/
theorem hasRealFourierCoeffs_tensorProdFun_of_forall {k : ℕ} (fs : ∀ _ : Fin k, ℝ → ℂ)
    (hfs : ∀ (i : Fin k) (m : ℤ), (fourierCoeff1D (fs i) m).im = 0) :
    HasRealFourierCoeffs (tensorProdFun fs) := by
  intro j; rw [torusFourierCoeff_tensorProdFun]
  have hreal : ∀ i : Fin k, fourierCoeff1D (fs i) (j i) =
      ((fourierCoeff1D (fs i) (j i)).re : ℂ) := fun i ↦ Complex.ext rfl (by simp [hfs i (j i)])
  calc (∏ i : Fin k, fourierCoeff1D (fs i) (j i)).im
      = (∏ i : Fin k, ((fourierCoeff1D (fs i) (j i)).re : ℂ)).im := by
        congr 1; exact Finset.prod_congr rfl fun i _ ↦ hreal i
    _ = ((∏ i : Fin k, (fourierCoeff1D (fs i) (j i)).re : ℝ) : ℂ).im := by
        rw [Complex.ofReal_prod]
    _ = 0 := Complex.ofReal_im _

end TensorProduct

section TrigPolyAndDensity

/-- The rectangular frequency box `∏ i, [-r i, r i]` in `Fin k → ℤ`. -/
def boxFreqSet {k : ℕ} (r : Fin k → ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (-(r i : ℤ)) (r i : ℤ)

theorem boxFreqSet_def {k : ℕ} (r : Fin k → ℕ) :
    boxFreqSet r = Fintype.piFinset fun i ↦ Finset.Icc (-(r i : ℤ)) (r i : ℤ) := rfl

@[simp, grind =]
theorem mem_boxFreqSet_iff {k : ℕ} {r : Fin k → ℕ} {j : Fin k → ℤ} :
    j ∈ boxFreqSet r ↔ ∀ i : Fin k, -(r i : ℤ) ≤ j i ∧ j i ≤ (r i : ℤ) := by
  simp [boxFreqSet_def]

/-- Predicate asserting that `f : (Fin k → ℝ) → ℂ` is a multivariate trigonometric polynomial of
coordinatewise degree at most `r : Fin k → ℕ`. -/
def IsTrigPolyDeg {k : ℕ} (r : Fin k → ℕ) (f : (Fin k → ℝ) → ℂ) : Prop :=
  ∃ c : (Fin k → ℤ) → ℂ, ∀ θ : Fin k → ℝ,
    f θ = ∑ j ∈ boxFreqSet r, c j * Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i)

theorem isTrigPolyDeg_def {k : ℕ} (r : Fin k → ℕ) (f : (Fin k → ℝ) → ℂ) :
    IsTrigPolyDeg r f ↔ ∃ c : (Fin k → ℤ) → ℂ, ∀ θ : Fin k → ℝ,
      f θ = ∑ j ∈ boxFreqSet r, c j * Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i) :=
  Iff.rfl

/-- Every trigonometric polynomial is `(2\pi)`-periodic in each coordinate. -/
theorem IsTrigPolyDeg.isPeriodPi2 {k : ℕ} {r : Fin k → ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IsTrigPolyDeg r f) : IsPeriodPi2 f := by
  rcases hf with ⟨c, hc⟩; intro x m; rw [hc, hc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  have hsum : Complex.I * ∑ i : Fin k, (j i : ℂ) * ((x i + 2 * Real.pi * m i : ℝ) : ℂ) =
      Complex.I * (∑ i : Fin k, (j i : ℂ) * x i) +
        ((∑ i : Fin k, j i * m i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; simp only [Finset.sum_mul, Finset.mul_sum, mul_add]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every trigonometric polynomial is continuous on `Fin k → ℝ`. -/
theorem IsTrigPolyDeg.continuous {k : ℕ} {r : Fin k → ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IsTrigPolyDeg r f) : Continuous f := by
  rcases hf with ⟨c, hc⟩
  rw [show f = fun θ ↦ ∑ j ∈ boxFreqSet r,
      c j * Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i) from funext hc]
  exact continuous_finsetSum (boxFreqSet r) fun j _ ↦
    continuous_const.mul (continuous_cexp_I_sum Complex.I j)

/-- Every trigonometric polynomial is integrable on `MeasureTheory.symmPiBox k`. -/
theorem IsTrigPolyDeg.integrableOn_symmPiBox {k : ℕ} {r : Fin k → ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IsTrigPolyDeg r f) : IntegrableOn f (symmPiBox k) volume :=
  hf.continuous.continuousOn.integrableOn_compact (isCompact_symmPiBox k)

private lemma torusFourierCoeff_trigMonomial {k : ℕ} (m j : Fin k → ℤ) :
    torusFourierCoeff (fun θ ↦ Complex.exp (Complex.I * ∑ i : Fin k, (m i : ℂ) * θ i)) j =
      if m = j then 1 else 0 := by
  have heq : (fun θ : Fin k → ℝ ↦ Complex.exp (Complex.I * ∑ i : Fin k, (m i : ℂ) * θ i)) =
      fun θ ↦ UnitAddTorus.mFourier m (boxToUnitAddTorus k θ) := by
    ext θ; exact (mFourier_boxToUnitAddTorus m θ).symm
  rw [heq, torusFourierCoeff_comp_boxToUnitAddTorus (UnitAddTorus.mFourier m) j,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have hprod : (fun z : UnitAddTorus (Fin k) ↦
      UnitAddTorus.mFourier (-j) z • UnitAddTorus.mFourier m z) =
      fun z ↦ ∏ i : Fin k, (AddCircle.fourier (-j i) (z i) * AddCircle.fourier (m i) (z i)) := by
    ext z; simp [UnitAddTorus.mFourier, Finset.prod_mul_distrib]
  rw [hprod, integral_fintype_prod_eq_prod (E := fun _ ↦ UnitAddCircle)
    (fun i t ↦ (AddCircle.fourier (-j i) t : ℂ) * AddCircle.fourier (m i) t)]
  have h1d (i : Fin k) :
      ∫ t : UnitAddCircle, (AddCircle.fourier (-j i) t : ℂ) * AddCircle.fourier
          (m i) t ∂AddCircle.haarAddCircle =
        if m i = j i then 1 else 0 := by
    change AddCircle.fourierCoeff (AddCircle.fourier (m i)) (j i) = _
    rw [AddCircle.fourierCoeff_fourier, Pi.single_apply]
    split_ifs <;> simp_all [eq_comm]
  simp_rw [h1d]
  by_cases h : m = j
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma torusFourierCoeff_trigSum {k : ℕ} (s : Finset (Fin k → ℤ))
    (c : (Fin k → ℤ) → ℂ) (j : Fin k → ℤ) :
    torusFourierCoeff
        (fun θ ↦ ∑ m ∈ s, c m * Complex.exp (Complex.I * ∑ i : Fin k, (m i : ℂ) * θ i)) j =
      if j ∈ s then c j else 0 := by
  have hint (m : Fin k → ℤ) : IntegrableOn
      (fun θ ↦ c m * Complex.exp (Complex.I * ∑ i : Fin k, (m i : ℂ) * θ i))
      (symmPiBox k) volume :=
    (continuous_const.mul (continuous_cexp_I_sum Complex.I m)).continuousOn.integrableOn_compact
      (isCompact_symmPiBox k)
  rw [torusFourierCoeff_def]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun m _ ↦ integrableOn_mul_exp_neg_I_sum (hint m) j, Finset.mul_sum]
  have hterm (m : Fin k → ℤ) : ((2 * Real.pi) ^ k : ℂ)⁻¹ *
      ∫ θ in symmPiBox k, c m * Complex.exp (Complex.I * ∑ i : Fin k, (m i : ℂ) * θ i) *
        Complex.exp (-Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i) =
      if m = j then c m else 0 := by
    change torusFourierCoeff
      (c m • fun θ ↦ Complex.exp (Complex.I * ∑ i : Fin k, (m i : ℂ) * θ i)) j = _
    rw [torusFourierCoeff_smul, torusFourierCoeff_trigMonomial]; split_ifs <;> simp
  simp_rw [hterm]
  by_cases hj : j ∈ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, Finset.sum_eq_single j]
    · simp
    · intro m _ hm; simp [hm]
    · intro hmem; exact absurd hj hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    exact Finset.sum_eq_zero fun m hm ↦ by simp [show m ≠ j from fun h ↦ hj (h ▸ hm)]

/-- Fourier coefficients of a trigonometric polynomial of degree `r` vanish outside
`[-r i, r i]`. -/
theorem IsTrigPolyDeg.torusFourierCoeff_eq_zero {k : ℕ} {r : Fin k → ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IsTrigPolyDeg r f) {j : Fin k → ℤ} (hj : ∃ i : Fin k, (r i : ℤ) < |j i|) :
    torusFourierCoeff f j = 0 := by
  rcases hf with ⟨c, hc⟩
  have hnot : j ∉ boxFreqSet r := by
    rw [mem_boxFreqSet_iff]; intro hmem; obtain ⟨i, hi⟩ := hj
    have hji := abs_le.mpr (hmem i); omega
  rw [show f = fun θ ↦ ∑ m ∈ boxFreqSet r,
      c m * Complex.exp (Complex.I * ∑ i : Fin k, (m i : ℂ) * θ i) from funext hc,
    torusFourierCoeff_trigSum, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- Every trigonometric polynomial equals the finite Fourier sum of its Fourier coefficients. -/
theorem IsTrigPolyDeg.eq_sum_torusFourierCoeff {k : ℕ} {r : Fin k → ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IsTrigPolyDeg r f) (θ : Fin k → ℝ) :
    f θ = ∑ j ∈ boxFreqSet r,
      torusFourierCoeff f j * Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i) := by
  rcases hf with ⟨c, hc⟩
  have hfn : f = fun φ ↦ ∑ m ∈ boxFreqSet r,
      c m * Complex.exp (Complex.I * ∑ i : Fin k, (m i : ℂ) * φ i) := funext hc
  rw [hc θ]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hfn, torusFourierCoeff_trigSum, ite_eq_left_iff.mpr fun h ↦ absurd hj h]

private noncomputable def torusLift {k : ℕ} (f : (Fin k → ℝ) → ℂ)
    (z : UnitAddTorus (Fin k)) : ℂ :=
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  f (fun i ↦ 2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (z i) : ℝ))

private lemma torusLift_comp_boxToUnitAddTorus_ae_eq {k : ℕ} (f : (Fin k → ℝ) → ℂ) :
    (fun θ ↦ torusLift f (boxToUnitAddTorus k θ)) =ᵐ[volume.restrict (symmPiBox k)] f := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  rw [Measure.restrict_congr_set (symmPiBox_ae_eq_torusIocBox k)]
  refine (ae_restrict_mem (measurableSet_torusIocBox k)).mono fun θ hθ ↦ ?_
  dsimp only [torusLift, boxToUnitAddTorus_apply]; congr 1; ext i
  have hmem := (mem_torusIocBox_iff.mp hθ) i
  have hdiv : θ i / (2 * Real.pi) ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    ⟨(lt_div_iff₀ Real.two_pi_pos).mpr (by linarith [hmem.1]),
     (div_le_iff₀ Real.two_pi_pos).mpr (by linarith [hmem.2])⟩
  rw [AddCircle.equivIoc_coe_of_mem hdiv]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'; field_simp

private lemma ae_eq_zero_of_forall_mFourierCoeff_eq_zero {k : ℕ}
    {H : UnitAddTorus (Fin k) → ℂ} (hH : Integrable H volume)
    (hcoeff : ∀ j : Fin k → ℤ, UnitAddTorus.mFourierCoeff H j = 0) :
    H =ᵐ[volume] 0 := by
  have hint (φ : C(UnitAddTorus (Fin k), ℂ)) : Integrable (fun z ↦ φ z • H z) volume :=
    hH.bdd_smul ‖φ‖ φ.continuous.aestronglyMeasurable (ae_of_all _ φ.norm_coe_le_norm)
  let L : C(UnitAddTorus (Fin k), ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ ∫ z, φ z • H z
      map_add' := fun φ ψ ↦ by
        simp only [add_apply, add_smul]; exact integral_add (hint φ) (hint ψ)
      map_smul' := fun c φ ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact integral_const_mul c _ }
  let Lc := L.mkContinuous (∫ z, ‖H z‖) fun φ ↦ by
    refine (norm_integral_le_of_norm_le (hH.norm.const_mul ‖φ‖) (ae_of_all _ fun z ↦ ?_)).trans_eq
      (by rw [integral_const_mul, mul_comm])
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm z) (norm_nonneg _)
  have hLc (φ : C(UnitAddTorus (Fin k), ℂ)) : Lc φ = ∫ z, φ z • H z := by simp [Lc, L]
  have hspan : Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin k))) ≤
      LinearMap.ker (Lc : _ →ₗ[ℂ] ℂ) :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun j ↦ LinearMap.mem_ker.2 <| by
      have hj := hcoeff (-j)
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_neg] at hj
      simpa [hLc] using hj
  have htop := Submodule.topologicalClosure_minimal _ hspan Lc.isClosed_ker
  rw [UnitAddTorus.span_mFourier_closure_eq_top, top_le_iff] at htop
  refine hH.ae_eq_zero_of_forall_integral_smul_eq_zero fun φ ↦ ?_
  let φc : C(UnitAddTorus (Fin k), ℂ) :=
    ⟨fun z ↦ (φ z : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
  have hmem : φc ∈ LinearMap.ker (Lc : _ →ₗ[ℂ] ℂ) := Submodule.eq_top_iff'.mp htop φc
  simpa [Complex.coe_smul, hLc, φc] using LinearMap.mem_ker.1 hmem

/-- **Uniqueness of $L^1$ Fourier coefficients on `[-\pi, \pi]^k`**: an integrable function on
`MeasureTheory.symmPiBox k` whose Fourier coefficients all vanish equals `0` a.e. -/
theorem ae_eq_zero_of_forall_torusFourierCoeff_eq_zero {k : ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (symmPiBox k) volume)
    (h : ∀ j : Fin k → ℤ, torusFourierCoeff f j = 0) :
    f =ᵐ[volume.restrict (symmPiBox k)] 0 := by
  let H := torusLift f
  have hcomp_ae : (fun θ ↦ H (boxToUnitAddTorus k θ)) =ᵐ[volume.restrict (symmPiBox k)] f :=
    torusLift_comp_boxToUnitAddTorus_ae_eq f
  have hH_int : Integrable H volume :=
    (integrableOn_symmPiBox_comp_boxToUnitAddTorus_iff H).mp (hf.congr_fun_ae hcomp_ae.symm)
  have hH_ae : H =ᵐ[volume] 0 := ae_eq_zero_of_forall_mFourierCoeff_eq_zero hH_int fun j ↦ by
    rw [← torusFourierCoeff_comp_boxToUnitAddTorus H j, torusFourierCoeff_congr_ae hcomp_ae j, h j]
  have hnorm : ∫ θ in symmPiBox k, ‖H (boxToUnitAddTorus k θ)‖ = 0 := by
    rw [integral_symmPiBox_comp_boxToUnitAddTorus (fun y ↦ ‖H y‖),
      integral_eq_zero_of_ae (hH_ae.mono fun y hy ↦ by simp [hy]), smul_zero]
  have hint_norm : IntegrableOn (fun θ ↦ ‖H (boxToUnitAddTorus k θ)‖) (symmPiBox k) volume :=
    ((integrableOn_symmPiBox_comp_boxToUnitAddTorus_iff H).mpr hH_int).norm
  have h0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
    hint_norm).mp hnorm
  exact hcomp_ae.symm.trans (h0.mono fun _ hθ ↦ norm_eq_zero.mp hθ)

/-- **Uniqueness of $L^1$ Fourier coefficients on `[-\pi, \pi]^k`**: two integrable functions on
`MeasureTheory.symmPiBox k` with identical Fourier coefficients agree a.e. on `symmPiBox k`. -/
theorem ae_eq_of_forall_torusFourierCoeff_eq {k : ℕ} {f g : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (symmPiBox k) volume) (hg : IntegrableOn g (symmPiBox k) volume)
    (h : ∀ j : Fin k → ℤ, torusFourierCoeff f j = torusFourierCoeff g j) :
    f =ᵐ[volume.restrict (symmPiBox k)] g := by
  have hfg : f - g =ᵐ[volume.restrict (symmPiBox k)] 0 :=
    ae_eq_zero_of_forall_torusFourierCoeff_eq_zero (hf.sub hg) fun j ↦ by
      rw [torusFourierCoeff_sub hf hg j, h j, sub_self]
  exact hfg.mono fun _ hθ ↦ sub_eq_zero.mp hθ

private lemma integrable_mFourier_sum {k : ℕ} (s : Finset (Fin k → ℤ)) (c : (Fin k → ℤ) → ℂ) :
    Integrable (fun z : UnitAddTorus (Fin k) ↦ ∑ j ∈ s, c j * UnitAddTorus.mFourier j z) volume :=
  integrable_finsetSum _ fun j _ ↦
    ((UnitAddTorus.mFourier j).continuous.const_mul (c j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private lemma ae_eq_star_comp_neg_of_real_mFourierCoeff {k : ℕ} {H : UnitAddTorus (Fin k) → ℂ}
    (hH_int : Integrable H volume) (hH_real : ∀ j, (UnitAddTorus.mFourierCoeff H j).im = 0) :
    H =ᵐ[volume] fun z ↦ star (H (-z)) := by
  let Hsym : UnitAddTorus (Fin k) → ℂ := fun z ↦ star (H (-z))
  have hHsym_int : Integrable Hsym volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (Integrable.comp_neg hH_int)
  have hHsym_coeff (j : Fin k → ℤ) :
      UnitAddTorus.mFourierCoeff Hsym j = UnitAddTorus.mFourierCoeff H j := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hconj : star (∫ z : UnitAddTorus (Fin k), UnitAddTorus.mFourier (-j) z • H z) =
        ∫ z : UnitAddTorus (Fin k), UnitAddTorus.mFourier (-j) z • H z :=
      Complex.conj_eq_iff_im.mpr (by
        rw [← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; exact hH_real j)
    rw [← hconj]
    change _ = starRingEnd ℂ (∫ z : UnitAddTorus (Fin k), UnitAddTorus.mFourier (-j) z • H z)
    rw [← integral_conj, ← integral_neg_eq_self
      (fun z ↦ starRingEnd ℂ (UnitAddTorus.mFourier (-j) z • H z)) volume]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hmf : starRingEnd ℂ (UnitAddTorus.mFourier (-j) (-z)) =
        UnitAddTorus.mFourier (-j) z := by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, map_prod, Pi.neg_apply,
        AddCircle.fourier_apply, smul_neg, neg_smul, AddCircle.fourier_neg']
      simp
    simp only [smul_eq_mul, map_mul, hmf]; rfl
  have hdiff : H - Hsym =ᵐ[volume] 0 :=
    ae_eq_zero_of_forall_mFourierCoeff_eq_zero (hH_int.sub hHsym_int) fun j ↦ by
      have hint (u : UnitAddTorus (Fin k) → ℂ) (hu : Integrable u volume) :
          Integrable (fun z ↦ UnitAddTorus.mFourier (-j) z • u z) volume :=
        hu.bdd_smul 1 (UnitAddTorus.mFourier (-j)).continuous.aestronglyMeasurable
          (ae_of_all _ fun z ↦ by simp [UnitAddTorus.mFourier, AddCircle.fourier_apply,
              Circle.norm_coe])
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub (hint H hH_int) (hint Hsym hHsym_int),
        ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, hHsym_coeff j, sub_self]
  exact hdiff.mono fun _ hz ↦ sub_eq_zero.mp hz

private lemma exists_mFourier_L1_approx {k : ℕ} {H : UnitAddTorus (Fin k) → ℂ}
    (hH_int : Integrable H volume) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Finset (Fin k → ℤ)) (c : (Fin k → ℤ) → ℂ),
      ∫ z : UnitAddTorus (Fin k), ‖H z - ∑ j ∈ F, c j * UnitAddTorus.mFourier j z‖ < ε := by
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨_, ⟨f₀, rfl⟩, hf₀_dist⟩ := Metric.mem_closure_iff.mp
    ((ContinuousMap.toLp_denseRange ℂ (volume : Measure (UnitAddTorus (Fin k)))
      ℂ ENNReal.one_ne_top) (hH_int.toL1 H)) (ε / 2) hhalf
  have hf₀_int : Integrable (fun z ↦ f₀ z) volume :=
    f₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdist1 : ∫ z : UnitAddTorus (Fin k), ‖H z - f₀ z‖ < ε / 2 := by
    have hcoe_f0 : ⇑(ContinuousMap.toLp (E := ℂ) (p := 1) volume ℂ f₀) =ᵐ[volume] f₀ :=
      ContinuousMap.coeFn_toLp (E := ℂ) (p := 1) (𝕜 := ℂ) volume f₀
    have hae : ⇑(hH_int.toL1 H - ContinuousMap.toLp 1 volume ℂ f₀) =ᵐ[volume]
        fun z ↦ H z - f₀ z := by
      filter_upwards [Lp.coeFn_sub (hH_int.toL1 H) (ContinuousMap.toLp 1 volume ℂ f₀),
        hH_int.coeFn_toL1, hcoe_f0] with z h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [dist_eq_norm, L1.norm_eq_integral_norm] at hf₀_dist
    have hint_eq : ∫ z : UnitAddTorus (Fin k),
        ‖⇑(hH_int.toL1 H - ContinuousMap.toLp 1 volume ℂ f₀) z‖ =
        ∫ z : UnitAddTorus (Fin k), ‖H z - f₀ z‖ :=
      integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
    rwa [hint_eq] at hf₀_dist
  have hdense_span := Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (UnitAddTorus.span_mFourier_closure_eq_top (d := Fin k))
  obtain ⟨u, hu_mem, hu_dist⟩ := Metric.mem_closure_iff.mp (hdense_span f₀) (ε / 2) hhalf
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hu_mem
  obtain ⟨g, rfl⟩ := hu_mem
  let q : C(UnitAddTorus (Fin k), ℂ) := g.sum fun j a ↦ a • UnitAddTorus.mFourier j
  have hq_int : Integrable (fun z ↦ q z) volume :=
    q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq_unif (z : UnitAddTorus (Fin k)) : ‖f₀ z - q z‖ < ε / 2 :=
    (ContinuousMap.norm_coe_le_norm (f₀ - q) z).trans_lt (by simpa [q, dist_eq_norm] using hu_dist)
  have hdist2 : ∫ z : UnitAddTorus (Fin k), ‖f₀ z - q z‖ ≤ ε / 2 := by
    calc ∫ z : UnitAddTorus (Fin k), ‖f₀ z - q z‖
        ≤ ∫ _ : UnitAddTorus (Fin k), ε / 2 :=
          integral_mono (hf₀_int.sub hq_int).norm (integrable_const (ε / 2))
            fun z ↦ (hq_unif z).le
      _ = ε / 2 := by simp
  have htri : ∫ z : UnitAddTorus (Fin k), ‖H z - q z‖ ≤
      (∫ z : UnitAddTorus (Fin k), ‖H z - f₀ z‖) +
        ∫ z : UnitAddTorus (Fin k), ‖f₀ z - q z‖ := by
    calc ∫ z : UnitAddTorus (Fin k), ‖H z - q z‖
        ≤ ∫ z : UnitAddTorus (Fin k), (‖H z - f₀ z‖ + ‖f₀ z - q z‖) :=
          integral_mono (hH_int.sub hq_int).norm
            ((hH_int.sub hf₀_int).norm.add (hf₀_int.sub hq_int).norm)
            fun z ↦ norm_sub_le_norm_sub_add_norm_sub (H z) (f₀ z) (q z)
      _ = (∫ z : UnitAddTorus (Fin k), ‖H z - f₀ z‖) +
            ∫ z : UnitAddTorus (Fin k), ‖f₀ z - q z‖ :=
          integral_add (hH_int.sub hf₀_int).norm (hf₀_int.sub hq_int).norm
  refine ⟨g.support, fun j ↦ g j, ?_⟩
  have hq_pt (z : UnitAddTorus (Fin k)) :
      ∑ j ∈ g.support, (fun j ↦ g j) j * UnitAddTorus.mFourier j z = q z := by
    simp [q, Finsupp.sum]
  simp_rw [hq_pt]; linarith

private lemma integral_symmetrize_mFourier_le {k : ℕ} {H : UnitAddTorus (Fin k) → ℂ}
    (hH_int : Integrable H volume) (hH_sym : H =ᵐ[volume] fun z ↦ star (H (-z)))
    (F : Finset (Fin k → ℤ)) (c : (Fin k → ℤ) → ℂ) :
    ∫ z : UnitAddTorus (Fin k), ‖H z - ∑ j ∈ F, ((c j).re : ℂ) * UnitAddTorus.mFourier j z‖ ≤
      ∫ z : UnitAddTorus (Fin k), ‖H z - ∑ j ∈ F, c j * UnitAddTorus.mFourier j z‖ := by
  let pTilde : UnitAddTorus (Fin k) → ℂ :=
    fun z ↦ ∑ j ∈ F, ((c j).re : ℂ) * UnitAddTorus.mFourier j z
  let qTilde : UnitAddTorus (Fin k) → ℂ :=
    fun z ↦ ∑ j ∈ F, c j * UnitAddTorus.mFourier j z
  have hp_sym (z : UnitAddTorus (Fin k)) :
      pTilde z = (1 / 2 : ℂ) * (qTilde z + star (qTilde (-z))) := by
    simp only [pTilde, qTilde, star_sum, star_mul']
    have hstar (j : Fin k → ℤ) : star (UnitAddTorus.mFourier j (-z)) =
        UnitAddTorus.mFourier j z := by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply,
        AddCircle.fourier_apply, smul_neg, AddCircle.fourier_neg']
      simp
    simp_rw [hstar, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_mul, ← mul_assoc]
    congr 1; apply Complex.ext <;> simp; ring
  have hq_int : Integrable (fun z ↦ ‖H z - qTilde z‖) volume :=
    (hH_int.sub (integrable_mFourier_sum F c)).norm
  have hq_neg_int : Integrable (fun z ↦ ‖H (-z) - qTilde (-z)‖) volume :=
    Integrable.comp_neg hq_int
  have hae_le : (fun z ↦ ‖H z - pTilde z‖) ≤ᵐ[volume]
      fun z ↦ (1 / 2 : ℝ) * ‖H z - qTilde z‖ + (1 / 2 : ℝ) * ‖H (-z) - qTilde (-z)‖ := by
    filter_upwards [hH_sym] with z hz
    have hsub :
        H z - pTilde z = (1 / 2 : ℂ) * ((H z - qTilde z) + star (H (-z) - qTilde (-z))) := by
      have hH_s : H z = (1 / 2 : ℂ) * (H z + star (H (-z))) := by
        conv_lhs => rw [hz]
        rw [← hz]; ring
      conv_lhs => rw [hH_s, hp_sym z]
      rw [star_sub]; ring
    rw [hsub, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    calc (1 / 2 : ℝ) * ‖(H z - qTilde z) + star (H (-z) - qTilde (-z))‖
        ≤ (1 / 2 : ℝ) * (‖H z - qTilde z‖ + ‖star (H (-z) - qTilde (-z))‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = (1 / 2 : ℝ) * ‖H z - qTilde z‖ + (1 / 2 : ℝ) * ‖H (-z) - qTilde (-z)‖ := by
          rw [norm_star]; ring
  have hp_int : Integrable (fun z ↦ ‖H z - pTilde z‖) volume :=
    (hH_int.sub (integrable_mFourier_sum F (fun j ↦ ((c j).re : ℂ)))).norm
  have hneg_eq : ∫ z : UnitAddTorus (Fin k), ‖H (-z) - qTilde (-z)‖ =
      ∫ z : UnitAddTorus (Fin k), ‖H z - qTilde z‖ :=
    integral_neg_eq_self (fun z ↦ ‖H z - qTilde z‖) volume
  have hadd_eq : ∫ z : UnitAddTorus (Fin k),
      ((1 / 2 : ℝ) * ‖H z - qTilde z‖ + (1 / 2 : ℝ) * ‖H (-z) - qTilde (-z)‖) =
      ∫ z : UnitAddTorus (Fin k), ‖H z - qTilde z‖ := by
    rw [integral_add (hq_int.const_mul _) (hq_neg_int.const_mul _),
      integral_const_mul, integral_const_mul, hneg_eq]; ring
  exact (integral_mono_ae hp_int ((hq_int.const_mul _).add (hq_neg_int.const_mul _)) hae_le).trans
    hadd_eq.le

/-- Every integrable function on `MeasureTheory.symmPiBox k` with real Fourier coefficients can be
approximated in $L^1(\mathrm{symmPiBox}\ k)$ by trigonometric polynomials with real Fourier
coefficients. -/
theorem exists_trigPoly_realCoeffs_tendsto_L1 {k : ℕ} {f : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (symmPiBox k) volume) (hreal : HasRealFourierCoeffs f) :
    ∃ (r : ℕ → Fin k → ℕ) (p : ℕ → (Fin k → ℝ) → ℂ),
      (∀ m, IsTrigPolyDeg (r m) (p m) ∧ HasRealFourierCoeffs (p m)) ∧
      Filter.Tendsto (fun m ↦ ∫ θ in symmPiBox k, ‖f θ - p m θ‖) Filter.atTop (𝓝 0) := by
  let H := torusLift f
  have hcomp_ae : (fun θ ↦ H (boxToUnitAddTorus k θ)) =ᵐ[volume.restrict (symmPiBox k)] f :=
    torusLift_comp_boxToUnitAddTorus_ae_eq f
  have hH_int : Integrable H volume :=
    (integrableOn_symmPiBox_comp_boxToUnitAddTorus_iff H).mp (hf.congr_fun_ae hcomp_ae.symm)
  have hH_sym : H =ᵐ[volume] fun z ↦ star (H (-z)) :=
    ae_eq_star_comp_neg_of_real_mFourierCoeff hH_int fun j ↦ by
      rw [← torusFourierCoeff_comp_boxToUnitAddTorus H j, torusFourierCoeff_congr_ae hcomp_ae j]
      exact hreal j
  have happrox : ∀ m : ℕ, ∃ (F : Finset (Fin k → ℤ)) (c : (Fin k → ℤ) → ℂ),
      ∫ z : UnitAddTorus (Fin k),
        ‖H z - ∑ j ∈ F, c j * UnitAddTorus.mFourier j z‖ < 1 / ((m : ℝ) + 1) :=
    fun m ↦ exists_mFourier_L1_approx hH_int (1 / ((m : ℝ) + 1)) (by positivity)
  choose F c hF using happrox
  let r : ℕ → Fin k → ℕ := fun m i ↦ (F m).sup fun j ↦ (j i).natAbs
  let c' : ℕ → (Fin k → ℤ) → ℂ := fun m j ↦ if j ∈ F m then ((c m j).re : ℂ) else 0
  let p : ℕ → (Fin k → ℝ) → ℂ := fun m θ ↦
    ∑ j ∈ boxFreqSet (r m), c' m j * Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i)
  refine ⟨r, p, fun m ↦ ⟨⟨c' m, fun θ ↦ rfl⟩, fun j ↦ ?_⟩, ?_⟩
  · rw [torusFourierCoeff_trigSum]; split_ifs
    · dsimp only [c']; split_ifs <;> simp
    · simp
  · have htend : Filter.Tendsto (fun m : ℕ ↦ (2 * Real.pi) ^ k * (1 / ((m : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((2 * Real.pi) ^ k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    have hsub : F m ⊆ boxFreqSet (r m) := fun j hj ↦ mem_boxFreqSet_iff.mpr fun i ↦ by
      have hle : ((j i).natAbs : ℤ) ≤ (r m i : ℤ) :=
        Int.ofNat_le.mpr (@Finset.le_sup _ _ _ _ (F m) (fun j ↦ (j i).natAbs) j hj)
      exact abs_le.mp ((Int.natCast_natAbs (j i)).symm ▸ hle)
    let pTilde : UnitAddTorus (Fin k) → ℂ :=
      fun z ↦ ∑ j ∈ F m, ((c m j).re : ℂ) * UnitAddTorus.mFourier j z
    have hp_comp (θ : Fin k → ℝ) : p m θ = pTilde (boxToUnitAddTorus k θ) := by
      simp only [p, pTilde, c', ite_mul, zero_mul, ← Finset.sum_filter]
      have hfilt : (boxFreqSet (r m)).filter (· ∈ F m) = F m := by
        ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hj ↦ hsub hj
      rw [hfilt]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mFourier_boxToUnitAddTorus]
    have hae : (fun θ ↦ ‖f θ - p m θ‖) =ᵐ[volume.restrict (symmPiBox k)]
        fun θ ↦ ‖H (boxToUnitAddTorus k θ) - pTilde (boxToUnitAddTorus k θ)‖ :=
      hcomp_ae.mono fun θ hθ ↦ by dsimp only at hθ ⊢; rw [hθ, hp_comp θ]
    rw [integral_congr_ae hae,
      integral_symmPiBox_comp_boxToUnitAddTorus (fun z ↦ ‖H z - pTilde z‖), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      ((integral_symmetrize_mFourier_le hH_int hH_sym (F m) (c m)).trans (hF m).le) (by positivity)

end TrigPolyAndDensity

end MeasureTheory
