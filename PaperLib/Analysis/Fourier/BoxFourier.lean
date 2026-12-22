/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Fourier Analysis on Anisotropic Centered Coordinate Boxes

This module develops normalized Fourier analysis on anisotropic centered coordinate boxes
`Q_L = ∏ i, (-L i / 2, L i / 2) ⊆ (ι → ℝ)` and `Q_L^oc = ∏ i, (-L i / 2, L i / 2]`, bridging to
`UnitAddTorus ι` and establishing Parseval decoupling, Fourier convolution, pointwise Fourier
inversion, and tensor-product factorizations under standard Lean axioms.

## Main declarations

* `Fourier.centeredBox`, `Fourier.centeredBoxIoc`, `Fourier.boxVolume`,
  `Fourier.centeredBox_ae_eq_centeredBoxIoc`, `Fourier.volume_centeredBoxIoc`.
* `Fourier.boxWaveVector`, `Fourier.boxFourierMode`, `Fourier.boxFourierMode_eq_mFourier`,
  `Fourier.boxFourierCoeff`, `Fourier.norm_boxFourierCoeff_le`.
* `Fourier.boxToUnitTorusEquiv`, `Fourier.measurePreserving_boxToUnitTorusEquiv`,
  `Fourier.hasSum_boxFourierCoeff_mul_normalized`, `Fourier.hasSum_boxFourierCoeff_mul`,
  `Fourier.hasSum_boxFourierCoeff_mul_prod`, `Fourier.hasSum_boxFourier_of_summable`,
  `Fourier.integral_centeredBox_eq_of_support_subset`.
* `Fourier.boxFourierCoeff_prod`, `Fourier.boxFourierCoeff_boxFourierMode`,
  `Fourier.boxFourierCoeff_coord_apply`, `Fourier.boxFourierCoeff_coord_mul_apply`.

## References

* Mihail Nedjalkov, Mauro Ballicchia, Robert Kosik, Josef Weinbub, *Gauge-Invariant
  Semi-Discrete Wigner Theory*, arXiv:2208.09208 (2022) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Complex MeasureTheory Real Set Filter Topology
open scoped BigOperators ENNReal Interval

namespace Fourier

section BoxSets
variable {ι : Type*}

/-- The open centered coordinate box `∏ i, (-L i / 2, L i / 2)` in `ι → ℝ`. -/
def centeredBox (L : ι → ℝ) : Set (ι → ℝ) := Set.univ.pi fun i ↦ Set.Ioo (-(L i / 2)) (L i / 2)

theorem centeredBox_def (L : ι → ℝ) :
    centeredBox L = Set.univ.pi fun i ↦ Set.Ioo (-(L i / 2)) (L i / 2) := by rw [centeredBox]

@[simp, grind =] theorem mem_centeredBox {L : ι → ℝ} {s : ι → ℝ} :
    s ∈ centeredBox L ↔ ∀ i, s i ∈ Set.Ioo (-(L i / 2)) (L i / 2) := by simp [centeredBox]

/-- The half-open centered coordinate box `∏ i, (-L i / 2, L i / 2]` in `ι → ℝ`. -/
def centeredBoxIoc (L : ι → ℝ) : Set (ι → ℝ) := Set.univ.pi fun i ↦ Set.Ioc (-(L i / 2)) (L i / 2)

theorem centeredBoxIoc_def (L : ι → ℝ) :
    centeredBoxIoc L = Set.univ.pi fun i ↦ Set.Ioc (-(L i / 2)) (L i / 2) := by rw [centeredBoxIoc]

@[simp, grind =] theorem mem_centeredBoxIoc {L : ι → ℝ} {s : ι → ℝ} :
    s ∈ centeredBoxIoc L ↔ ∀ i, s i ∈ Set.Ioc (-(L i / 2)) (L i / 2) := by simp [centeredBoxIoc]

/-- The open centered box is contained in the half-open centered box. -/
theorem centeredBox_subset_centeredBoxIoc (L : ι → ℝ) : centeredBox L ⊆ centeredBoxIoc L :=
  fun _ hs i _ ↦ Set.Ioo_subset_Ioc_self (mem_centeredBox.1 hs i)

/-- Monotonicity of centered boxes with respect to side lengths. -/
theorem centeredBox_mono {L₁ L₂ : ι → ℝ} (hL : ∀ i, L₁ i ≤ L₂ i) :
    centeredBox L₁ ⊆ centeredBox L₂ := fun _ hs ↦
  mem_centeredBox.2 fun i ↦ ⟨by linarith [hL i, (mem_centeredBox.1 hs i).1],
    by linarith [hL i, (mem_centeredBox.1 hs i).2]⟩

end BoxSets

section BoxTopology
variable {ι : Type*} [Finite ι]

/-- The open centered box is open in `ι → ℝ`. -/
theorem isOpen_centeredBox (L : ι → ℝ) : IsOpen (centeredBox L) := by
  rw [centeredBox_def]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- The open centered box is measurable. -/
theorem measurableSet_centeredBox (L : ι → ℝ) : MeasurableSet (centeredBox L) :=
  (isOpen_centeredBox L).measurableSet

/-- The half-open centered box is measurable. -/
theorem measurableSet_centeredBoxIoc (L : ι → ℝ) : MeasurableSet (centeredBoxIoc L) := by
  rw [centeredBoxIoc_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

end BoxTopology

section BoxMeasure
variable {ι : Type*} [Fintype ι]

/-- The Lebesgue volume `∏ i, L i` of a box with side lengths `L : ι → ℝ`. -/
def boxVolume (L : ι → ℝ) : ℝ := ∏ i : ι, L i

theorem boxVolume_def (L : ι → ℝ) : boxVolume L = ∏ i : ι, L i := by rw [boxVolume]

/-- `centeredBox L` and `centeredBoxIoc L` agree almost everywhere under Lebesgue measure. -/
theorem centeredBox_ae_eq_centeredBoxIoc (L : ι → ℝ) :
    centeredBox L =ᵐ[volume] centeredBoxIoc L := by
  rw [centeredBox_def, centeredBoxIoc_def, volume_pi]
  exact Measure.ae_eq_set_pi fun _ _ ↦ Ioo_ae_eq_Ioc

/-- A box with strictly positive side lengths has strictly positive volume. -/
theorem boxVolume_pos {L : ι → ℝ} (hL : ∀ i, 0 < L i) : 0 < boxVolume L := by
  rw [boxVolume_def]; exact Finset.prod_pos fun i _ ↦ hL i

/-- A box with strictly positive side lengths has nonzero volume. -/
theorem boxVolume_ne_zero {L : ι → ℝ} (hL : ∀ i, 0 < L i) : boxVolume L ≠ 0 :=
  (boxVolume_pos hL).ne'

/-- Lebesgue measure of `centeredBox L` when side lengths are nonnegative. -/
theorem volume_centeredBox {L : ι → ℝ} (hL : ∀ i, 0 ≤ L i) :
    volume (centeredBox L) = ENNReal.ofReal (boxVolume L) := by
  rw [centeredBox_def, volume_pi_Ioo, boxVolume_def]
  have hprod : ∏ i : ι, ENNReal.ofReal (L i / 2 - -(L i / 2)) = ∏ i : ι, ENNReal.ofReal (L i) :=
    Finset.prod_congr rfl fun i _ ↦ by ring_nf
  rw [hprod, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hL i]

/-- Lebesgue measure of `centeredBoxIoc L` when side lengths are nonnegative. -/
theorem volume_centeredBoxIoc {L : ι → ℝ} (hL : ∀ i, 0 ≤ L i) :
    volume (centeredBoxIoc L) = ENNReal.ofReal (boxVolume L) := by
  rw [← measure_congr (centeredBox_ae_eq_centeredBoxIoc L)]; exact volume_centeredBox hL

/-- Real Lebesgue measure of `centeredBox L` when side lengths are nonnegative. -/
theorem volume_centeredBox_toReal {L : ι → ℝ} (hL : ∀ i, 0 ≤ L i) :
    (volume (centeredBox L)).toReal = boxVolume L := by
  rw [volume_centeredBox hL, boxVolume_def,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ hL i)]

/-- Real Lebesgue measure of `centeredBoxIoc L` when side lengths are nonnegative. -/
theorem volume_centeredBoxIoc_toReal {L : ι → ℝ} (hL : ∀ i, 0 ≤ L i) :
    (volume (centeredBoxIoc L)).toReal = boxVolume L := by
  rw [volume_centeredBoxIoc hL, boxVolume_def,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ hL i)]

end BoxMeasure

section WaveVectors
variable {ι : Type*}

/-- The Fourier wavevector `2π n_i / L_i` on a box of side lengths `L : ι → ℝ`. -/
def boxWaveVector (L : ι → ℝ) (n : ι → ℤ) (i : ι) : ℝ := 2 * Real.pi * (n i : ℝ) / L i

theorem boxWaveVector_def (L : ι → ℝ) (n : ι → ℤ) :
    boxWaveVector L n = fun i ↦ 2 * Real.pi * (n i : ℝ) / L i := by ext i; rw [boxWaveVector]

theorem boxWaveVector_apply (L : ι → ℝ) (n : ι → ℤ) (i : ι) :
    boxWaveVector L n i = 2 * Real.pi * (n i : ℝ) / L i := by rw [boxWaveVector]

/-- The zero frequency has zero wavevector. -/
@[simp] theorem boxWaveVector_zero (L : ι → ℝ) (i : ι) : boxWaveVector L 0 i = 0 := by
  simp [boxWaveVector]

/-- Wavevectors are additive in the integer frequency. -/
theorem boxWaveVector_add (L : ι → ℝ) (m n : ι → ℤ) (i : ι) :
    boxWaveVector L (m + n) i = boxWaveVector L m i + boxWaveVector L n i := by
  simp only [boxWaveVector, Pi.add_apply, Int.cast_add]; ring

/-- Negating the integer frequency negates the wavevector. -/
@[simp] theorem boxWaveVector_neg (L : ι → ℝ) (n : ι → ℤ) (i : ι) :
    boxWaveVector L (-n) i = -boxWaveVector L n i := by
  simp only [boxWaveVector, Pi.neg_apply, Int.cast_neg]; ring

end WaveVectors

section ModesAndFourierCoeffs
variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The plane-wave Fourier mode `s ↦ exp (I * ∑ i, boxWaveVector L n i * s i)` on `ι → ℝ`. -/
def boxFourierMode (L : ι → ℝ) (n : ι → ℤ) (s : ι → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ i : ι, (boxWaveVector L n i * s i : ℝ))

theorem boxFourierMode_def (L : ι → ℝ) (n : ι → ℤ) :
    boxFourierMode L n =
      fun s ↦ Complex.exp (Complex.I * ∑ i : ι, (boxWaveVector L n i * s i : ℝ)) := by
  ext s; rw [boxFourierMode]

theorem boxFourierMode_apply (L : ι → ℝ) (n : ι → ℤ) (s : ι → ℝ) :
    boxFourierMode L n s = Complex.exp (Complex.I * ∑ i : ι, (boxWaveVector L n i * s i : ℝ)) := by
  rw [boxFourierMode]

/-- Bridge between `boxFourierMode` and `UnitAddTorus.mFourier`. -/
theorem boxFourierMode_eq_mFourier (L : ι → ℝ) (n : ι → ℤ) (s : ι → ℝ) :
    boxFourierMode L n s =
      UnitAddTorus.mFourier n fun i ↦ ((s i / L i : ℝ) : UnitAddCircle) := by
  rw [boxFourierMode_apply, TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1; simp only [boxWaveVector_apply]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The zero-frequency box Fourier mode is identically `1`. -/
@[simp] theorem boxFourierMode_zero (L : ι → ℝ) (s : ι → ℝ) : boxFourierMode L 0 s = 1 := by
  simp [boxFourierMode]

/-- Multiplicativity of `boxFourierMode` in the frequency index. -/
theorem boxFourierMode_add (L : ι → ℝ) (m n : ι → ℤ) (s : ι → ℝ) :
    boxFourierMode L (m + n) s = boxFourierMode L m s * boxFourierMode L n s := by
  simp only [boxFourierMode, boxWaveVector_add, add_mul, Complex.ofReal_add,
    Finset.sum_add_distrib, mul_add, Complex.exp_add]

/-- Negating the frequency conjugates `boxFourierMode`. -/
theorem boxFourierMode_neg (L : ι → ℝ) (n : ι → ℤ) (s : ι → ℝ) :
    boxFourierMode L (-n) s = star (boxFourierMode L n s) := by
  rw [boxFourierMode_eq_mFourier, boxFourierMode_eq_mFourier, UnitAddTorus.mFourier_neg]; rfl

/-- Complex conjugation of a box Fourier mode negates its frequency. -/
@[simp] theorem star_boxFourierMode (L : ι → ℝ) (n : ι → ℤ) (s : ι → ℝ) :
    star (boxFourierMode L n s) = boxFourierMode L (-n) s := (boxFourierMode_neg L n s).symm

/-- Every box Fourier mode has unit norm. -/
@[simp] theorem norm_boxFourierMode (L : ι → ℝ) (n : ι → ℤ) (s : ι → ℝ) :
    ‖boxFourierMode L n s‖ = 1 := by
  rw [boxFourierMode_eq_mFourier, UnitAddTorus.norm_mFourier_apply]

/-- Additivity of `boxFourierMode` in the spatial variable. -/
theorem boxFourierMode_add_right (L : ι → ℝ) (n : ι → ℤ) (s t : ι → ℝ) :
    boxFourierMode L n (s + t) = boxFourierMode L n s * boxFourierMode L n t := by
  simp only [boxFourierMode, Pi.add_apply, mul_add, Complex.ofReal_add, Finset.sum_add_distrib,
    Complex.exp_add]

/-- Continuity of `boxFourierMode`. -/
theorem continuous_boxFourierMode (L : ι → ℝ) (n : ι → ℤ) : Continuous (boxFourierMode L n) := by
  rw [boxFourierMode_def]; fun_prop

/-- Measurability of `boxFourierMode`. -/
theorem measurable_boxFourierMode (L : ι → ℝ) (n : ι → ℤ) : Measurable (boxFourierMode L n) :=
  (continuous_boxFourierMode L n).measurable

/-- Normalized `n`-th Fourier coefficient of `f : (ι → ℝ) → E` on `centeredBox L`. -/
def boxFourierCoeff (L : ι → ℝ) (f : (ι → ℝ) → E) (n : ι → ℤ) : E :=
  (boxVolume L)⁻¹ • ∫ s in centeredBox L, star (boxFourierMode L n s) • f s

theorem boxFourierCoeff_def (L : ι → ℝ) (f : (ι → ℝ) → E) (n : ι → ℤ) :
    boxFourierCoeff L f n =
      (boxVolume L)⁻¹ • ∫ s in centeredBox L, star (boxFourierMode L n s) • f s := by
  rw [boxFourierCoeff]

private theorem integrableOn_star_boxFourierMode_smul {L : ι → ℝ} {f : (ι → ℝ) → E}
    (hf : IntegrableOn f (centeredBox L)) (n : ι → ℤ) :
    IntegrableOn (fun s ↦ star (boxFourierMode L n s) • f s) (centeredBox L) :=
  hf.smul_of_top_right (memLp_top_of_bound
    (((continuous_boxFourierMode L (-n)).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self).congr (Filter.Eventually.of_forall fun _ ↦ by simp))
    1 (Filter.Eventually.of_forall fun _ ↦ by simp))

/-- Additivity of `boxFourierCoeff` for integrable functions on `centeredBox L`. -/
theorem boxFourierCoeff_add {L : ι → ℝ} {f g : (ι → ℝ) → E}
    (hf : IntegrableOn f (centeredBox L)) (hg : IntegrableOn g (centeredBox L)) (n : ι → ℤ) :
    boxFourierCoeff L (fun s ↦ f s + g s) n = boxFourierCoeff L f n + boxFourierCoeff L g n := by
  simp only [boxFourierCoeff_def, smul_add]
  rw [integral_add (integrableOn_star_boxFourierMode_smul hf n)
    (integrableOn_star_boxFourierMode_smul hg n), smul_add]

/-- Subtractivity of `boxFourierCoeff` for integrable functions on `centeredBox L`. -/
theorem boxFourierCoeff_sub {L : ι → ℝ} {f g : (ι → ℝ) → E}
    (hf : IntegrableOn f (centeredBox L)) (hg : IntegrableOn g (centeredBox L)) (n : ι → ℤ) :
    boxFourierCoeff L (fun s ↦ f s - g s) n = boxFourierCoeff L f n - boxFourierCoeff L g n := by
  simp only [boxFourierCoeff_def, smul_sub]
  rw [integral_sub (integrableOn_star_boxFourierMode_smul hf n)
    (integrableOn_star_boxFourierMode_smul hg n), smul_sub]

/-- Complex scalar homogeneity of `boxFourierCoeff`. -/
theorem boxFourierCoeff_smul (L : ι → ℝ) (c : ℂ) (f : (ι → ℝ) → E) (n : ι → ℤ) :
    boxFourierCoeff L (fun s ↦ c • f s) n = c • boxFourierCoeff L f n := by
  simp only [boxFourierCoeff_def]
  rw [show (fun s ↦ star (boxFourierMode L n s) • (c • f s)) =
      fun s ↦ c • (star (boxFourierMode L n s) • f s) from funext fun s ↦ smul_comm _ _ _,
    integral_smul, smul_comm]

/-- Box Fourier coefficients depend only on values of `f` on `centeredBox L`. -/
theorem boxFourierCoeff_congrOn {L : ι → ℝ} {f g : (ι → ℝ) → E}
    (h : EqOn f g (centeredBox L)) (n : ι → ℤ) : boxFourierCoeff L f n = boxFourierCoeff L g n := by
  simp only [boxFourierCoeff_def]
  exact congrArg _ (setIntegral_congr_fun (measurableSet_centeredBox L) fun s hs ↦ by rw [h hs])

/-- Box Fourier coefficients are invariant under almost-everywhere equality on `centeredBox L`. -/
theorem boxFourierCoeff_congr_ae {L : ι → ℝ} {f g : (ι → ℝ) → E}
    (h : f =ᵐ[volume.restrict (centeredBox L)] g) (n : ι → ℤ) :
    boxFourierCoeff L f n = boxFourierCoeff L g n := by
  simp only [boxFourierCoeff_def]
  exact congrArg _ (integral_congr_ae (h.mono fun s hs ↦ by dsimp only; rw [hs]))

/-- Integral norm bound for `boxFourierCoeff`. -/
theorem norm_boxFourierCoeff_le_integral {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (f : (ι → ℝ) → E) (n : ι → ℤ) :
    ‖boxFourierCoeff L f n‖ ≤ (boxVolume L)⁻¹ * ∫ s in centeredBox L, ‖f s‖ := by
  rw [boxFourierCoeff_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (boxVolume_pos hL).le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (boxVolume_pos hL).le)
  calc ‖∫ s in centeredBox L, star (boxFourierMode L n s) • f s‖
      ≤ ∫ s in centeredBox L, ‖star (boxFourierMode L n s) • f s‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ s in centeredBox L, ‖f s‖ :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [norm_smul])

/-- Pointwise bound on `centeredBox L` controls all normalized box Fourier coefficients. -/
theorem norm_boxFourierCoeff_le {L : ι → ℝ} (hL : ∀ i, 0 < L i) {f : (ι → ℝ) → E}
    (hf : AEStronglyMeasurable f (volume.restrict (centeredBox L))) {M : ℝ}
    (hM : ∀ s ∈ centeredBox L, ‖f s‖ ≤ M) (n : ι → ℤ) : ‖boxFourierCoeff L f n‖ ≤ M := by
  have hvol : volume (centeredBox L) ≠ ⊤ := by
    rw [volume_centeredBox fun i ↦ (hL i).le]; exact ENNReal.ofReal_ne_top
  calc ‖boxFourierCoeff L f n‖
      ≤ (boxVolume L)⁻¹ * ∫ s in centeredBox L, ‖f s‖ := norm_boxFourierCoeff_le_integral hL f n
    _ ≤ (boxVolume L)⁻¹ * ∫ _ in centeredBox L, M := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (boxVolume_pos hL).le)
        refine setIntegral_mono_on (Integrable.mono' (integrableOn_const hvol) hf.norm
          ((ae_restrict_mem (measurableSet_centeredBox L)).mono fun s hs ↦ by simpa using hM s hs))
          (integrableOn_const hvol) (measurableSet_centeredBox L) hM
    _ = M := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def,
          volume_centeredBox_toReal fun i ↦ (hL i).le, ← mul_assoc,
          inv_mul_cancel₀ (boxVolume_ne_zero hL), one_mul]

end ModesAndFourierCoeffs

section BoxEquiv
variable {ι : Type*}

private lemma mem_centeredBoxIoc_div_iff {L : ι → ℝ} (hL : ∀ i, 0 < L i) (s : ι → ℝ) :
    (∀ i, s i / L i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) ↔ s ∈ centeredBoxIoc L := by
  rw [mem_centeredBoxIoc]; refine forall_congr' fun i ↦ ?_; have hLi := hL i
  simp only [Set.mem_Ioc, lt_div_iff₀ hLi, div_le_iff₀ hLi]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private def boxScaleEquiv (L : ι → ℝ) (hL : ∀ i, 0 < L i) :
    {s : ι → ℝ // s ∈ centeredBoxIoc L} ≃ᵐ
      {y : ι → ℝ // ∀ i, y i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} where
  toFun s := ⟨fun i ↦ s.val i / L i, (mem_centeredBoxIoc_div_iff hL s.val).2 s.property⟩
  invFun y := ⟨fun i ↦ L i * y.val i, (mem_centeredBoxIoc_div_iff hL _).1 (fun i ↦ by
    simpa [mul_div_cancel_left₀ _ (hL i).ne'] using y.property i)⟩
  left_inv s := Subtype.ext (funext fun i ↦ mul_div_cancel₀ _ (hL i).ne')
  right_inv y := Subtype.ext (funext fun i ↦ mul_div_cancel_left₀ _ (hL i).ne')
  measurable_toFun := Measurable.subtype_mk (measurable_pi_iff.2 fun i ↦
    ((measurable_pi_apply i).comp measurable_subtypeVal).div_const _)
  measurable_invFun := Measurable.subtype_mk (measurable_pi_iff.2 fun i ↦
    ((measurable_pi_apply i).comp measurable_subtypeVal).const_mul _)

/-- Measurable equivalence between `centeredBoxIoc L` and `UnitAddTorus ι`. -/
def boxToUnitTorusEquiv (L : ι → ℝ) (hL : ∀ i, 0 < L i) :
    {s : ι → ℝ // s ∈ centeredBoxIoc L} ≃ᵐ UnitAddTorus ι :=
  (boxScaleEquiv L hL).trans (UnitAddTorus.measurableEquivPiIoc (fun _ ↦ -(1 / 2 : ℝ))).symm

/-- Forward evaluation of `boxToUnitTorusEquiv`. -/
@[simp] theorem boxToUnitTorusEquiv_apply {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (s : {s : ι → ℝ // s ∈ centeredBoxIoc L}) (i : ι) :
    boxToUnitTorusEquiv L hL s i = ((s.val i / L i : ℝ) : UnitAddCircle) := by
  rw [boxToUnitTorusEquiv]; rfl

/-- Inverse evaluation of `boxToUnitTorusEquiv`. -/
@[simp] theorem boxToUnitTorusEquiv_symm_apply {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (z : UnitAddTorus ι) (i : ι) :
    ((boxToUnitTorusEquiv L hL).symm z).val i =
      L i * (AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) (z i)).val := by rw [boxToUnitTorusEquiv]; rfl

private def lpCastTorusMeasure {μ₁ μ₂ : Measure (UnitAddTorus ι)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ := h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem integral_conj_mul_lpCast {μ₁ μ₂ : Measure (UnitAddTorus ι)} (h : μ₁ = μ₂)
    (f g : Lp ℂ 2 μ₁) :
    ∫ t, starRingEnd ℂ ((lpCastTorusMeasure h f) t) * (lpCastTorusMeasure h g) t ∂μ₂ =
      ∫ t, starRingEnd ℂ (f t) * g t ∂μ₁ := by subst h; rfl

end BoxEquiv

section TorusAnalysis
variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem map_coord_div_volume {L : ι → ℝ} (hL : ∀ i, 0 < L i) :
    Measure.map (fun s : ι → ℝ ↦ fun i ↦ s i / L i) volume =
      ENNReal.ofReal (boxVolume L) • volume := by
  classical
  let f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.toLin' (Matrix.diagonal fun i ↦ (L i)⁻¹)
  have hfeq : ⇑f = fun s : ι → ℝ ↦ fun i ↦ s i / L i := by
    ext s i; simp [f, Matrix.mulVec_diagonal, div_eq_inv_mul]
  have hdet : LinearMap.det f = (boxVolume L)⁻¹ := by
    simp [f, Matrix.det_diagonal, boxVolume_def, Finset.prod_inv_distrib]
  rw [← hfeq, Real.map_linearMap_volume_pi_eq_smul_volume_pi
    (hdet ▸ inv_ne_zero (boxVolume_ne_zero hL)), hdet, inv_inv, abs_of_pos (boxVolume_pos hL)]

/-- `boxToUnitTorusEquiv` preserves normalized Lebesgue measure onto Haar volume on
`UnitAddTorus ι`. -/
theorem measurePreserving_boxToUnitTorusEquiv {L : ι → ℝ} (hL : ∀ i, 0 < L i) :
    MeasurePreserving (boxToUnitTorusEquiv L hL)
      (ENNReal.ofReal (boxVolume L)⁻¹ • Measure.comap Subtype.val volume)
      (volume : Measure (UnitAddTorus ι)) := by
  let S₀ : Set (ι → ℝ) := {y : ι → ℝ | ∀ i, y i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}
  have hS₀ : MeasurableSet S₀ := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  let divMap : (ι → ℝ) → (ι → ℝ) := fun s i ↦ s i / L i
  have hdiv_meas : Measurable divMap := Continuous.measurable (continuous_pi fun i ↦
    (continuous_apply i : Continuous fun s : ι → ℝ ↦ s i).div_const (L i))
  have hpre : divMap ⁻¹' S₀ = centeredBoxIoc L := Set.ext fun s ↦ mem_centeredBoxIoc_div_iff hL s
  have hscale_meas : Measurable ⇑(boxScaleEquiv L hL) := (boxScaleEquiv L hL).measurable
  have hscale_mp : MeasurePreserving (boxScaleEquiv L hL)
      (ENNReal.ofReal (boxVolume L)⁻¹ • Measure.comap Subtype.val volume)
      (Measure.comap Subtype.val volume) := by
    refine ⟨hscale_meas, ?_⟩
    rw [Measure.map_smul (ENNReal.ofReal (boxVolume L)⁻¹) hscale_meas.aemeasurable]
    have hmap_comap : Measure.map (boxScaleEquiv L hL) (Measure.comap Subtype.val volume) =
        ENNReal.ofReal (boxVolume L) • Measure.comap Subtype.val volume := by
      refine (MeasurableEmbedding.subtypeVal hS₀).map_injective ?_
      have hcomm : (Subtype.val : S₀ → ι → ℝ) ∘ ⇑(boxScaleEquiv L hL) =
          divMap ∘ (Subtype.val : centeredBoxIoc L → ι → ℝ) := rfl
      have hmm1 : Measure.map (Subtype.val : S₀ → ι → ℝ)
          (Measure.map (boxScaleEquiv L hL) (Measure.comap Subtype.val volume)) =
          Measure.map ((Subtype.val : S₀ → ι → ℝ) ∘ ⇑(boxScaleEquiv L hL))
            (Measure.comap Subtype.val volume) :=
        Measure.map_map measurable_subtypeVal hscale_meas
      have hmm2 : Measure.map divMap
          (Measure.map (Subtype.val : centeredBoxIoc L → ι → ℝ)
            (Measure.comap Subtype.val volume)) =
          Measure.map (divMap ∘ (Subtype.val : centeredBoxIoc L → ι → ℝ))
            (Measure.comap Subtype.val volume) :=
        Measure.map_map hdiv_meas measurable_subtypeVal
      rw [Measure.map_smul (ENNReal.ofReal (boxVolume L)) measurable_subtypeVal.aemeasurable,
        hmm1, hcomm, ← hmm2, map_comap_subtypeVal (measurableSet_centeredBoxIoc L),
        ← hpre, ← Measure.restrict_map hdiv_meas hS₀, map_coord_div_volume hL,
        Measure.restrict_smul]
      congr 1; exact (map_comap_subtypeVal hS₀ volume).symm
    rw [hmap_comap, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 (boxVolume_pos hL).le),
      inv_mul_cancel₀ (boxVolume_ne_zero hL), ENNReal.ofReal_one, one_smul]
  have htorus_mp :
      MeasurePreserving (UnitAddTorus.measurableEquivPiIoc fun _ : ι ↦ -(1 / 2 : ℝ)).symm
        (Measure.comap Subtype.val volume) (volume : Measure (UnitAddTorus ι)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact (UnitAddTorus.measurePreserving_equivPiIoc fun _ : ι ↦ -(1 / 2 : ℝ)).symm
  rw [boxToUnitTorusEquiv]; exact htorus_mp.comp hscale_mp

/-- Change of variables between integration over `centeredBox L` and Haar integration over
`UnitAddTorus ι`. -/
theorem integral_centeredBox_comp_toUnitTorus {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (g : UnitAddTorus ι → E) :
    ∫ s in centeredBox L, g (fun i ↦ ((s i / L i : ℝ) : UnitAddCircle)) =
      boxVolume L • ∫ z : UnitAddTorus ι, g z := by
  have hmp := (measurePreserving_boxToUnitTorusEquiv hL).integral_comp' g
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 (boxVolume_pos hL).le)] at hmp
  have hsub : (∫ s : {s : ι → ℝ // s ∈ centeredBoxIoc L},
      g ((boxToUnitTorusEquiv L hL) s) ∂Measure.comap Subtype.val volume) =
      ∫ s in centeredBox L, g (fun i ↦ ((s i / L i : ℝ) : UnitAddCircle)) := by
    rw [Measure.restrict_congr_set (centeredBox_ae_eq_centeredBoxIoc L),
      ← integral_subtype_comap (measurableSet_centeredBoxIoc L)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦
      congrArg g (funext (boxToUnitTorusEquiv_apply hL s)))
  rw [hsub] at hmp
  calc (∫ s in centeredBox L, g (fun i ↦ ((s i / L i : ℝ) : UnitAddCircle)))
      = boxVolume L • ((boxVolume L)⁻¹ •
          ∫ s in centeredBox L, g (fun i ↦ ((s i / L i : ℝ) : UnitAddCircle))) := by
        rw [smul_smul, mul_inv_cancel₀ (boxVolume_ne_zero hL), one_smul]
    _ = boxVolume L • ∫ z : UnitAddTorus ι, g z := by rw [hmp]

private def boxLiftTorus {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (f : (ι → ℝ) → E) (z : UnitAddTorus ι) : E := f ((boxToUnitTorusEquiv L hL).symm z).val

private lemma mFourierCoeff_boxLiftTorus {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (f : (ι → ℝ) → E) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (boxLiftTorus hL f) n = boxFourierCoeff L f n := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, boxFourierCoeff_def]
  have hmp := (measurePreserving_boxToUnitTorusEquiv hL).integral_comp'
    (fun z ↦ UnitAddTorus.mFourier (-n) z • boxLiftTorus hL f z)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 (boxVolume_pos hL).le)] at hmp
  rw [← hmp, Measure.restrict_congr_set (centeredBox_ae_eq_centeredBoxIoc L),
    ← integral_subtype_comap (measurableSet_centeredBoxIoc L)]
  refine congrArg ((boxVolume L)⁻¹ • ·)
    (integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_))
  dsimp only [boxLiftTorus]
  rw [MeasurableEquiv.symm_apply_apply, funext (boxToUnitTorusEquiv_apply hL s),
    star_boxFourierMode, boxFourierMode_eq_mFourier]

private lemma memLp_boxLiftTorus {L : ι → ℝ} (hL : ∀ i, 0 < L i) {f : (ι → ℝ) → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p (volume.restrict (centeredBox L))) :
    MemLp (boxLiftTorus hL f) p (volume : Measure (UnitAddTorus ι)) := by
  have hf' : MemLp f p (Measure.map (Subtype.val : centeredBoxIoc L → ι → ℝ)
      (Measure.comap Subtype.val volume)) := by
    rwa [map_comap_subtypeVal (measurableSet_centeredBoxIoc L),
      ← Measure.restrict_congr_set (centeredBox_ae_eq_centeredBoxIoc L)]
  exact ((hf'.comp_of_map measurable_subtypeVal.aemeasurable).smul_measure
    (c := ENNReal.ofReal (boxVolume L)⁻¹) ENNReal.ofReal_ne_top).comp_measurePreserving
    (measurePreserving_boxToUnitTorusEquiv hL).symm

private theorem mFourierCoeff_lpCast {μ₁ μ₂ : Measure (UnitAddTorus ι)} (h : μ₁ = μ₂)
    (f : Lp ℂ 2 μ₁) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (lpCastTorusMeasure h f) n = UnitAddTorus.mFourierCoeff f n := by
  subst h; rfl

private theorem hasSum_prod_mFourierCoeff_vol
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus ι))) :
    HasSum (fun n ↦ starRingEnd ℂ (UnitAddTorus.mFourierCoeff f n) *
        UnitAddTorus.mFourierCoeff g n) (∫ t, starRingEnd ℂ (f t) * g t) := by
  let hvol := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι)
  let e := lpCastTorusMeasure hvol
  have hL : (fun n ↦ starRingEnd ℂ (UnitAddTorus.mFourierCoeff (e f) n) *
        UnitAddTorus.mFourierCoeff (e g) n) =
      fun n ↦ starRingEnd ℂ (UnitAddTorus.mFourierCoeff f n) *
        UnitAddTorus.mFourierCoeff g n :=
    funext fun n ↦ by rw [mFourierCoeff_lpCast, mFourierCoeff_lpCast]
  exact hL ▸ integral_conj_mul_lpCast hvol f g ▸ UnitAddTorus.hasSum_prod_mFourierCoeff (e f) (e g)

/-- Normalized Parseval decoupling on `centeredBox L`: for `L²` functions `f, g` on `centeredBox L`,
`∑' n, boxFourierCoeff L f n * boxFourierCoeff L g (-n) =
(boxVolume L)⁻¹ * ∫ s in centeredBox L, f s * g s`. -/
theorem hasSum_boxFourierCoeff_mul_normalized {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    {f g : (ι → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (centeredBox L)))
    (hg : MemLp g 2 (volume.restrict (centeredBox L))) :
    HasSum (fun n : ι → ℤ ↦ boxFourierCoeff L f n * boxFourierCoeff L g (-n))
      ((boxVolume L)⁻¹ * ∫ s in centeredBox L, f s * g s) := by
  have hF : MemLp (boxLiftTorus hL (fun s ↦ starRingEnd ℂ (f s))) 2 volume :=
    memLp_boxLiftTorus hL (hf.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap)
  have hG := memLp_boxLiftTorus hL hg
  have hparse := hasSum_prod_mFourierCoeff_vol (hF.toLp _) (hG.toLp _)
  have hc {u : (ι → ℝ) → ℂ} (hu : MemLp (boxLiftTorus hL u) 2 volume) (n : ι → ℤ) :
      UnitAddTorus.mFourierCoeff (hu.toLp _) n =
        UnitAddTorus.mFourierCoeff (boxLiftTorus hL u) n := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (hu.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz])
  have hterm (n : ι → ℤ) : starRingEnd ℂ (UnitAddTorus.mFourierCoeff (hF.toLp _) n) *
        UnitAddTorus.mFourierCoeff (hG.toLp _) n =
      boxFourierCoeff L f (-n) * boxFourierCoeff L g n := by
    rw [hc hG n, mFourierCoeff_boxLiftTorus, hc hF n,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_conj]
    have hconj : (∫ t, starRingEnd ℂ (UnitAddTorus.mFourier (-n) t •
        boxLiftTorus hL (fun s ↦ starRingEnd ℂ (f s)) t)) =
        UnitAddTorus.mFourierCoeff (boxLiftTorus hL f) (-n) := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        simp [smul_eq_mul, ← UnitAddTorus.mFourier_neg, boxLiftTorus])
    rw [hconj, mFourierCoeff_boxLiftTorus]
  have hrhs : (∫ t, starRingEnd ℂ ((hF.toLp _) t) * (hG.toLp _) t) =
      (boxVolume L : ℂ)⁻¹ * ∫ s in centeredBox L, f s * g s := by
    have heq : (∫ t, starRingEnd ℂ ((hF.toLp _) t) * (hG.toLp _) t) =
        ∫ t, boxLiftTorus hL f t * boxLiftTorus hL g t := by
      refine integral_congr_ae ?_
      filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with t h1 h2; rw [h1, h2]; simp [boxLiftTorus]
    rw [heq]
    have hmp := (measurePreserving_boxToUnitTorusEquiv hL).integral_comp'
      (fun z ↦ boxLiftTorus hL f z * boxLiftTorus hL g z)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 (boxVolume_pos hL).le)] at hmp
    rw [← hmp, Measure.restrict_congr_set (centeredBox_ae_eq_centeredBoxIoc L),
      ← integral_subtype_comap (measurableSet_centeredBoxIoc L), real_smul, Complex.ofReal_inv]
    exact congrArg ((boxVolume L : ℂ)⁻¹ * ·) (integral_congr_ae (Filter.Eventually.of_forall
      fun s ↦ by dsimp [boxLiftTorus]; rw [MeasurableEquiv.symm_apply_apply]))
  simp_rw [hterm, hrhs] at hparse
  exact (Equiv.neg (ι → ℤ)).hasSum_iff.1 (by simpa [Function.comp_def] using hparse)

/-- Unnormalized Parseval decoupling on `centeredBox L`: for `L²` functions `f, g` on
`centeredBox L`, `∑' n, boxFourierCoeff L f n * ∫ s in centeredBox L, boxFourierMode L n s * g s =
∫ s in centeredBox L, f s * g s`. -/
theorem hasSum_boxFourierCoeff_mul {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    {f g : (ι → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (centeredBox L)))
    (hg : MemLp g 2 (volume.restrict (centeredBox L))) :
    HasSum
      (fun n : ι → ℤ ↦ boxFourierCoeff L f n * ∫ s in centeredBox L, boxFourierMode L n s * g s)
      (∫ s in centeredBox L, f s * g s) := by
  have h := (hasSum_boxFourierCoeff_mul_normalized hL hf hg).mul_left (boxVolume L : ℂ)
  have hv : (boxVolume L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (boxVolume_ne_zero hL)
  rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hv, one_mul] at h
  refine h.congr_fun fun n ↦ ?_
  have hterm : (boxVolume L : ℂ) * boxFourierCoeff L g (-n) =
      ∫ s in centeredBox L, boxFourierMode L n s * g s := by
    rw [boxFourierCoeff_def, real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hv,
      one_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
      dsimp only; rw [star_boxFourierMode, neg_neg, smul_eq_mul])
  rw [← hterm]; ring

/-- Fourier convolution identity on `centeredBox L`. -/
theorem hasSum_boxFourierCoeff_mul_prod {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    {f g : (ι → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (centeredBox L)))
    (hg : MemLp g 2 (volume.restrict (centeredBox L))) (n : ι → ℤ) :
    HasSum (fun k : ι → ℤ ↦ boxFourierCoeff L f k * boxFourierCoeff L g (n - k))
      (boxFourierCoeff L (fun s ↦ f s * g s) n) := by
  let g' : (ι → ℝ) → ℂ := fun s ↦ star (boxFourierMode L n s) * g s
  have hg' : MemLp g' 2 (volume.restrict (centeredBox L)) :=
    hg.of_le_mul (c := (1 : ℝ))
      ((((continuous_boxFourierMode L (-n)).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self).congr (Filter.Eventually.of_forall fun _ ↦ by simp)).mul
        hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun s ↦ by simp [g'])
  have h := hasSum_boxFourierCoeff_mul_normalized hL hf hg'
  have hrhs : (boxVolume L : ℂ)⁻¹ * ∫ s in centeredBox L, f s * g' s =
      boxFourierCoeff L (fun s ↦ f s * g s) n := by
    rw [boxFourierCoeff_def, real_smul, Complex.ofReal_inv]
    exact congrArg ((boxVolume L : ℂ)⁻¹ * ·) (integral_congr_ae (Filter.Eventually.of_forall
      fun s ↦ by simp only [g', smul_eq_mul]; ring))
  rw [Complex.ofReal_inv, hrhs] at h
  refine h.congr_fun fun k ↦ congrArg (boxFourierCoeff L f k * ·) ?_
  rw [boxFourierCoeff_def, boxFourierCoeff_def]
  refine congrArg ((boxVolume L)⁻¹ • ·)
    (integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_))
  simp only [g', smul_eq_mul, star_boxFourierMode]
  rw [sub_eq_add_neg, neg_add, boxFourierMode_add]; ring

/-- Series form of the Fourier convolution identity on `centeredBox L`. -/
theorem boxFourierCoeff_mul_eq_tsum {L : ι → ℝ} (hL : ∀ i, 0 < L i)
    {f g : (ι → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (centeredBox L)))
    (hg : MemLp g 2 (volume.restrict (centeredBox L))) (n : ι → ℤ) :
    boxFourierCoeff L (fun s ↦ f s * g s) n =
      ∑' k : ι → ℤ, boxFourierCoeff L f k * boxFourierCoeff L g (n - k) :=
  (hasSum_boxFourierCoeff_mul_prod hL hf hg n).tsum_eq.symm

/-- Pointwise Fourier inversion on `centeredBox L` for continuous functions vanishing outside
`centeredBox L` with summable box Fourier coefficients. -/
theorem hasSum_boxFourier_of_summable {L : ι → ℝ} (hL : ∀ i, 0 < L i) {f : (ι → ℝ) → ℂ}
    (hf_cont : Continuous f) (hf_supp : ∀ s, s ∉ centeredBox L → f s = 0)
    (hf_sum : Summable (boxFourierCoeff L f)) {s : ι → ℝ} (hs : s ∈ centeredBox L) :
    HasSum (fun n : ι → ℤ ↦ boxFourierCoeff L f n * boxFourierMode L n s) (f s) := by
  classical
  let G : (ι → ℝ) → ℂ := fun x ↦ ∑' m : ι → ℤ, f (fun i ↦ x i - (m i : ℝ) * L i)
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]; intro x₀
    let bound (i : ι) : ℤ := ⌈(|x₀ i| + L i) / L i⌉
    let F₀ : Finset (ι → ℤ) := Fintype.piFinset fun i ↦ Finset.Icc (-bound i) (bound i)
    let U : Set (ι → ℝ) := Set.univ.pi fun i ↦ {y : ℝ | |y - x₀ i| < L i / 2}
    have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ ↦
      isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
    have hU_mem : x₀ ∈ U := fun i _ ↦ by simpa [U] using half_pos (hL i)
    have heq : ∀ x ∈ U, G x = ∑ m ∈ F₀, f (fun i ↦ x i - (m i : ℝ) * L i) := by
      intro x hx; refine tsum_eq_sum fun m hm ↦ hf_supp _ ?_; rw [mem_centeredBox]; push Not
      simp only [F₀, Fintype.mem_piFinset, Finset.mem_Icc, not_forall, not_and, not_le] at hm
      obtain ⟨i, hi⟩ := hm; have hLi := hL i
      have hmi : bound i < |m i| := by
        by_cases h1 : -bound i ≤ m i
        · exact lt_abs.2 (Or.inl (hi h1))
        · push Not at h1; exact lt_of_lt_of_le (by omega) (neg_le_abs _)
      have hmul : |x₀ i| + L i < |(m i : ℝ) * L i| := by
        rw [abs_mul, abs_of_pos hLi]
        exact (div_lt_iff₀ hLi).1 ((Int.le_ceil _).trans_lt (by exact_mod_cast hmi))
      have hxi : |x i - x₀ i| < L i / 2 := hx i (Set.mem_univ i)
      refine ⟨i, fun hmem ↦ ?_⟩
      have hsub : |x i - (m i : ℝ) * L i| < L i / 2 := abs_lt.2 ⟨hmem.1, hmem.2⟩
      linarith [abs_sub_abs_le_abs_sub ((m i : ℝ) * L i) (x i),
        abs_sub_comm ((m i : ℝ) * L i) (x i), abs_sub_abs_le_abs_sub (x i) (x₀ i)]
    exact (Continuous.continuousAt (by fun_prop : Continuous fun x ↦
      ∑ m ∈ F₀, f (fun i ↦ x i - (m i : ℝ) * L i))).congr
      (Filter.eventually_of_mem (hU_open.mem_nhds hU_mem) fun x hx ↦ (heq x hx).symm)
  let H : (ι → ℝ) → ℂ := fun y ↦ G (fun i ↦ L i * y i)
  have hH_cont : Continuous H := hG_cont.comp (continuous_pi fun i ↦
    continuous_const.mul (continuous_apply i : Continuous fun y : ι → ℝ ↦ y i))
  have hH_per : ∀ m : ι → ℤ, Function.Periodic H fun i ↦ (m i : ℝ) := fun m y ↦ by
    simp only [H, G, Pi.add_apply]
    refine (Equiv.addRight m).tsum_eq _ |>.symm.trans (tsum_congr fun k ↦ ?_)
    congr 1; ext i; simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add]; ring
  obtain ⟨g, hg_cont, hg_eq⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hH_cont hH_per
  have hg_box : ∀ t ∈ centeredBox L, g (fun i ↦ ((t i / L i : ℝ) : UnitAddCircle)) = f t := by
    intro t ht; rw [hg_eq]; simp only [H, G, mul_div_cancel₀ _ (hL _).ne']
    rw [tsum_eq_single (0 : ι → ℤ)]
    · simp
    · intro m hm; apply hf_supp; rw [mem_centeredBox]; push Not
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hm; refine ⟨i, fun hmem ↦ hi ?_⟩
      rw [mem_centeredBox] at ht
      have hlt : |(m i : ℝ)| * L i < 1 * L i := by
        rw [← abs_of_pos (hL i), ← abs_mul, abs_of_pos (hL i), one_mul]
        calc |(m i : ℝ) * L i| = |t i - (t i - (m i : ℝ) * L i)| := by ring_nf
          _ ≤ |t i| + |t i - (m i : ℝ) * L i| := abs_sub _ _
          _ < L i / 2 + L i / 2 := add_lt_add (abs_lt.2 ⟨(ht i).1, (ht i).2⟩)
              (abs_lt.2 ⟨hmem.1, hmem.2⟩)
          _ = L i := add_halves _
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast lt_of_mul_lt_mul_right hlt (hL i).le)
  have hcoeff (n : ι → ℤ) : UnitAddTorus.mFourierCoeff g n = boxFourierCoeff L f n := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, boxFourierCoeff_def]
    have hcov := integral_centeredBox_comp_toUnitTorus hL
      (fun z ↦ UnitAddTorus.mFourier (-n) z • g z)
    have hrew : (∫ s in centeredBox L, star (boxFourierMode L n s) • f s) =
        ∫ s in centeredBox L,
          UnitAddTorus.mFourier (-n) (fun i ↦ ((s i / L i : ℝ) : UnitAddCircle)) •
            g (fun i ↦ ((s i / L i : ℝ) : UnitAddCircle)) :=
      setIntegral_congr_fun (measurableSet_centeredBox L) fun t ht ↦ by
        rw [hg_box t ht, star_boxFourierMode, boxFourierMode_eq_mFourier]
    rw [hrew, hcov, smul_smul, inv_mul_cancel₀ (boxVolume_ne_zero hL), one_smul]
  let gC : C(UnitAddTorus ι, ℂ) := ⟨g, hg_cont⟩
  have hpt := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := gC)
    (hf_sum.congr fun n ↦ (hcoeff n).symm) (fun i ↦ ((s i / L i : ℝ) : UnitAddCircle))
  rw [show gC (fun i ↦ ((s i / L i : ℝ) : UnitAddCircle)) = f s from hg_box s hs] at hpt
  refine hpt.congr_fun fun n ↦ ?_
  change boxFourierCoeff L f n * boxFourierMode L n s =
    UnitAddTorus.mFourierCoeff g n •
      UnitAddTorus.mFourier n (fun i ↦ ((s i / L i : ℝ) : UnitAddCircle))
  rw [hcoeff n, smul_eq_mul, boxFourierMode_eq_mFourier]

/-- Enlargement of the integration domain for box Fourier integrals when `f` is supported inside
the smaller box `centeredBox L₁`. -/
theorem integral_centeredBox_eq_of_support_subset {L₁ L₂ : ι → ℝ} (hL : ∀ i, L₁ i ≤ L₂ i)
    {f : (ι → ℝ) → E} (hf_supp : ∀ s, s ∉ centeredBox L₁ → f s = 0) (n : ι → ℤ) :
    ∫ s in centeredBox L₂, star (boxFourierMode L₂ n s) • f s =
      ∫ s in centeredBox L₁, star (boxFourierMode L₂ n s) • f s :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_centeredBox L₂)
    (centeredBox_mono hL) fun s hs ↦ by simp [hf_supp s hs.2]

end TorusAnalysis

section ProductFactors
variable {ι : Type*} [Fintype ι]

private lemma inv_mul_integral_exp_waveVector {L : ℝ} (hL : 0 < L) (n : ℤ) :
    (L : ℂ)⁻¹ * ∫ t in (-(L / 2))..(L / 2),
        Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) / L) * t : ℝ)) =
      if n = 0 then 1 else 0 := by
  have hcoeff : (L : ℂ)⁻¹ * ∫ t in (-(L / 2))..(L / 2),
        Complex.exp (-Complex.I * ((2 * Real.pi * (n : ℝ) / L) * t : ℝ)) =
      AddCircle.fourierCoeffOn (by linarith : -(L / 2) < L / 2)
        (fun t : ℝ ↦ AddCircle.fourier 0 (t : AddCircle (L / 2 - -(L / 2)))) n := by
    rw [AddCircle.fourierCoeffOn_eq_integral, show L / 2 - -(L / 2) = L by ring]
    simp only [real_smul, one_div, Complex.ofReal_inv, AddCircle.fourier_zero, smul_eq_mul, mul_one]
    refine congrArg ((L : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun t _ ↦ ?_)
    rw [AddCircle.fourier_coe_apply]; congr 1; push_cast; ring
  rw [hcoeff, TauCeti.fourierCoeffOn_fourier (by linarith) 0 n, Pi.single_apply]

/-- Product factorization for `boxFourierCoeff` of `s ↦ ∏ i, g i (s i)`. -/
theorem boxFourierCoeff_prod {L : ι → ℝ} (hL : ∀ i, 0 < L i) (g : ι → ℝ → ℂ) (n : ι → ℤ) :
    boxFourierCoeff L (fun s ↦ ∏ i : ι, g i (s i)) n =
      ∏ i : ι, ((L i : ℂ)⁻¹ * ∫ t in (-(L i / 2))..(L i / 2),
        Complex.exp (-Complex.I * (boxWaveVector L n i * t : ℝ)) * g i t) := by
  rw [boxFourierCoeff_def, Measure.restrict_congr_set (centeredBox_ae_eq_centeredBoxIoc L),
    centeredBoxIoc_def, volume_pi, Measure.restrict_pi_pi]
  have hprod : (fun s : ι → ℝ ↦ star (boxFourierMode L n s) • ∏ i : ι, g i (s i)) =
      fun s ↦ ∏ i : ι, Complex.exp (-Complex.I * (boxWaveVector L n i * s i : ℝ)) * g i (s i) := by
    ext s; rw [smul_eq_mul, star_boxFourierMode, boxFourierMode_apply]; push_cast
    rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ congrArg (· * g i (s i)) (by
      rw [boxWaveVector_neg]; push_cast; ring_nf)
  rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : ι ↦ ℝ)
    (fun i t ↦ Complex.exp (-Complex.I * (boxWaveVector L n i * t : ℝ)) * g i t),
    real_smul, boxVolume_def, Complex.ofReal_inv, Complex.ofReal_prod, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← intervalIntegral.integral_of_le (by linarith [hL i] : -(L i / 2) ≤ L i / 2)]

/-- Orthonormality of the box Fourier modes on `centeredBox L`. -/
theorem boxFourierCoeff_boxFourierMode {L : ι → ℝ} (hL : ∀ i, 0 < L i) (m n : ι → ℤ) :
    boxFourierCoeff L (boxFourierMode L m) n = if m = n then 1 else 0 := by
  let g : ι → ℝ → ℂ := fun i t ↦ Complex.exp (Complex.I * (boxWaveVector L m i * t : ℝ))
  have hfun : boxFourierMode L m = fun s ↦ ∏ i : ι, g i (s i) := by
    ext s; rw [boxFourierMode_apply, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  rw [hfun, boxFourierCoeff_prod hL g n]
  have hfac (i : ι) : ((L i : ℂ)⁻¹ * ∫ t in (-(L i / 2))..(L i / 2),
        Complex.exp (-Complex.I * (boxWaveVector L n i * t : ℝ)) * g i t) =
      if m i = n i then 1 else 0 := by
    have hexp : (∫ t in (-(L i / 2))..(L i / 2),
          Complex.exp (-Complex.I * (boxWaveVector L n i * t : ℝ)) * g i t) =
        ∫ t in (-(L i / 2))..(L i / 2),
          Complex.exp (-Complex.I * ((2 * Real.pi * ((n i - m i : ℤ) : ℝ) / L i) * t : ℝ)) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        simp only [g, ← Complex.exp_add, boxWaveVector_apply]; congr 1; push_cast; ring
    rw [hexp, inv_mul_integral_exp_waveVector (hL i) (n i - m i)]
    by_cases h : m i = n i <;> simp [h, sub_eq_zero, eq_comm]
  simp_rw [hfac]
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn)]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hmn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Normalized box Fourier coefficient of a single-coordinate function `s ↦ g (s i)`. -/
theorem boxFourierCoeff_coord_apply [DecidableEq ι] {L : ι → ℝ} (hL : ∀ i, 0 < L i) (i : ι)
    (g : ℝ → ℂ) (n : ι → ℤ) :
    boxFourierCoeff L (fun s ↦ g (s i)) n =
      if ∀ j, j ≠ i → n j = 0 then
        (L i : ℂ)⁻¹ * ∫ t in (-(L i / 2))..(L i / 2),
          Complex.exp (-Complex.I * (boxWaveVector L n i * t : ℝ)) * g t
      else 0 := by
  let I₁ (j : ι) (h : ℝ → ℂ) : ℂ := (L j : ℂ)⁻¹ * ∫ t in (-(L j / 2))..(L j / 2),
    Complex.exp (-Complex.I * (boxWaveVector L n j * t : ℝ)) * h t
  let G : ι → ℝ → ℂ := fun j t ↦ if j = i then g t else 1
  rw [show (fun s : ι → ℝ ↦ g (s i)) = fun s ↦ ∏ j : ι, G j (s j) from
    funext fun s ↦ by simp [G, Finset.prod_ite_eq'], boxFourierCoeff_prod hL G n]
  have hfac (j : ι) : I₁ j (G j) = if j = i then I₁ i g else if n j = 0 then 1 else 0 := by
    by_cases hj : j = i
    · subst hj; simp [I₁, G]
    · simp only [I₁, G, hj, ↓reduceIte, mul_one, boxWaveVector_apply]
      exact inv_mul_integral_exp_waveVector (hL j) (n j)
  change (∏ j : ι, I₁ j (G j)) = if ∀ j, j ≠ i → n j = 0 then I₁ i g else 0; simp_rw [hfac]
  by_cases hcond : ∀ j, j ≠ i → n j = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj, hcond j hj]
    · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]; push Not at hcond
    obtain ⟨j, hj, hnj⟩ := hcond; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hnj])

/-- Normalized box Fourier coefficient of a two-coordinate product `s ↦ g₁ (s i) * g₂ (s j)` for
distinct coordinates `i ≠ j`. -/
theorem boxFourierCoeff_coord_mul_apply [DecidableEq ι] {L : ι → ℝ} (hL : ∀ i, 0 < L i) {i j : ι}
    (hij : i ≠ j) (g₁ g₂ : ℝ → ℂ) (n : ι → ℤ) :
    boxFourierCoeff L (fun s ↦ g₁ (s i) * g₂ (s j)) n =
      if ∀ k, k ≠ i → k ≠ j → n k = 0 then
        ((L i : ℂ)⁻¹ * ∫ t in (-(L i / 2))..(L i / 2),
            Complex.exp (-Complex.I * (boxWaveVector L n i * t : ℝ)) * g₁ t) *
          ((L j : ℂ)⁻¹ * ∫ t in (-(L j / 2))..(L j / 2),
            Complex.exp (-Complex.I * (boxWaveVector L n j * t : ℝ)) * g₂ t)
      else 0 := by
  let I₁ (k : ι) (h : ℝ → ℂ) : ℂ := (L k : ℂ)⁻¹ * ∫ t in (-(L k / 2))..(L k / 2),
    Complex.exp (-Complex.I * (boxWaveVector L n k * t : ℝ)) * h t
  let G : ι → ℝ → ℂ := fun k t ↦ if k = i then g₁ t else if k = j then g₂ t else 1
  have hfun : (fun s : ι → ℝ ↦ g₁ (s i) * g₂ (s j)) = fun s ↦ ∏ k : ι, G k (s k) := by
    ext s; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
    simp only [G, ↓reduceIte, hij.symm]
    rw [Finset.prod_eq_one fun k hk ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk; simp [hk.1, hk.2], mul_one]
  rw [hfun, boxFourierCoeff_prod hL G n]
  have hfac (k : ι) : I₁ k (G k) =
      if k = i then I₁ i g₁ else if k = j then I₁ j g₂ else if n k = 0 then 1 else 0 := by
    by_cases hki : k = i
    · subst hki; simp [I₁, G]
    · by_cases hkj : k = j
      · subst hkj; simp [I₁, G, hki]
      · simp only [I₁, G, hki, hkj, ↓reduceIte, mul_one, boxWaveVector_apply]
        exact inv_mul_integral_exp_waveVector (hL k) (n k)
  change (∏ k : ι, I₁ k (G k)) = if ∀ k, k ≠ i → k ≠ j → n k = 0 then I₁ i g₁ * I₁ j g₂ else 0
  simp_rw [hfac]
  by_cases hcond : ∀ k, k ≠ i → k ≠ j → n k = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
    simp only [↓reduceIte, hij.symm]
    rw [Finset.prod_eq_one fun k hk ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      simp [hk.1, hk.2, hcond k hk.2 hk.1], mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]; push Not at hcond
    obtain ⟨k, hki, hkj, hnk⟩ := hcond
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hki, hkj, hnk])

end ProductFactors

end Fourier
