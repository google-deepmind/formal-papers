module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Fourier-Sine Series, Parseval Identity, and Cardinal-Sine Expansion on `(0, L)`

This module develops the `L²(0, L)` harmonic analysis of the Fourier-sine system
`{sin((nπ / L)(L - x))}_{n ≥ 1}` on a finite interval `(0, L)` (`0 < L`) via odd reflection onto
`(-L, L]` and Mathlib's Fourier theory on `AddCircle (2 * L)`. All results are proved under the
standard Lean axioms.

## Main declarations

* `MeasureTheory.fourierSineTransform`, `MeasureTheory.fourierSineCoeff`: the finite Fourier-sine
  transform `(2 / L) * ∫ x in (0)..L, f x * sin((zπ / L)(L - x))` and its discrete coefficients at
  natural indices `n : ℕ`.
* `MeasureTheory.oddReflect`: odd reflection of a function on `(0, L)` onto `(-L, L)`.
* `MeasureTheory.fourierCoeffOn_oddReflect`, `MeasureTheory.fourierCoeffOn_oddReflect_zero`,
  `MeasureTheory.fourierCoeffOn_oddReflect_natSucc`,
  `MeasureTheory.fourierCoeffOn_oddReflect_neg_natSucc`: exact formulas relating the complex
  exponential Fourier coefficients of `oddReflect L f` on `[-L, L]` to `fourierSineCoeff L f`.
* `MeasureTheory.hasSum_sq_fourierSineCoeff`, `MeasureTheory.tsum_sq_fourierSineCoeff`: Parseval's
  identity `∑' n, ‖fourierSineCoeff L f (n + 1)‖^2 = (2 / L) * ∫ x in (0)..L, ‖f x‖^2`.
* `MeasureTheory.summable_norm_sq_fourierSineCoeff`,
  `MeasureTheory.summable_norm_fourierSineCoeff_div`,
  `MeasureTheory.norm_fourierSineCoeff_sq_le`: `ℓ²` and weighted `ℓ¹` summability bounds for
  Fourier-sine coefficients of `L²(0, L)` functions.
* `MeasureTheory.ae_eq_zero_of_fourierSineCoeff_eq_zero`,
  `MeasureTheory.ae_eq_zero_of_fourierSineTransform_int_eq_zero`: completeness of the Fourier-sine
  system in `L²(0, L)`.
* `MeasureTheory.tsum_conj_mul_fourierSineCoeff`: polarized Parseval identity on `(0, L)`.
* `MeasureTheory.integral_mul_sin_sub_eq_tsum`,
  `MeasureTheory.integral_rescaled_sin_eq_tsum`: cardinal-sine expansion of the finite Fourier-sine
  transform in terms of the Fourier-sine coefficients.

## References

* Lung-Hui Chen, *Recovering the Topology in One Point Interaction Problem on Extended Non-Local
  Star Graphs*, arXiv:2506.22322 (2025) (source licensed under CC BY 4.0).
-/

namespace MeasureTheory

public section

open scoped ComplexConjugate ENNReal
open Set AddCircle intervalIntegral

/-! ### Finite Fourier-Sine Transform and Coefficients -/

/-- The finite Fourier-sine transform
`(2 / L) * ∫ x in (0)..L, f x * Complex.sin ((z * Real.pi / L) * (L - x))` on `(0, L)`. -/
noncomputable def fourierSineTransform (L : ℝ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (2 / (L : ℂ)) * ∫ x in (0 : ℝ)..L, f x * Complex.sin ((z * Real.pi / L) * (L - x))

/-- Unapplied definitional unfolding of `fourierSineTransform`. -/
theorem fourierSineTransform_def (L : ℝ) (f : ℝ → ℂ) :
    fourierSineTransform L f = fun z ↦
      (2 / (L : ℂ)) * ∫ x in (0 : ℝ)..L, f x * Complex.sin ((z * Real.pi / L) * (L - x)) := by
  ext z
  rw [fourierSineTransform]

/-- Applied definitional unfolding of `fourierSineTransform`. -/
theorem fourierSineTransform_apply (L : ℝ) (f : ℝ → ℂ) (z : ℂ) :
    fourierSineTransform L f z =
      (2 / (L : ℂ)) * ∫ x in (0 : ℝ)..L, f x * Complex.sin ((z * Real.pi / L) * (L - x)) := by
  rw [fourierSineTransform]

/-- The finite Fourier-sine transform vanishes at `z = 0`. -/
@[simp]
theorem fourierSineTransform_zero (L : ℝ) (f : ℝ → ℂ) :
    fourierSineTransform L f 0 = 0 := by
  simp [fourierSineTransform_apply]

/-- The `n`-th Fourier-sine coefficient
`(2 / L) * ∫ x in (0)..L, f x * Complex.sin ((n * Real.pi / L) * (L - x))` on `(0, L)`. -/
noncomputable def fourierSineCoeff (L : ℝ) (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  fourierSineTransform L f n

/-- Unapplied definitional unfolding of `fourierSineCoeff`. -/
theorem fourierSineCoeff_def (L : ℝ) (f : ℝ → ℂ) :
    fourierSineCoeff L f = fun n : ℕ ↦ fourierSineTransform L f n := by
  ext n
  rw [fourierSineCoeff]

/-- Applied definitional unfolding of `fourierSineCoeff` in terms of `fourierSineTransform`. -/
theorem fourierSineCoeff_apply (L : ℝ) (f : ℝ → ℂ) (n : ℕ) :
    fourierSineCoeff L f n = fourierSineTransform L f n := by
  rw [fourierSineCoeff]

/-- Integral representation of `fourierSineCoeff`. -/
theorem fourierSineCoeff_eq_integral (L : ℝ) (f : ℝ → ℂ) (n : ℕ) :
    fourierSineCoeff L f n =
      (2 / (L : ℂ)) *
        ∫ x in (0 : ℝ)..L, f x * Complex.sin (((n : ℂ) * Real.pi / L) * (L - x)) := by
  rw [fourierSineCoeff, fourierSineTransform]

/-- The zeroth Fourier-sine coefficient vanishes identically. -/
@[simp]
theorem fourierSineCoeff_zero (L : ℝ) (f : ℝ → ℂ) :
    fourierSineCoeff L f 0 = 0 := by
  rw [fourierSineCoeff_apply, Nat.cast_zero, fourierSineTransform_zero]

/-- Almost-everywhere equal functions on `(0, L]` have identical Fourier-sine coefficients. -/
theorem fourierSineCoeff_congr_ae {L : ℝ} (hL : 0 < L) {f₁ f₂ : ℝ → ℂ}
    (h : f₁ =ᵐ[volume.restrict (Ioc 0 L)] f₂) (n : ℕ) :
    fourierSineCoeff L f₁ n = fourierSineCoeff L f₂ n := by
  rw [fourierSineCoeff_eq_integral, fourierSineCoeff_eq_integral]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hu : f₁ =ᵐ[volume.restrict (uIoc 0 L)] f₂ :=
    ae_restrict_of_ae_restrict_of_subset (uIoc_of_le hL.le).subset h
  filter_upwards [ae_imp_of_ae_restrict hu] with x hx hxmem
  rw [hx hxmem]

/-! ### Odd Reflection onto `(-L, L)` -/

/-- Odd reflection of `f : ℝ → ℂ` from `(0, L)` onto `(-L, L)`: `f (L - x)` for `0 < x`,
`-f (L + x)` for `x < 0`, and `0` at `x = 0`. -/
noncomputable def oddReflect (L : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then f (L - x) else if x < 0 then -f (L + x) else 0

/-- Unapplied definitional unfolding of `oddReflect`. -/
theorem oddReflect_def (L : ℝ) (f : ℝ → ℂ) :
    oddReflect L f = fun x ↦ if 0 < x then f (L - x) else if x < 0 then -f (L + x) else 0 := by
  ext x
  rw [oddReflect]

/-- Applied definitional unfolding of `oddReflect`. -/
@[simp]
theorem oddReflect_apply (L : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    oddReflect L f x = if 0 < x then f (L - x) else if x < 0 then -f (L + x) else 0 := by
  rw [oddReflect]

/-- Value of `oddReflect L f` at positive points. -/
theorem oddReflect_of_pos {L x : ℝ} (f : ℝ → ℂ) (hx : 0 < x) :
    oddReflect L f x = f (L - x) := by
  simp [hx]

/-- Value of `oddReflect L f` at negative points. -/
theorem oddReflect_of_neg {L x : ℝ} (f : ℝ → ℂ) (hx : x < 0) :
    oddReflect L f x = -f (L + x) := by
  have hx' : ¬ (0 < x) := not_lt.mpr hx.le
  simp [hx', hx]

private lemma memLp_two_of_continuous_on_Ioc {a b : ℝ} {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioc a b)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hM x (Ioc_subset_Icc_self hx)

/-- Square-integrability of `oddReflect L f` on `(-L, L]` when `f ∈ L²(0, L)`. -/
theorem memLp_oddReflect {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    MemLp (oddReflect L f) 2 (volume.restrict (Ioc (-L) L)) := by
  have hsplit : Ioc (-L) L = Ioc (-L) 0 ∪ Ioc 0 L :=
    (Ioc_union_Ioc_eq_Ioc (by linarith) hL.le).symm
  rw [hsplit]
  have hleft : MemLp (oddReflect L f) 2 (volume.restrict (Ioc (-L) 0)) := by
    have hmp : MeasurePreserving (fun x : ℝ ↦ L + x)
        (volume.restrict (Ioc (-L) 0)) (volume.restrict (Ioc 0 L)) := by
      have h1 : MeasurePreserving (fun x : ℝ ↦ L + x) volume volume :=
        measurePreserving_add_left volume L
      have hpre : (fun x : ℝ ↦ L + x) ⁻¹' Ioc 0 L = Ioc (-L) 0 := by
        ext x
        simp only [mem_preimage, mem_Ioc]
        constructor <;> intro h <;> constructor <;> linarith
      simpa [hpre] using h1.restrict_preimage (s := Ioc 0 L) measurableSet_Ioc
    have hcomp : MemLp (fun x ↦ -f (L + x)) 2 (volume.restrict (Ioc (-L) 0)) :=
      (hf.comp_measurePreserving hmp).neg
    refine hcomp.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx hne
    exact (oddReflect_of_neg f (lt_of_le_of_ne hx.2 hne)).symm
  have hright : MemLp (oddReflect L f) 2 (volume.restrict (Ioc 0 L)) := by
    have hmp : MeasurePreserving (fun x : ℝ ↦ L - x)
        (volume.restrict (Ioc 0 L)) (volume.restrict (Ioc 0 L)) := by
      have hneg : MeasurePreserving (fun x : ℝ ↦ -x) volume volume := by
        refine ⟨measurable_neg, ?_⟩
        have : IsLocallyFiniteMeasure (Measure.map (fun x : ℝ ↦ -x) volume) := by
          refine ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
          rw [Measure.map_apply measurable_neg measurableSet_Ioo]
          have hpre : (fun y : ℝ ↦ -y) ⁻¹' Ioo (x - 1) (x + 1) = Ioo (-(x + 1)) (-(x - 1)) := by
            ext y; simp only [mem_preimage, mem_Ioo]
            constructor <;> intro h <;> constructor <;> linarith
          rw [hpre, Real.volume_Ioo]
          exact ENNReal.ofReal_lt_top
        refine Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_
        rw [Measure.map_apply measurable_neg measurableSet_Ioc]
        have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioc a b = Ico (-b) (-a) := by
          ext x; simp only [mem_preimage, mem_Ioc, mem_Ico]
          constructor <;> intro h <;> constructor <;> linarith
        rw [hpre, Real.volume_Ico, Real.volume_Ioc]
        congr 1; ring
      have h1 : MeasurePreserving (fun x : ℝ ↦ L - x) volume volume := by
        simpa [sub_eq_add_neg, Function.comp_def] using
          (measurePreserving_add_left volume L).comp hneg
      have hpre : (fun x : ℝ ↦ L - x) ⁻¹' Ioc 0 L = Ico 0 L := by
        ext x; simp only [mem_preimage, mem_Ioc, mem_Ico]
        constructor <;> intro h <;> constructor <;> linarith
      have hrestrict : MeasurePreserving (fun x : ℝ ↦ L - x)
          (volume.restrict (Ico 0 L)) (volume.restrict (Ioc 0 L)) := by
        simpa [hpre] using h1.restrict_preimage (s := Ioc 0 L) measurableSet_Ioc
      rwa [restrict_Ico_eq_restrict_Ioc] at hrestrict
    have hcomp : MemLp (fun x ↦ f (L - x)) 2 (volume.restrict (Ioc 0 L)) :=
      hf.comp_measurePreserving hmp
    refine hcomp.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (oddReflect_of_pos f hx.1).symm
  exact (hleft.add_measure hright).mono_measure (Measure.restrict_union_le _ _)

/-- `L²` norm-squared doubling identity `∫_{-L}^L ‖oddReflect L f x‖^2 dx = 2 ∫_0^L ‖f x‖^2 dx`. -/
theorem integral_norm_sq_oddReflect {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    ∫ x in (-L)..L, ‖oddReflect L f x‖ ^ 2 = 2 * ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 := by
  have hmem := memLp_oddReflect hL hf
  have hint_full : IntervalIntegrable (fun x ↦ ‖oddReflect L f x‖ ^ 2) volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hint_rpow := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    exact hint_rpow.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ by simp)
  have hint1 : IntervalIntegrable (fun x ↦ ‖oddReflect L f x‖ ^ 2) volume (-L) 0 :=
    hint_full.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right hL.le)
  have hint2 : IntervalIntegrable (fun x ↦ ‖oddReflect L f x‖ ^ 2) volume 0 L :=
    hint_full.mono_set (by
      rw [uIcc_of_le hL.le, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left (by linarith))
  rw [← integral_add_adjacent_intervals hint1 hint2]
  have hleft : ∫ x in (-L)..0, ‖oddReflect L f x‖ ^ 2 = ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 := by
    have hcongr : ∫ x in (-L)..0, ‖oddReflect L f x‖ ^ 2 = ∫ x in (-L)..0, ‖f (L + x)‖ ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ x ∂volume, x ∈ Ioc (-L) 0 → x ≠ 0 := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx _
        exact hx
      filter_upwards [hae] with x hx hmemx
      rw [uIoc_of_le (by linarith)] at hmemx
      rw [oddReflect_of_neg f (lt_of_le_of_ne hmemx.2 (hx hmemx)), norm_neg]
    rw [hcongr]
    simpa [add_comm] using integral_comp_add_left (fun t ↦ ‖f t‖ ^ 2) L (a := -L) (b := 0)
  have hright : ∫ x in (0 : ℝ)..L, ‖oddReflect L f x‖ ^ 2 = ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 := by
    have hcongr :
        ∫ x in (0 : ℝ)..L, ‖oddReflect L f x‖ ^ 2 = ∫ x in (0 : ℝ)..L, ‖f (L - x)‖ ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      refine Filter.Eventually.of_forall fun x hmemx ↦ ?_
      rw [uIoc_of_le hL.le] at hmemx
      rw [oddReflect_of_pos f hmemx.1]
    rw [hcongr]
    simpa using integral_comp_sub_left (fun t ↦ ‖f t‖ ^ 2) L (a := 0) (b := L)
  rw [hleft, hright]
  ring

/-! ### Fourier Coefficients of the Odd Reflection -/

private lemma exp_neg_mul_I_sub_exp_mul_I (w : ℂ) :
    Complex.exp (-(w * Complex.I)) - Complex.exp (w * Complex.I) =
      -2 * Complex.I * Complex.sin w := by
  have h1 := Complex.exp_mul_I w
  have h2 : Complex.exp (-(w * Complex.I)) = Complex.cos w - Complex.sin w * Complex.I := by
    have hneg := Complex.exp_mul_I (-w)
    rw [Complex.cos_neg, Complex.sin_neg] at hneg
    have harg : -w * Complex.I = -(w * Complex.I) := by ring
    rw [harg] at hneg
    rw [hneg]
    ring
  rw [h2, h1]
  ring

private lemma fourier_sub_eq_neg_two_mul_I_mul_sin {L t : ℝ} (hL : 0 < L) (k : ℤ) :
    AddCircle.fourier (-k) ((L - t : ℝ) : AddCircle (L - -L)) -
      AddCircle.fourier (-k) ((t - L : ℝ) : AddCircle (L - -L)) =
        -2 * Complex.I * Complex.sin ((k : ℂ) * Real.pi * (L - t) / L) := by
  have h2L : ((2 * L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply]
  have hT : ((L - -L : ℝ) : ℂ) = (2 * L : ℝ) := by push_cast; ring
  rw [hT]
  push_cast
  let w : ℂ := (k : ℂ) * ↑Real.pi * (↑L - ↑t) / ↑L
  have harg1 : 2 * ↑Real.pi * Complex.I * (-↑k) * (↑L - ↑t) / (2 * ↑L) = -(w * Complex.I) := by
    simp only [w]; field_simp [h2L, hL']
  have harg2 : 2 * ↑Real.pi * Complex.I * (-↑k) * (↑t - ↑L) / (2 * ↑L) = w * Complex.I := by
    simp only [w]; field_simp [h2L, hL']; ring
  rw [harg1, harg2]
  exact exp_neg_mul_I_sub_exp_mul_I w

/-- General formula for the `k`-th complex Fourier coefficient of `oddReflect L f` on `[-L, L]`. -/
theorem fourierCoeffOn_oddReflect {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (k : ℤ) :
    AddCircle.fourierCoeffOn (by linarith : -L < L) (oddReflect L f) k =
      (-Complex.I / L) * ∫ x in (0 : ℝ)..L,
        f x * Complex.sin ((k : ℂ) * Real.pi * (L - x) / L) := by
  have hab : -L < L := by linarith
  have hFact : Fact (0 < L - -L) := ⟨by linarith⟩
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp only [Complex.real_smul]
  have hmem := memLp_oddReflect hL hf
  have hint_prod : IntervalIntegrable
      (fun x : ℝ ↦ AddCircle.fourier (-k) (x : AddCircle (L - -L)) • oddReflect L f x)
      volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    have hcont : Continuous (fun x : ℝ ↦ AddCircle.fourier (-k) (x : AddCircle (L - -L))) :=
      (map_continuous (AddCircle.fourier (-k))).comp (AddCircle.continuous_mk' _)
    have hmem1 : MemLp (fun x : ℝ ↦ AddCircle.fourier (-k) (x : AddCircle (L - -L))) 2
        (volume.restrict (Ioc (-L) L)) :=
      memLp_two_of_continuous_on_Ioc hcont
    have hint1 : IntegrableOn
        (fun x : ℝ ↦ AddCircle.fourier (-k) (x : AddCircle (L - -L)) * oddReflect L f x)
        (Ioc (-L) L) volume :=
      hmem1.integrable_mul hmem
    simpa [smul_eq_mul] using hint1
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ AddCircle.fourier (-k) (x : AddCircle (L - -L)) • oddReflect L f x)
      volume (-L) 0 :=
    hint_prod.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le hab.le]
      exact Icc_subset_Icc_right hL.le)
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ AddCircle.fourier (-k) (x : AddCircle (L - -L)) • oddReflect L f x)
      volume 0 L :=
    hint_prod.mono_set (by
      rw [uIcc_of_le hL.le, uIcc_of_le hab.le]
      exact Icc_subset_Icc_left (by linarith))
  rw [← integral_add_adjacent_intervals hint1 hint2]
  have hleft :
      ∫ x in (-L)..0, AddCircle.fourier (-k) (x : AddCircle (L - -L)) • oddReflect L f x =
      -∫ t in (0 : ℝ)..L,
        AddCircle.fourier (-k) ((t - L : ℝ) : AddCircle (L - -L)) * f t := by
    have hcongr :
        ∫ x in (-L)..0, AddCircle.fourier (-k) (x : AddCircle (L - -L)) • oddReflect L f x =
        ∫ x in (-L)..0,
          -(AddCircle.fourier (-k) (x : AddCircle (L - -L)) * f (L + x)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ x ∂volume, x ∈ Ioc (-L) 0 → x ≠ 0 := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx _
        exact hx
      filter_upwards [hae] with x hx hmemx
      rw [uIoc_of_le (by linarith)] at hmemx
      rw [oddReflect_of_neg f (lt_of_le_of_ne hmemx.2 (hx hmemx)), smul_eq_mul, mul_neg]
    rw [hcongr, intervalIntegral.integral_neg]
    congr 1
    have hsub := integral_comp_add_left
      (fun t ↦ AddCircle.fourier (-k) ((t - L : ℝ) : AddCircle (L - -L)) * f t)
      L (a := -L) (b := 0)
    simpa [add_sub_cancel_left, add_comm] using hsub
  have hright :
      ∫ x in (0 : ℝ)..L, AddCircle.fourier (-k) (x : AddCircle (L - -L)) • oddReflect L f x =
      ∫ t in (0 : ℝ)..L,
        AddCircle.fourier (-k) ((L - t : ℝ) : AddCircle (L - -L)) * f t := by
    have hcongr :
        ∫ x in (0 : ℝ)..L, AddCircle.fourier (-k) (x : AddCircle (L - -L)) • oddReflect L f x =
        ∫ x in (0 : ℝ)..L,
          AddCircle.fourier (-k) (x : AddCircle (L - -L)) * f (L - x) := by
      refine intervalIntegral.integral_congr_ae ?_
      refine Filter.Eventually.of_forall fun x hmemx ↦ ?_
      rw [uIoc_of_le hL.le] at hmemx
      rw [oddReflect_of_pos f hmemx.1, smul_eq_mul]
    rw [hcongr]
    have hsub := integral_comp_sub_left
      (fun t ↦ AddCircle.fourier (-k) ((L - t : ℝ) : AddCircle (L - -L)) * f t)
      L (a := 0) (b := L)
    simpa [sub_sub_cancel] using hsub
  rw [hleft, hright, ← sub_eq_neg_add]
  have hf_int : IntervalIntegrable f volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact hf.integrable one_le_two
  have hint_a : IntervalIntegrable
      (fun t ↦ AddCircle.fourier (-k) ((L - t : ℝ) : AddCircle (L - -L)) * f t) volume 0 L := by
    have hcont : Continuous
        (fun t : ℝ ↦ AddCircle.fourier (-k) ((L - t : ℝ) : AddCircle (L - -L))) :=
      (map_continuous (AddCircle.fourier (-k))).comp
        ((AddCircle.continuous_mk' _).comp (continuous_const.sub continuous_id))
    exact hf_int.continuousOn_mul hcont.continuousOn
  have hint_b : IntervalIntegrable
      (fun t ↦ AddCircle.fourier (-k) ((t - L : ℝ) : AddCircle (L - -L)) * f t) volume 0 L := by
    have hcont : Continuous
        (fun t : ℝ ↦ AddCircle.fourier (-k) ((t - L : ℝ) : AddCircle (L - -L))) :=
      (map_continuous (AddCircle.fourier (-k))).comp
        ((AddCircle.continuous_mk' _).comp (continuous_id.sub continuous_const))
    exact hf_int.continuousOn_mul hcont.continuousOn
  rw [← intervalIntegral.integral_sub hint_a hint_b]
  have hcombine : ∀ t : ℝ,
      AddCircle.fourier (-k) ((L - t : ℝ) : AddCircle (L - -L)) * f t -
        AddCircle.fourier (-k) ((t - L : ℝ) : AddCircle (L - -L)) * f t =
      (-2 * Complex.I) * (f t * Complex.sin ((k : ℂ) * Real.pi * (L - t) / L)) := by
    intro t
    rw [← sub_mul, fourier_sub_eq_neg_two_mul_I_mul_sin hL k]
    ring
  simp_rw [hcombine, intervalIntegral.integral_const_mul]
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hT' : L - -L = 2 * L := by ring
  rw [hT']
  push_cast
  field_simp [hL']

/-- The zeroth complex Fourier coefficient of `oddReflect L f` on `[-L, L]` vanishes. -/
@[simp]
theorem fourierCoeffOn_oddReflect_zero {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    AddCircle.fourierCoeffOn (by linarith : -L < L) (oddReflect L f) 0 = 0 := by
  rw [fourierCoeffOn_oddReflect hL hf 0]
  simp

/-- The `(n + 1)`-st complex Fourier coefficient of `oddReflect L f` on `[-L, L]` equals
`(-I / 2) * fourierSineCoeff L f (n + 1)`. -/
theorem fourierCoeffOn_oddReflect_natSucc {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (n : ℕ) :
    AddCircle.fourierCoeffOn (by linarith : -L < L) (oddReflect L f) (n + 1 : ℕ) =
      (-Complex.I / 2) * fourierSineCoeff L f (n + 1) := by
  rw [fourierCoeffOn_oddReflect hL hf (n + 1 : ℕ), fourierSineCoeff_eq_integral]
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  push_cast
  have harg : ∀ x : ℝ,
      ((n : ℂ) + 1) * ↑Real.pi * (↑L - ↑x) / ↑L =
        (((n : ℂ) + 1) * ↑Real.pi / ↑L) * (↑L - ↑x) := by
    intro x; ring
  simp_rw [harg]
  field_simp [hL']

/-- The `-(n + 1)`-st complex Fourier coefficient of `oddReflect L f` on `[-L, L]` equals
`(I / 2) * fourierSineCoeff L f (n + 1)`. -/
theorem fourierCoeffOn_oddReflect_neg_natSucc {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (n : ℕ) :
    AddCircle.fourierCoeffOn (by linarith : -L < L) (oddReflect L f) (-(n + 1 : ℕ)) =
      (Complex.I / 2) * fourierSineCoeff L f (n + 1) := by
  rw [fourierCoeffOn_oddReflect hL hf (-(n + 1 : ℕ)), fourierSineCoeff_eq_integral]
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  push_cast
  have harg : ∀ x : ℝ,
      Complex.sin (-((n : ℂ) + 1) * ↑Real.pi * (↑L - ↑x) / ↑L) =
        -Complex.sin ((((n : ℂ) + 1) * ↑Real.pi / ↑L) * (↑L - ↑x)) := by
    intro x
    have : -((n : ℂ) + 1) * ↑Real.pi * (↑L - ↑x) / ↑L =
        -((((n : ℂ) + 1) * ↑Real.pi / ↑L) * (↑L - ↑x)) := by ring
    rw [this, Complex.sin_neg]
  simp_rw [harg, mul_neg, intervalIntegral.integral_neg]
  field_simp [hL']

/-! ### Parseval's Identity and Completeness for Fourier-Sine Series -/

/-- Parseval's identity (as `HasSum`) for the Fourier-sine coefficients of `f ∈ L²(0, L)`. -/
theorem hasSum_sq_fourierSineCoeff {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    HasSum (fun n : ℕ ↦ ‖fourierSineCoeff L f (n + 1)‖ ^ 2)
      ((2 / L) * ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2) := by
  have hab : -L < L := by linarith
  have hparseval := AddCircle.hasSum_sq_fourierCoeffOn hab (memLp_oddReflect hL hf)
  have h2L : L - -L = 2 * L := by ring
  rw [h2L, integral_norm_sq_oddReflect hL hf, smul_eq_mul] at hparseval
  have hrhs : (2 * L)⁻¹ * (2 * ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2) =
      (1 / 2 : ℝ) * ((2 / L) * ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2) := by
    field_simp [hL.ne']
  rw [hrhs] at hparseval
  have hnat_summable : Summable
      (fun n : ℕ ↦ ‖AddCircle.fourierCoeffOn hab (oddReflect L f) (n : ℤ)‖ ^ 2) :=
    hparseval.summable.comp_injective (fun a b h ↦ by omega)
  have hpos_summable : Summable
      (fun n : ℕ ↦ ‖AddCircle.fourierCoeffOn hab (oddReflect L f) (n + 1 : ℕ)‖ ^ 2) :=
    hparseval.summable.comp_injective (fun a b h ↦ by omega)
  have hneg_summable : Summable
      (fun n : ℕ ↦ ‖AddCircle.fourierCoeffOn hab (oddReflect L f) (-(n + 1 : ℕ))‖ ^ 2) :=
    hparseval.summable.comp_injective (fun a b h ↦ by omega)
  have hdecomp : HasSum
      (fun n : ℕ ↦ ‖AddCircle.fourierCoeffOn hab (oddReflect L f) (n + 1 : ℕ)‖ ^ 2 +
        ‖AddCircle.fourierCoeffOn hab (oddReflect L f) (-(n + 1 : ℕ))‖ ^ 2)
      ((1 / 2 : ℝ) * ((2 / L) * ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2)) := by
    have hsum_eq := hparseval.tsum_eq
    rw [tsum_of_nat_of_neg_add_one hnat_summable hneg_summable,
      hnat_summable.tsum_eq_zero_add, Nat.cast_zero,
      fourierCoeffOn_oddReflect_zero hL hf] at hsum_eq
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add] at hsum_eq
    rw [← hsum_eq]
    exact hpos_summable.hasSum.add hneg_summable.hasSum
  have hterm : ∀ n : ℕ,
      ‖AddCircle.fourierCoeffOn hab (oddReflect L f) (n + 1 : ℕ)‖ ^ 2 +
        ‖AddCircle.fourierCoeffOn hab (oddReflect L f) (-(n + 1 : ℕ))‖ ^ 2 =
      (1 / 2 : ℝ) * ‖fourierSineCoeff L f (n + 1)‖ ^ 2 := by
    intro n
    rw [fourierCoeffOn_oddReflect_natSucc hL hf n, fourierCoeffOn_oddReflect_neg_natSucc hL hf n,
      norm_mul, norm_mul]
    have hnorm1 : ‖-Complex.I / 2‖ = 1 / 2 := by
      rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
    have hnorm2 : ‖Complex.I / 2‖ = 1 / 2 := by
      rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
    rw [hnorm1, hnorm2]
    ring
  simp_rw [hterm] at hdecomp
  have hscaled := hdecomp.mul_left 2
  simpa only [← mul_assoc, mul_one_div_cancel (two_ne_zero : (2 : ℝ) ≠ 0), one_mul] using hscaled

/-- Parseval's identity (as `tsum`) for the Fourier-sine coefficients of `f ∈ L²(0, L)`. -/
theorem tsum_sq_fourierSineCoeff {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    ∑' n : ℕ, ‖fourierSineCoeff L f (n + 1)‖ ^ 2 = (2 / L) * ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 :=
  (hasSum_sq_fourierSineCoeff hL hf).tsum_eq

/-- Square-summability of the Fourier-sine coefficients of `f ∈ L²(0, L)`. -/
theorem summable_norm_sq_fourierSineCoeff {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    Summable (fun n : ℕ ↦ ‖fourierSineCoeff L f (n + 1)‖ ^ 2) :=
  (hasSum_sq_fourierSineCoeff hL hf).summable

/-- Individual `L²` bound `‖fourierSineCoeff L f (n + 1)‖^2 ≤ (2 / L) * ∫_0^L ‖f x‖^2 dx` on each
Fourier-sine coefficient. -/
theorem norm_fourierSineCoeff_sq_le {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (n : ℕ) :
    ‖fourierSineCoeff L f (n + 1)‖ ^ 2 ≤ (2 / L) * ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 := by
  rw [← tsum_sq_fourierSineCoeff hL hf]
  exact (summable_norm_sq_fourierSineCoeff hL hf).le_tsum n (fun k _ ↦ sq_nonneg _)

/-- Weighted `ℓ¹` summability `∑' n, ‖fourierSineCoeff L f (n + 1)‖ / (n + 1) < ∞` for
`f ∈ L²(0, L)` via AM–GM against `∑' n, 1 / (n + 1)^2 < ∞`. -/
theorem summable_norm_fourierSineCoeff_div {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    Summable (fun n : ℕ ↦ ‖fourierSineCoeff L f (n + 1)‖ / (n + 1 : ℝ)) := by
  have h1 := summable_norm_sq_fourierSineCoeff hL hf
  have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
    have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 2)) := by
      simp
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hnat
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((h1.add h2).mul_left (1 / 2))
  have hsq : 0 ≤ (‖fourierSineCoeff L f (n + 1)‖ - 1 / (n + 1 : ℝ)) ^ 2 := sq_nonneg _
  have hdiv : ‖fourierSineCoeff L f (n + 1)‖ / (n + 1 : ℝ) =
      ‖fourierSineCoeff L f (n + 1)‖ * (1 / (n + 1 : ℝ)) := by ring
  rw [hdiv]
  nlinarith [sq_nonneg (1 / (n + 1 : ℝ)), div_pow (1 : ℝ) (n + 1 : ℝ) 2]

/-- Completeness of the Fourier-sine system in `L²(0, L)`: if every Fourier-sine coefficient
`fourierSineCoeff L f (n + 1)` vanishes, then `f = 0` almost everywhere on `(0, L]`. -/
theorem ae_eq_zero_of_fourierSineCoeff_eq_zero {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L)))
    (hzero : ∀ n : ℕ, fourierSineCoeff L f (n + 1) = 0) :
    f =ᵐ[volume.restrict (Ioc 0 L)] 0 := by
  have hparseval := tsum_sq_fourierSineCoeff hL hf
  simp only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero] at hparseval
  have hint : ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 = 0 := by
    have h2L : (2 / L) ≠ 0 := by positivity
    exact mul_eq_zero.mp hparseval.symm |>.resolve_left h2L
  rw [integral_of_le hL.le] at hint
  have hint_rpow := hf.integrable_norm_rpow (by norm_num) (by norm_num)
  have hmem1 : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume.restrict (Ioc 0 L)) :=
    hint_rpow.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ by simp)
  have hae_sq : (fun x ↦ ‖f x‖ ^ 2) =ᵐ[volume.restrict (Ioc 0 L)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hmem1).mp hint
  filter_upwards [hae_sq] with x hx
  simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hx
  exact hx

/-- Completeness of the Fourier-sine system in `L²(0, L)` indexed by `ℤ`: if
`fourierSineTransform L f n = 0` for all `n : ℤ`, then `f = 0` almost everywhere on `(0, L]`. -/
theorem ae_eq_zero_of_fourierSineTransform_int_eq_zero {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L)))
    (hzero : ∀ n : ℤ, fourierSineTransform L f n = 0) :
    f =ᵐ[volume.restrict (Ioc 0 L)] 0 := by
  refine ae_eq_zero_of_fourierSineCoeff_eq_zero hL hf fun n ↦ ?_
  simpa [fourierSineCoeff_apply] using hzero (n + 1 : ℕ)

/-! ### Polarized Parseval Identity and Cardinal-Sine Expansion -/

private lemma complex_polarization_identity (u v : ℂ) :
    (4 : ℂ) * (conj u * v) =
      ((‖u + v‖ ^ 2 : ℝ) : ℂ) - ((‖u - v‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * (((‖u + Complex.I * v‖ ^ 2 : ℝ) : ℂ) -
          ((‖u - Complex.I * v‖ ^ 2 : ℝ) : ℂ)) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  apply Complex.ext <;> simp <;> ring

private lemma fourierSineCoeff_linear {L : ℝ} (hL : 0 < L) (a b : ℂ) {f₁ f₂ : ℝ → ℂ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioc 0 L)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioc 0 L))) (n : ℕ) :
    fourierSineCoeff L (fun x ↦ a * f₁ x + b * f₂ x) (n + 1) =
      a * fourierSineCoeff L f₁ (n + 1) + b * fourierSineCoeff L f₂ (n + 1) := by
  simp only [fourierSineCoeff_eq_integral]
  have hf1_int : IntervalIntegrable f₁ volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr (hf₁.integrable one_le_two)
  have hf2_int : IntervalIntegrable f₂ volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr (hf₂.integrable one_le_two)
  have hint1 : IntervalIntegrable (fun x : ℝ ↦
      a * (f₁ x * Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L - x)))) volume 0 L :=
    (hf1_int.mul_continuousOn (by fun_prop : Continuous fun x : ℝ ↦
      Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L - x))).continuousOn).const_mul a
  have hint2 : IntervalIntegrable (fun x : ℝ ↦
      b * (f₂ x * Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L - x)))) volume 0 L :=
    (hf2_int.mul_continuousOn (by fun_prop : Continuous fun x : ℝ ↦
      Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L - x))).continuousOn).const_mul b
  have hfun : (fun x : ℝ ↦
      (a * f₁ x + b * f₂ x) * Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L - x))) =
      (fun x : ℝ ↦
        a * (f₁ x * Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L - x))) +
        b * (f₂ x * Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L - x)))) := by
    ext x; ring
  rw [hfun, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- Polarized Parseval identity on `(0, L)`: for `f₁, f₂ ∈ L²(0, L)`,
`∑' n, conj (fourierSineCoeff L f₁ (n + 1)) * fourierSineCoeff L f₂ (n + 1) =
  (2 / L) * ∫ x in (0)..L, conj (f₁ x) * f₂ x`. -/
theorem tsum_conj_mul_fourierSineCoeff {L : ℝ} (hL : 0 < L) {f₁ f₂ : ℝ → ℂ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioc 0 L)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioc 0 L))) :
    ∑' n : ℕ, conj (fourierSineCoeff L f₁ (n + 1)) * fourierSineCoeff L f₂ (n + 1) =
      (2 / (L : ℂ)) * ∫ x in (0 : ℝ)..L, conj (f₁ x) * f₂ x := by
  have hp1 : MemLp (fun x ↦ f₁ x + f₂ x) 2 (volume.restrict (Ioc 0 L)) := hf₁.add hf₂
  have hm1 : MemLp (fun x ↦ f₁ x - f₂ x) 2 (volume.restrict (Ioc 0 L)) := hf₁.sub hf₂
  have hp2 : MemLp (fun x ↦ f₁ x + Complex.I * f₂ x) 2 (volume.restrict (Ioc 0 L)) :=
    hf₁.add (hf₂.const_mul Complex.I)
  have hm2 : MemLp (fun x ↦ f₁ x - Complex.I * f₂ x) 2 (volume.restrict (Ioc 0 L)) :=
    hf₁.sub (hf₂.const_mul Complex.I)
  have hs1 := summable_norm_sq_fourierSineCoeff hL hp1
  have hs2 := summable_norm_sq_fourierSineCoeff hL hm1
  have hs3 := summable_norm_sq_fourierSineCoeff hL hp2
  have hs4 := summable_norm_sq_fourierSineCoeff hL hm2
  have hof1 :
      ((∑' n : ℕ, ‖fourierSineCoeff L (fun x ↦ f₁ x + f₂ x) (n + 1)‖ ^ 2 : ℝ) : ℂ) =
      ∑' n : ℕ, ((‖fourierSineCoeff L (fun x ↦ f₁ x + f₂ x) (n + 1)‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.map_tsum hs1
  have hof2 :
      ((∑' n : ℕ, ‖fourierSineCoeff L (fun x ↦ f₁ x - f₂ x) (n + 1)‖ ^ 2 : ℝ) : ℂ) =
      ∑' n : ℕ, ((‖fourierSineCoeff L (fun x ↦ f₁ x - f₂ x) (n + 1)‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.map_tsum hs2
  have hof3 :
      ((∑' n : ℕ,
        ‖fourierSineCoeff L (fun x ↦ f₁ x + Complex.I * f₂ x) (n + 1)‖ ^ 2 : ℝ) : ℂ) =
      ∑' n : ℕ,
        ((‖fourierSineCoeff L (fun x ↦ f₁ x + Complex.I * f₂ x) (n + 1)‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.map_tsum hs3
  have hof4 :
      ((∑' n : ℕ,
        ‖fourierSineCoeff L (fun x ↦ f₁ x - Complex.I * f₂ x) (n + 1)‖ ^ 2 : ℝ) : ℂ) =
      ∑' n : ℕ,
        ((‖fourierSineCoeff L (fun x ↦ f₁ x - Complex.I * f₂ x) (n + 1)‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.map_tsum hs4
  have hsum_pol :
      (4 : ℂ) * ∑' n : ℕ, conj (fourierSineCoeff L f₁ (n + 1)) * fourierSineCoeff L f₂ (n + 1) =
      ((∑' n : ℕ, ‖fourierSineCoeff L (fun x ↦ f₁ x + f₂ x) (n + 1)‖ ^ 2 : ℝ) : ℂ) -
      ((∑' n : ℕ, ‖fourierSineCoeff L (fun x ↦ f₁ x - f₂ x) (n + 1)‖ ^ 2 : ℝ) : ℂ) -
      Complex.I *
        (((∑' n : ℕ,
            ‖fourierSineCoeff L (fun x ↦ f₁ x + Complex.I * f₂ x) (n + 1)‖ ^ 2 : ℝ) : ℂ) -
         ((∑' n : ℕ,
            ‖fourierSineCoeff L (fun x ↦ f₁ x - Complex.I * f₂ x) (n + 1)‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← tsum_mul_left, hof1, hof2, hof3, hof4]
    have hsum1 := Complex.ofRealCLM.summable hs1
    have hsum2 := Complex.ofRealCLM.summable hs2
    have hsum3 := Complex.ofRealCLM.summable hs3
    have hsum4 := Complex.ofRealCLM.summable hs4
    simp only [Complex.ofRealCLM_apply] at hsum1 hsum2 hsum3 hsum4
    rw [← hsum1.tsum_sub hsum2, ← hsum3.tsum_sub hsum4,
      ← (hsum3.sub hsum4).tsum_mul_left Complex.I,
      ← (hsum1.sub hsum2).tsum_sub ((hsum3.sub hsum4).mul_left Complex.I)]
    refine tsum_congr fun n ↦ ?_
    have hc_p1 : fourierSineCoeff L (fun x ↦ f₁ x + f₂ x) (n + 1) =
        fourierSineCoeff L f₁ (n + 1) + fourierSineCoeff L f₂ (n + 1) := by
      simpa using fourierSineCoeff_linear hL 1 1 hf₁ hf₂ n
    have hc_m1 : fourierSineCoeff L (fun x ↦ f₁ x - f₂ x) (n + 1) =
        fourierSineCoeff L f₁ (n + 1) - fourierSineCoeff L f₂ (n + 1) := by
      simpa [sub_eq_add_neg] using fourierSineCoeff_linear hL 1 (-1) hf₁ hf₂ n
    have hc_p2 : fourierSineCoeff L (fun x ↦ f₁ x + Complex.I * f₂ x) (n + 1) =
        fourierSineCoeff L f₁ (n + 1) + Complex.I * fourierSineCoeff L f₂ (n + 1) := by
      simpa using fourierSineCoeff_linear hL 1 Complex.I hf₁ hf₂ n
    have hc_m2 : fourierSineCoeff L (fun x ↦ f₁ x - Complex.I * f₂ x) (n + 1) =
        fourierSineCoeff L f₁ (n + 1) - Complex.I * fourierSineCoeff L f₂ (n + 1) := by
      simpa [sub_eq_add_neg] using fourierSineCoeff_linear hL 1 (-Complex.I) hf₁ hf₂ n
    rw [hc_p1, hc_m1, hc_p2, hc_m2, complex_polarization_identity]
  rw [tsum_sq_fourierSineCoeff hL hp1, tsum_sq_fourierSineCoeff hL hm1,
    tsum_sq_fourierSineCoeff hL hp2, tsum_sq_fourierSineCoeff hL hm2] at hsum_pol
  have hint_pol : (4 : ℂ) * ((2 / (L : ℂ)) * ∫ x in (0 : ℝ)..L, conj (f₁ x) * f₂ x) =
      (((2 / L) * ∫ x in (0 : ℝ)..L, ‖f₁ x + f₂ x‖ ^ 2 : ℝ) : ℂ) -
      (((2 / L) * ∫ x in (0 : ℝ)..L, ‖f₁ x - f₂ x‖ ^ 2 : ℝ) : ℂ) -
      Complex.I *
        ((((2 / L) * ∫ x in (0 : ℝ)..L, ‖f₁ x + Complex.I * f₂ x‖ ^ 2 : ℝ) : ℂ) -
         (((2 / L) * ∫ x in (0 : ℝ)..L, ‖f₁ x - Complex.I * f₂ x‖ ^ 2 : ℝ) : ℂ)) := by
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ ((‖f₁ x + f₂ x‖ ^ 2 : ℝ) : ℂ)) volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
      have hr : Integrable (fun x ↦ ‖f₁ x + f₂ x‖ ^ 2) (volume.restrict (Ioc 0 L)) :=
        (hp1.integrable_norm_rpow (by norm_num) (by norm_num)).congr
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ by simp)
      exact Complex.ofRealCLM.integrable_comp hr
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ ((‖f₁ x - f₂ x‖ ^ 2 : ℝ) : ℂ)) volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
      have hr : Integrable (fun x ↦ ‖f₁ x - f₂ x‖ ^ 2) (volume.restrict (Ioc 0 L)) :=
        (hm1.integrable_norm_rpow (by norm_num) (by norm_num)).congr
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ by simp)
      exact Complex.ofRealCLM.integrable_comp hr
    have hi3 : IntervalIntegrable
        (fun x : ℝ ↦ ((‖f₁ x + Complex.I * f₂ x‖ ^ 2 : ℝ) : ℂ)) volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
      have hr : Integrable (fun x ↦ ‖f₁ x + Complex.I * f₂ x‖ ^ 2) (volume.restrict (Ioc 0 L)) :=
        (hp2.integrable_norm_rpow (by norm_num) (by norm_num)).congr
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ by simp)
      exact Complex.ofRealCLM.integrable_comp hr
    have hi4 : IntervalIntegrable
        (fun x : ℝ ↦ ((‖f₁ x - Complex.I * f₂ x‖ ^ 2 : ℝ) : ℂ)) volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
      have hr : Integrable (fun x ↦ ‖f₁ x - Complex.I * f₂ x‖ ^ 2) (volume.restrict (Ioc 0 L)) :=
        (hm2.integrable_norm_rpow (by norm_num) (by norm_num)).congr
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ by simp)
      exact Complex.ofRealCLM.integrable_comp hr
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      ← intervalIntegral.integral_ofReal]
    have hfactor : ∀ a b c d : ℂ,
        ((2 / (L : ℂ)) * a - (2 / (L : ℂ)) * b) -
          Complex.I * ((2 / (L : ℂ)) * c - (2 / (L : ℂ)) * d) =
        (2 / (L : ℂ)) * ((a - b) - Complex.I * (c - d)) := fun a b c d ↦ by ring
    rw [hfactor, ← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_sub hi3 hi4,
      ← intervalIntegral.integral_const_mul Complex.I,
      ← intervalIntegral.integral_sub (hi1.sub hi2) ((hi3.sub hi4).const_mul Complex.I)]
    have hmul_lhs : (4 : ℂ) * ((2 / (L : ℂ)) * ∫ x in (0 : ℝ)..L, conj (f₁ x) * f₂ x) =
        (2 / (L : ℂ)) * ∫ x in (0 : ℝ)..L, (4 : ℂ) * (conj (f₁ x) * f₂ x) := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [hmul_lhs]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    exact complex_polarization_identity (f₁ x) (f₂ x)
  rw [← hint_pol] at hsum_pol
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hsum_pol

private lemma complex_cos_nat_mul_pi (n : ℕ) :
    Complex.cos ((n : ℂ) * Real.pi) = (-1 : ℂ) ^ n := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
  norm_cast

private lemma integral_sin_mul_sin_eq {L : ℝ} (hL : 0 < L) (n : ℕ) (z : ℂ)
    (hz : z ^ 2 ≠ (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2) :
    ∫ x in (0 : ℝ)..L,
      Complex.sin (((n + 1 : ℕ) : ℂ) * Real.pi * x / L) * Complex.sin (z * x) =
      ((-1 : ℂ) ^ (n + 1) * (((n + 1 : ℕ) : ℂ) * Real.pi / L) * Complex.sin (z * L)) /
        (z ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2) := by
  let a : ℂ := ((n + 1 : ℕ) : ℂ) * Real.pi / L
  let F : ℝ → ℂ := fun x ↦
    (a * Complex.cos (a * x) * Complex.sin (z * x) -
      z * Complex.sin (a * x) * Complex.cos (z * x)) / (z ^ 2 - a ^ 2)
  have hsub : z ^ 2 - a ^ 2 ≠ 0 := sub_ne_zero.mpr hz
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) L,
      HasDerivAt F (Complex.sin (a * x) * Complex.sin (z * x)) x := by
    intro x _
    have hax : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ)) a x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a
    have hzx : HasDerivAt (fun t : ℝ ↦ z * (t : ℂ)) z x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul z
    have hcos_a : HasDerivAt (fun t : ℝ ↦ Complex.cos (a * t)) (-Complex.sin (a * x) * a) x := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_cos (a * x)).comp x hax
    have hsin_a : HasDerivAt (fun t : ℝ ↦ Complex.sin (a * t)) (Complex.cos (a * x) * a) x := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_sin (a * x)).comp x hax
    have hcos_z : HasDerivAt (fun t : ℝ ↦ Complex.cos (z * t)) (-Complex.sin (z * x) * z) x := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_cos (z * x)).comp x hzx
    have hsin_z : HasDerivAt (fun t : ℝ ↦ Complex.sin (z * t)) (Complex.cos (z * x) * z) x := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_sin (z * x)).comp x hzx
    have hnum := ((hcos_a.const_mul a).mul hsin_z).sub ((hsin_a.const_mul z).mul hcos_z)
    convert hnum.div_const (z ^ 2 - a ^ 2) using 1
    field_simp [hsub]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.sin (a * x) * Complex.sin (z * x))
      volume 0 L :=
    (by fun_prop : Continuous fun x : ℝ ↦
      Complex.sin (a * x) * Complex.sin (z * x)).intervalIntegrable 0 L
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  have harg : ∀ x : ℝ, ((n + 1 : ℕ) : ℂ) * Real.pi * x / L = a * x := by
    intro x; simp only [a]; ring
  simp_rw [harg]
  rw [hftc]
  have hF0 : F 0 = 0 := by simp [F]
  have haL : a * (L : ℂ) = ((n + 1 : ℕ) : ℂ) * Real.pi := by
    simp only [a]
    have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    field_simp [hL']
  have hsin_aL : Complex.sin (a * (L : ℂ)) = 0 := by
    rw [haL, Complex.sin_nat_mul_pi]
  have hcos_aL : Complex.cos (a * (L : ℂ)) = (-1 : ℂ) ^ (n + 1) := by
    rw [haL, complex_cos_nat_mul_pi]
  simp only [F, hF0, sub_zero, hsin_aL, hcos_aL, mul_zero, zero_mul]
  simp only [a]
  field_simp [hsub]

/-- Cardinal-sine expansion of the finite Fourier-sine transform on `(0, L)`: for `f ∈ L²(0, L)`
and `z ∈ ℂ` away from the poles `±(n + 1)π / L`,
`∫_0^L f(x) sin(z(L - x)) dx = sin(z L) ∑' n, (-1)^{n+1} ((n+1)π / L) fourierSineCoeff L f (n+1) /
(z^2 - ((n+1)π / L)^2)`. -/
theorem integral_mul_sin_sub_eq_tsum {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (z : ℂ)
    (hz : ∀ n : ℕ, z ^ 2 ≠ (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2) :
    ∫ x in (0 : ℝ)..L, f x * Complex.sin (z * (L - x)) =
      Complex.sin (z * L) * ∑' n : ℕ,
        ((-1 : ℂ) ^ (n + 1) * (((n + 1 : ℕ) : ℂ) * Real.pi / L) *
          fourierSineCoeff L f (n + 1)) /
          (z ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2) := by
  let g₁ : ℝ → ℂ := fun x ↦ conj (Complex.sin (z * (L - x)))
  have hg₁ : MemLp g₁ 2 (volume.restrict (Ioc 0 L)) :=
    memLp_two_of_continuous_on_Ioc (by fun_prop)
  have hpol := tsum_conj_mul_fourierSineCoeff hL hg₁ hf
  have hlhs_eq : (2 / (L : ℂ)) * ∫ x in (0 : ℝ)..L, conj (g₁ x) * f x =
      (2 / (L : ℂ)) * ∫ x in (0 : ℝ)..L, f x * Complex.sin (z * (L - x)) := by
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [g₁, mul_comm]
  rw [hlhs_eq] at hpol
  have hcoeff_g₁ : ∀ n : ℕ, conj (fourierSineCoeff L g₁ (n + 1)) =
      (2 / (L : ℂ)) *
        (((-1 : ℂ) ^ (n + 1) * (((n + 1 : ℕ) : ℂ) * Real.pi / L) * Complex.sin (z * L)) /
          (z ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2)) := by
    intro n
    simp only [fourierSineCoeff_eq_integral, g₁, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal]
    have hint_g : IntervalIntegrable (fun x : ℝ ↦
        conj (Complex.sin (z * (L - x))) *
          Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L - x))) volume 0 L :=
      (by fun_prop : Continuous fun x : ℝ ↦
        conj (Complex.sin (z * (L - x))) *
          Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L - x))).intervalIntegrable 0 L
    have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_g
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
    rw [← hcomm]
    have hcongr : ∫ x in (0 : ℝ)..L,
        conj (conj (Complex.sin (z * (L - x))) *
          Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L - x))) =
        ∫ t in (0 : ℝ)..L,
          Complex.sin (((n + 1 : ℕ) : ℂ) * Real.pi * t / L) * Complex.sin (z * t) := by
      have hsub := integral_comp_sub_left
        (fun t : ℝ ↦ Complex.sin (((n + 1 : ℕ) : ℂ) * Real.pi * t / L) * Complex.sin (z * t))
        L (a := 0) (b := L)
      rw [sub_self, sub_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [map_mul, Complex.conj_conj]
      have hreal_sin : conj (Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L - x))) =
          Complex.sin (((n + 1 : ℕ) : ℂ) * Real.pi * (L - x) / L) := by
        have harg : (((n + 1 : ℕ) : ℂ) * Real.pi / L) * (L - x) =
            (((((n + 1 : ℕ) : ℝ) * Real.pi / L) * (L - x) : ℝ) : ℂ) := by push_cast; ring
        rw [harg, ← Complex.ofReal_sin, Complex.conj_ofReal, Complex.ofReal_sin]
        congr 1; push_cast; ring
      rw [hreal_sin]
      push_cast
      rw [mul_comm]
    rw [hcongr, integral_sin_mul_sin_eq hL n z (hz n)]
  have hterm : ∀ n : ℕ,
      conj (fourierSineCoeff L g₁ (n + 1)) * fourierSineCoeff L f (n + 1) =
      (2 / (L : ℂ)) * (Complex.sin (z * L) *
        (((-1 : ℂ) ^ (n + 1) * (((n + 1 : ℕ) : ℂ) * Real.pi / L) *
          fourierSineCoeff L f (n + 1)) /
          (z ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2))) := by
    intro n
    rw [hcoeff_g₁ n]
    ring
  simp_rw [hterm, tsum_mul_left] at hpol
  have h2L : (2 / (L : ℂ)) ≠ 0 :=
    div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hL.ne')
  exact mul_left_cancel₀ h2L hpol.symm

/-- Rescaled cardinal-sine expansion on `(0, π)`:
`(L / π) ∫_0^π f((L / π)(π - y)) sin((z * L / π) y) dy` equals the cardinal-sine series of
`fourierSineCoeff L f`. -/
theorem integral_rescaled_sin_eq_tsum {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) (z : ℂ)
    (hz : ∀ n : ℕ, z ^ 2 ≠ (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2) :
    ((L / Real.pi : ℝ) : ℂ) *
        ∫ y in (0 : ℝ)..Real.pi,
          f ((L / Real.pi) * (Real.pi - y)) * Complex.sin ((z * L / Real.pi) * y) =
      Complex.sin (z * L) * ∑' n : ℕ,
        ((-1 : ℂ) ^ (n + 1) * (((n + 1 : ℕ) : ℂ) * Real.pi / L) *
          fourierSineCoeff L f (n + 1)) /
          (z ^ 2 - (((n + 1 : ℕ) : ℂ) * Real.pi / L) ^ 2) := by
  rw [← integral_mul_sin_sub_eq_tsum hL hf z hz]
  let c : ℝ := L / Real.pi
  have hc : 0 < c := div_pos hL Real.pi_pos
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hsub := integral_comp_mul_left
    (fun t : ℝ ↦ f (L - t) * Complex.sin (z * t)) hc.ne' (a := 0) (b := Real.pi)
  have hc0 : c * 0 = 0 := mul_zero c
  have hcpi : c * Real.pi = L := div_mul_cancel₀ L Real.pi_pos.ne'
  rw [hc0, hcpi, Complex.real_smul, Complex.ofReal_inv] at hsub
  have hleft_eq : ∫ y in (0 : ℝ)..Real.pi,
      f ((L / Real.pi) * (Real.pi - y)) * Complex.sin ((z * L / Real.pi) * y) =
      ∫ y in (0 : ℝ)..Real.pi, f (L - c * y) * Complex.sin (z * (c * y)) := by
    refine integral_congr fun y _ ↦ ?_
    have h1 : (L / Real.pi) * (Real.pi - y) = L - c * y := by
      simp only [c]; field_simp [Real.pi_pos.ne']
    have h2 : (z * L / Real.pi) * (y : ℂ) = z * (c * y) := by
      simp only [c, Complex.ofReal_div]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']
    rw [h1, h2]
  rw [hleft_eq]
  change (c : ℂ) * ∫ y in (0 : ℝ)..Real.pi, f (L - c * y) * Complex.sin (z * (c * y)) = _
  have hmul := congrArg (fun w : ℂ ↦ (c : ℂ) * w) hsub
  simp only [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul] at hmul
  push_cast at hmul
  rw [hmul]
  simpa [sub_sub_cancel, mul_comm] using
    integral_comp_sub_left (fun x : ℝ ↦ f x * Complex.sin (z * (L - x))) L (a := 0) (b := L)

end

end MeasureTheory
