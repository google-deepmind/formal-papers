/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NormedSpace.LpOrthogonality

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quadratic Pythagorean Inequalities in $L^p(\mu)$

This module establishes the sharp quadratic Pythagorean (weak parallelogram) inequalities of
Bynum, Ball--Carlen--Lieb, and Cheng--Ross in complex Lebesgue spaces $L^p(\mu)$ for
$1 < p < \infty$:

1. **Upper quadratic Pythagorean inequality (`2 ≤ p < ∞`)**:
   `MeasureTheory.Lp.norm_add_sq_le_of_isBirkhoffOrthogonal` proves
   `‖f + g‖ ^ 2 ≤ ‖f‖ ^ 2 + (p.toReal - 1) * ‖g‖ ^ 2` whenever
   `NormedSpace.IsBirkhoffOrthogonal ℂ f g`.
2. **Lower quadratic Pythagorean inequality (`1 < p ≤ 2`)**:
   `MeasureTheory.Lp.norm_add_sq_ge_of_isBirkhoffOrthogonal` proves
   `‖f‖ ^ 2 + (p.toReal - 1) * ‖g‖ ^ 2 ≤ ‖f + g‖ ^ 2` whenever
   `NormedSpace.IsBirkhoffOrthogonal ℂ f g`.
3. **Hilbert-space Pythagorean identity (`p = 2`)**:
   `MeasureTheory.Lp.norm_add_sq_eq_of_isBirkhoffOrthogonal_two` combines both estimates at $p = 2$
   to obtain `‖f + g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2`.

## Main declarations

- `MeasureTheory.Lp.norm_add_sq_le_of_isBirkhoffOrthogonal`: upper quadratic Pythagorean
  inequality for $2 \le p < \infty$.
- `MeasureTheory.Lp.norm_add_sq_ge_of_isBirkhoffOrthogonal`: lower quadratic Pythagorean
  inequality for $1 < p \le 2$.
- `MeasureTheory.Lp.norm_add_sq_eq_of_isBirkhoffOrthogonal_two`: Hilbert Pythagorean identity
  at $p = 2$.

## References

* Raymond Centner, Raymond Cheng, Christopher Felder, *Optimal Polynomial Approximants in
  $H^p$*, arXiv:2305.16068 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal

namespace MeasureTheory.Lp

/-! ### Section 1: Smooth Regularized Kernel Derivatives and Pointwise Bounds -/

section SmoothKernel

private noncomputable def regSq (ε : ℝ) (a b : ℂ) (t : ℝ) : ℝ :=
  ‖a + (t : ℂ) * b‖ ^ 2 + ε ^ 2

private noncomputable def regDeriv1 (ε q : ℝ) (a b : ℂ) (t : ℝ) : ℝ :=
  q * (regSq ε a b t) ^ (q / 2 - 1) * Complex.re (star (a + (t : ℂ) * b) * b)

private noncomputable def regDeriv2 (ε q : ℝ) (a b : ℂ) (t : ℝ) : ℝ :=
  q * (regSq ε a b t) ^ (q / 2 - 2) *
    ((q - 2) * (Complex.re (star (a + (t : ℂ) * b) * b)) ^ 2 + regSq ε a b t * ‖b‖ ^ 2)

private lemma regSq_pos {ε : ℝ} (hε : 0 < ε) (a b : ℂ) (t : ℝ) : 0 < regSq ε a b t := by
  dsimp [regSq]
  positivity

private lemma sq_le_regSq (ε : ℝ) (a b : ℂ) (t : ℝ) :
    ε ^ 2 ≤ regSq ε a b t := by
  dsimp [regSq]
  linarith [sq_nonneg ‖a + (t : ℂ) * b‖]

private lemma re_star_mul_sq_le (ε : ℝ) (a b : ℂ) (t : ℝ) :
    (Complex.re (star (a + (t : ℂ) * b) * b)) ^ 2 ≤ regSq ε a b t * ‖b‖ ^ 2 := by
  calc (Complex.re (star (a + (t : ℂ) * b) * b)) ^ 2
      = |Complex.re (star (a + (t : ℂ) * b) * b)| ^ 2 := (sq_abs _).symm
    _ ≤ ‖star (a + (t : ℂ) * b) * b‖ ^ 2 := by
        gcongr; exact Complex.abs_re_le_norm _
    _ = ‖a + (t : ℂ) * b‖ ^ 2 * ‖b‖ ^ 2 := by
        rw [norm_mul, Complex.star_def, Complex.norm_conj, mul_pow]
    _ ≤ regSq ε a b t * ‖b‖ ^ 2 := by
        dsimp [regSq]; gcongr; linarith [sq_nonneg ε]

private lemma norm_add_smul_le {M : ℝ} {a b : ℂ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    {t : ℝ} (ht : |t| ≤ 2) : ‖a + (t : ℂ) * b‖ ≤ 3 * M := by
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  calc ‖a + (t : ℂ) * b‖ ≤ ‖a‖ + ‖(t : ℂ) * b‖ := norm_add_le _ _
    _ = ‖a‖ + |t| * ‖b‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ M + 2 * M := by gcongr
    _ = 3 * M := by ring

private lemma abs_re_star_mul_le {M : ℝ} {a b : ℂ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    {t : ℝ} (ht : |t| ≤ 2) :
    |Complex.re (star (a + (t : ℂ) * b) * b)| ≤ 3 * M ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  have hnorm := norm_add_smul_le ha hb ht
  calc |Complex.re (star (a + (t : ℂ) * b) * b)|
      ≤ ‖star (a + (t : ℂ) * b) * b‖ := Complex.abs_re_le_norm _
    _ = ‖a + (t : ℂ) * b‖ * ‖b‖ := by rw [norm_mul, Complex.star_def, Complex.norm_conj]
    _ ≤ (3 * M) * M := by gcongr
    _ = 3 * M ^ 2 := by ring

private lemma hasDerivAt_regSq (ε : ℝ) (a b : ℂ) (t : ℝ) :
    HasDerivAt (regSq ε a b) (2 * Complex.re (star (a + (t : ℂ) * b) * b)) t := by
  set z : ℝ → ℂ := fun s ↦ a + (s : ℂ) * b
  have hz_deriv : HasDerivAt z b t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa [z] using (h1.mul_const b).const_add a
  have hre : HasDerivAt (fun s : ℝ ↦ (z s).re) b.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz_deriv
  have him : HasDerivAt (fun s : ℝ ↦ (z s).im) b.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz_deriv
  have hsq : HasDerivAt (fun s : ℝ ↦ ‖z s‖ ^ 2) (2 * Complex.re (star (z t) * b)) t := by
    convert (hre.mul hre).add (him.mul him) using 1
    · funext s
      simp only [Pi.add_apply]
      rw [Complex.sq_norm, Complex.normSq_apply]
      rfl
    · simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re]
      ring
  exact hsq.add_const (ε ^ 2)

private lemma hasDerivAt_regSq_rpow {ε : ℝ} (hε : 0 < ε) (q : ℝ) (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (regSq ε a b s) ^ (q / 2)) (regDeriv1 ε q a b t) t := by
  have hpos := regSq_pos hε a b t
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (q / 2))
      ((q / 2) * (regSq ε a b t) ^ (q / 2 - 1)) (regSq ε a b t) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  convert hrpow.comp t (hasDerivAt_regSq ε a b t) using 1
  · funext s; rfl
  · dsimp [regDeriv1]; ring

private lemma hasDerivAt_re_star_mul (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.re (star (a + (s : ℂ) * b) * b)) (‖b‖ ^ 2) t := by
  have hlin : (fun s : ℝ ↦ Complex.re (star (a + (s : ℂ) * b) * b)) =
      fun s : ℝ ↦ Complex.re (star a * b) + s * ‖b‖ ^ 2 := by
    funext s
    have h1 : star (a + (s : ℂ) * b) * b =
        star a * b + (s : ℂ) * ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, add_mul]
      rw [mul_assoc (s : ℂ), Complex.conj_mul', Complex.ofReal_pow]
    rw [h1, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [hlin]
  simpa using ((hasDerivAt_id' t).mul_const (‖b‖ ^ 2)).const_add (Complex.re (star a * b))

private lemma hasDerivAt_regDeriv1 {ε : ℝ} (hε : 0 < ε) (q : ℝ) (a b : ℂ) (t : ℝ) :
    HasDerivAt (regDeriv1 ε q a b) (regDeriv2 ε q a b t) t := by
  have hpos := regSq_pos hε a b t
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (q / 2 - 1))
      ((q / 2 - 1) * (regSq ε a b t) ^ (q / 2 - 1 - 1)) (regSq ε a b t) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hfac1 : HasDerivAt (fun s : ℝ ↦ (regSq ε a b s) ^ (q / 2 - 1))
      ((q / 2 - 1) * (regSq ε a b t) ^ (q / 2 - 2) *
        (2 * Complex.re (star (a + (t : ℂ) * b) * b))) t := by
    convert hrpow.comp t (hasDerivAt_regSq ε a b t) using 1
    · funext s; rfl
    · ring_nf
  have hprod := (hfac1.mul (hasDerivAt_re_star_mul a b t)).const_mul q
  convert hprod using 1
  · funext y; dsimp [regDeriv1]; ring
  · dsimp [regDeriv2]
    have hsplit : (regSq ε a b t) ^ (q / 2 - 1) =
        (regSq ε a b t) ^ (q / 2 - 2) * regSq ε a b t := by
      rw [← Real.rpow_add_one hpos.ne']
      congr 1; ring
    rw [hsplit]
    ring

private lemma regDeriv2_le_of_two_le {ε q : ℝ} (hε : 0 < ε) (hq : 2 ≤ q)
    (a b : ℂ) (t : ℝ) :
    regDeriv2 ε q a b t ≤ q * (q - 1) * (regSq ε a b t) ^ (q / 2 - 1) * ‖b‖ ^ 2 := by
  have hpos := regSq_pos hε a b t
  have hq0 : 0 ≤ q := by linarith
  have hre_sq := re_star_mul_sq_le (ε := ε) a b t
  have hbr : (q - 2) * (Complex.re (star (a + (t : ℂ) * b) * b)) ^ 2 +
      regSq ε a b t * ‖b‖ ^ 2 ≤ (q - 1) * (regSq ε a b t * ‖b‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hre_sq (sub_nonneg.mpr hq)
    linarith
  have hsplit : (regSq ε a b t) ^ (q / 2 - 1) =
      (regSq ε a b t) ^ (q / 2 - 2) * regSq ε a b t := by
    rw [← Real.rpow_add_one hpos.ne']
    congr 1; ring
  dsimp [regDeriv2]
  calc q * (regSq ε a b t) ^ (q / 2 - 2) *
        ((q - 2) * (Complex.re (star (a + (t : ℂ) * b) * b)) ^ 2 + regSq ε a b t * ‖b‖ ^ 2)
      ≤ q * (regSq ε a b t) ^ (q / 2 - 2) * ((q - 1) * (regSq ε a b t * ‖b‖ ^ 2)) := by
        gcongr
    _ = q * (q - 1) * ((regSq ε a b t) ^ (q / 2 - 2) * regSq ε a b t) * ‖b‖ ^ 2 := by ring
    _ = q * (q - 1) * (regSq ε a b t) ^ (q / 2 - 1) * ‖b‖ ^ 2 := by rw [← hsplit]

private lemma regDeriv2_ge_of_le_two {ε q : ℝ} (hε : 0 < ε) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (a b : ℂ) (t : ℝ) :
    q * (q - 1) * (regSq ε a b t) ^ (q / 2 - 1) * ‖b‖ ^ 2 ≤ regDeriv2 ε q a b t := by
  have hpos := regSq_pos hε a b t
  have hq0 : 0 ≤ q := by linarith
  have hre_sq := re_star_mul_sq_le (ε := ε) a b t
  have hbr : (q - 1) * (regSq ε a b t * ‖b‖ ^ 2) ≤
      (q - 2) * (Complex.re (star (a + (t : ℂ) * b) * b)) ^ 2 + regSq ε a b t * ‖b‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonpos_left hre_sq (sub_nonpos.mpr hq2)
    linarith
  have hsplit : (regSq ε a b t) ^ (q / 2 - 1) =
      (regSq ε a b t) ^ (q / 2 - 2) * regSq ε a b t := by
    rw [← Real.rpow_add_one hpos.ne']
    congr 1; ring
  dsimp [regDeriv2]
  calc q * (q - 1) * (regSq ε a b t) ^ (q / 2 - 1) * ‖b‖ ^ 2
      = q * (regSq ε a b t) ^ (q / 2 - 2) * ((q - 1) * (regSq ε a b t * ‖b‖ ^ 2)) := by
        rw [hsplit]; ring
    _ ≤ q * (regSq ε a b t) ^ (q / 2 - 2) *
          ((q - 2) * (Complex.re (star (a + (t : ℂ) * b) * b)) ^ 2 + regSq ε a b t * ‖b‖ ^ 2) := by
        gcongr

private noncomputable def regBoundConst (ε r M : ℝ) : ℝ :=
  max ((ε ^ 2) ^ r) (((3 * M) ^ 2 + 1) ^ r)

private lemma regSq_le_upper {ε M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a b : ℂ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) {t : ℝ} (ht : |t| ≤ 2) :
    regSq ε a b t ≤ (3 * M) ^ 2 + 1 := by
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  have hnorm := norm_add_smul_le ha hb ht
  dsimp [regSq]
  have hsq1 : ‖a + (t : ℂ) * b‖ ^ 2 ≤ (3 * M) ^ 2 := by gcongr
  have hsq2 : ε ^ 2 ≤ 1 := by nlinarith
  linarith

private lemma regSq_rpow_le_bound {ε r M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a b : ℂ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) {t : ℝ} (ht : |t| ≤ 2) :
    (regSq ε a b t) ^ r ≤ regBoundConst ε r M := by
  have hlo : ε ^ 2 ≤ regSq ε a b t := sq_le_regSq ε a b t
  have hhi := regSq_le_upper hε0 hε1 ha hb ht
  rcases le_or_gt 0 r with hr | hr
  · exact (Real.rpow_le_rpow (regSq_pos hε0 a b t).le hhi hr).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε0) hlo hr.le).trans (le_max_left _ _)

private lemma abs_regDeriv1_le {ε q M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq : 0 < q)
    {a b : ℂ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) {t : ℝ} (ht : |t| ≤ 2) :
    |regDeriv1 ε q a b t| ≤ q * regBoundConst ε (q / 2 - 1) M * (3 * M ^ 2) := by
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  have hre := abs_re_star_mul_le ha hb ht
  dsimp [regDeriv1]
  rw [abs_mul, abs_mul, abs_of_nonneg hq.le,
    abs_of_nonneg (Real.rpow_nonneg (regSq_pos hε0 a b t).le _)]
  have h1 := regSq_rpow_le_bound (r := q / 2 - 1) hε0 hε1 ha hb ht
  have h2 : 0 ≤ regBoundConst ε (q / 2 - 1) M :=
    (Real.rpow_nonneg (regSq_pos hε0 a b t).le _).trans h1
  calc q * (regSq ε a b t) ^ (q / 2 - 1) * |Complex.re (star (a + (t : ℂ) * b) * b)|
      ≤ q * regBoundConst ε (q / 2 - 1) M * (3 * M ^ 2) := by gcongr

private lemma abs_regDeriv2_le {ε q M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq : 1 < q)
    {a b : ℂ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) {t : ℝ} (ht : |t| ≤ 2) :
    |regDeriv2 ε q a b t| ≤
      q * regBoundConst ε (q / 2 - 2) M *
        (|q - 2| * (3 * M ^ 2) ^ 2 + ((3 * M) ^ 2 + 1) * M ^ 2) := by
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  have hre := abs_re_star_mul_le ha hb ht
  have hsq := regSq_le_upper hε0 hε1 ha hb ht
  have hbr : |(q - 2) * (Complex.re (star (a + (t : ℂ) * b) * b)) ^ 2 +
      regSq ε a b t * ‖b‖ ^ 2| ≤ |q - 2| * (3 * M ^ 2) ^ 2 + ((3 * M) ^ 2 + 1) * M ^ 2 := by
    calc |(q - 2) * (Complex.re (star (a + (t : ℂ) * b) * b)) ^ 2 + regSq ε a b t * ‖b‖ ^ 2|
        ≤ |(q - 2) * (Complex.re (star (a + (t : ℂ) * b) * b)) ^ 2| +
            |regSq ε a b t * ‖b‖ ^ 2| := abs_add_le _ _
      _ = |q - 2| * |Complex.re (star (a + (t : ℂ) * b) * b)| ^ 2 +
            regSq ε a b t * ‖b‖ ^ 2 := by
          rw [abs_mul, abs_pow, abs_mul, abs_of_nonneg (regSq_pos hε0 a b t).le,
            abs_of_nonneg (sq_nonneg ‖b‖)]
      _ ≤ |q - 2| * (3 * M ^ 2) ^ 2 + ((3 * M) ^ 2 + 1) * M ^ 2 := by gcongr
  dsimp [regDeriv2]
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ q),
    abs_of_nonneg (Real.rpow_nonneg (regSq_pos hε0 a b t).le _)]
  have h1 := regSq_rpow_le_bound (r := q / 2 - 2) hε0 hε1 ha hb ht
  have h2 : 0 ≤ regBoundConst ε (q / 2 - 2) M :=
    (Real.rpow_nonneg (regSq_pos hε0 a b t).le _).trans h1
  calc q * (regSq ε a b t) ^ (q / 2 - 2) *
        |(q - 2) * (Complex.re (star (a + (t : ℂ) * b) * b)) ^ 2 + regSq ε a b t * ‖b‖ ^ 2|
      ≤ q * regBoundConst ε (q / 2 - 2) M *
          (|q - 2| * (3 * M ^ 2) ^ 2 + ((3 * M) ^ 2 + 1) * M ^ 2) := by gcongr

end SmoothKernel

/-! ### Section 2: Integral Hölder and Reverse Hölder Estimates -/

section IntegralHolder

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]

private lemma integrable_of_bounded {E : Type*} [NormedAddCommGroup E] {h : α → E}
    (hh : AEStronglyMeasurable h ν) {C : ℝ} (hC : ∀ x, ‖h x‖ ≤ C) : Integrable h ν :=
  Integrable.of_bound hh C (Eventually.of_forall hC)

omit [IsFiniteMeasure ν] in
private lemma aestronglyMeasurable_regSq {f g : α → ℂ} (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g ν) (ε t : ℝ) :
    AEStronglyMeasurable (fun x ↦ regSq ε (f x) (g x) t) ν :=
  ((hf.add (hg.const_mul (t : ℂ))).norm.pow 2).add_const (ε ^ 2)

omit [IsFiniteMeasure ν] in
private lemma aestronglyMeasurable_re_star_mul {f g : α → ℂ} (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g ν) (t : ℝ) :
    AEStronglyMeasurable (fun x ↦ Complex.re (star (f x + (t : ℂ) * g x) * g x)) ν :=
  Complex.reCLM.continuous.comp_aestronglyMeasurable
    ((Complex.conjCLE.continuous.comp_aestronglyMeasurable (hf.add (hg.const_mul (t : ℂ)))).mul hg)

private lemma integrable_regSq_rpow {ε q M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {f g : α → ℂ} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hfM : ∀ x, ‖f x‖ ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M) {t : ℝ} (ht : |t| ≤ 2) :
    Integrable (fun x ↦ (regSq ε (f x) (g x) t) ^ (q / 2)) ν := by
  refine integrable_of_bounded
    ((aestronglyMeasurable_regSq hf hg ε t).aemeasurable.pow_const _).aestronglyMeasurable
    (C := regBoundConst ε (q / 2) M) fun x ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _)]
  exact regSq_rpow_le_bound hε0 hε1 (hfM x) (hgM x) ht

private lemma integrable_regSq_mul_norm_sq {ε q M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {f g : α → ℂ} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hfM : ∀ x, ‖f x‖ ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M) {t : ℝ} (ht : |t| ≤ 2) :
    Integrable (fun x ↦ (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2) ν := by
  refine integrable_of_bounded
    (((aestronglyMeasurable_regSq hf hg ε t).aemeasurable.pow_const
      _).aestronglyMeasurable.mul (hg.norm.pow 2))
    (C := regBoundConst ε (q / 2 - 1) M * M ^ 2) fun x ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg
    (Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _) (sq_nonneg _))]
  have h1 := regSq_rpow_le_bound (r := q / 2 - 1) hε0 hε1 (hfM x) (hgM x) ht
  have h2 : 0 ≤ regBoundConst ε (q / 2 - 1) M :=
    (Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _).trans h1
  have h3 : ‖g x‖ ^ 2 ≤ M ^ 2 := by gcongr; exact hgM x
  exact mul_le_mul h1 h3 (sq_nonneg _) h2

private lemma holder_reg_ge_two {ε q M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq : 2 ≤ q)
    {f g : α → ℂ} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hfM : ∀ x, ‖f x‖ ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M) (t : ℝ) (ht : |t| ≤ 2) :
    ∫ x, (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2 ∂ν ≤
      (∫ x, (regSq ε (f x) (g x) t) ^ (q / 2) ∂ν) ^ (1 - 2 / q) *
        (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · norm_num
  · have hq0 : 0 < q := by linarith
    have hq2_pos : 0 < q - 2 := by linarith
    have hr_conj : (q / (q - 2)).HolderConjugate (q / 2) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hq2_pos).mpr (by linarith), ?_⟩
      field_simp [hq0.ne', hq2_pos.ne']
      ring
    have henn_conj : (ENNReal.ofReal (q / (q - 2))).HolderConjugate (ENNReal.ofReal (q / 2)) :=
      hr_conj.ennrealOfReal
    let u : α → ℂ := fun x ↦ (((regSq ε (f x) (g x) t) ^ (q / 2 - 1) : ℝ) : ℂ)
    let v : α → ℂ := fun x ↦ ((‖g x‖ ^ 2 : ℝ) : ℂ)
    have hreg_meas := aestronglyMeasurable_regSq hf hg ε t
    have hu_meas : AEStronglyMeasurable u ν :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hreg_meas.aemeasurable.pow_const _).aestronglyMeasurable
    have hv_meas : AEStronglyMeasurable v ν :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable (hg.norm.pow 2)
    have hu_int := integrable_regSq_rpow (q := q) hε0 hε1 hf hg hfM hgM ht
    have hv_int : Integrable (fun x ↦ ‖g x‖ ^ q) ν := by
      refine integrable_of_bounded (hg.norm.aemeasurable.pow_const _).aestronglyMeasurable
        (C := M ^ q) fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hgM x) hq0.le
    have hholder := TauCeti.enorm_integral_mul_le (μ := ν)
      (p := ENNReal.ofReal (q / (q - 2))) (q := ENNReal.ofReal (q / 2)) (u := u) (v := v)
    have h_enorm_u : eLpNorm u (ENNReal.ofReal (q / (q - 2))) ν =
        ENNReal.ofReal ((∫ x, (regSq ε (f x) (g x) t) ^ (q / 2) ∂ν) ^ (1 - 2 / q)) := by
      rw [eLpNorm_eq_eLpNorm'
        (ENNReal.ofReal_pos.mpr (div_pos hq0 hq2_pos)).ne' ENNReal.ofReal_ne_top hu_meas,
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal (div_nonneg hq0.le hq2_pos.le)]
      have hcongr : (fun x ↦ ‖u x‖ₑ ^ (q / (q - 2))) =
          fun x ↦ ENNReal.ofReal ((regSq ε (f x) (g x) t) ^ (q / 2)) := by
        funext x
        have hpos := regSq_pos hε0 (f x) (g x) t
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hpos.le _)
            (div_nonneg hq0.le hq2_pos.le),
          ← Real.rpow_mul hpos.le]
        congr 2; field_simp [hq0.ne', hq2_pos.ne']
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hu_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _),
        ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _)
          (one_div_nonneg.mpr (div_nonneg hq0.le hq2_pos.le))]
      congr 2; field_simp [hq0.ne', hq2_pos.ne']
    have h_enorm_v : eLpNorm v (ENNReal.ofReal (q / 2)) ν =
        ENNReal.ofReal ((∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q)) := by
      rw [eLpNorm_eq_eLpNorm'
        (ENNReal.ofReal_pos.mpr (div_pos hq0 two_pos)).ne' ENNReal.ofReal_ne_top hv_meas,
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal (div_nonneg hq0.le zero_le_two)]
      have hcongr : (fun x ↦ ‖v x‖ₑ ^ (q / 2)) = fun x ↦ ENNReal.ofReal (‖g x‖ ^ q) := by
        funext x
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (div_nonneg hq0.le zero_le_two),
          ← Real.rpow_natCast ‖g x‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
          mul_div_cancel₀ q two_ne_zero]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hv_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (one_div_nonneg.mpr (div_nonneg hq0.le zero_le_two))]
      congr 2; field_simp [hq0.ne']
    have hmul_eq : (fun x ↦ u x * v x) =
        fun x ↦ RCLike.ofReal ((regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2) := by
      funext x; dsimp [u, v]; rw [← Complex.ofReal_mul]
    rw [hmul_eq, integral_ofReal, ← ofReal_norm, RCLike.norm_ofReal,
      abs_of_nonneg (integral_nonneg fun _ ↦
        mul_nonneg (Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _) (sq_nonneg _)),
      h_enorm_u, h_enorm_v, ← ENNReal.ofReal_mul
        (Real.rpow_nonneg (integral_nonneg fun _ ↦
          Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _) _)] at hholder
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _) _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _))).mp hholder

private lemma holder_reg_le_two {ε q M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq1 : 1 < q) (hq2 : q ≤ 2)
    {f g : α → ℂ} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hfM : ∀ x, ‖f x‖ ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M) (t : ℝ) (ht : |t| ≤ 2) :
    (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q) ≤
      (∫ x, (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2 ∂ν) *
        (∫ x, (regSq ε (f x) (g x) t) ^ (q / 2) ∂ν) ^ (2 / q - 1) := by
  have hq0 : 0 < q := by linarith
  rcases eq_or_lt_of_le hq2 with rfl | hq2_lt
  · norm_num
  · have h2q_pos : 0 < 2 - q := by linarith
    have hr_conj : (2 / q).HolderConjugate (2 / (2 - q)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hq0).mpr hq2_lt, ?_⟩
      field_simp [hq0.ne', h2q_pos.ne']
      ring
    have henn_conj : (ENNReal.ofReal (2 / q)).HolderConjugate (ENNReal.ofReal (2 / (2 - q))) :=
      hr_conj.ennrealOfReal
    let u : α → ℂ :=
      fun x ↦ ((((regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2) ^ (q / 2) : ℝ) : ℂ)
    let v : α → ℂ :=
      fun x ↦ ((((regSq ε (f x) (g x) t) ^ (q / 2)) ^ (1 - q / 2) : ℝ) : ℂ)
    have hreg_meas := aestronglyMeasurable_regSq hf hg ε t
    have hbase_meas :
        AEStronglyMeasurable (fun x ↦ (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2) ν :=
      (hreg_meas.aemeasurable.pow_const _).aestronglyMeasurable.mul (hg.norm.pow 2)
    have hu_meas : AEStronglyMeasurable u ν :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hbase_meas.aemeasurable.pow_const _).aestronglyMeasurable
    have hv_meas : AEStronglyMeasurable v ν :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((hreg_meas.aemeasurable.pow_const _).pow_const _).aestronglyMeasurable
    have hu_int := integrable_regSq_mul_norm_sq (q := q) hε0 hε1 hf hg hfM hgM ht
    have hv_int := integrable_regSq_rpow (q := q) hε0 hε1 hf hg hfM hgM ht
    have hholder := TauCeti.enorm_integral_mul_le (μ := ν)
      (p := ENNReal.ofReal (2 / q)) (q := ENNReal.ofReal (2 / (2 - q))) (u := u) (v := v)
    have h_enorm_u : eLpNorm u (ENNReal.ofReal (2 / q)) ν =
        ENNReal.ofReal ((∫ x, (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2 ∂ν) ^ (q / 2)) := by
      rw [eLpNorm_eq_eLpNorm'
        (ENNReal.ofReal_pos.mpr (div_pos two_pos hq0)).ne' ENNReal.ofReal_ne_top hu_meas,
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal (div_nonneg zero_le_two hq0.le)]
      have hcongr : (fun x ↦ ‖u x‖ₑ ^ (2 / q)) =
          fun x ↦ ENNReal.ofReal ((regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2) := by
        funext x
        have hnn : 0 ≤ (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2 :=
          mul_nonneg (Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _) (sq_nonneg _)
        have hexp : (q / 2) * (2 / q) = 1 := by field_simp [hq0.ne']
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hnn _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn _)
            (div_nonneg zero_le_two hq0.le),
          ← Real.rpow_mul hnn, hexp, Real.rpow_one]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hu_int
        (Eventually.of_forall fun _ ↦
          mul_nonneg (Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _) (sq_nonneg _)),
        ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun _ ↦
            mul_nonneg (Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _) (sq_nonneg _))
          (one_div_nonneg.mpr (div_nonneg zero_le_two hq0.le))]
      congr 2; field_simp [hq0.ne']
    have h_enorm_v : eLpNorm v (ENNReal.ofReal (2 / (2 - q))) ν =
        ENNReal.ofReal ((∫ x, (regSq ε (f x) (g x) t) ^ (q / 2) ∂ν) ^ (1 - q / 2)) := by
      rw [eLpNorm_eq_eLpNorm'
        (ENNReal.ofReal_pos.mpr (div_pos two_pos h2q_pos)).ne' ENNReal.ofReal_ne_top hv_meas,
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal (div_nonneg zero_le_two h2q_pos.le)]
      have hcongr : (fun x ↦ ‖v x‖ₑ ^ (2 / (2 - q))) =
          fun x ↦ ENNReal.ofReal ((regSq ε (f x) (g x) t) ^ (q / 2)) := by
        funext x
        have hpos := regSq_pos hε0 (f x) (g x) t
        have hexp : (q / 2) * ((1 - q / 2) * (2 / (2 - q))) = q / 2 := by
          field_simp [h2q_pos.ne']
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hpos.le _) _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hpos.le _) _)
            (div_nonneg zero_le_two h2q_pos.le),
          ← Real.rpow_mul (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le, hexp]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hv_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _),
        ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _)
          (one_div_nonneg.mpr (div_nonneg zero_le_two h2q_pos.le))]
      congr 2; field_simp [h2q_pos.ne']
    have hmul_eq : (fun x ↦ u x * v x) = fun x ↦ RCLike.ofReal (‖g x‖ ^ q) := by
      funext x
      dsimp [u, v]
      rw [← Complex.ofReal_mul]
      congr 1
      have hpos := regSq_pos hε0 (f x) (g x) t
      have hexp : (q / 2 - 1) * (q / 2) + (q / 2) * (1 - q / 2) = 0 := by ring
      rw [Real.mul_rpow (Real.rpow_nonneg hpos.le _) (sq_nonneg _),
        ← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le,
        mul_right_comm _ ((‖g x‖ ^ 2) ^ (q / 2)), ← Real.rpow_add hpos, hexp, Real.rpow_zero,
        one_mul, ← Real.rpow_natCast ‖g x‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
        mul_div_cancel₀ q two_ne_zero]
    rw [hmul_eq, integral_ofReal, ← ofReal_norm, RCLike.norm_ofReal,
      abs_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      h_enorm_u, h_enorm_v, ← ENNReal.ofReal_mul
        (Real.rpow_nonneg (integral_nonneg fun _ ↦
          mul_nonneg (Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _) (sq_nonneg _)) _)] at hholder
    have hq_bound : ∫ x, ‖g x‖ ^ q ∂ν ≤
        (∫ x, (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2 ∂ν) ^ (q / 2) *
          (∫ x, (regSq ε (f x) (g x) t) ^ (q / 2) ∂ν) ^ (1 - q / 2) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
        (Real.rpow_nonneg (integral_nonneg fun _ ↦
          mul_nonneg (Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _) (sq_nonneg _)) _)
        (Real.rpow_nonneg (integral_nonneg fun _ ↦
          Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _) _))).mp hholder
    have hpow := Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hq_bound
      (div_nonneg zero_le_two hq0.le)
    rw [Real.mul_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ ↦
        mul_nonneg (Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _) (sq_nonneg _)) _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _) _),
      ← Real.rpow_mul (integral_nonneg fun _ ↦
        mul_nonneg (Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _) (sq_nonneg _)),
      ← Real.rpow_mul (integral_nonneg fun _ ↦
        Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _),
      div_mul_div_cancel₀ two_ne_zero, div_self hq0.ne', Real.rpow_one] at hpow
    have hexp2 : (1 - q / 2) * (2 / q) = 2 / q - 1 := by field_simp [hq0.ne']
    rwa [hexp2] at hpow

end IntegralHolder

/-! ### Section 3: Finite-Measure Second-Derivative Taylor Argument -/

section FiniteMeasureTaylor

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]

private lemma taylor_upper_Icc {ψ ψ' ψ'' : ℝ → ℝ} {C : ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' t) t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ψ'' t ≤ C) :
    ψ 1 ≤ ψ 0 + ψ' 0 + C / 2 := by
  let θ' : ℝ → ℝ := fun t ↦ ψ' t - ψ' 0 - C * t
  let θ : ℝ → ℝ := fun t ↦ ψ t - ψ 0 - ψ' 0 * t - (C / 2) * t ^ 2
  have hθ'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt θ' (ψ'' t - C) t := by
    intro t ht
    convert ((h2 t ht).sub_const (ψ' 0)).sub ((hasDerivAt_id' t).const_mul C) using 1
    ring
  have hθ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt θ (θ' t) t := by
    intro t ht
    have hsq : HasDerivAt (fun s : ℝ ↦ (C / 2) * s ^ 2) ((C / 2) * (2 * t)) t := by
      convert ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (C / 2) using 1
      · funext s; simp only [Pi.mul_apply]; ring
      · ring
    convert (((h1 t ht).sub_const (ψ 0)).sub ((hasDerivAt_id' t).const_mul (ψ' 0))).sub hsq
      using 1
    dsimp [θ']; ring
  have hθ'_anti : AntitoneOn θ' (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hθ'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hθ'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hθ'_deriv t (interior_subset ht)).deriv]
    linarith [hbound t (interior_subset ht)]
  have hθ_anti : AntitoneOn θ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hθ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hθ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hθ_deriv t (interior_subset ht)).deriv]
    have hle := hθ'_anti (left_mem_Icc.mpr zero_le_one) (interior_subset ht)
      (interior_subset ht).1
    have h0 : θ' 0 = 0 := by simp [θ']
    linarith
  have h10 := hθ_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0 : θ 0 = 0 := by simp [θ]
  dsimp [θ] at h10
  linarith

private lemma taylor_lower_Icc {ψ ψ' ψ'' : ℝ → ℝ} {C : ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' t) t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, C ≤ ψ'' t) :
    ψ 0 + ψ' 0 + C / 2 ≤ ψ 1 := by
  have hup := taylor_upper_Icc (ψ := fun t ↦ -ψ t) (ψ' := fun t ↦ -ψ' t)
    (ψ'' := fun t ↦ -ψ'' t) (C := -C)
    (fun t ht ↦ (h1 t ht).neg) (fun t ht ↦ (h2 t ht).neg) (fun t ht ↦ by linarith [hbound t ht])
  linarith

private lemma integrable_reg_scaled {ε q M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {f g : α → ℂ} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hfM : ∀ x, ‖f x‖ ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M) {t : ℝ} (ht2 : |t| ≤ 2) :
    Integrable (fun x ↦ q * (q - 1) * (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2) ν := by
  have hbase := integrable_regSq_mul_norm_sq (q := q) hε0 hε1 hf hg hfM hgM ht2
  have heq : (fun x ↦ q * (q - 1) * (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2) =
      fun x ↦ (q * (q - 1)) * ((regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2) := by
    funext x; ring
  rw [heq]
  exact hbase.const_mul (q * (q - 1))

private lemma integrable_regDeriv2 {ε q M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq1 : 1 < q)
    {f g : α → ℂ} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hfM : ∀ x, ‖f x‖ ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M) {t : ℝ} (ht2 : |t| ≤ 2) :
    Integrable (fun x ↦ regDeriv2 ε q (f x) (g x) t) ν := by
  have hreg_meas := aestronglyMeasurable_regSq hf hg ε t
  have hre := aestronglyMeasurable_re_star_mul hf hg t
  refine integrable_of_bounded
    (((hreg_meas.aemeasurable.pow_const _).aestronglyMeasurable.const_mul q).mul
      (((hre.pow 2).const_mul (q - 2)).add (hreg_meas.mul (hg.norm.pow 2))))
    (C := q * regBoundConst ε (q / 2 - 2) M *
      (|q - 2| * (3 * M ^ 2) ^ 2 + ((3 * M) ^ 2 + 1) * M ^ 2)) fun x ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_regDeriv2_le hε0 hε1 hq1 (hfM x) (hgM x) ht2

private lemma finite_reg_quadratic_ineq {ε q M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hq1 : 1 < q) (hν : ν ≠ 0)
    {f g : α → ℂ} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hfM : ∀ x, ‖f x‖ ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M) :
    let φ : ℝ → ℝ := fun t ↦ ∫ x, (regSq ε (f x) (g x) t) ^ (q / 2) ∂ν
    let φ' : ℝ → ℝ := fun t ↦ ∫ x, regDeriv1 ε q (f x) (g x) t ∂ν
    let ψ : ℝ → ℝ := fun t ↦ (φ t) ^ (2 / q)
    let ψ' : ℝ → ℝ := fun t ↦ (2 / q) * (φ t) ^ (2 / q - 1) * φ' t
    (2 ≤ q → ψ 1 ≤ ψ 0 + ψ' 0 + (q - 1) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q)) ∧
    (q ≤ 2 → ψ 0 + ψ' 0 + (q - 1) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q) ≤ ψ 1) := by
  intro φ φ' ψ ψ'
  have hq0 : 0 < q := by linarith
  let φ'' : ℝ → ℝ := fun t ↦ ∫ x, regDeriv2 ε q (f x) (g x) t ∂ν
  have hφ_pos : ∀ t : ℝ, 0 < φ t := by
    intro t
    have hint : Integrable (fun x ↦ (regSq ε (f x) (g x) t) ^ (q / 2)) ν := by
      refine integrable_of_bounded
        ((aestronglyMeasurable_regSq hf hg ε t).aemeasurable.pow_const _).aestronglyMeasurable
        (C := ((M + |t| * M) ^ 2 + ε ^ 2) ^ (q / 2)) fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (regSq_pos hε0 _ _ _).le _)]
      apply Real.rpow_le_rpow (regSq_pos hε0 _ _ _).le _ (by positivity)
      have hn : ‖f x + (t : ℂ) * g x‖ ≤ M + |t| * M := by
        calc ‖f x + (t : ℂ) * g x‖ ≤ ‖f x‖ + ‖(t : ℂ) * g x‖ := norm_add_le _ _
          _ = ‖f x‖ + |t| * ‖g x‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ M + |t| * M :=
              add_le_add (hfM x) (mul_le_mul_of_nonneg_left (hgM x) (abs_nonneg t))
      dsimp [regSq]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hn 2) le_rfl
    have hlow : (ε ^ 2) ^ (q / 2) * ν.real univ ≤ φ t := by
      rw [mul_comm, ← smul_eq_mul, ← integral_const]
      refine integral_mono (integrable_const _) hint fun x ↦ ?_
      exact Real.rpow_le_rpow (sq_pos_of_pos hε0).le (sq_le_regSq ε (f x) (g x) t)
        (by positivity)
    have hν_pos : 0 < ν.real univ :=
      ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp hν) (measure_ne_top ν univ)
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (sq_pos_of_pos hε0) _) hν_pos) hlow
  have hsub_ball : ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball t (1 / 2) ⊆ Metric.ball (0 : ℝ) 2 := by
    intro t ht s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs ⊢
    rw [sub_zero]
    have habs : |s| ≤ |t| + |s - t| := by simpa using abs_add_le t (s - t)
    rw [abs_of_nonneg ht.1] at habs
    linarith [ht.2]
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable
        (fun x ↦ (regSq ε (f x) (g x) s) ^ (q / 2)) ν :=
      Eventually.of_forall fun s ↦
        ((aestronglyMeasurable_regSq hf hg ε s).aemeasurable.pow_const _).aestronglyMeasurable
    have hint0 := integrable_regSq_rpow (q := q) hε0 hε1 hf hg hfM hgM
      (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
    have hm1 : AEStronglyMeasurable (fun x ↦ regDeriv1 ε q (f x) (g x) t) ν :=
      (((aestronglyMeasurable_regSq hf hg ε t).aemeasurable.pow_const
        _).aestronglyMeasurable.const_mul q).mul (aestronglyMeasurable_re_star_mul hf hg t)
    have hb1 : ∀ᵐ x ∂ν, ∀ s ∈ Metric.ball t (1 / 2),
        ‖regDeriv1 ε q (f x) (g x) s‖ ≤ q * regBoundConst ε (q / 2 - 1) M * (3 * M ^ 2) := by
      refine Eventually.of_forall fun x s hs ↦ ?_
      rw [Real.norm_eq_abs]
      have hs2 := hsub_ball t ht hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs2
      exact abs_regDeriv1_le hε0 hε1 hq0 (hfM x) (hgM x) hs2.le
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1 / 2)) hmeas hint0 hm1 hb1
      (integrable_const _)
      (Eventually.of_forall fun x s _ ↦ hasDerivAt_regSq_rpow hε0 q (f x) (g x) s)).2
  have hφ'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := by
    intro t ht
    have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ regDeriv1 ε q (f x) (g x) s) ν :=
      Eventually.of_forall fun s ↦
        (((aestronglyMeasurable_regSq hf hg ε s).aemeasurable.pow_const
          _).aestronglyMeasurable.const_mul q).mul (aestronglyMeasurable_re_star_mul hf hg s)
    have hint0 : Integrable (fun x ↦ regDeriv1 ε q (f x) (g x) t) ν := by
      refine integrable_of_bounded hmeas.self_of_nhds
        (C := q * regBoundConst ε (q / 2 - 1) M * (3 * M ^ 2)) fun x ↦ ?_
      rw [Real.norm_eq_abs]
      exact abs_regDeriv1_le hε0 hε1 hq0 (hfM x) (hgM x)
        (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
    have hm2 := (integrable_regDeriv2 hε0 hε1 hq1 hf hg hfM hgM
      (by rw [abs_of_nonneg ht.1]; linarith [ht.2])).aestronglyMeasurable
    have hb2 : ∀ᵐ x ∂ν, ∀ s ∈ Metric.ball t (1 / 2),
        ‖regDeriv2 ε q (f x) (g x) s‖ ≤
          q * regBoundConst ε (q / 2 - 2) M *
            (|q - 2| * (3 * M ^ 2) ^ 2 + ((3 * M) ^ 2 + 1) * M ^ 2) := by
      refine Eventually.of_forall fun x s hs ↦ ?_
      rw [Real.norm_eq_abs]
      have hs2 := hsub_ball t ht hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs2
      exact abs_regDeriv2_le hε0 hε1 hq1 (hfM x) (hgM x) hs2.le
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1 / 2)) hmeas hint0 hm2 hb2
      (integrable_const _)
      (Eventually.of_forall fun x s _ ↦ hasDerivAt_regDeriv1 hε0 q (f x) (g x) s)).2
  let ψ'' : ℝ → ℝ := fun t ↦
    (2 / q) * (φ t) ^ (2 / q - 2) * ((2 / q - 1) * (φ' t) ^ 2 + φ t * φ'' t)
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl (hφ_pos t).ne')).comp t (hφ_deriv t ht)
  have hψ'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' t) t := by
    intro t ht
    have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (2 / q - 1))
        ((2 / q - 1) * (φ t) ^ (2 / q - 1 - 1)) (φ t) :=
      Real.hasDerivAt_rpow_const (Or.inl (hφ_pos t).ne')
    have hfac1 : HasDerivAt (fun s : ℝ ↦ (φ s) ^ (2 / q - 1))
        ((2 / q - 1) * (φ t) ^ (2 / q - 2) * φ' t) t := by
      convert hrpow.comp t (hφ_deriv t ht) using 1
      · funext s; rfl
      · ring_nf
    have hprod := (hfac1.mul (hφ'_deriv t ht)).const_mul (2 / q)
    convert hprod using 1
    · funext y; dsimp [ψ']; ring
    · dsimp [ψ'']
      have hsplit : (φ t) ^ (2 / q - 1) = (φ t) ^ (2 / q - 2) * φ t := by
        rw [← Real.rpow_add_one (hφ_pos t).ne']
        congr 1; ring
      rw [hsplit]
      ring_nf
  refine ⟨fun hq2 ↦ ?_, fun hq2 ↦ ?_⟩
  · have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
        ψ'' t ≤ 2 * (q - 1) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q) := by
      intro t ht
      have ht2 : |t| ≤ 2 := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
      have hint_rhs := integrable_reg_scaled (q := q) hε0 hε1 hf hg hfM hgM ht2
      have hint_lhs := integrable_regDeriv2 hε0 hε1 hq1 hf hg hfM hgM ht2
      have hφ''_le : φ'' t ≤ q * (q - 1) *
          (φ t) ^ (1 - 2 / q) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q) := by
        calc φ'' t ≤ ∫ x, q * (q - 1) *
              (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2 ∂ν :=
              integral_mono hint_lhs hint_rhs fun x ↦ regDeriv2_le_of_two_le hε0 hq2 _ _ _
          _ = q * (q - 1) * ∫ x, (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2 ∂ν := by
              have hrew : (fun x ↦ q * (q - 1) *
                  (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2) =
                  fun x ↦ (q * (q - 1)) *
                    ((regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2) := by
                funext x; ring
              rw [hrew, integral_const_mul]
          _ ≤ q * (q - 1) * ((φ t) ^ (1 - 2 / q) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q)) := by
              have hq_nn : 0 ≤ q * (q - 1) := by nlinarith
              exact mul_le_mul_of_nonneg_left
                (holder_reg_ge_two hε0 hε1 hq2 hf hg hfM hgM t ht2) hq_nn
          _ = q * (q - 1) * (φ t) ^ (1 - 2 / q) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q) := by ring
      have hsq_nonpos : (2 / q - 1) * (φ' t) ^ 2 ≤ 0 := by
        have hle1 : 2 / q ≤ 1 := (div_le_one hq0).mpr hq2
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      have hφt := hφ_pos t
      have hfac_nn : 0 ≤ (2 / q) * (φ t) ^ (2 / q - 2) := by positivity
      calc ψ'' t
          = (2 / q) * (φ t) ^ (2 / q - 2) * ((2 / q - 1) * (φ' t) ^ 2 + φ t * φ'' t) := rfl
        _ ≤ (2 / q) * (φ t) ^ (2 / q - 2) *
              (0 + φ t * (q * (q - 1) * (φ t) ^ (1 - 2 / q) *
                (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q))) := by
            gcongr
        _ = 2 * (q - 1) *
              ((φ t) ^ (2 / q - 2) * φ t * (φ t) ^ (1 - 2 / q)) *
              (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q) := by
            field_simp [hq0.ne']; ring
        _ = 2 * (q - 1) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q) := by
            have h1 : (φ t) ^ (2 / q - 2) * φ t = (φ t) ^ (2 / q - 1) := by
              rw [← Real.rpow_add_one hφt.ne']; congr 1; ring
            rw [h1, ← Real.rpow_add hφt]
            have hexp : (2 / q - 1) + (1 - 2 / q) = 0 := by ring
            rw [hexp, Real.rpow_zero, mul_one]
    have htay := taylor_upper_Icc hψ_deriv hψ'_deriv hbound
    have hhalf : 2 * (q - 1) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q) / 2 =
        (q - 1) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q) := by ring
    rwa [hhalf] at htay
  · have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
        2 * (q - 1) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q) ≤ ψ'' t := by
      intro t ht
      have ht2 : |t| ≤ 2 := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
      have hint_lhs := integrable_reg_scaled (q := q) hε0 hε1 hf hg hfM hgM ht2
      have hint_rhs := integrable_regDeriv2 hε0 hε1 hq1 hf hg hfM hgM ht2
      have hφ''_ge : q * (q - 1) *
          ∫ x, (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2 ∂ν ≤ φ'' t := by
        calc q * (q - 1) * ∫ x, (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2 ∂ν
            = ∫ x, q * (q - 1) *
                (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2 ∂ν := by
              have hrew : (fun x ↦ q * (q - 1) *
                  (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2) =
                  fun x ↦ (q * (q - 1)) *
                    ((regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2) := by
                funext x; ring
              rw [hrew, integral_const_mul]
          _ ≤ φ'' t :=
              integral_mono hint_lhs hint_rhs fun x ↦ regDeriv2_ge_of_le_two hε0 hq1 hq2 _ _ _
      have hsq_nonneg : 0 ≤ (2 / q - 1) * (φ' t) ^ 2 := by
        have hge1 : 1 ≤ 2 / q := (one_le_div hq0).mpr hq2
        exact mul_nonneg (by linarith) (sq_nonneg _)
      have hφt := hφ_pos t
      have hfac_nn : 0 ≤ (2 / q) * (φ t) ^ (2 / q - 2) := by positivity
      have hq_nn : 0 ≤ q * (q - 1) := by nlinarith
      calc 2 * (q - 1) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q)
          ≤ 2 * (q - 1) *
              ((∫ x, (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2 ∂ν) *
                (φ t) ^ (2 / q - 1)) := by
            gcongr
            exact holder_reg_le_two hε0 hε1 hq1 hq2 hf hg hfM hgM t ht2
        _ = (2 / q) * (φ t) ^ (2 / q - 2) *
              (0 + φ t * (q * (q - 1) *
                ∫ x, (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2 ∂ν)) := by
            have h1 : (φ t) ^ (2 / q - 2) * φ t = (φ t) ^ (2 / q - 1) := by
              rw [← Real.rpow_add_one hφt.ne']; congr 1; ring
            calc 2 * (q - 1) *
                  ((∫ x, (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2 ∂ν) *
                    (φ t) ^ (2 / q - 1))
                = 2 * (q - 1) *
                    ((∫ x, (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2 ∂ν) *
                      ((φ t) ^ (2 / q - 2) * φ t)) := by rw [h1]
              _ = (2 / q) * (φ t) ^ (2 / q - 2) *
                    (0 + φ t * (q * (q - 1) *
                      ∫ x, (regSq ε (f x) (g x) t) ^ (q / 2 - 1) * ‖g x‖ ^ 2 ∂ν)) := by
                  field_simp [hq0.ne']; ring
        _ ≤ (2 / q) * (φ t) ^ (2 / q - 2) * ((2 / q - 1) * (φ' t) ^ 2 + φ t * φ'' t) := by
            gcongr
        _ = ψ'' t := rfl
    have htay := taylor_lower_Icc hψ_deriv hψ'_deriv hbound
    have hhalf : 2 * (q - 1) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q) / 2 =
        (q - 1) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q) := by ring
    rwa [hhalf] at htay

private lemma finite_quadratic_ineq {q M : ℝ} (hq1 : 1 < q)
    (hM : 0 ≤ M) (hν : ν ≠ 0)
    {f g : α → ℂ} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hfM : ∀ x, ‖f x‖ ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M)
    (hf_int_pos : 0 < ∫ x, ‖f x‖ ^ q ∂ν) :
    let ker := Complex.re (∫ x, ((‖f x‖ ^ (q - 2) : ℝ) : ℂ) * star (f x) * g x ∂ν)
    (2 ≤ q →
      (∫ x, ‖f x + g x‖ ^ q ∂ν) ^ (2 / q) ≤
        (∫ x, ‖f x‖ ^ q ∂ν) ^ (2 / q) +
          2 * (∫ x, ‖f x‖ ^ q ∂ν) ^ (2 / q - 1) * ker +
          (q - 1) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q)) ∧
    (q ≤ 2 →
      (∫ x, ‖f x‖ ^ q ∂ν) ^ (2 / q) +
        2 * (∫ x, ‖f x‖ ^ q ∂ν) ^ (2 / q - 1) * ker +
        (q - 1) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q) ≤
      (∫ x, ‖f x + g x‖ ^ q ∂ν) ^ (2 / q)) := by
  intro ker
  have hq0 : 0 < q := by linarith
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε0 : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε1 : ∀ k : ℕ, ε k ≤ 1 := fun k ↦ by
    dsimp [ε]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let φ0 : ℕ → ℝ := fun k ↦ ∫ x, (regSq (ε k) (f x) (g x) 0) ^ (q / 2) ∂ν
  let φ1 : ℕ → ℝ := fun k ↦ ∫ x, (regSq (ε k) (f x) (g x) 1) ^ (q / 2) ∂ν
  let φ'0 : ℕ → ℝ := fun k ↦ ∫ x, regDeriv1 (ε k) q (f x) (g x) 0 ∂ν
  have hφ0_lim : Tendsto φ0 atTop (𝓝 (∫ x, ‖f x‖ ^ q ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ ((M ^ 2 + 1) ^ (q / 2))) ?_ (integrable_const _) ?_ ?_
    · intro k
      exact ((aestronglyMeasurable_regSq hf hg (ε k) 0).aemeasurable.pow_const
        _).aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (regSq_pos (hε0 k) _ _ _).le _)]
      apply Real.rpow_le_rpow (regSq_pos (hε0 k) _ _ _).le _ (by positivity)
      dsimp [regSq]; simp only [zero_mul, add_zero]
      have h1 : ‖f x‖ ^ 2 ≤ M ^ 2 := by gcongr; exact hfM x
      have h2 : (ε k) ^ 2 ≤ 1 := by nlinarith [hε0 k, hε1 k]
      linarith
    · refine Eventually.of_forall fun x ↦ ?_
      have hbase : Tendsto (fun k ↦ regSq (ε k) (f x) (g x) 0) atTop (𝓝 (‖f x‖ ^ 2)) := by
        dsimp [regSq]; simp only [zero_mul, add_zero]
        have hsq0 : Tendsto (fun k ↦ (ε k) ^ 2) atTop (𝓝 0) := by
          simpa using hε_lim.pow 2
        simpa using tendsto_const_nhds.add hsq0
      have hrpow := ((Real.continuous_rpow_const (by positivity : 0 ≤ q / 2)).tendsto
        (‖f x‖ ^ 2)).comp hbase
      convert hrpow using 1
      · rfl
      · rw [← Real.rpow_natCast ‖f x‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
          mul_div_cancel₀ q two_ne_zero]
  have hφ1_lim : Tendsto φ1 atTop (𝓝 (∫ x, ‖f x + g x‖ ^ q ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ (((2 * M) ^ 2 + 1) ^ (q / 2))) ?_ (integrable_const _) ?_ ?_
    · intro k
      exact ((aestronglyMeasurable_regSq hf hg (ε k) 1).aemeasurable.pow_const
        _).aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (regSq_pos (hε0 k) _ _ _).le _)]
      apply Real.rpow_le_rpow (regSq_pos (hε0 k) _ _ _).le _ (by positivity)
      dsimp [regSq]; simp only [one_mul]
      have hn : ‖f x + g x‖ ≤ 2 * M := by
        calc ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
          _ ≤ M + M := add_le_add (hfM x) (hgM x)
          _ = 2 * M := by ring
      have h1 : ‖f x + g x‖ ^ 2 ≤ (2 * M) ^ 2 := by gcongr
      have h2 : (ε k) ^ 2 ≤ 1 := by nlinarith [hε0 k, hε1 k]
      linarith
    · refine Eventually.of_forall fun x ↦ ?_
      have hbase : Tendsto (fun k ↦ regSq (ε k) (f x) (g x) 1) atTop (𝓝 (‖f x + g x‖ ^ 2)) := by
        dsimp [regSq]; simp only [one_mul]
        have hsq0 : Tendsto (fun k ↦ (ε k) ^ 2) atTop (𝓝 0) := by
          simpa using hε_lim.pow 2
        simpa using tendsto_const_nhds.add hsq0
      have hrpow := ((Real.continuous_rpow_const (by positivity : 0 ≤ q / 2)).tendsto
        (‖f x + g x‖ ^ 2)).comp hbase
      convert hrpow using 1
      · rfl
      · rw [← Real.rpow_natCast ‖f x + g x‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
          mul_div_cancel₀ q two_ne_zero]
  have hφ'0_lim : Tendsto φ'0 atTop (𝓝 (q * ker)) := by
    have hker_eq : q * ker =
        ∫ x, q * Complex.re (((‖f x‖ ^ (q - 2) : ℝ) : ℂ) * star (f x) * g x) ∂ν := by
      have hint_ker : Integrable (fun x ↦ ((‖f x‖ ^ (q - 2) : ℝ) : ℂ) * star (f x) * g x) ν := by
        have hm_ker : AEStronglyMeasurable
            (fun x ↦ ((‖f x‖ ^ (q - 2) : ℝ) : ℂ) * star (f x) * g x) ν :=
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable
            (hf.norm.aemeasurable.pow_const _).aestronglyMeasurable).mul
            (Complex.conjCLE.continuous.comp_aestronglyMeasurable hf)).mul hg
        refine integrable_of_bounded hm_ker (C := M ^ (q - 1) * M) fun x ↦ ?_
        rcases eq_or_ne (f x) 0 with hfx | hfx
        · rw [hfx, star_zero, mul_zero, zero_mul, _root_.norm_zero]; positivity
        · have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
          have hexp : (q - 2) + 1 = q - 1 := by ring
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg hfx_pos.le _), Complex.star_def,
            Complex.norm_conj, ← Real.rpow_add_one hfx_pos.ne', hexp]
          have h1 : ‖f x‖ ^ (q - 1) ≤ M ^ (q - 1) :=
            Real.rpow_le_rpow hfx_pos.le (hfM x) (by linarith)
          exact mul_le_mul h1 (hgM x) (norm_nonneg _) (Real.rpow_nonneg hM _)
      have hcomm : ∫ x, Complex.re (((‖f x‖ ^ (q - 2) : ℝ) : ℂ) * star (f x) * g x) ∂ν =
          Complex.re (∫ x, ((‖f x‖ ^ (q - 2) : ℝ) : ℂ) * star (f x) * g x ∂ν) :=
        Complex.reCLM.integral_comp_comm hint_ker
      change q * Complex.re (∫ x, ((‖f x‖ ^ (q - 2) : ℝ) : ℂ) * star (f x) * g x ∂ν) = _
      rw [← hcomm, ← integral_const_mul]
    rw [hker_eq]
    let domC : ℝ := q * max (M ^ (q - 1)) ((M ^ 2 + 1) ^ (q / 2 - 1) * M) * M
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ domC) ?_ (integrable_const _) ?_ ?_
    · intro k
      exact (((aestronglyMeasurable_regSq hf hg (ε k) 0).aemeasurable.pow_const
        _).aestronglyMeasurable.const_mul q).mul (aestronglyMeasurable_re_star_mul hf hg 0)
    · intro k
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs]
      dsimp [regDeriv1, regSq]
      simp only [zero_mul, add_zero]
      rw [abs_mul, abs_mul, abs_of_nonneg hq0.le,
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hre : |Complex.re (star (f x) * g x)| ≤ ‖f x‖ * ‖g x‖ := by
        calc |Complex.re (star (f x) * g x)| ≤ ‖star (f x) * g x‖ := Complex.abs_re_le_norm _
          _ = ‖f x‖ * ‖g x‖ := by rw [norm_mul, Complex.star_def, Complex.norm_conj]
      have hpow_le : (‖f x‖ ^ 2 + (ε k) ^ 2) ^ (q / 2 - 1) * ‖f x‖ ≤
          max (M ^ (q - 1)) ((M ^ 2 + 1) ^ (q / 2 - 1) * M) := by
        rcases le_or_gt 0 (q / 2 - 1) with hexp | hexp
        · have h1 : (‖f x‖ ^ 2 + (ε k) ^ 2) ^ (q / 2 - 1) ≤ (M ^ 2 + 1) ^ (q / 2 - 1) := by
            apply Real.rpow_le_rpow (by positivity) _ hexp
            have : ‖f x‖ ^ 2 ≤ M ^ 2 := by gcongr; exact hfM x
            have : (ε k) ^ 2 ≤ 1 := by nlinarith [hε0 k, hε1 k]
            linarith
          have h2 : (‖f x‖ ^ 2 + (ε k) ^ 2) ^ (q / 2 - 1) * ‖f x‖ ≤
              (M ^ 2 + 1) ^ (q / 2 - 1) * M :=
            mul_le_mul h1 (hfM x) (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)
          exact h2.trans (le_max_right _ _)
        · rcases eq_or_ne (f x) 0 with hfx | hfx
          · simp only [hfx, _root_.norm_zero, mul_zero]
            exact le_trans (Real.rpow_nonneg hM _) (le_max_left _ _)
          · have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
            have h1 : (‖f x‖ ^ 2 + (ε k) ^ 2) ^ (q / 2 - 1) ≤ (‖f x‖ ^ 2) ^ (q / 2 - 1) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hfx_pos)
                (by linarith [sq_pos_of_pos (hε0 k)]) hexp.le
            have h2 : (‖f x‖ ^ 2) ^ (q / 2 - 1) * ‖f x‖ = ‖f x‖ ^ (q - 1) := by
              rw [← Real.rpow_natCast ‖f x‖ 2, ← Real.rpow_mul hfx_pos.le, Nat.cast_ofNat,
                ← Real.rpow_add_one hfx_pos.ne']
              congr 1; ring
            have h3 : ‖f x‖ ^ (q - 1) ≤ M ^ (q - 1) :=
              Real.rpow_le_rpow hfx_pos.le (hfM x) (by linarith)
            calc (‖f x‖ ^ 2 + (ε k) ^ 2) ^ (q / 2 - 1) * ‖f x‖
                ≤ (‖f x‖ ^ 2) ^ (q / 2 - 1) * ‖f x‖ := by gcongr
              _ = ‖f x‖ ^ (q - 1) := h2
              _ ≤ M ^ (q - 1) := h3
              _ ≤ max (M ^ (q - 1)) ((M ^ 2 + 1) ^ (q / 2 - 1) * M) := le_max_left _ _
      calc q * (‖f x‖ ^ 2 + (ε k) ^ 2) ^ (q / 2 - 1) * |Complex.re (star (f x) * g x)|
          ≤ q * (‖f x‖ ^ 2 + (ε k) ^ 2) ^ (q / 2 - 1) * (‖f x‖ * ‖g x‖) := by gcongr
        _ = q * ((‖f x‖ ^ 2 + (ε k) ^ 2) ^ (q / 2 - 1) * ‖f x‖) * ‖g x‖ := by ring
        _ ≤ q * max (M ^ (q - 1)) ((M ^ 2 + 1) ^ (q / 2 - 1) * M) * M := by gcongr; exact hgM x
    · refine Eventually.of_forall fun x ↦ ?_
      dsimp [regDeriv1, regSq]
      simp only [zero_mul, add_zero]
      rcases eq_or_ne (f x) 0 with hfx | hfx
      · simp [hfx]
      · have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
        have hbase : Tendsto (fun k ↦ ‖f x‖ ^ 2 + (ε k) ^ 2) atTop (𝓝 (‖f x‖ ^ 2)) := by
          have hsq0 : Tendsto (fun k ↦ (ε k) ^ 2) atTop (𝓝 0) := by
            simpa using hε_lim.pow 2
          simpa using tendsto_const_nhds.add hsq0
        have hrpow : Tendsto (fun k ↦ (‖f x‖ ^ 2 + (ε k) ^ 2) ^ (q / 2 - 1)) atTop
            (𝓝 ((‖f x‖ ^ 2) ^ (q / 2 - 1))) :=
          ((Real.continuousAt_rpow_const _ _ (Or.inl (sq_pos_of_pos hfx_pos).ne')).tendsto).comp
            hbase
        have hpow_eq : (‖f x‖ ^ 2) ^ (q / 2 - 1) = ‖f x‖ ^ (q - 2) := by
          rw [← Real.rpow_natCast ‖f x‖ 2, ← Real.rpow_mul hfx_pos.le, Nat.cast_ofNat]
          congr 1; ring
        rw [hpow_eq] at hrpow
        have hmul := (hrpow.const_mul q).mul_const (Complex.re (star (f x) * g x))
        simpa only [Complex.star_def, mul_assoc, Complex.re_ofReal_mul] using hmul
  let ψ0 : ℕ → ℝ := fun k ↦ (φ0 k) ^ (2 / q)
  let ψ1 : ℕ → ℝ := fun k ↦ (φ1 k) ^ (2 / q)
  let ψ'0 : ℕ → ℝ := fun k ↦ (2 / q) * (φ0 k) ^ (2 / q - 1) * φ'0 k
  have hψ0_lim : Tendsto ψ0 atTop (𝓝 ((∫ x, ‖f x‖ ^ q ∂ν) ^ (2 / q))) :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ 2 / q)).tendsto _).comp hφ0_lim
  have hψ1_lim : Tendsto ψ1 atTop (𝓝 ((∫ x, ‖f x + g x‖ ^ q ∂ν) ^ (2 / q))) :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ 2 / q)).tendsto _).comp hφ1_lim
  have hψ'0_lim : Tendsto ψ'0 atTop
      (𝓝 (2 * (∫ x, ‖f x‖ ^ q ∂ν) ^ (2 / q - 1) * ker)) := by
    have hrpow : Tendsto (fun k ↦ (φ0 k) ^ (2 / q - 1)) atTop
        (𝓝 ((∫ x, ‖f x‖ ^ q ∂ν) ^ (2 / q - 1))) :=
      ((Real.continuousAt_rpow_const _ _ (Or.inl hf_int_pos.ne')).tendsto).comp hφ0_lim
    have hprod := (hrpow.const_mul (2 / q)).mul hφ'0_lim
    convert hprod using 1
    field_simp [hq0.ne']
  have hrhs_lim : Tendsto (fun k ↦ ψ0 k + ψ'0 k + (q - 1) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q))
      atTop
      (𝓝 ((∫ x, ‖f x‖ ^ q ∂ν) ^ (2 / q) +
        2 * (∫ x, ‖f x‖ ^ q ∂ν) ^ (2 / q - 1) * ker +
        (q - 1) * (∫ x, ‖g x‖ ^ q ∂ν) ^ (2 / q))) :=
    (hψ0_lim.add hψ'0_lim).add tendsto_const_nhds
  refine ⟨fun hq2 ↦ ?_, fun hq2 ↦ ?_⟩
  · refine le_of_tendsto_of_tendsto hψ1_lim hrhs_lim (Eventually.of_forall fun k ↦ ?_)
    exact (finite_reg_quadratic_ineq (hε0 k) (hε1 k) hq1 hν hf hg hfM hgM).1 hq2
  · refine le_of_tendsto_of_tendsto hrhs_lim hψ1_lim (Eventually.of_forall fun k ↦ ?_)
    exact (finite_reg_quadratic_ineq (hε0 k) (hε1 k) hq1 hν hf hg hfM hgM).2 hq2

end FiniteMeasureTaylor

/-! ### Section 4: Quadratic Pythagorean Inequalities on Arbitrary $L^p(\mu)$ -/

section QuadraticPythagorean

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

private lemma integrable_extremalKernel_mul_aux (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (f g : Lp ℂ p μ) :
    Integrable (fun x ↦ ((‖f x‖ ^ (p.toReal - 2) : ℝ) : ℂ) * star (f x) * g x) μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq0 : 0 < p.toReal := by linarith
  have hq1 : 0 < p.toReal - 1 := by linarith
  have hp_conj : p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    field_simp [hq0.ne', hq1.ne']
    ring
  have henn_conj : (ENNReal.ofReal (p.toReal / (p.toReal - 1))).HolderConjugate p := by
    have h := hp_conj.symm.ennrealOfReal
    rwa [ENNReal.ofReal_toReal hp_top] at h
  let u : α → ℂ := fun x ↦ ((‖f x‖ ^ (p.toReal - 2) : ℝ) : ℂ) * star (f x)
  have hu_meas : AEStronglyMeasurable u μ :=
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const _).aestronglyMeasurable).mul
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)))
  have hu_top : eLpNorm u (ENNReal.ofReal (p.toReal / (p.toReal - 1))) μ < ⊤ := by
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr (div_pos hq0 hq1)).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_nonneg hq0.le hq1.le)]
    · have hcongr : (fun x ↦ ‖u x‖ₑ ^ (p.toReal / (p.toReal - 1))) =
          fun x ↦ ENNReal.ofReal (‖f x‖ ^ p.toReal) := by
        funext x
        have hnorm_u : ‖u x‖ = ‖f x‖ ^ (p.toReal - 1) := by
          rcases eq_or_ne (f x) 0 with hfx | hfx
          · simp [u, hfx, Real.zero_rpow hq1.ne']
          · have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
            dsimp [u]
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg hfx_pos.le _),
              Complex.norm_conj, ← Real.rpow_add_one hfx_pos.ne']
            congr 1; ring
        rw [← ofReal_norm, hnorm_u,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (div_nonneg hq0.le hq1.le),
          ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ p.toReal hq1.ne']
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
        ((Lp.memLp f).integrable_norm_rpow hp0 hp_top)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact ENNReal.ofReal_lt_top
    · exact hu_meas
  have hle : eLpNorm (fun x ↦ u x * g x) 1 μ ≤
      eLpNorm u (ENNReal.ofReal (p.toReal / (p.toReal - 1))) μ * eLpNorm g p μ := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (· * ·) 1 continuous_mul
      (ae_of_all _ fun x ↦ by simpa only [NNReal.coe_one, one_mul] using norm_mul_le (u x) (g x))
      zero_lt_one
  have hlt : eLpNorm (fun x ↦ u x * g x) 1 μ < ⊤ :=
    hle.trans_lt (ENNReal.mul_lt_top hu_top (Lp.memLp g).eLpNorm_lt_top)
  have huv_meas : AEStronglyMeasurable (fun x ↦ u x * g x) μ :=
    hu_meas.mul (Lp.aestronglyMeasurable g)
  exact ⟨huv_meas, by rw [HasFiniteIntegral, ← eLpNorm_one_eq_lintegral_eNorm huv_meas]; exact hlt⟩

private lemma tendsto_setIntegral_rpow_indicator {q : ℝ} (hq0 : 0 < q) {S : ℕ → Set α}
    (hS_meas : ∀ n, MeasurableSet (S n)) {h : α → ℂ}
    (hint : Integrable (fun x ↦ ‖h x‖ ^ q) μ)
    (hev : ∀ x, h x ≠ 0 → ∀ᶠ n in atTop, x ∈ S n) :
    Tendsto (fun n ↦ ∫ x in S n, ‖h x‖ ^ q ∂μ) atTop (𝓝 (∫ x, ‖h x‖ ^ q ∂μ)) := by
  have hrew : (fun n ↦ ∫ x in S n, ‖h x‖ ^ q ∂μ) =
      fun n ↦ ∫ x, (S n).indicator (fun y ↦ ‖h y‖ ^ q) x ∂μ :=
    funext fun n ↦ (integral_indicator (hS_meas n)).symm
  rw [hrew]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖h x‖ ^ q)
    (fun n ↦ (hint.aestronglyMeasurable.indicator (hS_meas n))) hint
    (fun n ↦ Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
    by_cases hx : x ∈ S n <;> simp [hx, Real.rpow_nonneg (norm_nonneg _) _]
  · by_cases hx : h x = 0
    · have hzero : (fun n ↦ (S n).indicator (fun y ↦ ‖h y‖ ^ q) x) = fun _ ↦ (0 : ℝ) := by
        funext n; by_cases hn : x ∈ S n <;> simp [hn, hx, Real.zero_rpow hq0.ne']
      simp [hzero, hx, Real.zero_rpow hq0.ne']
    · exact tendsto_const_nhds.congr' ((hev x hx).mono fun n hn ↦ (indicator_of_mem hn _).symm)

private lemma lp_quadratic_general [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (f g : Lp ℂ p μ) (hf_ne : ‖f‖ ≠ 0) :
    let q := p.toReal
    let ker := Complex.re (∫ x, ((‖f x‖ ^ (q - 2) : ℝ) : ℂ) * star (f x) * g x ∂μ)
    (2 ≤ p → ‖f + g‖ ^ 2 ≤ ‖f‖ ^ 2 + 2 * ‖f‖ ^ (2 - q) * ker + (q - 1) * ‖g‖ ^ 2) ∧
    (p ≤ 2 → ‖f‖ ^ 2 + 2 * ‖f‖ ^ (2 - q) * ker + (q - 1) * ‖g‖ ^ 2 ≤ ‖f + g‖ ^ 2) := by
  intro q ker
  have hq_def : q = p.toReal := rfl
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq1 : 1 < q := by simpa [q] using ENNReal.toReal_strict_mono hp_top hp1
  have hq0 : 0 < q := by linarith
  have hf_norm_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf_ne)
  let f₀ : α → ℂ := (Lp.aestronglyMeasurable f).mk f
  let g₀ : α → ℂ := (Lp.aestronglyMeasurable g).mk g
  have hf_ae : f =ᵐ[μ] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hg_ae : g =ᵐ[μ] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hf₀_meas : StronglyMeasurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hg₀_meas : StronglyMeasurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hint_f : Integrable (fun x ↦ ‖f₀ x‖ ^ q) μ := by
    refine ((Lp.memLp f).integrable_norm_rpow hp0 hp_top).congr ?_
    filter_upwards [hf_ae] with x hx; rw [hq_def, hx]
  have hint_g : Integrable (fun x ↦ ‖g₀ x‖ ^ q) μ := by
    refine ((Lp.memLp g).integrable_norm_rpow hp0 hp_top).congr ?_
    filter_upwards [hg_ae] with x hx; rw [hq_def, hx]
  have hint_fg : Integrable (fun x ↦ ‖(f₀ + g₀) x‖ ^ q) μ := by
    refine ((Lp.memLp (f + g)).integrable_norm_rpow hp0 hp_top).congr ?_
    filter_upwards [Lp.coeFn_add f g, hf_ae, hg_ae] with x hadd hfx hgx
    rw [hq_def, hadd, Pi.add_apply, Pi.add_apply, hfx, hgx]
  have hint_sum : Integrable (fun x ↦ (‖f₀ x‖ + ‖g₀ x‖) ^ q) μ := by
    have hnorm_mem : MemLp (fun x ↦ ‖f x‖ + ‖g x‖) p μ :=
      (Lp.memLp f).norm.add (Lp.memLp g).norm
    refine (hnorm_mem.integrable_norm_rpow hp0 hp_top).congr ?_
    filter_upwards [hf_ae, hg_ae] with x hfx hgx
    rw [hq_def, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), hfx, hgx]
  have hint_ker : Integrable (fun x ↦ ((‖f₀ x‖ ^ (q - 2) : ℝ) : ℂ) * star (f₀ x) * g₀ x) μ := by
    refine (integrable_extremalKernel_mul_aux hp1 hp_top f g).congr ?_
    filter_upwards [hf_ae, hg_ae] with x hfx hgx
    rw [hq_def, hfx, hgx]
  let S : ℕ → Set α := fun n ↦
    {x | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖f₀ x‖ + ‖g₀ x‖ ∧ ‖f₀ x‖ + ‖g₀ x‖ ≤ (n : ℝ) + 1}
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    (hf₀_meas.norm.add hg₀_meas.norm).measurable measurableSet_Icc
  have hS_fin : ∀ n : ℕ, μ (S n) < ⊤ := by
    intro n
    have hc_pos : 0 < ((1 : ℝ) / ((n : ℝ) + 1)) ^ q := by positivity
    have hmeas_sum : Measurable (fun x ↦ (‖f₀ x‖ + ‖g₀ x‖) ^ q) :=
      ((hf₀_meas.norm.add hg₀_meas.norm).measurable).pow_const q
    have hlt := mul_meas_ge_le_lintegral (μ := μ) hmeas_sum.eNorm
      (ENNReal.ofReal (((1 : ℝ) / ((n : ℝ) + 1)) ^ q))
    have hsub : S n ⊆ {x | ENNReal.ofReal (((1 : ℝ) / ((n : ℝ) + 1)) ^ q) ≤
        ‖(‖f₀ x‖ + ‖g₀ x‖) ^ q‖ₑ} := by
      intro x hx
      change ENNReal.ofReal (((1 : ℝ) / ((n : ℝ) + 1)) ^ q) ≤ ‖(‖f₀ x‖ + ‖g₀ x‖) ^ q‖ₑ
      rw [← ofReal_norm,
        Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hx.1 hq0.le)
    have hfin_int : ∫⁻ x, ‖(‖f₀ x‖ + ‖g₀ x‖) ^ q‖ₑ ∂μ < ⊤ := hint_sum.hasFiniteIntegral
    have hfin_set : μ {x | ENNReal.ofReal (((1 : ℝ) / ((n : ℝ) + 1)) ^ q) ≤
        ‖(‖f₀ x‖ + ‖g₀ x‖) ^ q‖ₑ} < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hlt
      exact hfin_int.not_ge hlt
    exact (measure_mono hsub).trans_lt hfin_set
  have hS_eventually : ∀ x : α, ‖f₀ x‖ + ‖g₀ x‖ ≠ 0 → ∀ᶠ n : ℕ in atTop, x ∈ S n := by
    intro x hx
    have hpos : 0 < ‖f₀ x‖ + ‖g₀ x‖ :=
      lt_of_le_of_ne (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hx)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (‖f₀ x‖ + ‖g₀ x‖)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((‖f₀ x‖ + ‖g₀ x‖)⁻¹)
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left N₁ N₂).trans hn)
    have hn2 : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hn)
    refine ⟨?_, by linarith⟩
    rw [div_le_iff₀ (by positivity)]
    have hinv : (‖f₀ x‖ + ‖g₀ x‖)⁻¹ ≤ (n : ℝ) + 1 := by linarith
    calc (1 : ℝ) = (‖f₀ x‖ + ‖g₀ x‖) * (‖f₀ x‖ + ‖g₀ x‖)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
      _ ≤ (‖f₀ x‖ + ‖g₀ x‖) * ((n : ℝ) + 1) := by gcongr
  have hlim_f : Tendsto (fun n ↦ ∫ x in S n, ‖f₀ x‖ ^ q ∂μ) atTop (𝓝 (‖f‖ ^ q)) := by
    have hval : ∫ x, ‖f₀ x‖ ^ q ∂μ = ‖f‖ ^ q := by
      rw [hq_def, ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f]
      exact integral_congr_ae (hf_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [← hval]
    refine tendsto_setIntegral_rpow_indicator hq0 hS_meas hint_f fun x hx ↦ ?_
    exact hS_eventually x (by positivity [norm_pos_iff.mpr hx, norm_nonneg (g₀ x)])
  have hlim_g : Tendsto (fun n ↦ ∫ x in S n, ‖g₀ x‖ ^ q ∂μ) atTop (𝓝 (‖g‖ ^ q)) := by
    have hval : ∫ x, ‖g₀ x‖ ^ q ∂μ = ‖g‖ ^ q := by
      rw [hq_def, ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top g]
      exact integral_congr_ae (hg_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [← hval]
    refine tendsto_setIntegral_rpow_indicator hq0 hS_meas hint_g fun x hx ↦ ?_
    exact hS_eventually x (by positivity [norm_nonneg (f₀ x), norm_pos_iff.mpr hx])
  have hlim_fg : Tendsto (fun n ↦ ∫ x in S n, ‖f₀ x + g₀ x‖ ^ q ∂μ) atTop (𝓝 (‖f + g‖ ^ q)) := by
    have hval : ∫ x, ‖(f₀ + g₀) x‖ ^ q ∂μ = ‖f + g‖ ^ q := by
      rw [hq_def, ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (f + g)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add f g, hf_ae, hg_ae] with x hadd hfx hgx
      rw [hadd, Pi.add_apply, Pi.add_apply, hfx, hgx]
    rw [← hval]
    refine tendsto_setIntegral_rpow_indicator hq0 hS_meas hint_fg fun x hx ↦ ?_
    apply hS_eventually x
    intro hsum0
    have hfx0 : f₀ x = 0 :=
      norm_eq_zero.mp (by linarith [norm_nonneg (f₀ x), norm_nonneg (g₀ x)])
    have hgx0 : g₀ x = 0 :=
      norm_eq_zero.mp (by linarith [norm_nonneg (f₀ x), norm_nonneg (g₀ x)])
    exact hx (by simp [hfx0, hgx0])
  have hlim_ker : Tendsto
      (fun n ↦ Complex.re (∫ x in S n, ((‖f₀ x‖ ^ (q - 2) : ℝ) : ℂ) * star (f₀ x) * g₀ x ∂μ))
      atTop (𝓝 ker) := by
    have hval : ∫ x, ((‖f₀ x‖ ^ (q - 2) : ℝ) : ℂ) * star (f₀ x) * g₀ x ∂μ =
        ∫ x, ((‖f x‖ ^ (q - 2) : ℝ) : ℂ) * star (f x) * g x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hf_ae, hg_ae] with x hfx hgx
      rw [hfx, hgx]
    have hker_eq : ker =
        Complex.re (∫ x, ((‖f₀ x‖ ^ (q - 2) : ℝ) : ℂ) * star (f₀ x) * g₀ x ∂μ) := by
      change Complex.re (∫ x, ((‖f x‖ ^ (q - 2) : ℝ) : ℂ) * star (f x) * g x ∂μ) = _
      rw [hval]
    rw [hker_eq]
    refine Complex.continuous_re.continuousAt.tendsto.comp ?_
    have hrew : (fun n ↦ ∫ x in S n, ((‖f₀ x‖ ^ (q - 2) : ℝ) : ℂ) * star (f₀ x) * g₀ x ∂μ) =
        fun n ↦ ∫ x, (S n).indicator
          (fun y ↦ ((‖f₀ y‖ ^ (q - 2) : ℝ) : ℂ) * star (f₀ y) * g₀ y) x ∂μ :=
      funext fun n ↦ (integral_indicator (hS_meas n)).symm
    rw [hrew]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖((‖f₀ x‖ ^ (q - 2) : ℝ) : ℂ) * star (f₀ x) * g₀ x‖)
      (fun n ↦ (hint_ker.aestronglyMeasurable.indicator (hS_meas n))) hint_ker.norm
      (fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · exact norm_indicator_le_norm_self _ _
    · by_cases hx : ‖f₀ x‖ + ‖g₀ x‖ = 0
      · have hfx0 : f₀ x = 0 :=
          norm_eq_zero.mp (by linarith [norm_nonneg (f₀ x), norm_nonneg (g₀ x)])
        have hzero : (fun n ↦ (S n).indicator
            (fun y ↦ ((‖f₀ y‖ ^ (q - 2) : ℝ) : ℂ) * star (f₀ y) * g₀ y) x) = fun _ ↦ (0 : ℂ) := by
          funext n; by_cases hn : x ∈ S n <;> simp [hn, hfx0]
        rw [hzero]
        simp only [hfx0, star_zero, mul_zero, zero_mul]
        exact tendsto_const_nhds
      · exact tendsto_const_nhds.congr'
          ((hS_eventually x hx).mono fun n hn ↦ (indicator_of_mem hn _).symm)
  have hev_f_pos : ∀ᶠ n : ℕ in atTop, 0 < ∫ x in S n, ‖f₀ x‖ ^ q ∂μ :=
    hlim_f.eventually (lt_mem_nhds (Real.rpow_pos_of_pos hf_norm_pos _))
  have hpow_f : Tendsto (fun n ↦ (∫ x in S n, ‖f₀ x‖ ^ q ∂μ) ^ (2 / q))
      atTop (𝓝 (‖f‖ ^ 2)) := by
    have h1 := ((Real.continuous_rpow_const (by positivity : 0 ≤ 2 / q)).tendsto _).comp hlim_f
    convert h1 using 1
    · rfl
    · rw [← Real.rpow_mul (norm_nonneg f), mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  have hpow_g : Tendsto (fun n ↦ (∫ x in S n, ‖g₀ x‖ ^ q ∂μ) ^ (2 / q))
      atTop (𝓝 (‖g‖ ^ 2)) := by
    have h1 := ((Real.continuous_rpow_const (by positivity : 0 ≤ 2 / q)).tendsto _).comp hlim_g
    convert h1 using 1
    · rfl
    · rw [← Real.rpow_mul (norm_nonneg g), mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  have hpow_fg : Tendsto (fun n ↦ (∫ x in S n, ‖f₀ x + g₀ x‖ ^ q ∂μ) ^ (2 / q))
      atTop (𝓝 (‖f + g‖ ^ 2)) := by
    have h1 := ((Real.continuous_rpow_const (by positivity : 0 ≤ 2 / q)).tendsto _).comp hlim_fg
    convert h1 using 1
    · rfl
    · rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
  have hpow_f2 : Tendsto (fun n ↦ (∫ x in S n, ‖f₀ x‖ ^ q ∂μ) ^ (2 / q - 1))
      atTop (𝓝 (‖f‖ ^ (2 - q))) := by
    have h1 := ((Real.continuousAt_rpow_const (‖f‖ ^ q) (2 / q - 1)
      (Or.inl (Real.rpow_pos_of_pos hf_norm_pos _).ne')).tendsto).comp hlim_f
    convert h1 using 1
    · rfl
    · rw [← Real.rpow_mul (norm_nonneg f)]
      congr 1; field_simp [hq0.ne']
  have hrhs_lim : Tendsto (fun n ↦
      (∫ x in S n, ‖f₀ x‖ ^ q ∂μ) ^ (2 / q) +
        2 * (∫ x in S n, ‖f₀ x‖ ^ q ∂μ) ^ (2 / q - 1) *
          Complex.re (∫ x in S n, ((‖f₀ x‖ ^ (q - 2) : ℝ) : ℂ) * star (f₀ x) * g₀ x ∂μ) +
        (q - 1) * (∫ x in S n, ‖g₀ x‖ ^ q ∂μ) ^ (2 / q))
      atTop
      (𝓝 (‖f‖ ^ 2 + 2 * ‖f‖ ^ (2 - q) * ker + (q - 1) * ‖g‖ ^ 2)) :=
    (hpow_f.add ((tendsto_const_nhds.mul hpow_f2).mul hlim_ker)).add
      (tendsto_const_nhds.mul hpow_g)
  have hstep_n : ∀ᶠ n : ℕ in atTop,
      (2 ≤ q →
        (∫ x in S n, ‖f₀ x + g₀ x‖ ^ q ∂μ) ^ (2 / q) ≤
          (∫ x in S n, ‖f₀ x‖ ^ q ∂μ) ^ (2 / q) +
            2 * (∫ x in S n, ‖f₀ x‖ ^ q ∂μ) ^ (2 / q - 1) *
              Complex.re (∫ x in S n, ((‖f₀ x‖ ^ (q - 2) : ℝ) : ℂ) * star (f₀ x) * g₀ x ∂μ) +
            (q - 1) * (∫ x in S n, ‖g₀ x‖ ^ q ∂μ) ^ (2 / q)) ∧
      (q ≤ 2 →
        (∫ x in S n, ‖f₀ x‖ ^ q ∂μ) ^ (2 / q) +
          2 * (∫ x in S n, ‖f₀ x‖ ^ q ∂μ) ^ (2 / q - 1) *
            Complex.re (∫ x in S n, ((‖f₀ x‖ ^ (q - 2) : ℝ) : ℂ) * star (f₀ x) * g₀ x ∂μ) +
          (q - 1) * (∫ x in S n, ‖g₀ x‖ ^ q ∂μ) ^ (2 / q) ≤
        (∫ x in S n, ‖f₀ x + g₀ x‖ ^ q ∂μ) ^ (2 / q)) := by
    filter_upwards [hev_f_pos] with n hn_pos
    have : IsFiniteMeasure (μ.restrict (S n)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hS_fin n⟩
    have hν_ne : μ.restrict (S n) ≠ 0 := by
      intro h0
      rw [h0, integral_zero_measure] at hn_pos
      exact lt_irrefl 0 hn_pos
    let fn : α → ℂ := (S n).indicator f₀
    let gn : α → ℂ := (S n).indicator g₀
    have hfn_meas : AEStronglyMeasurable fn (μ.restrict (S n)) :=
      (hf₀_meas.indicator (hS_meas n)).aestronglyMeasurable
    have hgn_meas : AEStronglyMeasurable gn (μ.restrict (S n)) :=
      (hg₀_meas.indicator (hS_meas n)).aestronglyMeasurable
    have hfnM : ∀ x, ‖fn x‖ ≤ (n : ℝ) + 1 := by
      intro x
      by_cases hx : x ∈ S n
      · simp only [fn, indicator_of_mem hx]
        linarith [hx.2, norm_nonneg (g₀ x)]
      · simp only [fn, indicator_of_notMem hx, _root_.norm_zero]
        positivity
    have hgnM : ∀ x, ‖gn x‖ ≤ (n : ℝ) + 1 := by
      intro x
      by_cases hx : x ∈ S n
      · simp only [gn, indicator_of_mem hx]
        linarith [hx.2, norm_nonneg (f₀ x)]
      · simp only [gn, indicator_of_notMem hx, _root_.norm_zero]
        positivity
    have hiff_f : ∫ x, ‖fn x‖ ^ q ∂(μ.restrict (S n)) = ∫ x in S n, ‖f₀ x‖ ^ q ∂μ := by
      refine setIntegral_congr_ae (hS_meas n) (Eventually.of_forall fun x hx ↦ ?_)
      simp [fn, indicator_of_mem hx]
    have hiff_g : ∫ x, ‖gn x‖ ^ q ∂(μ.restrict (S n)) = ∫ x in S n, ‖g₀ x‖ ^ q ∂μ := by
      refine setIntegral_congr_ae (hS_meas n) (Eventually.of_forall fun x hx ↦ ?_)
      simp [gn, indicator_of_mem hx]
    have hiff_fg : ∫ x, ‖fn x + gn x‖ ^ q ∂(μ.restrict (S n)) =
        ∫ x in S n, ‖f₀ x + g₀ x‖ ^ q ∂μ := by
      refine setIntegral_congr_ae (hS_meas n) (Eventually.of_forall fun x hx ↦ ?_)
      simp [fn, gn, indicator_of_mem hx]
    have hiff_ker : ∫ x, ((‖fn x‖ ^ (q - 2) : ℝ) : ℂ) * star (fn x) * gn x ∂(μ.restrict (S n)) =
        ∫ x in S n, ((‖f₀ x‖ ^ (q - 2) : ℝ) : ℂ) * star (f₀ x) * g₀ x ∂μ := by
      refine setIntegral_congr_ae (hS_meas n) (Eventually.of_forall fun x hx ↦ ?_)
      simp [fn, gn, indicator_of_mem hx]
    have hfin := finite_quadratic_ineq (ν := μ.restrict (S n)) (M := (n : ℝ) + 1)
      hq1 (by positivity) hν_ne hfn_meas hgn_meas hfnM hgnM (by rwa [hiff_f])
    dsimp only at hfin
    rwa [hiff_f, hiff_g, hiff_fg, hiff_ker] at hfin
  refine ⟨fun hp2 ↦ ?_, fun hp2 ↦ ?_⟩
  · have hq2 : 2 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp2
    exact le_of_tendsto_of_tendsto hpow_fg hrhs_lim
      (hstep_n.mono fun _ hn ↦ hn.1 hq2)
  · have hq2 : q ≤ 2 := by simpa [q] using ENNReal.toReal_mono ENNReal.coe_lt_top.ne hp2
    exact le_of_tendsto_of_tendsto hrhs_lim hpow_fg
      (hstep_n.mono fun _ hn ↦ hn.2 hq2)

/-- **Upper quadratic Pythagorean inequality in `Lp ℂ p μ` (`2 ≤ p < ∞`)**: if
`IsBirkhoffOrthogonal ℂ f g`, then `‖f + g‖ ^ 2 ≤ ‖f‖ ^ 2 + (p - 1) * ‖g‖ ^ 2`. -/
theorem norm_add_sq_le_of_isBirkhoffOrthogonal [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ∞)
    {f g : Lp ℂ p μ} (h : NormedSpace.IsBirkhoffOrthogonal ℂ f g) :
    ‖f + g‖ ^ 2 ≤ ‖f‖ ^ 2 + (p.toReal - 1) * ‖g‖ ^ 2 := by
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp2
  have hq2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp2
  rcases eq_or_ne ‖f‖ 0 with hf0 | hf_ne
  · have hf_eq : f = 0 := norm_eq_zero.mp hf0
    rw [hf_eq, zero_add, norm_zero]
    nlinarith [sq_nonneg ‖g‖]
  · have hgen := (lp_quadratic_general hp1 hp_top f g hf_ne).1 hp2
    have hortho := (isBirkhoffOrthogonal_iff_integral_eq_zero hp1 hp_top f g).mp h
    rw [hortho, Complex.zero_re, mul_zero, add_zero] at hgen
    exact hgen

/-- **Lower quadratic Pythagorean inequality in `Lp ℂ p μ` (`1 < p ≤ 2`)**: if
`IsBirkhoffOrthogonal ℂ f g`, then `‖f‖ ^ 2 + (p - 1) * ‖g‖ ^ 2 ≤ ‖f + g‖ ^ 2`. -/
theorem norm_add_sq_ge_of_isBirkhoffOrthogonal [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2)
    {f g : Lp ℂ p μ} (h : NormedSpace.IsBirkhoffOrthogonal ℂ f g) :
    ‖f‖ ^ 2 + (p.toReal - 1) * ‖g‖ ^ 2 ≤ ‖f + g‖ ^ 2 := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt ENNReal.coe_lt_top).ne
  have hq1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.coe_lt_top.ne hp2
  rcases eq_or_ne ‖f‖ 0 with hf0 | hf_ne
  · have hf_eq : f = 0 := norm_eq_zero.mp hf0
    rw [hf_eq, zero_add, norm_zero]
    nlinarith [sq_nonneg ‖g‖]
  · have hgen := (lp_quadratic_general hp1 hp_top f g hf_ne).2 hp2
    have hortho := (isBirkhoffOrthogonal_iff_integral_eq_zero hp1 hp_top f g).mp h
    rw [hortho, Complex.zero_re, mul_zero, add_zero] at hgen
    exact hgen

/-- **Hilbert-space Pythagorean identity in `Lp ℂ 2 μ`**: if `IsBirkhoffOrthogonal ℂ f g`, then
`‖f + g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2`. -/
theorem norm_add_sq_eq_of_isBirkhoffOrthogonal_two {f g : Lp ℂ 2 μ}
    (h : NormedSpace.IsBirkhoffOrthogonal ℂ f g) :
    ‖f + g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  have hle := norm_add_sq_le_of_isBirkhoffOrthogonal le_rfl (by simp) h
  have hge := norm_add_sq_ge_of_isBirkhoffOrthogonal (by norm_num) le_rfl h
  simp only [ENNReal.toReal_ofNat] at hle hge
  linarith

end QuadraticPythagorean

end MeasureTheory.Lp
