module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Stepanoff Almost Periodic Functions and the Bochner–Fejér Approximation Theorem

This module develops the Stepanoff $S^1$ norm on $\mathbb{R} \to E$, trigonometric polynomials,
Stepanoff almost periodic functions, two-sided Bohr–Fourier ergodic means and countable Bohr
spectra, and proves the Bochner–Fejér approximation theorem in Stepanoff $S^1$ norm.

## Main declarations

* `Fourier.stepanoffENorm`, `Fourier.stepanoffNorm`: extended and real Stepanoff $S^1$ norms
  with homogeneity, translation invariance, triangle inequalities, and integral bounds.
* `Fourier.trigPolynomial`, `Fourier.IsStepanoffAlmostPeriodic`: trigonometric polynomials and
  Stepanoff $S^1$ almost periodicity, closure rules, and periodic witnesses.
* `Fourier.HasBohrFourierMean`, `Fourier.bohrFourierCoeff`, `Fourier.bohrSpectrum`: two-sided
  Bohr–Fourier ergodic means, limit existence (`tendsto_bohrFourierCoeff`), trig-polynomial
  evaluation, and spectrum countability (`countable_bohrSpectrum`).
* `Fourier.bohrFejerKernel`, `Fourier.IsStepanoffAlmostPeriodic.exists_bochnerFejer_approx`,
  `Fourier.IsStepanoffAlmostPeriodic.exists_bochnerFejer_seq`: multidimensional Fejér kernels on
  $\mathbb{Q}$-independent bases and the Bochner–Fejér approximation theorem.

## References

* João Fontinha, Jorge Buescu, Jaouen Ramalho, *Laplace measure transitions and ghosts for
  meromorphic functions*, arXiv:2604.04162 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Fourier

private lemma norm_cexp_I (a t : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp [mul_assoc]

/-! ### 1. The Stepanoff $S^1$ Norm -/

section StepanoffNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- Extended Stepanoff $S^1$ norm `⨆ x : ℝ, ∫⁻ t in Set.Ico x (x + 1), ‖f t‖ₑ`. -/
def stepanoffENorm (f : ℝ → E) : ℝ≥0∞ :=
  ⨆ x : ℝ, ∫⁻ t in Set.Ico x (x + 1), ‖f t‖ₑ

/-- Definitional formula for `Fourier.stepanoffENorm`. -/
theorem stepanoffENorm_def (f : ℝ → E) :
    stepanoffENorm f = ⨆ x : ℝ, ∫⁻ t in Set.Ico x (x + 1), ‖f t‖ₑ := by
  unfold stepanoffENorm; rfl

/-- Real Stepanoff $S^1$ norm `(stepanoffENorm f).toReal`. -/
def stepanoffNorm (f : ℝ → E) : ℝ :=
  (stepanoffENorm f).toReal

/-- Definitional formula for `Fourier.stepanoffNorm`. -/
theorem stepanoffNorm_def (f : ℝ → E) : stepanoffNorm f = (stepanoffENorm f).toReal := by
  unfold stepanoffNorm; rfl

/-- Nonnegativity of `Fourier.stepanoffNorm`. -/
theorem stepanoffNorm_nonneg (f : ℝ → E) : 0 ≤ stepanoffNorm f := ENNReal.toReal_nonneg

/-- Unit-interval `Ico x (x + 1)` Lebesgue integral bound by `Fourier.stepanoffENorm`. -/
theorem setLIntegral_Ico_enorm_le_stepanoffENorm (f : ℝ → E) (x : ℝ) :
    ∫⁻ t in Set.Ico x (x + 1), ‖f t‖ₑ ≤ stepanoffENorm f := by
  rw [stepanoffENorm_def]
  exact le_iSup (fun y : ℝ ↦ ∫⁻ t in Set.Ico y (y + 1), ‖f t‖ₑ) x

/-- Characterization of upper bounds on `Fourier.stepanoffENorm`. -/
theorem stepanoffENorm_le_iff {f : ℝ → E} {C : ℝ≥0∞} :
    stepanoffENorm f ≤ C ↔ ∀ x : ℝ, ∫⁻ t in Set.Ico x (x + 1), ‖f t‖ₑ ≤ C := by
  rw [stepanoffENorm_def]; exact iSup_le_iff

/-- The extended Stepanoff norm of `0` is `0`. -/
@[simp, grind =] theorem stepanoffENorm_zero : stepanoffENorm (0 : ℝ → E) = 0 := by
  simp [stepanoffENorm_def]

/-- The Stepanoff norm of `0` is `0`. -/
@[simp, grind =] theorem stepanoffNorm_zero : stepanoffNorm (0 : ℝ → E) = 0 := by
  simp [stepanoffNorm_def]

/-- Invariance of `Fourier.stepanoffENorm` under negation. -/
@[simp, grind =] theorem stepanoffENorm_neg (f : ℝ → E) :
    stepanoffENorm (-f) = stepanoffENorm f := by
  simp [stepanoffENorm_def]

/-- Invariance of `Fourier.stepanoffNorm` under negation. -/
@[simp, grind =] theorem stepanoffNorm_neg (f : ℝ → E) :
    stepanoffNorm (-f) = stepanoffNorm f := by
  simp [stepanoffNorm_def]

private lemma setLIntegral_Ico_comp_add (f : ℝ → E) (x u : ℝ) :
    ∫⁻ t in Set.Ico x (x + 1), ‖f (t + u)‖ₑ =
      ∫⁻ s in Set.Ico (x + u) (x + u + 1), ‖f s‖ₑ := by
  have hmp := measurePreserving_add_right volume u
  have hemb : MeasurableEmbedding (fun t : ℝ ↦ t + u) :=
    (Homeomorph.addRight u).isClosedEmbedding.measurableEmbedding
  have hpre : (fun t : ℝ ↦ t + u) ⁻¹' Set.Ico (x + u) (x + u + 1) = Set.Ico x (x + 1) := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [← hpre]
  exact hmp.setLIntegral_comp_preimage_emb hemb (fun s ↦ ‖f s‖ₑ) (Set.Ico (x + u) (x + u + 1))

/-- Translation invariance of `Fourier.stepanoffENorm`. -/
theorem stepanoffENorm_translate (f : ℝ → E) (u : ℝ) :
    stepanoffENorm (fun t ↦ f (t + u)) = stepanoffENorm f := by
  simp_rw [stepanoffENorm_def, setLIntegral_Ico_comp_add]
  exact (Equiv.addRight u).iSup_comp (g := fun y : ℝ ↦ ∫⁻ s in Set.Ico y (y + 1), ‖f s‖ₑ)

/-- Translation invariance of `Fourier.stepanoffNorm`. -/
theorem stepanoffNorm_translate (f : ℝ → E) (u : ℝ) :
    stepanoffNorm (fun t ↦ f (t + u)) = stepanoffNorm f := by
  rw [stepanoffNorm_def, stepanoffNorm_def, stepanoffENorm_translate]

/-- Homogeneity of `Fourier.stepanoffENorm` under scalar multiplication. -/
@[simp, grind =] theorem stepanoffENorm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (f : ℝ → E) :
    stepanoffENorm (c • f) = ‖c‖ₑ * stepanoffENorm f := by
  simp_rw [stepanoffENorm_def, Pi.smul_apply, eNorm_smul,
    lintegral_const_mul' ‖c‖ₑ _ eNorm_ne_top, ENNReal.mul_iSup]

/-- Homogeneity of `Fourier.stepanoffNorm` under scalar multiplication. -/
@[simp, grind =] theorem stepanoffNorm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (f : ℝ → E) :
    stepanoffNorm (c • f) = ‖c‖ * stepanoffNorm f := by
  rw [stepanoffNorm_def, stepanoffENorm_smul, ENNReal.toReal_mul, toReal_eNorm, stepanoffNorm_def]

/-- Triangle inequality for `Fourier.stepanoffENorm`. -/
theorem stepanoffENorm_add_le {f g : ℝ → E} (hf : AEStronglyMeasurable f volume) :
    stepanoffENorm (f + g) ≤ stepanoffENorm f + stepanoffENorm g := by
  refine stepanoffENorm_le_iff.mpr fun x ↦ ?_
  calc
    ∫⁻ t in Set.Ico x (x + 1), ‖(f + g) t‖ₑ
        ≤ ∫⁻ t in Set.Ico x (x + 1), (‖f t‖ₑ + ‖g t‖ₑ) :=
          lintegral_mono fun t ↦ eNorm_add_le (f t) (g t)
    _ = (∫⁻ t in Set.Ico x (x + 1), ‖f t‖ₑ) + ∫⁻ t in Set.Ico x (x + 1), ‖g t‖ₑ :=
          lintegral_add_left' hf.eNorm.restrict _
    _ ≤ stepanoffENorm f + stepanoffENorm g :=
          add_le_add (setLIntegral_Ico_enorm_le_stepanoffENorm f x)
            (setLIntegral_Ico_enorm_le_stepanoffENorm g x)

/-- Subadditivity of `Fourier.stepanoffENorm` under subtraction. -/
theorem stepanoffENorm_sub_le {f g : ℝ → E} (hf : AEStronglyMeasurable f volume) :
    stepanoffENorm (f - g) ≤ stepanoffENorm f + stepanoffENorm g := by
  simpa only [sub_eq_add_neg, stepanoffENorm_neg] using stepanoffENorm_add_le hf (g := -g)

/-- Triangle inequality for `Fourier.stepanoffNorm` under finiteness. -/
theorem stepanoffNorm_add_le {f g : ℝ → E} (hf : AEStronglyMeasurable f volume)
    (hf_fin : stepanoffENorm f ≠ ⊤) (hg_fin : stepanoffENorm g ≠ ⊤) :
    stepanoffNorm (f + g) ≤ stepanoffNorm f + stepanoffNorm g := by
  rw [stepanoffNorm_def, stepanoffNorm_def, stepanoffNorm_def, ← ENNReal.toReal_add hf_fin hg_fin]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_fin, hg_fin⟩) (stepanoffENorm_add_le hf)

/-- Subadditivity of `Fourier.stepanoffNorm` under subtraction and finiteness. -/
theorem stepanoffNorm_sub_le {f g : ℝ → E} (hf : AEStronglyMeasurable f volume)
    (hf_fin : stepanoffENorm f ≠ ⊤) (hg_fin : stepanoffENorm g ≠ ⊤) :
    stepanoffNorm (f - g) ≤ stepanoffNorm f + stepanoffNorm g := by
  rw [sub_eq_add_neg]
  exact (stepanoffNorm_add_le hf hf_fin (by simpa using hg_fin)).trans_eq (by simp)

/-- Bound on `Fourier.stepanoffENorm` by a uniform pointwise norm bound `C`. -/
theorem stepanoffENorm_le_of_norm_le {f : ℝ → E} {C : ℝ}
    (hf : ∀ t : ℝ, ‖f t‖ ≤ C) : stepanoffENorm f ≤ ENNReal.ofReal C := by
  refine stepanoffENorm_le_iff.mpr fun x ↦ ?_
  calc
    ∫⁻ t in Set.Ico x (x + 1), ‖f t‖ₑ
        ≤ ∫⁻ _ in Set.Ico x (x + 1), ENNReal.ofReal C :=
          lintegral_mono fun t ↦ (ofReal_norm (f t)) ▸ ENNReal.ofReal_le_ofReal (hf t)
    _ = ENNReal.ofReal C * volume (Set.Ico x (x + 1)) := setLIntegral_const _ _
    _ = ENNReal.ofReal C := by
          rw [Real.volume_Ico, show x + 1 - x = 1 by ring, ENNReal.ofReal_one, mul_one]

/-- Bound on `Fourier.stepanoffNorm` by a uniform pointwise norm bound `C`. -/
theorem stepanoffNorm_le_of_norm_le {f : ℝ → E} {C : ℝ}
    (hf : ∀ t : ℝ, ‖f t‖ ≤ C) : stepanoffNorm f ≤ C :=
  have hC : 0 ≤ C := (norm_nonneg (f 0)).trans (hf 0)
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (stepanoffENorm_le_of_norm_le hf)).trans_eq
    (ENNReal.toReal_ofReal hC)

/-- Bound on `Fourier.stepanoffNorm` by `⨆ t, ‖f t‖` when bounded above. -/
theorem stepanoffNorm_le_iSup_norm {f : ℝ → E} (hf : BddAbove (Set.range fun t : ℝ ↦ ‖f t‖)) :
    stepanoffNorm f ≤ ⨆ t : ℝ, ‖f t‖ :=
  stepanoffNorm_le_of_norm_le fun t ↦ le_ciSup hf t

private lemma setLIntegral_Ico_enorm_eq_ofReal {f : ℝ → E}
    (hf : LocallyIntegrable f volume) (x y : ℝ) :
    ∫⁻ t in Set.Ico x y, ‖f t‖ₑ = ENNReal.ofReal (∫ t in Set.Ico x y, ‖f t‖) :=
  (ofReal_integral_norm_eq_lintegral_eNorm
    ((hf.integrableOn_isCompact isCompact_Icc).mono_set Set.Ico_subset_Icc_self)).symm

private lemma locallyIntegrable_intervalIntegrable {F : Type*} [NormedAddCommGroup F]
    {g : ℝ → F} (hg : LocallyIntegrable g volume) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((hg.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hba).mpr
      ((hg.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)).symm

/-- Real `iSup` characterization of `Fourier.stepanoffNorm` for locally integrable functions. -/
theorem stepanoffNorm_eq_iSup {f : ℝ → E} (hf : LocallyIntegrable f volume)
    (hfin : stepanoffENorm f ≠ ⊤) :
    stepanoffNorm f = ⨆ x : ℝ, ∫ t in Set.Ico x (x + 1), ‖f t‖ := by
  have hunit (x : ℝ) : ∫ t in Set.Ico x (x + 1), ‖f t‖ ≤ stepanoffNorm f := by
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      ← setLIntegral_Ico_enorm_eq_ofReal hf x (x + 1), stepanoffNorm_def]
    exact ENNReal.toReal_mono hfin (setLIntegral_Ico_enorm_le_stepanoffENorm f x)
  have hsup_nn : 0 ≤ ⨆ x : ℝ, ∫ t in Set.Ico x (x + 1), ‖f t‖ :=
    (integral_nonneg fun _ ↦ norm_nonneg _).trans
      (le_ciSup ⟨stepanoffNorm f, Set.forall_mem_range.mpr hunit⟩ 0)
  apply le_antisymm
  · rw [stepanoffNorm_def, ← ENNReal.ofReal_le_ofReal_iff hsup_nn, ENNReal.ofReal_toReal hfin]
    refine stepanoffENorm_le_iff.mpr fun x ↦ ?_
    rw [setLIntegral_Ico_enorm_eq_ofReal hf x (x + 1)]
    exact ENNReal.ofReal_le_ofReal (le_ciSup ⟨stepanoffNorm f, Set.forall_mem_range.mpr hunit⟩ x)
  · exact ciSup_le hunit

/-- Unit-interval norm integral bound by `Fourier.stepanoffNorm`. -/
theorem setIntegral_Ico_norm_le_stepanoffNorm {f : ℝ → E} (hf : LocallyIntegrable f volume)
    (hfin : stepanoffENorm f ≠ ⊤) (x : ℝ) :
    ∫ t in Set.Ico x (x + 1), ‖f t‖ ≤ stepanoffNorm f := by
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
    ← setLIntegral_Ico_enorm_eq_ofReal hf x (x + 1), stepanoffNorm_def]
  exact ENNReal.toReal_mono hfin (setLIntegral_Ico_enorm_le_stepanoffENorm f x)

private lemma setLIntegral_biUnion_finset_le {ι : Type*} (s : Finset ι) (A : ι → Set ℝ)
    (g : ℝ → ℝ≥0∞) : ∫⁻ t in ⋃ i ∈ s, A i, g t ≤ ∑ i ∈ s, ∫⁻ t in A i, g t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    refine (lintegral_mono' (Measure.restrict_union_le _ _) le_rfl).trans ?_
    rw [lintegral_add_measure]; exact add_le_add le_rfl ih

/-- Bound on `∫ t in a..b, ‖f t‖` (`a ≤ b`) in terms of `Fourier.stepanoffNorm`. -/
theorem intervalIntegral_norm_le_stepanoffNorm {f : ℝ → E} (hf : LocallyIntegrable f volume)
    (hfin : stepanoffENorm f ≠ ⊤) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖f t‖ ≤ (Nat.ceil (b - a) : ℝ) * stepanoffNorm f := by
  have hcov : Set.Ico a b ⊆ ⋃ j ∈ Finset.range (Nat.ceil (b - a)),
      Set.Ico (a + j) (a + j + 1) := fun t ht ↦ by
    rw [Set.mem_Ico] at ht
    have hfl : (Nat.floor (t - a) : ℝ) ≤ t - a := Nat.floor_le (sub_nonneg.mpr ht.1)
    have hlt : t - a < (Nat.floor (t - a) : ℝ) + 1 := Nat.lt_floor_add_one (t - a)
    refine Set.mem_iUnion₂.mpr ⟨Nat.floor (t - a), Finset.mem_range.mpr (Nat.cast_lt.mp
      (hfl.trans_lt ((sub_lt_sub_right ht.2 a).trans_le (Nat.le_ceil (b - a))))),
      ⟨by linarith, by linarith⟩⟩
  have hle : ∫⁻ t in Set.Ico a b, ‖f t‖ₑ ≤ (Nat.ceil (b - a) : ℝ≥0∞) * stepanoffENorm f := by
    calc
      ∫⁻ t in Set.Ico a b, ‖f t‖ₑ
          ≤ ∫⁻ t in ⋃ j ∈ Finset.range (Nat.ceil (b - a)), Set.Ico (a + j) (a + j + 1), ‖f t‖ₑ :=
            lintegral_mono_set hcov
      _ ≤ ∑ j ∈ Finset.range (Nat.ceil (b - a)), ∫⁻ t in Set.Ico (a + j) (a + j + 1), ‖f t‖ₑ :=
            setLIntegral_biUnion_finset_le _ _ _
      _ ≤ ∑ _ ∈ Finset.range (Nat.ceil (b - a)), stepanoffENorm f :=
            Finset.sum_le_sum fun j _ ↦ setLIntegral_Ico_enorm_le_stepanoffENorm f (a + j)
      _ = (Nat.ceil (b - a) : ℝ≥0∞) * stepanoffENorm f := by simp [Finset.sum_const]
  rw [intervalIntegral.integral_of_le hab, ← integral_Ico_eq_integral_Ioc]
  rw [setLIntegral_Ico_enorm_eq_ofReal hf a b] at hle
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) hle
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ← stepanoffNorm_def] at hto

private lemma norm_intervalIntegral_exp_smul_le [NormedSpace ℂ E]
    {f : ℝ → E} (hf : LocallyIntegrable f volume)
    (hfin : stepanoffENorm f ≠ ⊤) (lam a b : ℝ) :
    ‖∫ t in a..b, Complex.exp (-((lam : ℂ) * Complex.I * (t : ℂ))) • f t‖ ≤
      (Nat.ceil |b - a| : ℝ) * stepanoffNorm f := by
  have hle (x y : ℝ) (hxy : x ≤ y) :
      ‖∫ t in x..y, Complex.exp (-((lam : ℂ) * Complex.I * (t : ℂ))) • f t‖ ≤
        (Nat.ceil (y - x) : ℝ) * stepanoffNorm f := by
    calc
      ‖∫ t in x..y, Complex.exp (-((lam : ℂ) * Complex.I * (t : ℂ))) • f t‖
          ≤ ∫ t in x..y, ‖Complex.exp (-((lam : ℂ) * Complex.I * (t : ℂ))) • f t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hxy
      _ = ∫ t in x..y, ‖f t‖ := intervalIntegral.integral_congr fun t _ ↦ by
            rw [norm_smul, show Complex.exp (-((lam : ℂ) * Complex.I * (t : ℂ))) =
              Complex.exp (((-lam : ℝ) : ℂ) * Complex.I * (t : ℂ)) by congr 1; push_cast; ring,
              norm_cexp_I, one_mul]
      _ ≤ (Nat.ceil (y - x) : ℝ) * stepanoffNorm f :=
            intervalIntegral_norm_le_stepanoffNorm hf hfin hxy
  rcases le_total a b with hab | hba
  · simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using hle a b hab
  · rw [intervalIntegral.integral_symm, norm_neg, abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    exact hle b a hba

end StepanoffNorm

/-! ### 2. Trigonometric Polynomials and Stepanoff Almost Periodicity -/

section StepanoffAlmostPeriodicDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Finite trigonometric polynomial `∑ lam ∈ S, exp (i * lam * t) • c lam`. -/
def trigPolynomial (S : Finset ℝ) (c : ℝ → E) (t : ℝ) : E :=
  ∑ lam ∈ S, Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ)) • c lam

/-- Function-level definitional formula for `Fourier.trigPolynomial`. -/
theorem trigPolynomial_def (S : Finset ℝ) (c : ℝ → E) :
    trigPolynomial S c =
      fun t : ℝ ↦ ∑ lam ∈ S, Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ)) • c lam := by
  unfold trigPolynomial; rfl

/-- Pointwise evaluation formula for `Fourier.trigPolynomial`. -/
@[simp, grind =] theorem trigPolynomial_apply (S : Finset ℝ) (c : ℝ → E) (t : ℝ) :
    trigPolynomial S c t =
      ∑ lam ∈ S, Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ)) • c lam := by
  unfold trigPolynomial; rfl

/-- Trigonometric polynomial over an empty frequency set vanishes identically. -/
theorem trigPolynomial_empty (c : ℝ → E) : trigPolynomial (∅ : Finset ℝ) c = 0 := by
  ext t; simp

/-- Multiplication evaluation of `Fourier.trigPolynomial` for `ℂ`-valued coefficients. -/
theorem trigPolynomial_complex_apply (S : Finset ℝ) (c : ℝ → ℂ) (t : ℝ) :
    trigPolynomial S c t =
      ∑ lam ∈ S, c lam * Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ)) := by
  simp [trigPolynomial_apply, smul_eq_mul, mul_comm]

/-- Continuity of `Fourier.trigPolynomial`. -/
@[fun_prop] theorem continuous_trigPolynomial (S : Finset ℝ) (c : ℝ → E) :
    Continuous (trigPolynomial S c) := by
  rw [trigPolynomial_def]; fun_prop

/-- A function `f : ℝ → E` is **Stepanoff almost periodic** if it is locally integrable on `ℝ`
and approximable in `Fourier.stepanoffENorm` by finite trigonometric polynomials. -/
def IsStepanoffAlmostPeriodic (f : ℝ → E) : Prop :=
  LocallyIntegrable f volume ∧
    ∀ ε > 0, ∃ (S : Finset ℝ) (c : ℝ → E),
      stepanoffENorm (fun t ↦ f t - trigPolynomial S c t) < ENNReal.ofReal ε

/-- Definitional formula for `Fourier.IsStepanoffAlmostPeriodic`. -/
theorem isStepanoffAlmostPeriodic_def (f : ℝ → E) :
    IsStepanoffAlmostPeriodic f =
      (LocallyIntegrable f volume ∧
        ∀ ε > 0, ∃ (S : Finset ℝ) (c : ℝ → E),
          stepanoffENorm (fun t ↦ f t - trigPolynomial S c t) < ENNReal.ofReal ε) := by
  unfold IsStepanoffAlmostPeriodic; rfl

/-- Equivalence characterization of `Fourier.IsStepanoffAlmostPeriodic`. -/
theorem isStepanoffAlmostPeriodic_iff (f : ℝ → E) :
    IsStepanoffAlmostPeriodic f ↔
      LocallyIntegrable f volume ∧
        ∀ ε > 0, ∃ (S : Finset ℝ) (c : ℝ → E),
          stepanoffENorm (fun t ↦ f t - trigPolynomial S c t) < ENNReal.ofReal ε := Iff.rfl

/-- Every Stepanoff almost periodic function is locally integrable on `ℝ`. -/
theorem IsStepanoffAlmostPeriodic.locallyIntegrable {f : ℝ → E}
    (hf : IsStepanoffAlmostPeriodic f) : LocallyIntegrable f volume := hf.1

private lemma stepanoffENorm_trigPolynomial_ne_top (S : Finset ℝ) (c : ℝ → E) :
    stepanoffENorm (trigPolynomial S c) ≠ ⊤ := by
  have hle (t : ℝ) : ‖trigPolynomial S c t‖ ≤ ∑ lam ∈ S, ‖c lam‖ := by
    rw [trigPolynomial_apply]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun lam _ ↦ ?_)
    rw [norm_smul, norm_cexp_I, one_mul]
  exact ((stepanoffENorm_le_of_norm_le hle).trans_lt ENNReal.ofReal_lt_top).ne

/-- Every Stepanoff almost periodic function has finite `Fourier.stepanoffENorm`. -/
theorem IsStepanoffAlmostPeriodic.stepanoffENorm_lt_top {f : ℝ → E}
    (hf : IsStepanoffAlmostPeriodic f) : stepanoffENorm f < ⊤ := by
  obtain ⟨S, c, hP⟩ := hf.2 1 one_pos
  have hf_eq : f = (fun t ↦ f t - trigPolynomial S c t) + trigPolynomial S c := by ext t; simp
  rw [hf_eq]
  have hasm : AEStronglyMeasurable (fun t ↦ f t - trigPolynomial S c t) volume :=
    hf.1.aestronglyMeasurable.sub (continuous_trigPolynomial S c).aestronglyMeasurable
  exact (stepanoffENorm_add_le hasm).trans_lt (ENNReal.add_lt_top.mpr
    ⟨hP.trans ENNReal.ofReal_lt_top, (stepanoffENorm_trigPolynomial_ne_top S c).lt_top⟩)

/-- The zero function is Stepanoff almost periodic. -/
theorem isStepanoffAlmostPeriodic_zero : IsStepanoffAlmostPeriodic (0 : ℝ → E) :=
  ⟨locallyIntegrable_zero, fun _ hε ↦ ⟨∅, fun _ ↦ 0, by
    simpa [stepanoffENorm_def] using ENNReal.ofReal_pos.mpr hε⟩⟩

/-- Every finite trigonometric polynomial is Stepanoff almost periodic. -/
theorem isStepanoffAlmostPeriodic_trigPolynomial (S : Finset ℝ) (c : ℝ → E) :
    IsStepanoffAlmostPeriodic (trigPolynomial S c) :=
  ⟨(continuous_trigPolynomial S c).locallyIntegrable, fun _ hε ↦
    ⟨S, c, by simpa [stepanoffENorm_def] using ENNReal.ofReal_pos.mpr hε⟩⟩

/-- Every constant function is Stepanoff almost periodic. -/
theorem isStepanoffAlmostPeriodic_const (c : E) :
    IsStepanoffAlmostPeriodic (fun _ : ℝ ↦ c) := by
  have hcon : (fun _ : ℝ ↦ c) = trigPolynomial {0} (fun _ ↦ c) := by ext t; simp
  exact hcon ▸ isStepanoffAlmostPeriodic_trigPolynomial {0} (fun _ ↦ c)

/-- Closure of `Fourier.IsStepanoffAlmostPeriodic` under addition. -/
theorem IsStepanoffAlmostPeriodic.add {f g : ℝ → E}
    (hf : IsStepanoffAlmostPeriodic f) (hg : IsStepanoffAlmostPeriodic g) :
    IsStepanoffAlmostPeriodic (f + g) := by
  classical
  refine ⟨hf.1.add hg.1, fun ε hε ↦ ?_⟩
  obtain ⟨S₁, c₁, h₁⟩ := hf.2 (ε / 2) (half_pos hε)
  obtain ⟨S₂, c₂, h₂⟩ := hg.2 (ε / 2) (half_pos hε)
  let c₃ : ℝ → E := fun lam ↦ (if lam ∈ S₁ then c₁ lam else 0) + (if lam ∈ S₂ then c₂ lam else 0)
  have hsum_eq (t : ℝ) : trigPolynomial (S₁ ∪ S₂) c₃ t =
      trigPolynomial S₁ c₁ t + trigPolynomial S₂ c₂ t := by
    simp only [trigPolynomial_apply, c₃, smul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left (fun x _ hx ↦ by simp [hx])]
      exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
    · rw [← Finset.sum_subset Finset.subset_union_right (fun x _ hx ↦ by simp [hx])]
      exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
  refine ⟨S₁ ∪ S₂, c₃, ?_⟩
  have hrew : (fun t ↦ (f + g) t - trigPolynomial (S₁ ∪ S₂) c₃ t) =
      (fun t ↦ f t - trigPolynomial S₁ c₁ t) + (fun t ↦ g t - trigPolynomial S₂ c₂ t) := by
    ext t; simp only [Pi.add_apply, hsum_eq t]; abel
  rw [hrew]
  have hasm : AEStronglyMeasurable (fun t ↦ f t - trigPolynomial S₁ c₁ t) volume :=
    hf.1.aestronglyMeasurable.sub (continuous_trigPolynomial S₁ c₁).aestronglyMeasurable
  exact (stepanoffENorm_add_le hasm).trans_lt ((ENNReal.add_lt_add h₁ h₂).trans_eq (by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]))

/-- Closure of `Fourier.IsStepanoffAlmostPeriodic` under scalar multiplication. -/
theorem IsStepanoffAlmostPeriodic.smul {f : ℝ → E} (hf : IsStepanoffAlmostPeriodic f) (a : ℂ) :
    IsStepanoffAlmostPeriodic (a • f) := by
  refine ⟨hf.1.smul a, fun ε hε ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨∅, fun _ ↦ 0, by simpa [stepanoffENorm_def] using ENNReal.ofReal_pos.mpr hε⟩
  obtain ⟨S, c, hP⟩ := hf.2 (ε / ‖a‖) (div_pos hε (norm_pos_iff.mpr ha))
  refine ⟨S, fun lam ↦ a • c lam, ?_⟩
  have hrew : (fun t ↦ (a • f) t - trigPolynomial S (fun lam ↦ a • c lam) t) =
      a • (fun t ↦ f t - trigPolynomial S c t) := by
    ext t; simp only [Pi.smul_apply, trigPolynomial_apply, Finset.smul_sum, smul_sub, smul_comm a]
  rw [hrew, stepanoffENorm_smul, ← ofReal_norm]
  have hmul := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr ha)).ne'
    ENNReal.ofReal_ne_top hP
  rwa [← ENNReal.ofReal_mul (norm_nonneg a), mul_div_cancel₀ _ (norm_ne_zero_iff.mpr ha)] at hmul

/-- Closure of `Fourier.IsStepanoffAlmostPeriodic` under negation. -/
theorem IsStepanoffAlmostPeriodic.neg {f : ℝ → E} (hf : IsStepanoffAlmostPeriodic f) :
    IsStepanoffAlmostPeriodic (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1)

/-- Closure of `Fourier.IsStepanoffAlmostPeriodic` under subtraction. -/
theorem IsStepanoffAlmostPeriodic.sub {f g : ℝ → E}
    (hf : IsStepanoffAlmostPeriodic f) (hg : IsStepanoffAlmostPeriodic g) :
    IsStepanoffAlmostPeriodic (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Every continuous `P`-periodic function (`0 < P`) is Stepanoff almost periodic. -/
theorem isStepanoffAlmostPeriodic_of_periodic [CompleteSpace E] {f : ℝ → E} {P : ℝ}
    (hf : Continuous f) (hP : 0 < P) (hfP : Function.Periodic f P) :
    IsStepanoffAlmostPeriodic f := by
  have : Fact (0 < P) := ⟨hP⟩
  refine ⟨hf.locallyIntegrable, fun ε hε ↦ ?_⟩
  have hrel : ∀ a b : ℝ, QuotientAddGroup.leftRel (AddSubgroup.zmultiples P) a b → f a = f b := by
    intro a b hab
    obtain ⟨k, hk⟩ := QuotientAddGroup.leftRel_apply.mp hab
    have hk' : -a + b = (k : ℝ) * P := by simpa [zsmul_eq_mul] using hk.symm
    have hsub : b = a + (k : ℝ) * P := by linarith
    rw [hsub, hfP.int_mul k a]
  let g : C(AddCircle P, E) := ⟨Quotient.lift f hrel, hf.quotient_lift hrel⟩
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp
    (AddCircle.tendstoUniformly_circleCesaroMean g) (ε / 2) (half_pos hε)).exists
  let S : Finset ℝ := (Finset.Ioo (-(N : ℤ)) N).image (fun k : ℤ ↦ 2 * Real.pi * k / P)
  let c : ℝ → E := fun lam ↦
    ((1 - |(lam * P / (2 * Real.pi))| / N : ℝ) : ℂ) •
      AddCircle.fourierCoeff g (Int.floor (lam * P / (2 * Real.pi) + 1 / 2))
  have hinj : Function.Injective (fun k : ℤ ↦ 2 * Real.pi * k / P) := fun k₁ k₂ hk ↦ by
    have hmul := congrArg (fun x ↦ x * P / (2 * Real.pi)) hk
    field_simp [hP.ne', Real.two_pi_pos.ne'] at hmul
    exact Int.cast_injective hmul
  refine ⟨S, c, ?_⟩
  have htrig (t : ℝ) :
      trigPolynomial S c t = AddCircle.circleCesaroMean N g (t : AddCircle P) := by
    rw [AddCircle.circleCesaroMean_eq_sum, trigPolynomial_apply,
      Finset.sum_image fun k₁ _ k₂ _ hk ↦ hinj hk]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have harg : 2 * Real.pi * (k : ℝ) / P * P / (2 * Real.pi) = (k : ℝ) := by
      field_simp [hP.ne', Real.two_pi_pos.ne']
    have hfl : Int.floor ((k : ℝ) + 1 / 2) = k :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hexp : Complex.exp (((2 * Real.pi * k / P : ℝ) : ℂ) * Complex.I * (t : ℂ)) =
        AddCircle.fourier k (t : AddCircle P) := by
      rw [AddCircle.fourier_coe_apply]; congr 1; push_cast; ring
    dsimp only [c]; rw [harg, hfl, hexp, smul_comm]
  have hbound (t : ℝ) : ‖f t - trigPolynomial S c t‖ ≤ ε / 2 := by
    rw [htrig]
    change ‖g (t : AddCircle P) - AddCircle.circleCesaroMean N g (t : AddCircle P)‖ ≤ ε / 2
    rw [← dist_eq_norm]
    exact (hN (t : AddCircle P)).le
  exact (stepanoffENorm_le_of_norm_le hbound).trans_lt
    (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε))

end StepanoffAlmostPeriodicDefs

/-! ### 3. Ergodic Means, Bohr–Fourier Coefficients, and Countable Spectrum -/

section BohrFourier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private noncomputable def bohrAvg (f : ℝ → E) (lam T : ℝ) : E :=
  (((2 * T)⁻¹ : ℝ) : ℂ) • ∫ t in (-T)..T, Complex.exp (-((lam : ℂ) * Complex.I * (t : ℂ))) • f t

private lemma intervalIntegrable_cexp_smul {f : ℝ → E} (hf : LocallyIntegrable f volume)
    (lam a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-((lam : ℂ) * Complex.I * (t : ℂ))) • f t)
      volume a b :=
  (locallyIntegrable_intervalIntegrable hf a b).continuousOn_smul
    (by fun_prop : Continuous _).continuousOn

/-- Two-sided Bohr–Fourier ergodic mean predicate. -/
def HasBohrFourierMean (f : ℝ → E) (lam : ℝ) (c : E) : Prop :=
  Tendsto (bohrAvg f lam) atTop (𝓝 c)

/-- Definitional formula for `Fourier.HasBohrFourierMean`. -/
theorem hasBohrFourierMean_def (f : ℝ → E) (lam : ℝ) (c : E) :
    HasBohrFourierMean f lam c =
      Tendsto (fun T : ℝ ↦ (((2 * T)⁻¹ : ℝ) : ℂ) •
        ∫ t in (-T)..T, Complex.exp (-((lam : ℂ) * Complex.I * (t : ℂ))) • f t) atTop (𝓝 c) := by
  unfold HasBohrFourierMean bohrAvg; rfl

/-- Equivalence characterization of `Fourier.HasBohrFourierMean`. -/
theorem hasBohrFourierMean_iff (f : ℝ → E) (lam : ℝ) (c : E) :
    HasBohrFourierMean f lam c ↔
      Tendsto (fun T : ℝ ↦ (((2 * T)⁻¹ : ℝ) : ℂ) •
        ∫ t in (-T)..T, Complex.exp (-((lam : ℂ) * Complex.I * (t : ℂ))) • f t) atTop (𝓝 c) :=
  Iff.rfl

/-- Uniqueness of the two-sided Bohr–Fourier ergodic mean. -/
theorem HasBohrFourierMean.unique {f : ℝ → E} {lam : ℝ} {c₁ c₂ : E}
    (h₁ : HasBohrFourierMean f lam c₁) (h₂ : HasBohrFourierMean f lam c₂) : c₁ = c₂ :=
  tendsto_nhds_unique h₁ h₂

/-- The Bohr–Fourier coefficient of `f` at frequency `lam`. -/
def bohrFourierCoeff (f : ℝ → E) (lam : ℝ) : E :=
  limUnder atTop (bohrAvg f lam)

/-- Definitional formula for `Fourier.bohrFourierCoeff`. -/
theorem bohrFourierCoeff_def (f : ℝ → E) (lam : ℝ) :
    bohrFourierCoeff f lam =
      limUnder atTop (fun T : ℝ ↦ (((2 * T)⁻¹ : ℝ) : ℂ) •
        ∫ t in (-T)..T, Complex.exp (-((lam : ℂ) * Complex.I * (t : ℂ))) • f t) := by
  unfold bohrFourierCoeff bohrAvg; rfl

/-- Identification of `Fourier.bohrFourierCoeff` from `Fourier.HasBohrFourierMean`. -/
theorem HasBohrFourierMean.bohrFourierCoeff_eq {f : ℝ → E} {lam : ℝ} {c : E}
    (hc : HasBohrFourierMean f lam c) : bohrFourierCoeff f lam = c := by
  unfold bohrFourierCoeff; exact hc.limUnder_eq

/-- The Bohr spectrum `{lam : ℝ | bohrFourierCoeff f lam ≠ 0}`. -/
def bohrSpectrum (f : ℝ → E) : Set ℝ :=
  {lam : ℝ | bohrFourierCoeff f lam ≠ 0}

/-- Definitional formula for `Fourier.bohrSpectrum`. -/
theorem bohrSpectrum_def (f : ℝ → E) :
    bohrSpectrum f = {lam : ℝ | bohrFourierCoeff f lam ≠ 0} := by
  unfold bohrSpectrum; rfl

/-- Membership characterization for `Fourier.bohrSpectrum`. -/
@[simp, grind =] theorem mem_bohrSpectrum_iff (f : ℝ → E) (lam : ℝ) :
    lam ∈ bohrSpectrum f ↔ bohrFourierCoeff f lam ≠ 0 := Iff.rfl

private lemma tendsto_bohrAvg_cexp_zero {μ : ℝ} (hμ : μ ≠ 0) :
    Tendsto (fun T : ℝ ↦ (((2 * T)⁻¹ : ℝ) : ℂ) *
      ∫ t in (-T)..T, Complex.exp ((μ : ℂ) * Complex.I * (t : ℂ))) atTop (𝓝 0) := by
  have hderiv (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((μ : ℂ) * Complex.I * (s : ℂ)) / ((μ : ℂ) * Complex.I))
        (Complex.exp ((μ : ℂ) * Complex.I * (t : ℂ))) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ (μ : ℂ) * Complex.I * (s : ℂ)) ((μ : ℂ) * Complex.I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((μ : ℂ) * Complex.I)
    have hne : (μ : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hμ) Complex.I_ne_zero
    have hd := (hmul.cexp).div_const ((μ : ℂ) * Complex.I)
    rwa [mul_div_cancel_right₀ _ hne] at hd
  have hint (T : ℝ) :
      ∫ t in (-T)..T, Complex.exp ((μ : ℂ) * Complex.I * (t : ℂ)) =
        (Complex.exp ((μ : ℂ) * Complex.I * (T : ℂ)) -
          Complex.exp ((μ : ℂ) * Complex.I * ((-T : ℝ) : ℂ))) / ((μ : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp ((μ : ℂ) * Complex.I * (t : ℂ))).intervalIntegrable _ _)]
    ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id (a := 1 / |μ|))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [hint T, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnum : ‖Complex.exp ((μ : ℂ) * Complex.I * (T : ℂ)) -
      Complex.exp ((μ : ℂ) * Complex.I * ((-T : ℝ) : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_cexp_I, norm_cexp_I]; norm_num)
  have hden : ‖(μ : ℂ) * Complex.I‖ = |μ| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  rw [hden]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (abs_nonneg μ))
    (by positivity)).trans_eq (by dsimp; field_simp [hT.ne'])

private lemma hasBohrFourierMean_cexp_const [CompleteSpace E] (μ lam : ℝ) (c : E) :
    HasBohrFourierMean (fun t ↦ Complex.exp ((μ : ℂ) * Complex.I * (t : ℂ)) • c) lam
      (if lam = μ then c else 0) := by
  change Tendsto (fun T ↦ bohrAvg (fun t ↦ Complex.exp ((μ : ℂ) * Complex.I * (t : ℂ)) • c) lam T)
    atTop (𝓝 (if lam = μ then c else 0))
  have hrew (t : ℝ) :
      Complex.exp (-((lam : ℂ) * Complex.I * (t : ℂ))) •
          (Complex.exp ((μ : ℂ) * Complex.I * (t : ℂ)) • c) =
        Complex.exp (((μ - lam : ℝ) : ℂ) * Complex.I * (t : ℂ)) • c := by
    rw [← mul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  have havg (T : ℝ) :
      bohrAvg (fun t ↦ Complex.exp ((μ : ℂ) * Complex.I * (t : ℂ)) • c) lam T =
        ((((2 * T)⁻¹ : ℝ) : ℂ) *
          ∫ t in (-T)..T, Complex.exp (((μ - lam : ℝ) : ℂ) * Complex.I * (t : ℂ))) • c := by
    dsimp only [bohrAvg]; simp_rw [hrew]; rw [intervalIntegral.integral_smul_const, smul_smul]
  simp_rw [havg]
  by_cases h : lam = μ
  · subst h
    simp only [↓reduceIte, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul, mul_one]
    have h1 : Tendsto (fun T : ℝ ↦ (((2 * T)⁻¹ : ℝ) : ℂ) * ((T + T : ℝ) : ℂ)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have h2T : (2 * T : ℝ) ≠ 0 := by linarith
      rw [show (T + T : ℝ) = 2 * T by ring, ← Complex.ofReal_mul, inv_mul_cancel₀ h2T,
        Complex.ofReal_one]
    simpa only [one_smul] using h1.smul_const c
  · simp only [h, ↓reduceIte]
    simpa only [zero_smul] using
      (tendsto_bohrAvg_cexp_zero (sub_ne_zero.mpr (Ne.symm h))).smul_const c

/-- Exact Bohr–Fourier mean of a finite trigonometric polynomial. -/
theorem hasBohrFourierMean_trigPolynomial [CompleteSpace E] (S : Finset ℝ) (c : ℝ → E)
    (lam : ℝ) : HasBohrFourierMean (trigPolynomial S c) lam (if lam ∈ S then c lam else 0) := by
  classical
  change Tendsto (fun T ↦ bohrAvg (trigPolynomial S c) lam T) atTop
    (𝓝 (if lam ∈ S then c lam else 0))
  have hsum (T : ℝ) :
      bohrAvg (trigPolynomial S c) lam T =
        ∑ μ ∈ S, bohrAvg (fun t ↦ Complex.exp ((μ : ℂ) * Complex.I * (t : ℂ)) • c μ) lam T := by
    dsimp only [bohrAvg]
    simp_rw [trigPolynomial_apply, Finset.smul_sum]
    rw [intervalIntegral.integral_finsetSum fun μ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _, Finset.smul_sum]
  simp_rw [hsum]
  simpa [Finset.sum_ite_eq'] using
    tendsto_finsetSum S fun μ _ ↦ hasBohrFourierMean_cexp_const μ lam (c μ)

/-- Exact Bohr–Fourier coefficient of a finite trigonometric polynomial. -/
@[simp, grind =] theorem bohrFourierCoeff_trigPolynomial [CompleteSpace E]
    (S : Finset ℝ) (c : ℝ → E) (lam : ℝ) :
    bohrFourierCoeff (trigPolynomial S c) lam = if lam ∈ S then c lam else 0 :=
  (hasBohrFourierMean_trigPolynomial S c lam).bohrFourierCoeff_eq

private lemma bohrAvg_sub {f g : ℝ → E} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (lam T : ℝ) :
    bohrAvg f lam T - bohrAvg g lam T = bohrAvg (f - g) lam T := by
  simp only [bohrAvg, ← smul_sub,
    ← intervalIntegral.integral_sub (intervalIntegrable_cexp_smul hf lam _ _)
      (intervalIntegrable_cexp_smul hg lam _ _)]
  rfl

private lemma norm_bohrAvg_sub_le {f g : ℝ → E} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (hfin : stepanoffENorm (f - g) ≠ ⊤)
    (lam : ℝ) {T : ℝ} (hT : 0 < T) :
    ‖bohrAvg f lam T - bohrAvg g lam T‖ ≤ (1 + (2 * T)⁻¹) * stepanoffNorm (f - g) := by
  rw [bohrAvg_sub hf hg, bohrAvg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbd := norm_intervalIntegral_exp_smul_le (hf.sub hg) hfin lam (-T) T
  have hceil : (Nat.ceil |T - -T| : ℝ) ≤ 2 * T + 1 := by
    rw [sub_neg_eq_add, show T + T = 2 * T by ring, abs_of_pos (by linarith)]
    exact (Nat.ceil_lt_add_one (by linarith)).le
  calc
    (2 * T)⁻¹ * ‖∫ t in (-T)..T, Complex.exp (-((lam : ℂ) * Complex.I * (t : ℂ))) • (f - g) t‖
        ≤ (2 * T)⁻¹ * ((Nat.ceil |T - -T| : ℝ) * stepanoffNorm (f - g)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
    _ ≤ (2 * T)⁻¹ * ((2 * T + 1) * stepanoffNorm (f - g)) := by
          gcongr; exact stepanoffNorm_nonneg _
    _ = (1 + (2 * T)⁻¹) * stepanoffNorm (f - g) := by field_simp [hT.ne']

/-- **Existence of Bohr–Fourier coefficients** for Stepanoff almost periodic functions. -/
theorem IsStepanoffAlmostPeriodic.tendsto_bohrFourierCoeff [CompleteSpace E] {f : ℝ → E}
    (hf : IsStepanoffAlmostPeriodic f) (lam : ℝ) :
    HasBohrFourierMean f lam (bohrFourierCoeff f lam) := by
  have hcauchy : Cauchy (atTop.map (bohrAvg f lam)) := by
    rw [Metric.cauchy_iff]
    refine ⟨atTop_neBot.map _, fun ε hε ↦ ?_⟩
    obtain ⟨S, c, hP⟩ := hf.2 (ε / 8) (by positivity)
    have hP_fin : stepanoffENorm (fun t ↦ f t - trigPolynomial S c t) ≠ ⊤ :=
      (hP.trans ENNReal.ofReal_lt_top).ne
    have hP_norm : stepanoffNorm (f - trigPolynomial S c) < ε / 8 :=
      ENNReal.toReal_lt_of_lt_ofReal hP
    obtain ⟨U, hU_mem, hU_diam⟩ := (Metric.cauchy_iff.mp
      (hasBohrFourierMean_trigPolynomial S c lam).cauchy_map).2 (ε / 2) (half_pos hε)
    rcases (mem_map.trans mem_atTop_sets).mp hU_mem with ⟨T₁, hT₁⟩
    refine ⟨(bohrAvg f lam) '' Set.Ici (max T₁ 1),
      mem_map.mpr (mem_atTop_sets.mpr ⟨max T₁ 1, fun T hT ↦ ⟨T, hT, rfl⟩⟩), ?_⟩
    rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩
    have hbd (S₀ : ℝ) (hS₀ : 1 ≤ S₀) :
        ‖bohrAvg f lam S₀ - bohrAvg (trigPolynomial S c) lam S₀‖ ≤ ε / 4 := by
      refine (norm_bohrAvg_sub_le hf.1 (continuous_trigPolynomial S c).locallyIntegrable hP_fin lam
        (by linarith)).trans ?_
      have hfac : 1 + (2 * S₀)⁻¹ ≤ 2 := by
        linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ 2 * S₀)]
      nlinarith [stepanoffNorm_nonneg (f - trigPolynomial S c)]
    have h1 := hbd T ((le_max_right T₁ 1).trans hT)
    have h2 := hbd T' ((le_max_right T₁ 1).trans hT')
    have h3 :
        ‖bohrAvg (trigPolynomial S c) lam T - bohrAvg (trigPolynomial S c) lam T'‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact hU_diam _ (hT₁ T ((le_max_left T₁ 1).trans hT)) _
        (hT₁ T' ((le_max_left T₁ 1).trans hT'))
    rw [dist_eq_norm]
    have htri : bohrAvg f lam T - bohrAvg f lam T' =
        (bohrAvg f lam T - bohrAvg (trigPolynomial S c) lam T) +
          ((bohrAvg (trigPolynomial S c) lam T - bohrAvg (trigPolynomial S c) lam T') +
          (bohrAvg (trigPolynomial S c) lam T' - bohrAvg f lam T')) := by abel
    rw [htri]
    refine ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans_lt ?_
    rw [norm_sub_rev (bohrAvg (trigPolynomial S c) lam T') (bohrAvg f lam T')]
    linarith
  obtain ⟨c, hc⟩ := CompleteSpace.complete hcauchy
  have hc' : HasBohrFourierMean f lam c := hc
  rwa [hc'.bohrFourierCoeff_eq]

/-- Bound on each Bohr–Fourier coefficient by `Fourier.stepanoffNorm`. -/
theorem IsStepanoffAlmostPeriodic.norm_bohrFourierCoeff_le_stepanoffNorm [CompleteSpace E]
    {f : ℝ → E} (hf : IsStepanoffAlmostPeriodic f) (lam : ℝ) :
    ‖bohrFourierCoeff f lam‖ ≤ stepanoffNorm f := by
  have h2T : Tendsto (fun T : ℝ ↦ (2 * T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)
  have hrhs : Tendsto (fun T : ℝ ↦ (1 + (2 * T)⁻¹) * stepanoffNorm f) atTop
      (𝓝 (1 * stepanoffNorm f)) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add h2T).mul_const
      (stepanoffNorm f)
  have hle : ∀ᶠ T : ℝ in atTop, ‖bohrAvg f lam T‖ ≤ (1 + (2 * T)⁻¹) * stepanoffNorm f := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hsub0 : f - (fun _ : ℝ ↦ (0 : E)) = f := by ext t; simp
    have hfin0 : stepanoffENorm (f - fun _ : ℝ ↦ (0 : E)) ≠ ⊤ := by
      rw [hsub0]; exact hf.stepanoffENorm_lt_top.ne
    simpa [bohrAvg, hsub0] using norm_bohrAvg_sub_le hf.1 locallyIntegrable_zero hfin0 lam hT
  simpa using le_of_tendsto_of_tendsto (hf.tendsto_bohrFourierCoeff lam).norm hrhs hle

/-- Linearity of `Fourier.bohrFourierCoeff` under subtraction. -/
theorem IsStepanoffAlmostPeriodic.bohrFourierCoeff_sub [CompleteSpace E] {f g : ℝ → E}
    (hf : IsStepanoffAlmostPeriodic f) (hg : IsStepanoffAlmostPeriodic g) (lam : ℝ) :
    bohrFourierCoeff (f - g) lam = bohrFourierCoeff f lam - bohrFourierCoeff g lam := by
  have hmean : HasBohrFourierMean (f - g) lam (bohrFourierCoeff f lam - bohrFourierCoeff g lam) :=
    ((hf.tendsto_bohrFourierCoeff lam).sub (hg.tendsto_bohrFourierCoeff lam)).congr
      fun T ↦ bohrAvg_sub hf.1 hg.1 lam T
  exact hmean.bohrFourierCoeff_eq

/-- **Countability of the Bohr spectrum** of a Stepanoff almost periodic function. -/
theorem IsStepanoffAlmostPeriodic.countable_bohrSpectrum [CompleteSpace E] {f : ℝ → E}
    (hf : IsStepanoffAlmostPeriodic f) : (bohrSpectrum f).Countable := by
  have hsub : bohrSpectrum f ⊆
      ⋃ n : ℕ, {lam : ℝ | (1 : ℝ) / (n + 1 : ℝ) ≤ ‖bohrFourierCoeff f lam‖} := by
    intro lam hlam
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hlam)
    exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
  refine (Set.countable_iUnion fun n ↦ ?_).mono hsub
  obtain ⟨S, c, hP⟩ := hf.2 (1 / (n + 1 : ℝ)) (by positivity)
  have hP_norm : stepanoffNorm (f - trigPolynomial S c) < 1 / (n + 1 : ℝ) :=
    ENNReal.toReal_lt_of_lt_ofReal hP
  refine (S.finite_toSet.subset fun lam hlam ↦ ?_).countable
  by_contra hnot
  have hnot' : lam ∉ S := hnot
  have hcoeff : bohrFourierCoeff f lam = bohrFourierCoeff (f - trigPolynomial S c) lam := by
    rw [hf.bohrFourierCoeff_sub (isStepanoffAlmostPeriodic_trigPolynomial S c) lam,
      bohrFourierCoeff_trigPolynomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot'), sub_zero]
  have hbd := hcoeff ▸
    (hf.sub (isStepanoffAlmostPeriodic_trigPolynomial S c)).norm_bohrFourierCoeff_le_stepanoffNorm
      lam
  exact absurd (hlam.trans hbd) (not_le.mpr hP_norm)

end BohrFourier

/-! ### 4. The Bochner–Fejér Kernel and Approximation Theorem -/

section BochnerFejer

/-- Multidimensional Bochner–Fejér kernel `∏ j, M⁻¹ * ‖∑_{m=0}^{M-1} exp(i m ω_j u)‖²`. -/
def bohrFejerKernel {r : ℕ} (M : ℕ) (ω : Fin r → ℝ) (u : ℝ) : ℝ :=
  ∏ j : Fin r, (M : ℝ)⁻¹ *
    ‖∑ m ∈ Finset.range M, Complex.exp ((m : ℂ) * (ω j : ℂ) * Complex.I * (u : ℂ))‖ ^ 2

/-- Function-level definitional formula for `Fourier.bohrFejerKernel`. -/
theorem bohrFejerKernel_def {r : ℕ} (M : ℕ) (ω : Fin r → ℝ) :
    bohrFejerKernel M ω = fun u : ℝ ↦ ∏ j : Fin r, (M : ℝ)⁻¹ *
      ‖∑ m ∈ Finset.range M, Complex.exp ((m : ℂ) * (ω j : ℂ) * Complex.I * (u : ℂ))‖ ^ 2 := by
  unfold bohrFejerKernel; rfl

/-- Pointwise evaluation formula for `Fourier.bohrFejerKernel`. -/
@[simp, grind =] theorem bohrFejerKernel_apply {r : ℕ} (M : ℕ) (ω : Fin r → ℝ) (u : ℝ) :
    bohrFejerKernel M ω u = ∏ j : Fin r, (M : ℝ)⁻¹ *
      ‖∑ m ∈ Finset.range M, Complex.exp ((m : ℂ) * (ω j : ℂ) * Complex.I * (u : ℂ))‖ ^ 2 := by
  unfold bohrFejerKernel; rfl

/-- Nonnegativity of `Fourier.bohrFejerKernel`. -/
theorem bohrFejerKernel_nonneg {r : ℕ} (M : ℕ) (ω : Fin r → ℝ) (u : ℝ) :
    0 ≤ bohrFejerKernel M ω u :=
  Finset.prod_nonneg fun _ _ ↦ by positivity

private lemma card_pair_sub_eq (M : ℕ) {k : ℤ} (hk : k ∈ Finset.Ioo (-(M : ℤ)) M) :
    (Finset.filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k)
      (Finset.range M ×ˢ Finset.range M)).card = M - k.natAbs := by
  rw [Finset.mem_Ioo] at hk
  rw [← Finset.card_range (M - k.natAbs)]
  rcases le_or_gt 0 k with hk0 | hk0
  · refine Finset.card_bij (fun (p : ℕ × ℕ) _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_range]; omega
    · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_filter] at hp₁ hp₂; exact Prod.ext (by omega) heq
    · intro n hn; rw [Finset.mem_range] at hn
      exact ⟨(n + k.natAbs, n), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
  · refine Finset.card_bij (fun (p : ℕ × ℕ) _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_range]; omega
    · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_filter] at hp₁ hp₂; exact Prod.ext heq (by omega)
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨(m, m + k.natAbs), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩

private lemma fejer1D_norm_sq_eq_sum {M : ℕ} (hM : 0 < M) (α u : ℝ) :
    (((M : ℝ)⁻¹ * ‖∑ m ∈ Finset.range M,
        Complex.exp ((m : ℂ) * (α : ℂ) * Complex.I * (u : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Finset.Ioo (-(M : ℤ)) M,
        ((1 - |(k : ℝ)| / M : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (α : ℂ) * Complex.I * (u : ℂ)) := by
  let z : ℂ := Complex.exp ((α : ℂ) * Complex.I * (u : ℂ))
  have hz_norm : ‖z‖ = 1 := norm_cexp_I α u
  have hz_conj : starRingEnd ℂ z = z⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj', hz_norm]; norm_num)
  have hterm (m : ℕ) : Complex.exp ((m : ℂ) * (α : ℂ) * Complex.I * (u : ℂ)) = z ^ m := by
    rw [← Complex.exp_natCast_mul]; congr 1; ring
  have hsq : ((‖∑ m ∈ Finset.range M, z ^ m‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, z ^ ((m : ℤ) - (n : ℤ)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_pow, hz_conj, ← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_neg,
      ← zpow_add₀ (norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)), sub_eq_add_neg]
  have hreidx :
      (∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, z ^ ((m : ℤ) - (n : ℤ))) =
        ∑ k ∈ Finset.Ioo (-(M : ℤ)) M, ((M - k.natAbs : ℕ) : ℂ) * z ^ k := by
    rw [← Finset.sum_product']
    refine (Finset.sum_fiberwise_of_maps_to (t := Finset.Ioo (-(M : ℤ)) M)
      (g := fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ)) (fun p hp ↦ by
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_Ioo]; omega)
      (fun p ↦ z ^ ((p.1 : ℤ) - (p.2 : ℤ)))).symm.trans ?_
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hcongr : ∑ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k)
        (Finset.range M ×ˢ Finset.range M), z ^ ((p.1 : ℤ) - (p.2 : ℤ)) =
        ∑ _ ∈ Finset.filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = k)
          (Finset.range M ×ˢ Finset.range M), z ^ k :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, card_pair_sub_eq M hk, nsmul_eq_mul]
  simp_rw [hterm, Complex.ofReal_mul, hsq, hreidx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ioo] at hk
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hcoef : (M : ℝ)⁻¹ * ((M - k.natAbs : ℕ) : ℝ) = 1 - |(k : ℝ)| / M := by
    rw [Nat.cast_sub (by omega : k.natAbs ≤ M), Nat.cast_natAbs, Int.cast_abs]; field_simp [hM_ne]
  have hz_k : z ^ k = Complex.exp ((k : ℂ) * (α : ℂ) * Complex.I * (u : ℂ)) := by
    rw [← Complex.exp_intCast_mul]; congr 1; ring
  rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hcoef, hz_k]

/-- Finite trigonometric polynomial expansion of `Fourier.bohrFejerKernel`. -/
theorem ofReal_bohrFejerKernel_eq_sum {r M : ℕ} (hM : 0 < M) (ω : Fin r → ℝ) (u : ℝ) :
    ((bohrFejerKernel M ω u : ℝ) : ℂ) =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Ioo (-(M : ℤ)) M),
        ((∏ j : Fin r, (1 - |(k j : ℝ)| / M) : ℝ) : ℂ) *
          Complex.exp (((∑ j : Fin r, (k j : ℝ) * ω j : ℝ) : ℂ) * Complex.I * (u : ℂ)) := by
  rw [bohrFejerKernel_apply, Complex.ofReal_prod]
  simp_rw [fejer1D_norm_sq_eq_sum hM, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.exp_sum]
  congr 2; push_cast; simp_rw [Finset.sum_mul]

private lemma exists_rat_basis_repr (S : Finset ℝ) :
    ∃ (r : ℕ) (ω : Fin r → ℝ) (m : ℝ → Fin r → ℤ),
      (∀ a : Fin r → ℤ, (∑ j : Fin r, (a j : ℝ) * ω j = 0) → ∀ j, a j = 0) ∧
      (∀ lam ∈ S, lam = ∑ j : Fin r, (m lam j : ℝ) * ω j) := by
  let V : Submodule ℚ ℝ := Submodule.span ℚ (S : Set ℝ)
  have : FiniteDimensional ℚ V := Module.Finite.span_of_finite ℚ S.finite_toSet
  let r : ℕ := Module.finrank ℚ V
  let b : Module.Basis (Fin r) ℚ V := Module.finBasis ℚ V
  let β : Fin r → ℝ := fun j ↦ (b j : ℝ)
  let D : ℕ := ∏ lam ∈ S.attach, ∏ j : Fin r,
      (b.repr ⟨lam.val, Submodule.subset_span lam.property⟩ j).den
  have hD_pos : 0 < D := Finset.prod_pos fun lam _ ↦ Finset.prod_pos fun j _ ↦
    (b.repr ⟨lam.val, Submodule.subset_span lam.property⟩ j).den_pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let ω : Fin r → ℝ := fun j ↦ β j / (D : ℝ)
  let m : ℝ → Fin r → ℤ := fun lam j ↦
    if h : lam ∈ S then
      let q : ℚ := b.repr ⟨lam, Submodule.subset_span h⟩ j
      q.num * ((D / q.den : ℕ) : ℤ)
    else 0
  refine ⟨r, ω, m, ?_, ?_⟩
  · intro a ha j
    have ha' : ∑ i : Fin r, (a i : ℚ) • (b i : V) = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum]
      simp_rw [Submodule.coe_smul, Rat.smul_def, Rat.cast_intCast]
      have hmul := congrArg (· * (D : ℝ)) ha
      simp only [Finset.sum_mul, zero_mul] at hmul
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hmul
      dsimp only [ω, β]
      rw [mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hD_pos.ne')]
    exact Int.cast_injective
      ((Fintype.linearIndependent_iff.mp b.linearIndependent) (fun i ↦ (a i : ℚ)) ha' j)
  · intro lam hlam
    have hrepr := congrArg Subtype.val (b.sum_repr ⟨lam, Submodule.subset_span hlam⟩)
    rw [Submodule.coe_sum] at hrepr
    simp_rw [Submodule.coe_smul, Rat.smul_def] at hrepr
    conv_lhs => rw [← hrepr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set q : ℚ := b.repr ⟨lam, Submodule.subset_span hlam⟩ j
    have hdvd : q.den ∣ D := (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun x : {y // y ∈ S} ↦ ∏ i : Fin r,
        (b.repr ⟨x.val, Submodule.subset_span x.property⟩ i).den) (Finset.mem_attach S ⟨lam, hlam⟩))
    have hq_eq : ((m lam j : ℤ) : ℚ) / (D : ℚ) = q := by
      have hm_eq : m lam j = q.num * ((D / q.den : ℕ) : ℤ) := by
        simp only [m, hlam, ↓reduceDIte]; rfl
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      rw [hm_eq, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne,
        show (q.num : ℚ) * ((D : ℚ) / (q.den : ℚ)) / (D : ℚ) =
          ((q.num : ℚ) / (q.den : ℚ)) * ((D : ℚ) / (D : ℚ)) by ring,
        div_self hD_ne, mul_one]
      exact Rat.num_div_den q
    have hq_real : ((m lam j : ℤ) : ℝ) / (D : ℝ) = (q : ℝ) := by exact_mod_cast hq_eq
    rw [← hq_real]
    simp only [ω, β, div_mul_eq_mul_div, mul_div_assoc']

private lemma quasiMeasurePreserving_sub_restrict (s t : Set ℝ) :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2)
      ((volume.restrict s).prod (volume.restrict t)) volume := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  have hq : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2) (volume.prod volume) volume := by
    refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun u hu hu0 ↦ ?_⟩
    rw [Measure.map_apply hmeas hu, Measure.prod_apply (hmeas hu)]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hmeas hu))).mpr
      (Eventually.of_forall fun y ↦ ?_)
    have hmp := volume.measurePreserving_sub_left y
    have hpre : Prod.mk y ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' u) = (fun x : ℝ ↦ y - x) ⁻¹' u := rfl
    dsimp only
    rw [hpre, hmp.measure_preimage hu.nullMeasurableSet, hu0]; rfl
  exact hq.mono_left
    (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self).absolutelyContinuous

private lemma locallyIntegrable_comp_sub_left {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : LocallyIntegrable g volume) (t : ℝ) :
    LocallyIntegrable (fun u : ℝ ↦ g (t - u)) volume := by
  refine fun x ↦ ⟨Set.Ioo (x - 1) (x + 1), isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩, ?_⟩
  have hmp := volume.measurePreserving_sub_left t
  have hemb : MeasurableEmbedding (fun u : ℝ ↦ t - u) :=
    (Homeomorph.subLeft t).isClosedEmbedding.measurableEmbedding
  have hpre : (fun u : ℝ ↦ t - u) ⁻¹' Set.Icc (t - (x + 1)) (t - (x - 1)) =
      Set.Icc (x - 1) (x + 1) := by
    ext u; simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hcomp : IntegrableOn (fun u ↦ g (t - u)) (Set.Icc (x - 1) (x + 1)) volume := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).mpr (hg.integrableOn_isCompact isCompact_Icc)
  exact hcomp.mono_set Set.Ioo_subset_Icc_self

private lemma tendsto_bohrFejerKernel_mean {r M : ℕ} (hM : 0 < M) {ω : Fin r → ℝ}
    (hω : ∀ a : Fin r → ℤ, (∑ j : Fin r, (a j : ℝ) * ω j = 0) → ∀ j, a j = 0) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ u in (-T)..T, bohrFejerKernel M ω u) atTop (𝓝 1) := by
  let Box : Finset (Fin r → ℤ) := Fintype.piFinset fun _ : Fin r ↦ Finset.Ioo (-(M : ℤ)) M
  let freq : (Fin r → ℤ) → ℝ := fun k ↦ ∑ j : Fin r, (k j : ℝ) * ω j
  let w : (Fin r → ℤ) → ℝ := fun k ↦ ∏ j : Fin r, (1 - |(k j : ℝ)| / M)
  have h0_mem : (0 : Fin r → ℤ) ∈ Box :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Ioo.mpr (by dsimp; omega)
  have hsum_C :
      Tendsto (fun T : ℝ ↦ (((2 * T)⁻¹ : ℝ) : ℂ) *
          ∫ u in (-T)..T, ((bohrFejerKernel M ω u : ℝ) : ℂ)) atTop (𝓝 1) := by
    have heq (T : ℝ) :
        (((2 * T)⁻¹ : ℝ) : ℂ) * ∫ u in (-T)..T, ((bohrFejerKernel M ω u : ℝ) : ℂ) =
          ∑ k ∈ Box, (((2 * T)⁻¹ : ℝ) : ℂ) * ∫ u in (-T)..T,
            ((w k : ℝ) : ℂ) * Complex.exp ((freq k : ℂ) * Complex.I * (u : ℂ)) := by
      simp_rw [ofReal_bohrFejerKernel_eq_sum hM]
      rw [intervalIntegral.integral_finsetSum fun k _ ↦
        (by fun_prop : Continuous _).intervalIntegrable _ _, Finset.mul_sum]
    simp_rw [heq]
    have htend (k : Fin r → ℤ) :
        Tendsto (fun T : ℝ ↦ (((2 * T)⁻¹ : ℝ) : ℂ) * ∫ u in (-T)..T,
            ((w k : ℝ) : ℂ) * Complex.exp ((freq k : ℂ) * Complex.I * (u : ℂ)))
          atTop (𝓝 (if k = 0 then (1 : ℂ) else 0)) := by
      have hterm_eq (T : ℝ) :
          (((2 * T)⁻¹ : ℝ) : ℂ) * ∫ u in (-T)..T,
              ((w k : ℝ) : ℂ) * Complex.exp ((freq k : ℂ) * Complex.I * (u : ℂ)) =
            ((w k : ℝ) : ℂ) * ((((2 * T)⁻¹ : ℝ) : ℂ) *
              ∫ u in (-T)..T, Complex.exp ((freq k : ℂ) * Complex.I * (u : ℂ))) := by
        rw [intervalIntegral.integral_const_mul]; ring
      simp_rw [hterm_eq]
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte, w, Pi.zero_apply, Int.cast_zero, abs_zero, zero_div, sub_zero,
          Finset.prod_const_one, Complex.ofReal_one, one_mul, freq, zero_mul, Finset.sum_const_zero,
          Complex.ofReal_zero, Complex.exp_zero, intervalIntegral.integral_const, sub_neg_eq_add]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have h2T : (2 * T : ℝ) ≠ 0 := by linarith
        rw [show (T + T : ℝ) = 2 * T by ring, Complex.real_smul, mul_one, ← Complex.ofReal_mul,
          inv_mul_cancel₀ h2T, Complex.ofReal_one]
      · simp only [hk, ↓reduceIte]
        have hfk : freq k ≠ 0 := fun h ↦ hk (funext (hω k h))
        simpa only [mul_zero] using (tendsto_bohrAvg_cexp_zero hfk).const_mul ((w k : ℝ) : ℂ)
    simpa [h0_mem] using tendsto_finsetSum Box fun k _ ↦ htend k
  refine ((Complex.continuous_re.tendsto 1).comp hsum_C).congr fun T ↦ ?_
  dsimp only [Function.comp_def]
  rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma stepanoffENorm_bochnerFejerMean_le [CompleteSpace E] {g : ℝ → E}
    (hg : IsStepanoffAlmostPeriodic g) {r M : ℕ} (hM : 0 < M) {ω : Fin r → ℝ}
    (hω : ∀ a : Fin r → ℤ, (∑ j : Fin r, (a j : ℝ) * ω j = 0) → ∀ j, a j = 0) :
    stepanoffENorm (fun t ↦
      ∑ k ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Ioo (-(M : ℤ)) M),
        ((∏ j : Fin r, (1 - |(k j : ℝ)| / M) : ℝ) : ℂ) •
          (Complex.exp (((∑ j : Fin r, (k j : ℝ) * ω j : ℝ) : ℂ) * Complex.I * (t : ℂ)) •
            bohrFourierCoeff g (∑ j : Fin r, (k j : ℝ) * ω j))) ≤
      stepanoffENorm g := by
  let Box : Finset (Fin r → ℤ) := Fintype.piFinset fun _ : Fin r ↦ Finset.Ioo (-(M : ℤ)) M
  let freq : (Fin r → ℤ) → ℝ := fun k ↦ ∑ j : Fin r, (k j : ℝ) * ω j
  let w : (Fin r → ℤ) → ℝ := fun k ↦ ∏ j : Fin r, (1 - |(k j : ℝ)| / M)
  let σg : ℝ → E := fun t ↦ ∑ k ∈ Box, ((w k : ℝ) : ℂ) •
    (Complex.exp ((freq k : ℂ) * Complex.I * (t : ℂ)) • bohrFourierCoeff g (freq k))
  let C_T : ℝ → ℝ → E := fun T t ↦
    (((2 * T)⁻¹ : ℝ) : ℂ) • ∫ u in (-T)..T, ((bohrFejerKernel M ω u : ℝ) : ℂ) • g (t - u)
  have hg_fin : stepanoffENorm g ≠ ⊤ := hg.stepanoffENorm_lt_top.ne
  have hK_cont : Continuous (bohrFejerKernel M ω) := by rw [bohrFejerKernel_def]; fun_prop
  refine stepanoffENorm_le_iff.mpr fun x ↦ ?_
  have h_unif (T : ℝ) (hT : 0 < T) (t : ℝ) (ht : t ∈ Set.Ico x (x + 1)) :
      ‖σg t - C_T T t‖ ≤
        ∑ k ∈ Box, |w k| * (‖bohrFourierCoeff g (freq k) - bohrAvg g (freq k) T‖ +
          (2 * T)⁻¹ * (2 * (Nat.ceil (|x| + 1) : ℝ) * stepanoffNorm g)) := by
    have hint_k (k : Fin r → ℤ) : IntervalIntegrable
        (fun u ↦ (((w k : ℝ) : ℂ) * Complex.exp ((freq k : ℂ) * Complex.I * (u : ℂ))) •
          g (t - u)) volume (-T) T :=
      (locallyIntegrable_intervalIntegrable (locallyIntegrable_comp_sub_left hg.1 t)
        (-T) T).continuousOn_smul (by fun_prop : Continuous _).continuousOn
    have hCT_eq : C_T T t = ∑ k ∈ Box, ((w k : ℝ) : ℂ) • ((((2 * T)⁻¹ : ℝ) : ℂ) •
        ∫ u in (-T)..T, Complex.exp ((freq k : ℂ) * Complex.I * (u : ℂ)) • g (t - u)) := by
      dsimp only [C_T]
      have hfun : (fun u : ℝ ↦ ((bohrFejerKernel M ω u : ℝ) : ℂ) • g (t - u)) = fun u : ℝ ↦
          ∑ k ∈ Box, (((w k : ℝ) : ℂ) * Complex.exp ((freq k : ℂ) * Complex.I * (u : ℂ))) •
            g (t - u) := by
        ext u; rw [ofReal_bohrFejerKernel_eq_sum hM, Finset.sum_smul]
      rw [hfun, intervalIntegral.integral_finsetSum fun k _ ↦ hint_k k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [mul_smul, intervalIntegral.integral_smul, smul_comm ((w k : ℝ) : ℂ)]
    rw [hCT_eq, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    let φ : ℝ → E := fun s ↦ Complex.exp (-((freq k : ℂ) * Complex.I * (s : ℂ))) • g s
    have hφ_loc : LocallyIntegrable φ volume := fun y ↦
      ⟨Set.Ioo (y - 1) (y + 1), isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩,
        ((hg.1.integrableOn_isCompact isCompact_Icc).continuousOn_smul
          (by fun_prop : Continuous _).continuousOn isCompact_Icc).mono_set
          Set.Ioo_subset_Icc_self⟩
    have hsub_eq :
        ∫ u in (-T)..T, Complex.exp ((freq k : ℂ) * Complex.I * (u : ℂ)) • g (t - u) =
          Complex.exp ((freq k : ℂ) * Complex.I * (t : ℂ)) • ∫ s in (t - T)..(t + T), φ s := by
      have hcomp : ∫ u in (-T)..T, Complex.exp ((freq k : ℂ) * Complex.I * (u : ℂ)) • g (t - u) =
          ∫ u in (-T)..T, Complex.exp ((freq k : ℂ) * Complex.I * (t : ℂ)) • φ (t - u) :=
        intervalIntegral.integral_congr fun u _ ↦ by
          dsimp only [φ]; rw [← mul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hcomp, intervalIntegral.integral_smul, intervalIntegral.integral_comp_sub_left φ t,
        sub_neg_eq_add]
    have hadj : (∫ s in (t - T)..(t + T), φ s) - ∫ s in (-T)..T, φ s =
        (∫ s in (t - T)..(-T), φ s) + ∫ s in T..(t + T), φ s := by
      have hi₁ := locallyIntegrable_intervalIntegrable hφ_loc (t - T) (-T)
      have hi₂ := locallyIntegrable_intervalIntegrable hφ_loc (-T) T
      have hi₃ := locallyIntegrable_intervalIntegrable hφ_loc T (t + T)
      have hsplit : ∫ s in (t - T)..(t + T), φ s =
          ((∫ s in (t - T)..(-T), φ s) + ∫ s in (-T)..T, φ s) + ∫ s in T..(t + T), φ s := by
        rw [intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
          intervalIntegral.integral_add_adjacent_intervals (hi₁.trans hi₂) hi₃]
      rw [hsplit]; abel
    have hshift_bd :
        ‖(((2 * T)⁻¹ : ℝ) : ℂ) • (∫ s in (t - T)..(t + T), φ s) - bohrAvg g (freq k) T‖ ≤
          (2 * T)⁻¹ * (2 * (Nat.ceil (|x| + 1) : ℝ) * stepanoffNorm g) := by
      have hsub_smul :
          (((2 * T)⁻¹ : ℝ) : ℂ) • (∫ s in (t - T)..(t + T), φ s) - bohrAvg g (freq k) T =
            (((2 * T)⁻¹ : ℝ) : ℂ) • ((∫ s in (t - T)..(t + T), φ s) - ∫ s in (-T)..T, φ s) :=
        (smul_sub _ _ _).symm
      rw [hsub_smul, hadj, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have ht_bd : |t| ≤ |x| + 1 := abs_le.mpr
        ⟨by linarith [ht.1, neg_le_abs x], by linarith [ht.2, le_abs_self x]⟩
      have hleft := norm_intervalIntegral_exp_smul_le hg.1 hg_fin (freq k) (t - T) (-T)
      have hright := norm_intervalIntegral_exp_smul_le hg.1 hg_fin (freq k) T (t + T)
      have hc1 : (Nat.ceil |-T - (t - T)| : ℝ) ≤ (Nat.ceil (|x| + 1) : ℝ) := by
        rw [show -T - (t - T) = -t by ring, abs_neg]; exact Nat.cast_le.mpr (Nat.ceil_mono ht_bd)
      have hc2 : (Nat.ceil |t + T - T| : ℝ) ≤ (Nat.ceil (|x| + 1) : ℝ) := by
        rw [show t + T - T = t by ring]; exact Nat.cast_le.mpr (Nat.ceil_mono ht_bd)
      have hnn := stepanoffNorm_nonneg g
      refine (norm_add_le _ _).trans ?_
      linarith [mul_le_mul_of_nonneg_right hc1 hnn, mul_le_mul_of_nonneg_right hc2 hnn]
    have hdiff_eq :
        ((w k : ℝ) : ℂ) • (Complex.exp ((freq k : ℂ) * Complex.I * (t : ℂ)) •
            bohrFourierCoeff g (freq k)) -
          ((w k : ℝ) : ℂ) • ((((2 * T)⁻¹ : ℝ) : ℂ) •
            ∫ u in (-T)..T, Complex.exp ((freq k : ℂ) * Complex.I * (u : ℂ)) • g (t - u)) =
          ((w k : ℝ) : ℂ) • (Complex.exp ((freq k : ℂ) * Complex.I * (t : ℂ)) •
            ((bohrFourierCoeff g (freq k) - bohrAvg g (freq k) T) +
              (bohrAvg g (freq k) T -
                (((2 * T)⁻¹ : ℝ) : ℂ) • (∫ s in (t - T)..(t + T), φ s)))) := by
      rw [hsub_eq,
        smul_comm (((2 * T)⁻¹ : ℝ) : ℂ) (Complex.exp ((freq k : ℂ) * Complex.I * (t : ℂ)))]
      simp only [← smul_sub]; congr 2; abel
    rw [hdiff_eq, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I, one_mul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
    rw [norm_sub_rev (bohrAvg g (freq k) T)]
    exact add_le_add le_rfl hshift_bd
  have hdelta (δ : ℝ) (hδ : 0 < δ) :
      ∫⁻ t in Set.Ico x (x + 1), ‖σg t‖ₑ ≤
        ENNReal.ofReal (1 + δ) * stepanoffENorm g + ENNReal.ofReal δ := by
    have herr_lim : Tendsto (fun T : ℝ ↦
        ∑ k ∈ Box, |w k| * (‖bohrFourierCoeff g (freq k) - bohrAvg g (freq k) T‖ +
          (2 * T)⁻¹ * (2 * (Nat.ceil (|x| + 1) : ℝ) * stepanoffNorm g))) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ k ∈ Box, |w k| * (0 + 0 * (2 * (Nat.ceil (|x| + 1) : ℝ) *
          stepanoffNorm g)) := by simp
      rw [h0]
      refine tendsto_finsetSum Box fun k _ ↦ tendsto_const_nhds.mul (Tendsto.add ?_
        ((tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)).mul_const _))
      simpa only [sub_self, norm_zero] using
        ((tendsto_const_nhds (x := bohrFourierCoeff g (freq k))).sub
          (hg.tendsto_bohrFourierCoeff (freq k))).norm
    obtain ⟨T, hT_pos, herr_le, hmean_le⟩ := ((eventually_gt_atTop (1 : ℝ)).and
      ((herr_lim.eventually (ge_mem_nhds hδ)).and
        ((tendsto_bohrFejerKernel_mean hM hω).eventually
          (ge_mem_nhds (by linarith : (1 : ℝ) < 1 + δ))))).exists
    have hT0 : 0 < T := by linarith
    let H : ℝ → ℝ≥0∞ := fun t ↦
      ENNReal.ofReal (2 * T)⁻¹ * ∫⁻ u in Set.Ico (-T) T,
        ENNReal.ofReal (bohrFejerKernel M ω u) * ‖g (t - u)‖ₑ
    have hpt (t : ℝ) (ht : t ∈ Set.Ico x (x + 1)) : ‖σg t‖ₑ ≤ H t + ENNReal.ofReal δ := by
      have hnorm_σ : ‖σg t‖ ≤ ‖C_T T t‖ + δ := by
        have := norm_add_le (σg t - C_T T t) (C_T T t)
        rw [sub_add_cancel] at this; linarith [(h_unif T hT0 t ht).trans herr_le]
      have hCT_norm : ‖C_T T t‖ ≤ (2 * T)⁻¹ * ∫ u in Set.Ico (-T) T,
          bohrFejerKernel M ω u * ‖g (t - u)‖ := by
        dsimp only [C_T]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hle :
            ‖∫ u in (-T)..T, ((bohrFejerKernel M ω u : ℝ) : ℂ) • g (t - u)‖ ≤
              ∫ u in (-T)..T, ‖((bohrFejerKernel M ω u : ℝ) : ℂ) • g (t - u)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
        refine hle.trans_eq ?_
        rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← integral_Ico_eq_integral_Ioc]
        exact integral_congr_ae (Eventually.of_forall fun u ↦ by
          dsimp only
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (bohrFejerKernel_nonneg M ω u)])
      have hint_norm : IntegrableOn (fun u ↦ bohrFejerKernel M ω u * ‖g (t - u)‖)
          (Set.Ico (-T) T) volume := by
        have hIcc : IntegrableOn (fun u ↦ bohrFejerKernel M ω u • ‖g (t - u)‖)
            (Set.Icc (-T) T) volume :=
          IntegrableOn.continuousOn_smul
            ((locallyIntegrable_comp_sub_left hg.1 t).integrableOn_isCompact isCompact_Icc).norm
            hK_cont.continuousOn isCompact_Icc
        simpa only [smul_eq_mul] using hIcc.mono_set Set.Ico_subset_Icc_self
      have hCT_enorm : ‖C_T T t‖ₑ ≤ H t := by
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal hCT_norm).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hint_norm
          (Eventually.of_forall fun u ↦ mul_nonneg (bohrFejerKernel_nonneg M ω u) (norm_nonneg _))]
        congr 1; refine lintegral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only; rw [ENNReal.ofReal_mul (bohrFejerKernel_nonneg M ω u), ofReal_norm]
      calc
        ‖σg t‖ₑ = ENNReal.ofReal ‖σg t‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (‖C_T T t‖ + δ) := ENNReal.ofReal_le_ofReal hnorm_σ
        _ = ‖C_T T t‖ₑ + ENNReal.ofReal δ := by
              rw [ENNReal.ofReal_add (norm_nonneg _) hδ.le, ofReal_norm]
        _ ≤ H t + ENNReal.ofReal δ := add_le_add hCT_enorm le_rfl
    have hswap : ∫⁻ t in Set.Ico x (x + 1), H t ≤ ENNReal.ofReal (1 + δ) * stepanoffENorm g := by
      simp only [H]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have haemeas : AEMeasurable
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bohrFejerKernel M ω p.2) * ‖g (p.1 - p.2)‖ₑ)
          ((volume.restrict (Set.Ico x (x + 1))).prod (volume.restrict (Set.Ico (-T) T))) :=
        (hK_cont.measurable.ennreal_ofReal.comp measurable_snd).aemeasurable.mul
          (hg.1.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub_restrict _ _))
      rw [lintegral_lintegral_swap haemeas]
      have hinner (u : ℝ) :
          ∫⁻ t in Set.Ico x (x + 1), ENNReal.ofReal (bohrFejerKernel M ω u) * ‖g (t - u)‖ₑ ≤
            ENNReal.ofReal (bohrFejerKernel M ω u) * stepanoffENorm g := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        have hcomp := setLIntegral_Ico_comp_add g x (-u)
        simp only [← sub_eq_add_neg] at hcomp
        exact hcomp ▸ setLIntegral_Ico_enorm_le_stepanoffENorm g (x - u)
      calc
        ENNReal.ofReal (2 * T)⁻¹ * ∫⁻ u in Set.Ico (-T) T,
            ∫⁻ t in Set.Ico x (x + 1), ENNReal.ofReal (bohrFejerKernel M ω u) * ‖g (t - u)‖ₑ
            ≤ (ENNReal.ofReal (2 * T)⁻¹ * ∫⁻ u in Set.Ico (-T) T,
                ENNReal.ofReal (bohrFejerKernel M ω u)) * stepanoffENorm g := by
              rw [mul_assoc]; gcongr
              rw [← lintegral_mul_const' _ _ hg_fin]; exact lintegral_mono hinner
        _ ≤ ENNReal.ofReal (1 + δ) * stepanoffENorm g := by
              gcongr
              have hint_K : IntegrableOn (bohrFejerKernel M ω) (Set.Ico (-T) T) volume :=
                hK_cont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
              rw [← ofReal_integral_eq_lintegral_ofReal hint_K
                (Eventually.of_forall fun u ↦ bohrFejerKernel_nonneg M ω u),
                ← ENNReal.ofReal_mul (by positivity), integral_Ico_eq_integral_Ioc,
                ← intervalIntegral.integral_of_le (by linarith)]
              exact ENNReal.ofReal_le_ofReal hmean_le
    calc
      ∫⁻ t in Set.Ico x (x + 1), ‖σg t‖ₑ
          ≤ ∫⁻ t in Set.Ico x (x + 1), (H t + ENNReal.ofReal δ) :=
            setLIntegral_mono' measurableSet_Ico fun t ht ↦ hpt t ht
      _ = (∫⁻ t in Set.Ico x (x + 1), H t) + ENNReal.ofReal δ := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ico,
              show x + 1 - x = 1 by ring, ENNReal.ofReal_one, mul_one]
      _ ≤ ENNReal.ofReal (1 + δ) * stepanoffENorm g + ENNReal.ofReal δ := add_le_add hswap le_rfl
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (1 + 1 / (n + 1 : ℝ)) * stepanoffENorm g +
        ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 (stepanoffENorm g)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 + 1 / (n + 1 : ℝ))) atTop (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal
        ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat)
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [one_mul, add_zero] using (ENNReal.Tendsto.mul_const h1 (.inr hg_fin)).add h2
  exact ge_of_tendsto hlim_rhs
    (Eventually.of_forall fun n ↦ hdelta (1 / (n + 1 : ℝ)) (by positivity))

/-- **Bochner–Fejér Approximation Theorem** ($\varepsilon$-approximation form). -/
theorem IsStepanoffAlmostPeriodic.exists_bochnerFejer_approx [CompleteSpace E] {f : ℝ → E}
    (hf : IsStepanoffAlmostPeriodic f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ℝ) (k : ℝ → ℝ),
      (↑F ⊆ bohrSpectrum f) ∧ (∀ lam, 0 ≤ k lam ∧ k lam ≤ 1) ∧
        stepanoffNorm (fun t ↦ f t -
          trigPolynomial F (fun lam ↦ ((k lam : ℝ) : ℂ) • bohrFourierCoeff f lam) t) < ε := by
  classical
  obtain ⟨S, c, hP⟩ := hf.2 (ε / 4) (by positivity)
  have hP_fin : stepanoffENorm (fun t ↦ f t - trigPolynomial S c t) ≠ ⊤ :=
    (hP.trans ENNReal.ofReal_lt_top).ne
  have hP_norm : stepanoffNorm (fun t ↦ f t - trigPolynomial S c t) < ε / 4 :=
    ENNReal.toReal_lt_of_lt_ofReal hP
  obtain ⟨r, ω, m, hω, hm⟩ := exists_rat_basis_repr S
  let freq : (Fin r → ℤ) → ℝ := fun kv ↦ ∑ j : Fin r, (kv j : ℝ) * ω j
  have hfreq_inj : Function.Injective freq := by
    intro k₁ k₂ hk
    have h0 : ∑ j : Fin r, ((k₁ j - k₂ j : ℤ) : ℝ) * ω j = 0 := by
      simp_rw [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hk
    exact funext fun j ↦ sub_eq_zero.mp (hω (fun j ↦ k₁ j - k₂ j) h0 j)
  let M₀ : ℕ := S.sup fun lam ↦ Finset.univ.sup fun j : Fin r ↦ (m lam j).natAbs
  have hw_lim (lam : ℝ) :
      Tendsto (fun M : ℕ ↦ ∏ j : Fin r, (1 - |(m lam j : ℝ)| / M)) atTop (𝓝 1) := by
    have hprod :
        Tendsto (fun M : ℕ ↦ ∏ j : Fin r, (1 - |(m lam j : ℝ)| / M)) atTop
          (𝓝 (∏ _j : Fin r, (1 : ℝ))) := by
      refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := |(m lam j : ℝ)|)).div_atTop tendsto_natCast_atTop_atTop)
    simpa using hprod
  have hPoly_lim :
      Tendsto (fun M : ℕ ↦ ∑ lam ∈ S, |1 - ∏ j : Fin r, (1 - |(m lam j : ℝ)| / M)| * ‖c lam‖)
        atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S fun lam _ ↦
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hw_lim lam)).abs).mul_const _
  obtain ⟨M, hM_gt, hM_eps⟩ := ((eventually_gt_atTop M₀).and
    (hPoly_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))).exists
  have hM_pos : 0 < M := lt_of_le_of_lt (Nat.zero_le M₀) hM_gt
  let Box : Finset (Fin r → ℤ) := Fintype.piFinset fun _ : Fin r ↦ Finset.Ioo (-(M : ℤ)) M
  let w : (Fin r → ℤ) → ℝ := fun kv ↦ ∏ j : Fin r, (1 - |(kv j : ℝ)| / M)
  have hm_mem (lam : ℝ) (hlam : lam ∈ S) : m lam ∈ Box := Fintype.mem_piFinset.mpr fun j ↦
    Finset.mem_Ioo.mpr (by
      have hlt : (m lam j).natAbs < M := lt_of_le_of_lt
        ((Finset.le_sup (f := fun j : Fin r ↦ (m lam j).natAbs) (Finset.mem_univ j)).trans
          (Finset.le_sup (f := fun x ↦ Finset.univ.sup fun i : Fin r ↦ (m x i).natAbs) hlam)) hM_gt
      omega)
  have hw_bd (kv : Fin r → ℤ) (hkv : kv ∈ Box) : 0 ≤ w kv ∧ w kv ≤ 1 := by
    have hfac (j : Fin r) : 0 ≤ 1 - |(kv j : ℝ)| / M ∧ 1 - |(kv j : ℝ)| / M ≤ 1 := by
      have hmem := Finset.mem_Ioo.mp (Fintype.mem_piFinset.mp hkv j)
      have hle : |(kv j : ℝ)| ≤ M :=
        abs_le.mpr ⟨by exact_mod_cast hmem.1.le, by exact_mod_cast hmem.2.le⟩
      exact ⟨sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hM_pos)).mpr hle),
        sub_le_self 1 (by positivity)⟩
    exact ⟨Finset.prod_nonneg fun j _ ↦ (hfac j).1,
      Finset.prod_le_one₀ (fun j _ ↦ (hfac j).1) (fun j _ ↦ (hfac j).2)⟩
  let F : Finset ℝ := (Box.image freq).filter (fun lam ↦ bohrFourierCoeff f lam ≠ 0)
  let k : ℝ → ℝ := fun lam ↦
    if h : lam ∈ F then w (Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp h).1)) else 0
  have hk_bd (lam : ℝ) : 0 ≤ k lam ∧ k lam ≤ 1 := by
    by_cases h : lam ∈ F
    · simp only [k, h, ↓reduceDIte]
      exact hw_bd _ (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp h).1)).1
    · simp [k, h]
  let σ : (ℝ → E) → ℝ → E := fun g t ↦ ∑ kv ∈ Box, ((w kv : ℝ) : ℂ) •
    (Complex.exp ((freq kv : ℂ) * Complex.I * (t : ℂ)) • bohrFourierCoeff g (freq kv))
  have hσf_eq (t : ℝ) :
      trigPolynomial F (fun lam ↦ ((k lam : ℝ) : ℂ) • bohrFourierCoeff f lam) t = σ f t := by
    rw [trigPolynomial_apply, Finset.sum_filter, Finset.sum_image fun k₁ _ k₂ _ hk ↦ hfreq_inj hk]
    refine Finset.sum_congr rfl fun kv hkv ↦ ?_
    by_cases hne : bohrFourierCoeff f (freq kv) = 0
    · simp [hne]
    · have hmem : freq kv ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨kv, hkv, rfl⟩, hne⟩
      have hk_eq : k (freq kv) = w kv := by
        simp only [k, hmem, ↓reduceDIte]; congr 1
        exact hfreq_inj
          (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hmem).1)).2
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h), hk_eq, smul_comm]
  have hσP_eq (t : ℝ) : σ (trigPolynomial S c) t =
      ∑ lam ∈ S, ((w (m lam) : ℝ) : ℂ) •
        (Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ)) • c lam) := by
    dsimp only [σ]; simp_rw [bohrFourierCoeff_trigPolynomial]
    have hrew : ∑ kv ∈ Box, ((w kv : ℝ) : ℂ) • (Complex.exp ((freq kv : ℂ) * Complex.I * (t : ℂ)) •
        (if freq kv ∈ S then c (freq kv) else 0)) =
        ∑ kv ∈ Box, if freq kv ∈ S then ((w kv : ℝ) : ℂ) •
          (Complex.exp ((freq kv : ℂ) * Complex.I * (t : ℂ)) • c (freq kv)) else 0 :=
      Finset.sum_congr rfl fun kv _ ↦ by split_ifs <;> simp
    rw [hrew, ← Finset.sum_filter]
    refine Finset.sum_bij (fun kv _ ↦ freq kv) (fun _ hkv ↦ (Finset.mem_filter.mp hkv).2)
      (fun _ _ _ _ hk ↦ hfreq_inj hk)
      (fun lam hlam ↦ ⟨m lam, Finset.mem_filter.mpr ⟨hm_mem lam hlam,
        by simpa only [freq, ← hm lam hlam] using hlam⟩, (hm lam hlam).symm⟩)
      (fun kv hkv ↦ by
        rw [(hfreq_inj (show freq kv = freq (m (freq kv)) from
          hm (freq kv) (Finset.mem_filter.mp hkv).2)).symm])
  have hP_diff_pt (t : ℝ) :
      ‖trigPolynomial S c t - σ (trigPolynomial S c) t‖ ≤ ∑ lam ∈ S, |1 - w (m lam)| * ‖c lam‖ := by
    rw [trigPolynomial_apply, hσP_eq, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lam _ ↦ ?_)
    have hdiff : Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ)) • c lam -
        ((w (m lam) : ℝ) : ℂ) • (Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ)) • c lam) =
        (((1 - w (m lam) : ℝ) : ℂ)) • (Complex.exp ((lam : ℂ) * Complex.I * (t : ℂ)) • c lam) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [hdiff, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I, one_mul]
  have hP_diff_enorm := stepanoffENorm_le_of_norm_le hP_diff_pt
  have hP_diff_fin : stepanoffENorm (fun t ↦ trigPolynomial S c t - σ (trigPolynomial S c) t) ≠ ⊤ :=
    (hP_diff_enorm.trans_lt ENNReal.ofReal_lt_top).ne
  have hP_diff_norm :
      stepanoffNorm (fun t ↦ trigPolynomial S c t - σ (trigPolynomial S c) t) < ε / 4 :=
    (stepanoffNorm_le_of_norm_le hP_diff_pt).trans_lt hM_eps
  have hσ_sub : σ (fun t ↦ f t - trigPolynomial S c t) =
      fun t ↦ σ f t - σ (trigPolynomial S c) t := by
    ext t; dsimp only [σ]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun kv _ ↦ ?_
    have hsub : bohrFourierCoeff (fun s ↦ f s - trigPolynomial S c s) (freq kv) =
        bohrFourierCoeff f (freq kv) - bohrFourierCoeff (trigPolynomial S c) (freq kv) :=
      hf.bohrFourierCoeff_sub (isStepanoffAlmostPeriodic_trigPolynomial S c) (freq kv)
    rw [hsub, smul_sub, smul_sub]
  have hσ_sub_enorm :
      stepanoffENorm (fun t ↦ σ f t - σ (trigPolynomial S c) t) ≤
        stepanoffENorm (fun t ↦ f t - trigPolynomial S c t) :=
    hσ_sub ▸ stepanoffENorm_bochnerFejerMean_le
      (hf.sub (isStepanoffAlmostPeriodic_trigPolynomial S c)) hM_pos hω
  have hσ_sub_fin : stepanoffENorm (fun t ↦ σ f t - σ (trigPolynomial S c) t) ≠ ⊤ :=
    (hσ_sub_enorm.trans_lt (hP.trans ENNReal.ofReal_lt_top)).ne
  have hσ_sub_norm :
      stepanoffNorm (fun t ↦ σ f t - σ (trigPolynomial S c) t) < ε / 4 :=
    (ENNReal.toReal_mono hP_fin hσ_sub_enorm).trans_lt hP_norm
  refine ⟨F, k, fun lam hlam ↦ (Finset.mem_filter.mp hlam).2, hk_bd, ?_⟩
  have hrew : (fun t ↦ f t - trigPolynomial F (fun lam ↦ ((k lam : ℝ) : ℂ) •
      bohrFourierCoeff f lam) t) =
      (fun t ↦ f t - trigPolynomial S c t) +
        ((fun t ↦ trigPolynomial S c t - σ (trigPolynomial S c) t) -
          (fun t ↦ σ f t - σ (trigPolynomial S c) t)) := by
    ext t; simp only [Pi.add_apply, Pi.sub_apply, hσf_eq t]; abel
  rw [hrew]
  have hasm1 : AEStronglyMeasurable (fun t ↦ f t - trigPolynomial S c t) volume :=
    hf.1.aestronglyMeasurable.sub (continuous_trigPolynomial S c).aestronglyMeasurable
  have hasm2 :
      AEStronglyMeasurable (fun t ↦ trigPolynomial S c t - σ (trigPolynomial S c) t) volume :=
    ((continuous_trigPolynomial S c).sub (by dsimp only [σ]; fun_prop)).aestronglyMeasurable
  have hfin2 : stepanoffENorm ((fun t ↦ trigPolynomial S c t - σ (trigPolynomial S c) t) -
      (fun t ↦ σ f t - σ (trigPolynomial S c) t)) ≠ ⊤ :=
    ((stepanoffENorm_sub_le hasm2).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hP_diff_fin.lt_top, hσ_sub_fin.lt_top⟩)).ne
  linarith [stepanoffNorm_add_le hasm1 hP_fin hfin2,
    stepanoffNorm_sub_le hasm2 hP_diff_fin hσ_sub_fin]

/-- **Bochner–Fejér Approximation Theorem** (sequential form). -/
theorem IsStepanoffAlmostPeriodic.exists_bochnerFejer_seq [CompleteSpace E] {f : ℝ → E}
    (hf : IsStepanoffAlmostPeriodic f) :
    ∃ (F : ℕ → Finset ℝ) (k : ℕ → ℝ → ℝ),
      (∀ N : ℕ, (↑(F N) ⊆ bohrSpectrum f) ∧ (∀ lam, 0 ≤ k N lam ∧ k N lam ≤ 1) ∧
        (∀ lam ∉ F N, k N lam = 0)) ∧
      Tendsto (fun N : ℕ ↦ stepanoffNorm (fun t ↦ f t -
        trigPolynomial (F N) (fun lam ↦ ((k N lam : ℝ) : ℂ) • bohrFourierCoeff f lam) t))
        atTop (𝓝 0) := by
  classical
  let hchoice (N : ℕ) := hf.exists_bochnerFejer_approx (ε := 1 / (N + 1 : ℝ)) (by positivity)
  let F : ℕ → Finset ℝ := fun N ↦ (hchoice N).choose
  let k₀ : ℕ → ℝ → ℝ := fun N ↦ (hchoice N).choose_spec.choose
  let k : ℕ → ℝ → ℝ := fun N lam ↦ if lam ∈ F N then k₀ N lam else 0
  refine ⟨F, k, fun N ↦ ?_, ?_⟩
  · obtain ⟨hsub, hbd, -⟩ := (hchoice N).choose_spec.choose_spec
    refine ⟨hsub, fun lam ↦ ?_, fun lam hnot ↦ by simp [k, hnot]⟩
    dsimp only [k]; split_ifs
    · exact hbd lam
    · norm_num
  · refine squeeze_zero (fun _ ↦ stepanoffNorm_nonneg _) (fun N ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨-, -, hnorm⟩ := (hchoice N).choose_spec.choose_spec
    have heq : (fun t ↦ f t -
        trigPolynomial (F N) (fun lam ↦ ((k N lam : ℝ) : ℂ) • bohrFourierCoeff f lam) t) =
        fun t ↦ f t -
          trigPolynomial (F N) (fun lam ↦ ((k₀ N lam : ℝ) : ℂ) • bohrFourierCoeff f lam) t := by
      ext t
      refine congrArg (f t - ·) ?_
      rw [trigPolynomial_apply, trigPolynomial_apply]
      exact Finset.sum_congr rfl fun lam hlam ↦ by simp [k, hlam]
    exact heq ▸ hnorm.le

end BochnerFejer

end Fourier

end
