module

public import PaperLib.Analysis.OrthogonalPolynomials.ZonalGegenbauer
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Orthogonal Polynomials and Reproducing Kernels on the Parabolic Biangle

This module develops the Koornwinder bivariate orthogonal polynomials and reproducing kernels on
the parabolic biangle $\Pi = \{(x_1, x_2) \in \mathbb{R}^2 : x_1^2 \le x_2 \le 1\}$ equipped with
the classical weight $w_{a,b}(x_1, x_2) = (1 - x_2)^a (x_2 - x_1^2)^{b - 1/2}$ for $a > -1$ and
$b > -1/2$, formalized under standard Lean axioms.

## Main declarations

* `ParabolicBiangle.parabolicBiangle`, `ParabolicBiangle.parabolicBoundary`, and
  `ParabolicBiangle.parabolicCorner`: the parabolic biangle domain, its lower parabolic arc, and
  the corner $(1, 1)$, together with compactness, convexity, measurability, and Fubini slice
  formulas (`ParabolicBiangle.integral_parabolicBiangle_eq` and
  `ParabolicBiangle.integral_parabolicBiangle_eq_horiz`).
* `ParabolicBiangle.parabolicWeight`, `ParabolicBiangle.parabolicNormConst`, and
  `ParabolicBiangle.parabolicMeasure`: the weight function, probability normalization constant,
  and normalized probability measure on $\Pi$.
* `ParabolicBiangle.parabolicBasisPoly`, `ParabolicBiangle.parabolicBasisFun`, and
  `ParabolicBiangle.parabolicBasisNormSq`: Koornwinder bivariate orthogonal polynomials, their
  evaluation identity on $\Pi$, total-degree bound, orthogonality, squared $L^2$ norms, and span
  completeness.
* `ParabolicBiangle.parabolicReprodKernel`, `ParabolicBiangle.parabolicProj`,
  `ParabolicBiangle.parabolicSumKernel`, `ParabolicBiangle.parabolicCesaroKernel`, and
  `ParabolicBiangle.parabolicCesaroMean`: reproducing, partial-sum, and Cesàro $(C, \delta)$
  kernels, polynomial reproduction, and curved-boundary zonal expansion.

## References

* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Nat Topology ENNReal Polynomial

namespace ParabolicBiangle

section DomainAndMeasure

/-- The parabolic biangle domain `Π = {x ∈ ℝ × ℝ | x.1 ^ 2 ≤ x.2 ∧ x.2 ≤ 1}`. -/
def parabolicBiangle : Set (ℝ × ℝ) := {x | x.1 ^ 2 ≤ x.2 ∧ x.2 ≤ 1}

/-- Definitional unfolding of `parabolicBiangle`. -/
theorem parabolicBiangle_def : parabolicBiangle = {x : ℝ × ℝ | x.1 ^ 2 ≤ x.2 ∧ x.2 ≤ 1} := (rfl)

@[simp] theorem mem_parabolicBiangle_iff {x : ℝ × ℝ} :
    x ∈ parabolicBiangle ↔ x.1 ^ 2 ≤ x.2 ∧ x.2 ≤ 1 := by rw [parabolicBiangle_def]; rfl

/-- The curved parabolic part of the boundary `{x ∈ parabolicBiangle | x.2 = x.1 ^ 2}`. -/
def parabolicBoundary : Set (ℝ × ℝ) := {x ∈ parabolicBiangle | x.2 = x.1 ^ 2}

/-- Definitional unfolding of `parabolicBoundary`. -/
theorem parabolicBoundary_def :
    parabolicBoundary = {x ∈ parabolicBiangle | x.2 = x.1 ^ 2} := (rfl)

@[simp] theorem mem_parabolicBoundary_iff {x : ℝ × ℝ} :
    x ∈ parabolicBoundary ↔ x ∈ parabolicBiangle ∧ x.2 = x.1 ^ 2 := by
  rw [parabolicBoundary_def]; rfl

/-- The distinguished corner point `(1, 1)` of the parabolic biangle. -/
def parabolicCorner : ℝ × ℝ := (1, 1)

/-- Definitional unfolding of `parabolicCorner`. -/
theorem parabolicCorner_def : parabolicCorner = (1, 1) := (rfl)

@[simp] theorem parabolicCorner_fst : parabolicCorner.1 = 1 := (rfl)

@[simp] theorem parabolicCorner_snd : parabolicCorner.2 = 1 := (rfl)

/-- The corner `(1, 1)` belongs to `parabolicBiangle`. -/
theorem parabolicCorner_mem_parabolicBiangle : parabolicCorner ∈ parabolicBiangle := by simp

/-- Every point `x ∈ parabolicBiangle` has `x.2 ∈ Set.Icc 0 1`. -/
theorem snd_mem_Icc_of_mem_parabolicBiangle {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) :
    x.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (sq_nonneg x.1) hx.1, hx.2⟩

/-- Every point `x ∈ parabolicBiangle` has `x.1 ∈ Set.Icc (-1) 1`. -/
theorem fst_mem_Icc_of_mem_parabolicBiangle {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) :
    x.1 ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (by simpa using Real.sqrt_le_sqrt (le_trans hx.1 hx.2))

private lemma mem_parabolicBiangle_iff_sqrt {x : ℝ × ℝ} :
    x ∈ parabolicBiangle ↔
      x.2 ∈ Set.Icc (0 : ℝ) 1 ∧ x.1 ∈ Set.Icc (-Real.sqrt x.2) (Real.sqrt x.2) := by
  refine ⟨fun hx ↦ ⟨snd_mem_Icc_of_mem_parabolicBiangle hx, abs_le.mp ?_⟩, fun ⟨hx2, hx1⟩ ↦ ?_⟩
  · simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hx.1
  · exact ⟨(sq_abs x.1).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr hx1) 2).trans_eq (Real.sq_sqrt hx2.1)), hx2.2⟩

private lemma mem_parabolicBiangle_iff_horiz {x : ℝ × ℝ} :
    x ∈ parabolicBiangle ↔ x.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ x.2 ∈ Set.Icc (x.1 ^ 2) 1 :=
  ⟨fun hx ↦ ⟨fst_mem_Icc_of_mem_parabolicBiangle hx, hx.1, hx.2⟩, fun ⟨_, hx2⟩ ↦ ⟨hx2.1, hx2.2⟩⟩

/-- The parabolic biangle is a compact subset of `ℝ × ℝ`. -/
theorem isCompact_parabolicBiangle : IsCompact parabolicBiangle :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((isClosed_le (continuous_fst.pow 2) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))
    fun _ hx ↦ ⟨fst_mem_Icc_of_mem_parabolicBiangle hx, snd_mem_Icc_of_mem_parabolicBiangle hx⟩

/-- The parabolic biangle is a convex subset of `ℝ × ℝ`. -/
theorem convex_parabolicBiangle : Convex ℝ parabolicBiangle := by
  intro x hx y hy u v hu hv huv; rw [mem_parabolicBiangle_iff] at hx hy ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨?_, by nlinarith⟩
  calc (u * x.1 + v * y.1) ^ 2
      = (u + v) * (u * x.1 ^ 2 + v * y.1 ^ 2) - u * v * (x.1 - y.1) ^ 2 := by ring
    _ ≤ u * x.1 ^ 2 + v * y.1 ^ 2 := by
        rw [huv, one_mul]; exact sub_le_self _ (mul_nonneg (mul_nonneg hu hv) (sq_nonneg _))
    _ ≤ u * x.2 + v * y.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.1 hu) (mul_le_mul_of_nonneg_left hy.1 hv)

/-- The parabolic biangle is a measurable subset of `ℝ × ℝ`. -/
theorem measurableSet_parabolicBiangle : MeasurableSet parabolicBiangle :=
  isCompact_parabolicBiangle.isClosed.measurableSet

/-- Classical weight `(1 - x.2) ^ a * (x.2 - x.1 ^ 2) ^ (b - 1 / 2)` on the parabolic biangle. -/
def parabolicWeight (a b : ℝ) (x : ℝ × ℝ) : ℝ :=
  (1 - x.2) ^ a * (x.2 - x.1 ^ 2) ^ (b - 1 / 2)

/-- Definitional unfolding of `parabolicWeight`. -/
theorem parabolicWeight_def (a b : ℝ) (x : ℝ × ℝ) :
    parabolicWeight a b x = (1 - x.2) ^ a * (x.2 - x.1 ^ 2) ^ (b - 1 / 2) := (rfl)

/-- Measurability of `parabolicWeight a b`. -/
theorem measurable_parabolicWeight (a b : ℝ) : Measurable (parabolicWeight a b) := by
  rw [show parabolicWeight a b = fun x : ℝ × ℝ ↦ (1 - x.2) ^ a * (x.2 - x.1 ^ 2) ^ (b - 1 / 2)
    from funext (parabolicWeight_def a b)]; fun_prop

/-- Nonnegativity of `parabolicWeight a b x` on `parabolicBiangle`. -/
theorem parabolicWeight_nonneg (a b : ℝ) {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) :
    0 ≤ parabolicWeight a b x :=
  mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _) (Real.rpow_nonneg (sub_nonneg.mpr hx.1) _)

/-- Probability normalization constant on the parabolic biangle. -/
def parabolicNormConst (a b : ℝ) : ℝ :=
  Polynomial.gegenbauerWeightConst b * Polynomial.jacobiBetaConst b a

/-- Definitional unfolding of `parabolicNormConst`. -/
theorem parabolicNormConst_def (a b : ℝ) :
    parabolicNormConst a b =
      Polynomial.gegenbauerWeightConst b * Polynomial.jacobiBetaConst b a := (rfl)

/-- Duplication identity expressing `parabolicNormConst a b` via `jacobiWeightNormConst`. -/
theorem parabolicNormConst_eq_jacobiWeightNormConst_mul {a b : ℝ} (hb : -1 / 2 < b) :
    parabolicNormConst a b =
      Polynomial.jacobiWeightNormConst (b - 1 / 2) (b - 1 / 2) *
        Polynomial.jacobiBetaConst b a := by
  rw [parabolicNormConst_def, Polynomial.gegenbauerWeightConst_eq_jacobiWeightNormConst hb]

/-- Strict positivity of `parabolicNormConst a b` for `-1 < a` and `-1 / 2 < b`. -/
theorem parabolicNormConst_pos {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) :
    0 < parabolicNormConst a b :=
  mul_pos (Polynomial.gegenbauerWeightConst_pos hb)
    (Polynomial.jacobiBetaConst_pos (by linarith) ha)

private lemma indicator_parabolic_slice_sqrt (f : ℝ × ℝ → ℝ)
    {x₂ : ℝ} (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) :
    (fun x₁ : ℝ ↦ parabolicBiangle.indicator f (x₁, x₂)) =
      (Set.Icc (-Real.sqrt x₂) (Real.sqrt x₂)).indicator (fun x₁ ↦ f (x₁, x₂)) := by
  ext x₁; by_cases h1 : x₁ ∈ Set.Icc (-Real.sqrt x₂) (Real.sqrt x₂)
  · simp [h1, (mem_parabolicBiangle_iff_sqrt (x := (x₁, x₂))).mpr ⟨hx₂, h1⟩]
  · simp [h1, show (x₁, x₂) ∉ parabolicBiangle from
      fun h ↦ h1 (mem_parabolicBiangle_iff_sqrt.mp h).2]

private lemma parabolicWeight_slice_eq {a b x₂ u : ℝ}
    (hx₂ : 0 ≤ x₂) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    parabolicWeight a b (u * Real.sqrt x₂, x₂) =
      (1 - x₂) ^ a * x₂ ^ (b - 1 / 2) * (1 - u ^ 2) ^ (b - 1 / 2) := by
  rw [parabolicWeight_def, mul_pow, Real.sq_sqrt hx₂,
    show x₂ - u ^ 2 * x₂ = x₂ * (1 - u ^ 2) by ring,
    Real.mul_rpow hx₂ (by nlinarith [hu.1, hu.2])]; ring

/-- Parabolic-coordinate Fubini slice identity `x₁ = u * √x₂` on `parabolicBiangle`. -/
theorem integral_parabolicBiangle_eq {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f parabolicBiangle volume) :
    ∫ x in parabolicBiangle, f x =
      ∫ x₂ in (0 : ℝ)..1, ∫ u in (-1 : ℝ)..1, f (u * Real.sqrt x₂, x₂) * Real.sqrt x₂ := by
  have hind := (integrable_indicator_iff measurableSet_parabolicBiangle).mpr hf
  rw [← integral_indicator measurableSet_parabolicBiangle,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod_symm _ hind]
  have hout : ∫ x₂, ∫ x₁, parabolicBiangle.indicator f (x₁, x₂) =
      ∫ x₂ in Set.Icc (0 : ℝ) 1, ∫ x₁, parabolicBiangle.indicator f (x₁, x₂) := by
    rw [← integral_indicator measurableSet_Icc]; congr 1; ext x₂
    by_cases hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1
    · simp [hx₂]
    · simp [hx₂, show (fun x₁ : ℝ ↦ parabolicBiangle.indicator f (x₁, x₂)) = 0 from funext
        fun x₁ ↦ by simp [show (x₁, x₂) ∉ parabolicBiangle from
          fun h ↦ hx₂ (snd_mem_Icc_of_mem_parabolicBiangle h)]]
  rw [hout, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with x₂ hx₂; rw [Set.uIoc_of_le zero_le_one] at hx₂
  have hsqrt_pos : 0 < Real.sqrt x₂ := Real.sqrt_pos.mpr hx₂.1
  rw [indicator_parabolic_slice_sqrt f ⟨hx₂.1.le, hx₂.2⟩, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -Real.sqrt x₂ ≤ Real.sqrt x₂)]
  have hmul := intervalIntegral.integral_comp_mul_right (a := (-1 : ℝ)) (b := 1)
    (f := fun x₁ ↦ f (x₁, x₂)) hsqrt_pos.ne'
  simp only [smul_eq_mul, neg_one_mul, one_mul] at hmul
  rw [intervalIntegral.integral_mul_const, hmul]; field_simp [hsqrt_pos.ne']

/-- Parabolic-coordinate slice identity for functions continuous on `parabolicBiangle`. -/
theorem integral_parabolicBiangle_eq_of_continuousOn {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f parabolicBiangle) :
    ∫ x in parabolicBiangle, f x =
      ∫ x₂ in (0 : ℝ)..1, ∫ u in (-1 : ℝ)..1, f (u * Real.sqrt x₂, x₂) * Real.sqrt x₂ :=
  integral_parabolicBiangle_eq (hf.integrableOn_compact isCompact_parabolicBiangle)

/-- Vertical-fiber Fubini slice identity `∫ x₁ in -1..1, ∫ x₂ in x₁^2..1, f (x₁, x₂)`. -/
theorem integral_parabolicBiangle_eq_horiz {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f parabolicBiangle volume) :
    ∫ x in parabolicBiangle, f x = ∫ x₁ in (-1 : ℝ)..1, ∫ x₂ in (x₁ ^ 2)..1, f (x₁, x₂) := by
  have hind := (integrable_indicator_iff measurableSet_parabolicBiangle).mpr hf
  rw [← integral_indicator measurableSet_parabolicBiangle,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod _ hind]
  have hout : ∫ x₁, ∫ x₂, parabolicBiangle.indicator f (x₁, x₂) =
      ∫ x₁ in Set.Icc (-1 : ℝ) 1, ∫ x₂, parabolicBiangle.indicator f (x₁, x₂) := by
    rw [← integral_indicator measurableSet_Icc]; congr 1; ext x₁
    by_cases hx₁ : x₁ ∈ Set.Icc (-1 : ℝ) 1
    · simp [hx₁]
    · simp [hx₁, show (fun x₂ : ℝ ↦ parabolicBiangle.indicator f (x₁, x₂)) = 0 from funext
        fun x₂ ↦ by simp [show (x₁, x₂) ∉ parabolicBiangle from
          fun h ↦ hx₁ (fst_mem_Icc_of_mem_parabolicBiangle h)]]
  rw [hout, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx₁
  have hin : (fun x₂ : ℝ ↦ parabolicBiangle.indicator f (x₁, x₂)) =
      (Set.Icc (x₁ ^ 2) 1).indicator (fun x₂ ↦ f (x₁, x₂)) := by
    ext x₂; by_cases h2 : x₂ ∈ Set.Icc (x₁ ^ 2) 1
    · simp [h2, (mem_parabolicBiangle_iff_horiz (x := (x₁, x₂))).mpr ⟨hx₁, h2⟩]
    · simp [h2, show (x₁, x₂) ∉ parabolicBiangle from
        fun h ↦ h2 (mem_parabolicBiangle_iff_horiz.mp h).2]
  rw [hin, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by nlinarith [hx₁.1, hx₁.2])]

/-- Integrability of `parabolicWeight a b` on `parabolicBiangle` for `-1 < a` and `-1 / 2 < b`. -/
theorem integrableOn_parabolicWeight {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) :
    IntegrableOn (parabolicWeight a b) parabolicBiangle volume := by
  have hmeas := (measurable_parabolicWeight a b).indicator measurableSet_parabolicBiangle
  rw [← integrable_indicator_iff measurableSet_parabolicBiangle]
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦
    Set.indicator_nonneg (fun _ hy ↦ parabolicWeight_nonneg a b hy) x),
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    lintegral_prod_symm _ hmeas.ennreal_ofReal.aemeasurable]
  have hae : ∀ᵐ x₂ ∂volume,
      ∫⁻ x₁, ENNReal.ofReal (parabolicBiangle.indicator (parabolicWeight a b) (x₁, x₂)) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun x₂ ↦ ENNReal.ofReal
          ((1 - x₂) ^ a * x₂ ^ b * (Polynomial.gegenbauerWeightConst b)⁻¹)) x₂ := by
    filter_upwards [show ∀ᵐ x₂ : ℝ ∂volume, x₂ ≠ 0 by rw [ae_iff]; simp,
      show ∀ᵐ x₂ : ℝ ∂volume, x₂ ≠ 1 by rw [ae_iff]; simp] with x₂ hx₂0 hx₂1
    by_cases hx₂ : x₂ ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx₂]
      have hsqrt_pos : 0 < Real.sqrt x₂ := Real.sqrt_pos.mpr hx₂.1
      have hfun : (fun x₁ : ℝ ↦
            ENNReal.ofReal (parabolicBiangle.indicator (parabolicWeight a b) (x₁, x₂))) =
          (Set.Icc (-Real.sqrt x₂) (Real.sqrt x₂)).indicator
            (fun x₁ ↦ ENNReal.ofReal (parabolicWeight a b (x₁, x₂))) := by
        have hslice := congrFun
          (indicator_parabolic_slice_sqrt (parabolicWeight a b) ⟨hx₂.1.le, hx₂.2.le⟩)
        ext x₁; rw [hslice x₁]; simp [Set.indicator_apply, apply_ite ENNReal.ofReal]
      rw [hfun, lintegral_indicator measurableSet_Icc]
      have hint_u : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ (b - 1 / 2)) volume (-1) 1 :=
        (Polynomial.intervalIntegrable_jacobiWeight_mul (α := b - 1 / 2) (β := b - 1 / 2)
          (f := fun _ ↦ 1) (by linarith) (by linarith) continuousOn_const).congr fun u hu ↦ by
            rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
            rw [mul_one, show 1 - u ^ 2 = (1 - u) * (1 + u) by ring,
              Real.mul_rpow (sub_nonneg.mpr hu.2) (by linarith [hu.1])]
      have hint_x₁ : IntegrableOn (fun x₁ : ℝ ↦ parabolicWeight a b (x₁, x₂))
          (Set.Icc (-Real.sqrt x₂) (Real.sqrt x₂)) volume := by
        rw [IntegrableOn, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc, ← IntegrableOn,
          ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        have hcomp : IntervalIntegrable
            (fun x₁ : ℝ ↦ (1 - (x₁ * (Real.sqrt x₂)⁻¹) ^ 2) ^ (b - 1 / 2))
            volume (-Real.sqrt x₂) (Real.sqrt x₂) := by
          simpa [inv_inv] using hint_u.comp_mul_right (c := (Real.sqrt x₂)⁻¹)
        refine (hcomp.const_mul ((1 - x₂) ^ a * x₂ ^ (b - 1 / 2))).congr fun x₁ hx₁ ↦ ?_
        rw [Set.uIoc_of_le (by linarith)] at hx₁
        have habs : |x₁ * (Real.sqrt x₂)⁻¹| ≤ 1 := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos), mul_inv_le_iff₀ hsqrt_pos, one_mul]
          exact abs_le.mpr ⟨hx₁.1.le, hx₁.2⟩
        have hsq := (sq_abs _).symm.trans_le
          ((pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2))
        rw [parabolicWeight_def, show x₂ - x₁ ^ 2 = x₂ * (1 - (x₁ * (Real.sqrt x₂)⁻¹) ^ 2) by
          have h2 := Real.sq_sqrt hx₂.1.le; field_simp [hsqrt_pos.ne']; nlinarith [h2],
          Real.mul_rpow hx₂.1.le (sub_nonneg.mpr hsq)]; ring
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x₁ (ae_restrict_mem measurableSet_Icc |>.mono
        fun x₁ h1 ↦ parabolicWeight_nonneg a b (mem_parabolicBiangle_iff_sqrt.mpr
          ⟨⟨hx₂.1.le, hx₂.2.le⟩, h1⟩)), MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -Real.sqrt x₂ ≤ Real.sqrt x₂)]
      have hmul := intervalIntegral.integral_comp_mul_right (a := (-1 : ℝ)) (b := 1)
        (f := fun x₁ ↦ parabolicWeight a b (x₁, x₂)) hsqrt_pos.ne'
      simp only [smul_eq_mul, neg_one_mul, one_mul] at hmul
      have hval : ∫ u in (-1 : ℝ)..1, parabolicWeight a b (u * Real.sqrt x₂, x₂) =
          (1 - x₂) ^ a * x₂ ^ (b - 1 / 2) * (Polynomial.gegenbauerWeightConst b)⁻¹ := by
        rw [← Polynomial.intervalIntegral_one_sub_sq_rpow hb,
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
          rw [parabolicWeight_slice_eq hx₂.1.le hu]
      rw [show ∫ x₁ in -Real.sqrt x₂..Real.sqrt x₂, parabolicWeight a b (x₁, x₂) =
          (1 - x₂) ^ a * (x₂ ^ (1 / 2 : ℝ) * x₂ ^ (b - 1 / 2)) *
            (Polynomial.gegenbauerWeightConst b)⁻¹ by
          rw [(inv_mul_eq_iff_eq_mul₀ hsqrt_pos.ne').mp (hmul.symm.trans hval), Real.sqrt_eq_rpow]
          ring, ← Real.rpow_add hx₂.1, show (1 / 2 : ℝ) + (b - 1 / 2) = b by ring]
    · rw [Set.indicator_of_notMem hx₂]
      simp [show ∀ x₁ : ℝ, (x₁, x₂) ∉ parabolicBiangle from fun x₁ h ↦ hx₂
        ⟨lt_of_le_of_ne (snd_mem_Icc_of_mem_parabolicBiangle h).1 (Ne.symm hx₂0),
          lt_of_le_of_ne (snd_mem_Icc_of_mem_parabolicBiangle h).2 hx₂1⟩]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo]
  have hint_x₂ : IntegrableOn
      (fun x₂ : ℝ ↦ (1 - x₂) ^ a * x₂ ^ b * (Polynomial.gegenbauerWeightConst b)⁻¹)
      (Set.Ioo (0 : ℝ) 1) volume := by
    refine IntegrableOn.mono_set ?_ Set.Ioo_subset_Ioc_self
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := b + 1) (b := a + 1)
      (by linarith) (by linarith)).mul_const
      (Polynomial.gegenbauerWeightConst b)⁻¹).congr fun _ _ ↦ by
        simp only [add_sub_cancel_right]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint_x₂
    (ae_restrict_mem measurableSet_Ioo |>.mono fun x₂ h2 ↦ mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (sub_nonneg.mpr h2.2.le) _) (Real.rpow_nonneg h2.1.le _))
      (inv_nonneg.mpr (Polynomial.gegenbauerWeightConst_pos hb).le))]
  exact ENNReal.ofReal_lt_top

/-- Integrability of `f * parabolicWeight a b` on `parabolicBiangle` for continuous `f`. -/
theorem integrableOn_mul_parabolicWeight {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f parabolicBiangle) :
    IntegrableOn (fun x ↦ f x * parabolicWeight a b x) parabolicBiangle volume := by
  obtain ⟨C, hC⟩ := isCompact_parabolicBiangle.exists_bound_of_continuousOn hf
  refine (integrableOn_parabolicWeight ha hb |>.const_mul C).mono'
    ((hf.aestronglyMeasurable measurableSet_parabolicBiangle).mul
      (measurable_parabolicWeight a b).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_parabolicBiangle] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (parabolicWeight_nonneg a b hx)]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC x hx)
    (parabolicWeight_nonneg a b hx)

/-- Total integral of `parabolicWeight a b` over `parabolicBiangle`. -/
theorem integral_parabolicBiangle_parabolicWeight {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) :
    ∫ x in parabolicBiangle, parabolicWeight a b x = (parabolicNormConst a b)⁻¹ := by
  rw [integral_parabolicBiangle_eq (integrableOn_parabolicWeight ha hb)]
  have hcongr : ∫ x₂ in (0 : ℝ)..1,
      ∫ u in (-1 : ℝ)..1, parabolicWeight a b (u * Real.sqrt x₂, x₂) * Real.sqrt x₂ =
      ∫ x₂ in (0 : ℝ)..1, (x₂ ^ b * (1 - x₂) ^ a) * (Polynomial.gegenbauerWeightConst b)⁻¹ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x₂ hx₂; rw [Set.uIoc_of_le zero_le_one] at hx₂
    rw [← Polynomial.intervalIntegral_one_sub_sq_rpow hb, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    rw [parabolicWeight_slice_eq hx₂.1.le hu, Real.sqrt_eq_rpow]
    have hpow : x₂ ^ (b - 1 / 2) * x₂ ^ (1 / 2 : ℝ) = x₂ ^ b := by
      rw [← Real.rpow_add hx₂.1]; congr 1; ring
    rw [← hpow]; ring
  rw [hcongr, intervalIntegral.integral_mul_const,
    Polynomial.intervalIntegral_rpow_one_sub_rpow (by linarith) ha,
    parabolicNormConst_def, mul_inv, mul_comm]

/-- Probability-normalized weighted measure on `parabolicBiangle`. -/
def parabolicMeasure (a b : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict parabolicBiangle).withDensity
    (fun x ↦ ENNReal.ofReal (parabolicNormConst a b * parabolicWeight a b x))

/-- Definitional unfolding of `parabolicMeasure`. -/
theorem parabolicMeasure_def (a b : ℝ) :
    parabolicMeasure a b = (volume.restrict parabolicBiangle).withDensity
      (fun x ↦ ENNReal.ofReal (parabolicNormConst a b * parabolicWeight a b x)) := (rfl)

/-- Almost every point with respect to `parabolicMeasure a b` lies in `parabolicBiangle`. -/
theorem ae_parabolicMeasure_mem (a b : ℝ) :
    ∀ᵐ x ∂(parabolicMeasure a b), x ∈ parabolicBiangle := by
  rw [parabolicMeasure_def]
  exact withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_parabolicBiangle)

/-- For `-1 < a` and `-1 / 2 < b`, `parabolicMeasure a b` is a probability measure. -/
theorem isProbabilityMeasure_parabolicMeasure {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) :
    IsProbabilityMeasure (parabolicMeasure a b) := by
  constructor
  rw [parabolicMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hc_pos := parabolicNormConst_pos ha hb
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_parabolicWeight ha hb).const_mul (parabolicNormConst a b))
    (ae_restrict_mem measurableSet_parabolicBiangle |>.mono fun x hx ↦
      mul_nonneg hc_pos.le (parabolicWeight_nonneg a b hx)),
    MeasureTheory.integral_const_mul, integral_parabolicBiangle_parabolicWeight ha hb,
    mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one]

/-- Integration against `parabolicMeasure a b` reduces to weighted integration on
`parabolicBiangle` for every function `f : ℝ × ℝ → ℝ`. -/
theorem integral_parabolicMeasure_eq {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    (f : ℝ × ℝ → ℝ) :
    ∫ x, f x ∂(parabolicMeasure a b) =
      parabolicNormConst a b * ∫ x in parabolicBiangle, f x * parabolicWeight a b x := by
  rw [parabolicMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (((measurable_parabolicWeight a b).const_mul _).ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_parabolicBiangle fun x hx ↦ ?_
  simp only [ENNReal.toReal_ofReal (mul_nonneg (parabolicNormConst_pos ha hb).le
    (parabolicWeight_nonneg a b hx)), smul_eq_mul]; ring

/-- Every function continuous on `parabolicBiangle` is integrable with respect to
`parabolicMeasure a b`. -/
theorem integrable_parabolicMeasure_of_continuousOn {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f parabolicBiangle) :
    Integrable f (parabolicMeasure a b) := by
  have := isProbabilityMeasure_parabolicMeasure ha hb
  obtain ⟨C, hC⟩ := isCompact_parabolicBiangle.exists_bound_of_continuousOn hf
  refine Integrable.mono' (integrable_const C)
    (by rw [parabolicMeasure_def]; exact (hf.aestronglyMeasurable
      measurableSet_parabolicBiangle).mono_ac (withDensity_absolutelyContinuous _ _)) ?_
  filter_upwards [ae_parabolicMeasure_mem a b] with x hx using hC x hx

end DomainAndMeasure

section KoornwinderBasis

private lemma continuous_eval_mvPoly2 (q : MvPolynomial (Fin 2) ℝ) :
    Continuous fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] q := by
  rw [show (fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] q) =
      fun x : ℝ × ℝ ↦ ∑ s ∈ q.support, q.coeff s * (x.1 ^ s 0 * x.2 ^ s 1) from funext fun x ↦ by
    conv_lhs => rw [q.as_sum]
    rw [map_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
      simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]]
  fun_prop

/-- Two bivariate polynomials over `ℝ` whose evaluations agree on `parabolicBiangle` are equal. -/
theorem mvPolynomial_eq_of_eval_eq_on_parabolicBiangle {p q : MvPolynomial (Fin 2) ℝ}
    (h : ∀ x ∈ parabolicBiangle, MvPolynomial.eval ![x.1, x.2] p =
      MvPolynomial.eval ![x.1, x.2] q) : p = q := by
  suffices hzero : p - q = 0 from sub_eq_zero.mp hzero
  set r := p - q
  have hr : ∀ x₁ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ x₂ ∈ Set.Icc (1 / 2 : ℝ) 1,
      MvPolynomial.eval ![x₁, x₂] r = 0 := fun x₁ hx₁ x₂ hx₂ ↦ by
    simpa [r, map_sub, sub_eq_zero] using h (x₁, x₂) ⟨by nlinarith [hx₁.1, hx₁.2, hx₂.1], hx₂.2⟩
  have h1d {P : ℝ[X]} {u v : ℝ} (huv : u < v) (hP : ∀ t ∈ Set.Icc u v, P.eval t = 0) : P = 0 :=
    Polynomial.eq_of_infinite_eval_eq P 0
      ((Set.Icc_infinite huv).mono fun t ht ↦ by simp [hP t ht])
  apply (MvPolynomial.finSuccEquiv ℝ 1).injective; rw [map_zero]
  set R := MvPolynomial.finSuccEquiv ℝ 1 r
  have hR_eval : ∀ x₂ ∈ Set.Icc (1 / 2 : ℝ) 1,
      Polynomial.map (MvPolynomial.eval ![x₂]) R = 0 := fun x₂ hx₂ ↦
    h1d (u := -1 / 2) (v := 1 / 2) (by norm_num) fun x₁ hx₁ ↦ by
      rw [← MvPolynomial.eval_eq_eval_mv_eval',
        show (Fin.cons x₁ ![x₂] : Fin 2 → ℝ) = ![x₁, x₂] by ext i; fin_cases i <;> rfl,
        hr x₁ hx₁ x₂ hx₂]
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro d; rw [Polynomial.coeff_zero]
  apply (MvPolynomial.finSuccEquiv ℝ 0).injective; rw [map_zero]
  set Qd := MvPolynomial.finSuccEquiv ℝ 0 (R.coeff d)
  have hQd_map : Polynomial.map (MvPolynomial.eval ![]) Qd = 0 :=
    h1d (u := 1 / 2) (v := 1) (by norm_num) fun x₂ hx₂ ↦ by
      rw [← MvPolynomial.eval_eq_eval_mv_eval',
        show (Fin.cons x₂ ![] : Fin 1 → ℝ) = ![x₂] by ext i; fin_cases i; rfl,
        ← Polynomial.coeff_map, hR_eval x₂ hx₂, Polynomial.coeff_zero]
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
  have hm := congrArg (fun S : ℝ[X] ↦ S.coeff m) hQd_map
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hm
  have hq : Qd.coeff m = MvPolynomial.C ((Qd.coeff m).coeff 0) := by
    ext s; rw [Subsingleton.elim s 0, MvPolynomial.coeff_C]; simp
  rw [hq] at hm; simp only [MvPolynomial.eval_C] at hm
  rw [hq, hm, map_zero, Polynomial.coeff_zero]

private lemma jacobiPoly_symm_eq_sum_even (β : ℝ) (k : ℕ) :
    Polynomial.jacobiPoly ℝ β β k = ∑ j ∈ Finset.range (k / 2 + 1),
      Polynomial.C ((Polynomial.jacobiPoly ℝ β β k).coeff (k - 2 * j)) *
        Polynomial.X ^ (k - 2 * j) := by
  set P := Polynomial.jacobiPoly ℝ β β k
  have hcomp_neg (Q : ℝ[X]) (d : ℕ) :
      (Q.comp (-Polynomial.X)).coeff d = (-1 : ℝ) ^ d * Q.coeff d := by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
    | monomial n c =>
      have hnegX : (-Polynomial.X : ℝ[X]) ^ n =
          Polynomial.C ((-1 : ℝ) ^ n) * Polynomial.X ^ n := by
        induction n with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ, pow_succ, ih, map_mul, map_neg, map_one]; ring
      rw [Polynomial.monomial_comp, hnegX, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
      by_cases hdn : d = n <;> [ (subst hdn; simp [mul_comm]); simp [hdn] ]
  have hpar : ∀ d ≤ k, (k - d) % 2 = 1 → P.coeff d = 0 := fun d _ hodd ↦ by
    have hneg := congrArg (fun Q : ℝ[X] ↦ Q.coeff d) (Polynomial.jacobiPoly_comp_neg_X ℝ β β k)
    rw [hcomp_neg, Polynomial.coeff_C_mul, show (-1 : ℝ) ^ k = -((-1 : ℝ) ^ d) by
      rw [show k = 2 * ((k - d) / 2) + 1 + d by omega, pow_add, pow_add, pow_mul]; norm_num]
      at hneg
    exact (mul_eq_zero.mp (by linarith : (-1 : ℝ) ^ d * P.coeff d = 0)).resolve_left
      (pow_ne_zero d (by norm_num))
  conv_lhs => rw [Polynomial.as_sum_range' P (k + 1)
    (Nat.lt_succ_of_le (Polynomial.natDegree_jacobiPoly_le ℝ β β k))]
  rw [show ∑ i ∈ Finset.range (k + 1), Polynomial.monomial i (P.coeff i) =
      ∑ i ∈ (Finset.range (k + 1)).filter (fun d ↦ (k - d) % 2 = 0),
        Polynomial.C (P.coeff i) * Polynomial.X ^ i by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial]; split_ifs with hev
    · rfl
    · rw [hpar d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) (by omega),
        Polynomial.monomial_zero_right]]
  exact Finset.sum_bij' (fun d _ ↦ (k - d) / 2) (fun j _ ↦ k - 2 * j)
    (fun d hd ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega)
    (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega)
    (fun d hd ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hd; omega)
    (fun j hj ↦ by simp only [Finset.mem_range] at hj; omega)
    (fun d hd ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hd
      rw [show k - 2 * ((k - d) / 2) = d by omega])

/-- Koornwinder bivariate orthogonal polynomial $P_{k,n}^{a,b} \in \mathbb{R}[X_0, X_1]$ on the
parabolic biangle. -/
def parabolicBasisPoly (a b : ℝ) (k n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  Polynomial.aeval (1 - 2 * MvPolynomial.X 1)
      (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a (n - k)) *
    ∑ j ∈ Finset.range (k / 2 + 1),
      MvPolynomial.C ((Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff (k - 2 * j)) *
        MvPolynomial.X 0 ^ (k - 2 * j) * MvPolynomial.X 1 ^ j

/-- Definitional unfolding of `parabolicBasisPoly`. -/
theorem parabolicBasisPoly_def (a b : ℝ) (k n : ℕ) :
    parabolicBasisPoly a b k n =
      Polynomial.aeval (1 - 2 * MvPolynomial.X 1)
          (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a (n - k)) *
        ∑ j ∈ Finset.range (k / 2 + 1),
          MvPolynomial.C ((Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff (k - 2 * j)) *
            MvPolynomial.X 0 ^ (k - 2 * j) * MvPolynomial.X 1 ^ j := (rfl)

@[simp] theorem parabolicBasisPoly_zero_zero (a b : ℝ) : parabolicBasisPoly a b 0 0 = 1 := by
  rw [parabolicBasisPoly_def]; simp [Polynomial.jacobiPoly_zero]

/-- Total-degree bound `(parabolicBasisPoly a b k n).totalDegree ≤ n` for `k ≤ n`. -/
theorem totalDegree_parabolicBasisPoly_le (a b : ℝ) {k n : ℕ} (hkn : k ≤ n) :
    (parabolicBasisPoly a b k n).totalDegree ≤ n := by
  rw [parabolicBasisPoly_def]
  have hlin : (1 - 2 * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) ?_)
    rw [show (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 from
      (map_ofNat MvPolynomial.C 2).symm]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
  have h1 : (Polynomial.aeval (1 - 2 * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ))
      (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a (n - k))).totalDegree ≤ n - k := by
    set Q := Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a (n - k)
    rw [Polynomial.as_sum_range' Q (n - k + 1)
      (Nat.lt_succ_of_le (Polynomial.natDegree_jacobiPoly_le ℝ _ _ _)), map_sum]
    refine MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ ?_
    have hi_le : i ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq, Polynomial.aeval_X]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact le_trans (MvPolynomial.totalDegree_pow _ _)
      (le_trans (Nat.mul_le_mul_left i hlin) (by omega))
  have h2 : (∑ j ∈ Finset.range (k / 2 + 1),
      MvPolynomial.C ((Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff (k - 2 * j)) *
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (k - 2 * j) *
        MvPolynomial.X 1 ^ j).totalDegree ≤ k :=
    MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ by
      have hj_le : j ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine le_trans (MvPolynomial.totalDegree_mul _ _) (le_trans (add_le_add
        (MvPolynomial.totalDegree_mul _ _) (le_of_eq (MvPolynomial.totalDegree_X_pow _ _))) ?_)
      rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]; omega
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)

/-- Function-level Koornwinder basis polynomial in parabolic coordinates. -/
def parabolicBasisFun (a b : ℝ) (k n : ℕ) (x : ℝ × ℝ) : ℝ :=
  (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a (n - k)).eval (1 - 2 * x.2) * x.2 ^ ((k : ℝ) / 2) *
    (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval (x.1 / Real.sqrt x.2)

/-- Definitional unfolding of `parabolicBasisFun`. -/
theorem parabolicBasisFun_def (a b : ℝ) (k n : ℕ) (x : ℝ × ℝ) :
    parabolicBasisFun a b k n x =
      (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a (n - k)).eval (1 - 2 * x.2) * x.2 ^ ((k : ℝ) / 2) *
        (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval (x.1 / Real.sqrt x.2) := (rfl)

@[simp] theorem parabolicBasisFun_zero_zero (a b : ℝ) (x : ℝ × ℝ) :
    parabolicBasisFun a b 0 0 x = 1 := by
  rw [parabolicBasisFun_def]; simp [Polynomial.jacobiPoly_zero]

/-- On all of `parabolicBiangle` (including `(0, 0)`), `parabolicBasisFun a b k n x` coincides
with `MvPolynomial.eval ![x.1, x.2] (parabolicBasisPoly a b k n)`. -/
theorem parabolicBasisFun_eq_eval_parabolicBasisPoly (a b : ℝ) (k n : ℕ)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) :
    parabolicBasisFun a b k n x = MvPolynomial.eval ![x.1, x.2] (parabolicBasisPoly a b k n) := by
  rw [parabolicBasisFun_def, parabolicBasisPoly_def, map_mul]
  have h1 : MvPolynomial.eval ![x.1, x.2] (Polynomial.aeval (1 - 2 * MvPolynomial.X 1)
      (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a (n - k))) =
      (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a (n - k)).eval (1 - 2 * x.2) := by
    simpa [Polynomial.coe_aeval_eq_eval] using
      (Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℝ) ![x.1, x.2])
        (1 - 2 * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ))
        (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a (n - k))).symm
  rw [h1, mul_assoc]; congr 1
  have hx2_nn : 0 ≤ x.2 := (snd_mem_Icc_of_mem_parabolicBiangle hx).1
  by_cases hx2_zero : x.2 = 0
  · have hx1_zero : x.1 = 0 := by nlinarith [hx.1, hx2_zero]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [hx2_zero, Polynomial.jacobiPoly_zero]
    · rw [hx2_zero, Real.zero_rpow (div_ne_zero (Nat.cast_ne_zero.mpr hk0) two_ne_zero),
        zero_mul, map_sum]; symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hx1_zero]
      by_cases hj0 : j = 0 <;> [ (subst hj0; simp [zero_pow hk0]); simp [zero_pow hj0] ]
  · have hsqrt_pos : 0 < Real.sqrt x.2 :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne hx2_nn (Ne.symm hx2_zero))
    have hrpow : x.2 ^ ((k : ℝ) / 2) = (Real.sqrt x.2) ^ k := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx2_nn]; congr 1; ring
    conv_lhs => rw [hrpow, ← Polynomial.coe_aeval_eq_eval,
      jacobiPoly_symm_eq_sum_even (b - 1 / 2) k, map_sum, Finset.mul_sum]
    rw [map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : 2 * j ≤ k := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
    set m := k - 2 * j
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Algebra.algebraMap_self, RingHom.id_apply]
    have hsplit : (Real.sqrt x.2) ^ k * (x.1 / Real.sqrt x.2) ^ m = x.1 ^ m * x.2 ^ j := by
      conv_lhs => lhs; rw [← Nat.sub_add_cancel hj_le, pow_add]
      rw [div_pow, pow_mul, Real.sq_sqrt hx2_nn]; field_simp [pow_ne_zero m hsqrt_pos.ne']; ring
    linear_combination ((Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff m) * hsplit

/-- Continuity of `parabolicBasisFun a b k n` on `parabolicBiangle`. -/
theorem continuousOn_parabolicBasisFun (a b : ℝ) (k n : ℕ) :
    ContinuousOn (parabolicBasisFun a b k n) parabolicBiangle :=
  (continuous_eval_mvPoly2 (parabolicBasisPoly a b k n)).continuousOn.congr fun _ hx ↦
    parabolicBasisFun_eq_eval_parabolicBasisPoly a b k n hx

/-- Probability-normalized squared $L^2$ norm of `parabolicBasisFun a b k n`. -/
def parabolicBasisNormSq (a b : ℝ) (k n : ℕ) : ℝ :=
  (Polynomial.jacobiBetaConst b a / Polynomial.jacobiBetaConst (b + (k : ℝ)) a) *
    Polynomial.normalizedJacobiNormSq (b + (k : ℝ)) a (n - k) *
    Polynomial.normalizedJacobiNormSq (b - 1 / 2) (b - 1 / 2) k

/-- Definitional unfolding of `parabolicBasisNormSq`. -/
theorem parabolicBasisNormSq_def (a b : ℝ) (k n : ℕ) :
    parabolicBasisNormSq a b k n =
      (Polynomial.jacobiBetaConst b a / Polynomial.jacobiBetaConst (b + (k : ℝ)) a) *
        Polynomial.normalizedJacobiNormSq (b + (k : ℝ)) a (n - k) *
        Polynomial.normalizedJacobiNormSq (b - 1 / 2) (b - 1 / 2) k := (rfl)

@[simp] theorem parabolicBasisNormSq_zero_zero {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) :
    parabolicBasisNormSq a b 0 0 = 1 := by
  rw [parabolicBasisNormSq_def]; simp only [Nat.cast_zero, add_zero, Nat.sub_zero]
  rw [Polynomial.normalizedJacobiNormSq_zero (by linarith) ha,
    Polynomial.normalizedJacobiNormSq_zero (by linarith) (by linarith),
    div_self (Polynomial.jacobiBetaConst_pos (by linarith) ha).ne', one_mul, mul_one]

/-- Strict positivity of `parabolicBasisNormSq a b k n` for `-1 < a` and `-1 / 2 < b`. -/
theorem parabolicBasisNormSq_pos {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) (k n : ℕ) :
    0 < parabolicBasisNormSq a b k n :=
  mul_pos (mul_pos (div_pos (Polynomial.jacobiBetaConst_pos (by linarith) ha)
      (Polynomial.jacobiBetaConst_pos (by linarith) ha))
    (Polynomial.normalizedJacobiNormSq_pos (by linarith) ha (n - k)))
    (Polynomial.normalizedJacobiNormSq_pos (by linarith) (by linarith) k)

/-- Nonvanishing of `parabolicBasisNormSq a b k n` for `-1 < a` and `-1 / 2 < b`. -/
theorem parabolicBasisNormSq_ne_zero {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) (k n : ℕ) :
    parabolicBasisNormSq a b k n ≠ 0 := (parabolicBasisNormSq_pos ha hb k n).ne'

/-- Bivariate orthogonality and squared-norm formula for `parabolicBasisFun` with respect to
`parabolicMeasure a b`. -/
theorem integral_parabolicBasisFun_mul {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    {k n k' n' : ℕ} (hkn : k ≤ n) (hkn' : k' ≤ n') :
    ∫ x, parabolicBasisFun a b k n x * parabolicBasisFun a b k' n' x ∂(parabolicMeasure a b) =
      if n = n' ∧ k = k' then parabolicBasisNormSq a b k n else 0 := by
  have hcont : ContinuousOn
      (fun x ↦ parabolicBasisFun a b k n x * parabolicBasisFun a b k' n' x) parabolicBiangle :=
    (continuousOn_parabolicBasisFun a b k n).mul (continuousOn_parabolicBasisFun a b k' n')
  rw [integral_parabolicMeasure_eq ha hb _,
    integral_parabolicBiangle_eq (integrableOn_mul_parabolicWeight ha hb hcont)]
  set Ix₂ := ∫ x₂ in (0 : ℝ)..1,
    (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a (n - k)).eval (1 - 2 * x₂) *
      (Polynomial.jacobiPoly ℝ (b + (k' : ℝ)) a (n' - k')).eval (1 - 2 * x₂) *
      x₂ ^ (b + ((k : ℝ) + (k' : ℝ)) / 2) * (1 - x₂) ^ a
  set Iu := ∫ u in (-1 : ℝ)..1,
    (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval u *
      (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k').eval u *
      Polynomial.jacobiWeight (b - 1 / 2) (b - 1 / 2) u
  have hslice : ∫ x₂ in (0 : ℝ)..1, ∫ u in (-1 : ℝ)..1,
      (parabolicBasisFun a b k n (u * Real.sqrt x₂, x₂) *
        parabolicBasisFun a b k' n' (u * Real.sqrt x₂, x₂) *
        parabolicWeight a b (u * Real.sqrt x₂, x₂)) * Real.sqrt x₂ = Ix₂ * Iu := by
    dsimp only [Ix₂, Iu]; rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x₂ hx₂; rw [Set.uIoc_of_le zero_le_one] at hx₂
    have hsqrt_pos : 0 < Real.sqrt x₂ := Real.sqrt_pos.mpr hx₂.1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    rw [parabolicBasisFun_def, parabolicBasisFun_def, parabolicWeight_def,
      mul_div_cancel_right₀ u hsqrt_pos.ne', mul_pow, Real.sq_sqrt hx₂.1.le,
      show x₂ - u ^ 2 * x₂ = x₂ * (1 - u ^ 2) by ring,
      Real.mul_rpow hx₂.1.le (by nlinarith [hu.1, hu.2]), Real.sqrt_eq_rpow,
      Polynomial.jacobiWeight_def, show 1 - u ^ 2 = (1 - u) * (1 + u) by ring,
      Real.mul_rpow (sub_nonneg.mpr hu.2) (by linarith [hu.1])]
    have hpow : x₂ ^ ((k : ℝ) / 2) * x₂ ^ ((k' : ℝ) / 2) *
        x₂ ^ (b - 1 / 2) * x₂ ^ (1 / 2 : ℝ) = x₂ ^ (b + ((k : ℝ) + (k' : ℝ)) / 2) := by
      rw [← Real.rpow_add hx₂.1, ← Real.rpow_add hx₂.1, ← Real.rpow_add hx₂.1]; congr 1; ring
    rw [← hpow]; ring
  rw [hslice]
  by_cases hkk' : k = k'
  · subst hkk'; rw [parabolicNormConst_eq_jacobiWeightNormConst_mul hb]
    have hu_int : Polynomial.jacobiWeightNormConst (b - 1 / 2) (b - 1 / 2) * Iu =
        Polynomial.normalizedJacobiNormSq (b - 1 / 2) (b - 1 / 2) k := by
      dsimp only [Iu]; rw [Polynomial.normalizedJacobiNormSq_def, Polynomial.jacobiNormSq_def]
      congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hx₂_int := Polynomial.jacobiBetaConst_mul_integral_jacobiPoly_one_sub_two_mul
      (α := b + (k : ℝ)) (β := a) (by linarith) ha (n - k) (n' - k)
    rw [show (∫ x₂ in (0 : ℝ)..1,
        (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a (n - k)).eval (1 - 2 * x₂) *
          (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a (n' - k)).eval (1 - 2 * x₂) *
          x₂ ^ (b + (k : ℝ)) * (1 - x₂) ^ a) = Ix₂ by
      dsimp only [Ix₂]; rw [show b + ((k : ℝ) + (k : ℝ)) / 2 = b + (k : ℝ) by ring]] at hx₂_int
    have hbk_ne := (Polynomial.jacobiBetaConst_pos (α := b + (k : ℝ)) (by linarith) ha).ne'
    calc Polynomial.jacobiWeightNormConst (b - 1 / 2) (b - 1 / 2) *
            Polynomial.jacobiBetaConst b a * (Ix₂ * Iu)
        = (Polynomial.jacobiBetaConst b a / Polynomial.jacobiBetaConst (b + (k : ℝ)) a) *
            (Polynomial.jacobiBetaConst (b + (k : ℝ)) a * Ix₂) *
            (Polynomial.jacobiWeightNormConst (b - 1 / 2) (b - 1 / 2) * Iu) := by
              field_simp [hbk_ne]
      _ = if n = n' ∧ k = k then parabolicBasisNormSq a b k n else 0 := by
            rw [hx₂_int, hu_int]; by_cases hnn' : n = n' <;>
              [ (subst hnn'; simp [parabolicBasisNormSq_def]);
                simp [hnn', show n - k ≠ n' - k by omega] ]
  · have hu_zero : Iu = 0 := by
      dsimp only [Iu]
      rw [← Polynomial.integral_jacobiPoly_mul_eq_zero (α := b - 1 / 2) (β := b - 1 / 2)
        (by linarith) (by linarith) hkk']
      exact intervalIntegral.integral_congr fun _ _ ↦ by rw [Polynomial.jacobiWeight_def]; ring
    rw [hu_zero, mul_zero, mul_zero]; simp [hkk']

/-- Span completeness of `{parabolicBasisPoly a b k m | m ≤ n, k ≤ m}` inside the space of
bivariate polynomials of `totalDegree ≤ n` for `-1 < a` and `-1 / 2 < b`. -/
theorem mem_span_parabolicBasisPoly {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) (n : ℕ)
    {p : MvPolynomial (Fin 2) ℝ} (hp : p.totalDegree ≤ n) :
    p ∈ Submodule.span ℝ
      {q : MvPolynomial (Fin 2) ℝ | ∃ m ≤ n, ∃ k ≤ m, q = parabolicBasisPoly a b k m} := by
  set S := Submodule.span ℝ
    {q : MvPolynomial (Fin 2) ℝ | ∃ m ≤ n, ∃ k ≤ m, q = parabolicBasisPoly a b k m}
  have hmon : ∀ d ≤ n, ∀ k l : ℕ, k + l = d →
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ k * MvPolynomial.X 1 ^ l ∈ S := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hdn k l hkld
      set Hk : MvPolynomial (Fin 2) ℝ := ∑ j ∈ Finset.range (k / 2 + 1),
        MvPolynomial.C ((Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff (k - 2 * j)) *
          MvPolynomial.X 0 ^ (k - 2 * j) * MvPolynomial.X 1 ^ j
      have hHk_X1 : Hk * MvPolynomial.X 1 ^ l ∈ S := by
        set q1 : ℝ[X] := (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) ^ l
        have hq1_nat : q1.natDegree ≤ l := by dsimp only [q1]; compute_degree!
        have hexp := congrArg
          (Polynomial.aeval (1 - 2 * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)))
          (Polynomial.poly_eq_sum_jacobiPoly (α := b + (k : ℝ)) (β := a) (by linarith) ha (l + 1)
            (Polynomial.degree_le_natDegree.trans_lt
              (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq1_nat))))
        have hlhs : Polynomial.aeval (1 - 2 * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)) q1 =
            MvPolynomial.X 1 ^ l := by
          dsimp only [q1]; simp only [map_pow, map_mul, map_sub, map_one, Polynomial.aeval_C,
            Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
          congr 1; rw [show (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 from
            (map_ofNat MvPolynomial.C 2).symm, sub_sub_cancel, ← mul_assoc, ← map_mul]; norm_num
        rw [hlhs, map_sum] at hexp; rw [hexp, Finset.mul_sum]
        refine Submodule.sum_mem _ fun r _ ↦ ?_
        rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
        set cr := (Polynomial.jacobiNormSq (b + (k : ℝ)) a r)⁻¹ * ∫ x in (-1 : ℝ)..1,
          Polynomial.jacobiWeight (b + (k : ℝ)) a x * q1.eval x *
            (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a r).eval x
        rw [show Hk * (MvPolynomial.C cr * Polynomial.aeval (1 - 2 * MvPolynomial.X 1)
              (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a r)) =
            cr • parabolicBasisPoly a b k (k + r) by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, parabolicBasisPoly_def,
            Nat.add_sub_cancel_left]; ring]
        exact S.smul_mem cr (Submodule.subset_span ⟨k + r, by omega, k, by omega, rfl⟩)
      have hc0_ne : (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff k ≠ 0 :=
        Polynomial.coeff_jacobiPoly_self_ne_zero _ _ k fun i hik ↦ by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          exact (by linarith [show (0 : ℝ) ≤ i by positivity] :
            (0 : ℝ) < (i : ℝ) + k + (b - 1 / 2) + (b - 1 / 2) + 1).ne'
      have hHk_split : Hk * MvPolynomial.X 1 ^ l =
          ((Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff k) •
            (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ l) +
          ∑ j ∈ Finset.Ico 1 (k / 2 + 1),
            ((Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff (k - 2 * j)) •
              (MvPolynomial.X 0 ^ (k - 2 * j) * MvPolynomial.X 1 ^ (j + l)) := by
        have hrange : Finset.range (k / 2 + 1) = insert 0 (Finset.Ico 1 (k / 2 + 1)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        dsimp only [Hk]; rw [hrange, Finset.sum_insert (by simp), add_mul, Finset.sum_mul,
          Nat.mul_zero, Nat.sub_zero, pow_zero, mul_one]; congr 1
        · rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_assoc]
        · exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, pow_add]; ring
      have hlow_mem : (∑ j ∈ Finset.Ico 1 (k / 2 + 1),
          ((Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff (k - 2 * j)) •
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (k - 2 * j) *
              MvPolynomial.X 1 ^ (j + l))) ∈ S :=
        Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ <| by
          have := Finset.mem_Ico.mp hj
          exact ih (d - j) (by omega) (by omega) (k - 2 * j) (j + l) (by omega)
      have hinv := S.smul_mem ((Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff k)⁻¹
        (by have := S.sub_mem hHk_X1 hlow_mem; rwa [hHk_split, add_sub_cancel_right] at this)
      rwa [smul_smul, inv_mul_cancel₀ hc0_ne, one_smul] at hinv
  rw [p.as_sum]; refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hs_deg : s 0 + s 1 ≤ n :=
    le_trans (by simpa [MvPolynomial.totalDegree, Finsupp.sum_fintype, Fin.sum_univ_two] using
      Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e) hs) hp
  have hmon_eq : (MvPolynomial.monomial s (p.coeff s) : MvPolynomial (Fin 2) ℝ) =
      (p.coeff s) • (MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1) := by
    conv_lhs => enter [1]; rw [show s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) by
      ext i; fin_cases i <;> simp]
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.C_mul_monomial]; simp
  rw [hmon_eq]; exact S.smul_mem _ (hmon (s 0 + s 1) hs_deg (s 0) (s 1) rfl)

/-- Explicit triangular basis expansion of any bivariate polynomial `p` of `totalDegree ≤ n` in
terms of `{parabolicBasisPoly a b k m | m ≤ n, k ≤ m}`. -/
theorem exists_sum_parabolicBasisPoly_eq {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b) (n : ℕ)
    {p : MvPolynomial (Fin 2) ℝ} (hp : p.totalDegree ≤ n) :
    ∃ c : ℕ → ℕ → ℝ, p = ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
      c m k • parabolicBasisPoly a b k m := by
  refine Submodule.span_induction ?_ ⟨fun _ _ ↦ 0, by simp⟩ ?_ ?_
    (mem_span_parabolicBasisPoly ha hb n hp)
  · rintro _ ⟨m₀, hm₀, k₀, hk₀, rfl⟩
    refine ⟨fun m k ↦ if m = m₀ ∧ k = k₀ then 1 else 0, ?_⟩; symm
    rw [Finset.sum_eq_single m₀]
    · rw [Finset.sum_eq_single k₀] <;>
        [simp; (intro k _ hk; simp [hk]);
          (intro hk; exfalso; exact hk (Finset.mem_range.mpr (by omega)))]
    · intro m _ hm; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hm]
    · intro hm; exfalso; exact hm (Finset.mem_range.mpr (by omega))
  · rintro u v _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    refine ⟨fun m k ↦ c₁ m k + c₂ m k, ?_⟩
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ (add_smul _ _ _).symm
  · rintro r u _ ⟨c, rfl⟩
    refine ⟨fun m k ↦ r * c m k, ?_⟩
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ (mul_smul _ _ _).symm

end KoornwinderBasis

section ReproducingAndCesaroKernels

/-- Degree-`n` reproducing kernel on the parabolic biangle. -/
def parabolicReprodKernel (a b : ℝ) (n : ℕ) (x y : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    parabolicBasisFun a b k n x * parabolicBasisFun a b k n y / parabolicBasisNormSq a b k n

/-- Definitional unfolding of `parabolicReprodKernel`. -/
theorem parabolicReprodKernel_def (a b : ℝ) (n : ℕ) (x y : ℝ × ℝ) :
    parabolicReprodKernel a b n x y = ∑ k ∈ Finset.range (n + 1),
      parabolicBasisFun a b k n x * parabolicBasisFun a b k n y /
        parabolicBasisNormSq a b k n := (rfl)

/-- Symmetry of `parabolicReprodKernel`. -/
theorem parabolicReprodKernel_symm (a b : ℝ) (n : ℕ) (x y : ℝ × ℝ) :
    parabolicReprodKernel a b n x y = parabolicReprodKernel a b n y x := by
  rw [parabolicReprodKernel_def, parabolicReprodKernel_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm (parabolicBasisFun a b k n x)]

@[simp] theorem parabolicReprodKernel_zero {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    (x y : ℝ × ℝ) : parabolicReprodKernel a b 0 x y = 1 := by
  rw [parabolicReprodKernel_def, Finset.sum_range_one]
  simp [parabolicBasisNormSq_zero_zero ha hb]

/-- Polynomial lift of `y ↦ parabolicReprodKernel a b n x y` on `parabolicBiangle`. -/
def parabolicReprodKernelPoly (a b : ℝ) (n : ℕ) (x : ℝ × ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    MvPolynomial.C (parabolicBasisFun a b k n x / parabolicBasisNormSq a b k n) *
      parabolicBasisPoly a b k n

/-- Definitional unfolding of `parabolicReprodKernelPoly`. -/
theorem parabolicReprodKernelPoly_def (a b : ℝ) (n : ℕ) (x : ℝ × ℝ) :
    parabolicReprodKernelPoly a b n x = ∑ k ∈ Finset.range (n + 1),
      MvPolynomial.C (parabolicBasisFun a b k n x / parabolicBasisNormSq a b k n) *
        parabolicBasisPoly a b k n := (rfl)

/-- Total-degree bound `(parabolicReprodKernelPoly a b n x).totalDegree ≤ n`. -/
theorem totalDegree_parabolicReprodKernelPoly_le (a b : ℝ) (n : ℕ) (x : ℝ × ℝ) :
    (parabolicReprodKernelPoly a b n x).totalDegree ≤ n := by
  rw [parabolicReprodKernelPoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact totalDegree_parabolicBasisPoly_le a b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Evaluation of `parabolicReprodKernelPoly a b n x` on `parabolicBiangle`. -/
theorem eval_parabolicReprodKernelPoly (a b : ℝ) (n : ℕ) (x : ℝ × ℝ)
    {y : ℝ × ℝ} (hy : y ∈ parabolicBiangle) :
    MvPolynomial.eval ![y.1, y.2] (parabolicReprodKernelPoly a b n x) =
      parabolicReprodKernel a b n x y := by
  rw [parabolicReprodKernelPoly_def, parabolicReprodKernel_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C,
    ← parabolicBasisFun_eq_eval_parabolicBasisPoly a b k n hy]; ring

/-- Orthogonal projection operator onto the degree-`n` harmonic subspace on `parabolicBiangle`. -/
def parabolicProj (a b : ℝ) (n : ℕ) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ y, f y * parabolicReprodKernel a b n x y ∂(parabolicMeasure a b)

/-- Definitional unfolding of `parabolicProj`. -/
theorem parabolicProj_def (a b : ℝ) (n : ℕ) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    parabolicProj a b n f x =
      ∫ y, f y * parabolicReprodKernel a b n x y ∂(parabolicMeasure a b) := (rfl)

private lemma integrable_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω from
      funext fun _ ↦ Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_apply t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Action of `parabolicProj a b n` on a basis function `parabolicBasisFun a b k' n'`. -/
theorem parabolicProj_parabolicBasisFun {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    (n : ℕ) {k' n' : ℕ} (hkn' : k' ≤ n') (x : ℝ × ℝ) :
    parabolicProj a b n (parabolicBasisFun a b k' n') x =
      if n = n' then parabolicBasisFun a b k' n' x else 0 := by
  rw [parabolicProj_def]
  have hsum : (fun y : ℝ × ℝ ↦ parabolicBasisFun a b k' n' y * parabolicReprodKernel a b n x y) =
      fun y ↦ ∑ k ∈ Finset.range (n + 1),
        (parabolicBasisFun a b k n x / parabolicBasisNormSq a b k n) *
          (parabolicBasisFun a b k' n' y * parabolicBasisFun a b k n y) := by
    ext y; rw [parabolicReprodKernel_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, integral_finset_sum_apply (Finset.range (n + 1)) (f := fun k y ↦
    (parabolicBasisFun a b k n x / parabolicBasisNormSq a b k n) *
      (parabolicBasisFun a b k' n' y * parabolicBasisFun a b k n y)) fun k _ ↦
    (integrable_parabolicMeasure_of_continuousOn ha hb
      ((continuousOn_parabolicBasisFun a b k' n').mul
        (continuousOn_parabolicBasisFun a b k n))).const_mul _,
    Finset.sum_congr rfl fun k hk ↦ by
      rw [MeasureTheory.integral_const_mul,
        integral_parabolicBasisFun_mul ha hb hkn' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]]
  split_ifs with hnn'
  · subst hnn'; rw [Finset.sum_eq_single k']
    · simp [div_mul_cancel₀ _ (parabolicBasisNormSq_ne_zero ha hb k' n)]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hk'; exfalso; exact hk' (Finset.mem_range.mpr (by omega))
  · exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hnn']

/-- Partial-sum reproducing kernel `∑ m ∈ range (n + 1), parabolicReprodKernel a b m x y`. -/
def parabolicSumKernel (a b : ℝ) (n : ℕ) (x y : ℝ × ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), parabolicReprodKernel a b m x y

/-- Definitional unfolding of `parabolicSumKernel`. -/
theorem parabolicSumKernel_def (a b : ℝ) (n : ℕ) (x y : ℝ × ℝ) :
    parabolicSumKernel a b n x y =
      ∑ m ∈ Finset.range (n + 1), parabolicReprodKernel a b m x y := (rfl)

/-- Symmetry of `parabolicSumKernel`. -/
theorem parabolicSumKernel_symm (a b : ℝ) (n : ℕ) (x y : ℝ × ℝ) :
    parabolicSumKernel a b n x y = parabolicSumKernel a b n y x := by
  rw [parabolicSumKernel_def, parabolicSumKernel_def]
  exact Finset.sum_congr rfl fun m _ ↦ parabolicReprodKernel_symm a b m x y

@[simp] theorem parabolicSumKernel_zero {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    (x y : ℝ × ℝ) : parabolicSumKernel a b 0 x y = 1 := by
  rw [parabolicSumKernel_def, Finset.sum_range_one, parabolicReprodKernel_zero ha hb]

/-- Polynomial lift of `y ↦ parabolicSumKernel a b n x y` on `parabolicBiangle`. -/
def parabolicSumKernelPoly (a b : ℝ) (n : ℕ) (x : ℝ × ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ m ∈ Finset.range (n + 1), parabolicReprodKernelPoly a b m x

/-- Definitional unfolding of `parabolicSumKernelPoly`. -/
theorem parabolicSumKernelPoly_def (a b : ℝ) (n : ℕ) (x : ℝ × ℝ) :
    parabolicSumKernelPoly a b n x =
      ∑ m ∈ Finset.range (n + 1), parabolicReprodKernelPoly a b m x := (rfl)

/-- Total-degree bound `(parabolicSumKernelPoly a b n x).totalDegree ≤ n`. -/
theorem totalDegree_parabolicSumKernelPoly_le (a b : ℝ) (n : ℕ) (x : ℝ × ℝ) :
    (parabolicSumKernelPoly a b n x).totalDegree ≤ n := by
  rw [parabolicSumKernelPoly_def]
  exact MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ le_trans
    (totalDegree_parabolicReprodKernelPoly_le a b m x)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))

/-- Evaluation of `parabolicSumKernelPoly a b n x` on `parabolicBiangle`. -/
theorem eval_parabolicSumKernelPoly (a b : ℝ) (n : ℕ) (x : ℝ × ℝ)
    {y : ℝ × ℝ} (hy : y ∈ parabolicBiangle) :
    MvPolynomial.eval ![y.1, y.2] (parabolicSumKernelPoly a b n x) =
      parabolicSumKernel a b n x y := by
  rw [parabolicSumKernelPoly_def, parabolicSumKernel_def, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ eval_parabolicReprodKernelPoly a b m x hy

/-- Continuity of `y ↦ parabolicSumKernel a b n x y` on `parabolicBiangle`. -/
theorem continuousOn_parabolicSumKernel_right (a b : ℝ) (n : ℕ) (x : ℝ × ℝ) :
    ContinuousOn (parabolicSumKernel a b n x) parabolicBiangle :=
  (continuous_eval_mvPoly2 (parabolicSumKernelPoly a b n x)).continuousOn.congr fun _ hy ↦
    (eval_parabolicSumKernelPoly a b n x hy).symm

/-- Reproducing property of `parabolicSumKernel a b n` on all bivariate polynomials of
`totalDegree ≤ n`. -/
theorem integral_parabolicMeasure_eval_mul_parabolicSumKernel {a b : ℝ} (ha : -1 < a)
    (hb : -1 / 2 < b) (n : ℕ) {p : MvPolynomial (Fin 2) ℝ} (hp : p.totalDegree ≤ n)
    {x : ℝ × ℝ} (hx : x ∈ parabolicBiangle) :
    ∫ y, MvPolynomial.eval ![y.1, y.2] p * parabolicSumKernel a b n x y ∂(parabolicMeasure a b) =
      MvPolynomial.eval ![x.1, x.2] p := by
  have hint_poly (q : MvPolynomial (Fin 2) ℝ) : Integrable
      (fun y : ℝ × ℝ ↦ MvPolynomial.eval ![y.1, y.2] q * parabolicSumKernel a b n x y)
      (parabolicMeasure a b) :=
    integrable_parabolicMeasure_of_continuousOn ha hb
      ((continuous_eval_mvPoly2 q).continuousOn.mul
        (continuousOn_parabolicSumKernel_right a b n x))
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by
      simp_rw [map_add, add_mul]; rw [integral_add (hint_poly u) (hint_poly v), hu, hv])
    (fun c u _ hu ↦ by
      simp_rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
        mul_assoc]; rw [MeasureTheory.integral_const_mul, hu])
    (mem_span_parabolicBasisPoly ha hb n hp)
  rintro _ ⟨m', hm', k', hk', rfl⟩
  have hcongr : ∫ y, MvPolynomial.eval ![y.1, y.2] (parabolicBasisPoly a b k' m') *
        parabolicSumKernel a b n x y ∂(parabolicMeasure a b) =
      ∫ y, parabolicBasisFun a b k' m' y * parabolicSumKernel a b n x y ∂(parabolicMeasure a b) :=
    integral_congr_ae ((ae_parabolicMeasure_mem a b).mono fun y hy ↦ by
      dsimp only; rw [parabolicBasisFun_eq_eval_parabolicBasisPoly a b k' m' hy])
  have hsum : (fun y : ℝ × ℝ ↦ parabolicBasisFun a b k' m' y * parabolicSumKernel a b n x y) =
      fun y ↦ ∑ m ∈ Finset.range (n + 1),
        parabolicBasisFun a b k' m' y * parabolicReprodKernel a b m x y :=
    funext fun _ ↦ by rw [parabolicSumKernel_def, Finset.mul_sum]
  rw [hcongr, hsum, integral_finset_sum_apply (Finset.range (n + 1))
    (f := fun m y ↦ parabolicBasisFun a b k' m' y * parabolicReprodKernel a b m x y) fun m _ ↦
    integrable_parabolicMeasure_of_continuousOn ha hb
      ((continuousOn_parabolicBasisFun a b k' m').mul
        ((continuous_eval_mvPoly2 (parabolicReprodKernelPoly a b m x)).continuousOn.congr
          fun _ hy ↦ (eval_parabolicReprodKernelPoly a b m x hy).symm)),
    Finset.sum_congr rfl fun m _ ↦ by
      rw [← parabolicProj_def, parabolicProj_parabolicBasisFun ha hb m hk' x],
    Finset.sum_eq_single m']
  · simp [parabolicBasisFun_eq_eval_parabolicBasisPoly a b k' m' hx]
  · intro m _ hm; simp [hm]
  · intro hm; exfalso; exact hm (Finset.mem_range.mpr (by omega))

/-- Curved-boundary zonal expansion of `parabolicReprodKernel a b n` along `(√x₂, x₂)` for
`0 ≤ x₂` and `-1 / 2 < b`. -/
theorem parabolicReprodKernel_boundary_left (a : ℝ) {b : ℝ} (hb : -1 / 2 < b) (n : ℕ)
    {x₂ : ℝ} (hx₂ : 0 ≤ x₂) (y : ℝ × ℝ) :
    parabolicReprodKernel a b n (Real.sqrt x₂, x₂) y =
      ∑ m ∈ Finset.range (n + 1),
        (Polynomial.jacobiBetaConst (b + (m : ℝ)) a / Polynomial.jacobiBetaConst b a) *
          ((Polynomial.jacobiPoly ℝ (b + (m : ℝ)) a (n - m)).eval (1 - 2 * x₂) *
            (Polynomial.jacobiPoly ℝ (b + (m : ℝ)) a (n - m)).eval (1 - 2 * y.2) /
            Polynomial.normalizedJacobiNormSq (b + (m : ℝ)) a (n - m)) *
          x₂ ^ ((m : ℝ) / 2) * y.2 ^ ((m : ℝ) / 2) *
          (Polynomial.zonalGegenbauerPoly b m).eval (y.1 / Real.sqrt y.2) := by
  rw [parabolicReprodKernel_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    rw [parabolicBasisFun_def, parabolicBasisFun_def, parabolicBasisNormSq_def,
      Polynomial.normalizedJacobiNormSq_zero (by linarith) (by linarith)]
    simp only [Nat.cast_zero, add_zero, Nat.sub_zero, zero_div, Real.rpow_zero, mul_one,
      Polynomial.jacobiPoly_zero, Polynomial.eval_one, Polynomial.zonalGegenbauerPoly_zero]
    by_cases hba : Polynomial.jacobiBetaConst b a = 0 <;> [simp [hba]; field_simp [hba]]
  · by_cases hx₂0 : x₂ = 0
    · subst hx₂0
      rw [parabolicBasisFun_def,
        Real.zero_rpow (div_ne_zero (Nat.cast_ne_zero.mpr hm0) two_ne_zero)]; ring
    · have hsqrt_ne := (Real.sqrt_pos.mpr (lt_of_le_of_ne hx₂ (Ne.symm hx₂0))).ne'
      rw [parabolicBasisFun_def, parabolicBasisFun_def, parabolicBasisNormSq_def,
        div_self hsqrt_ne, Polynomial.zonalGegenbauerPoly_eq_jacobi_div hb m,
        Polynomial.eval_mul, Polynomial.eval_C]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- Cesàro `(C, δ)` summability kernel of order `δ` and degree `n` on the parabolic biangle. -/
def parabolicCesaroKernel (a b δ : ℝ) (n : ℕ) (x y : ℝ × ℝ) : ℝ :=
  (Ring.choose (δ + (n : ℝ)) n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
    Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) * parabolicSumKernel a b m x y

/-- Definitional unfolding of `parabolicCesaroKernel`. -/
theorem parabolicCesaroKernel_def (a b δ : ℝ) (n : ℕ) (x y : ℝ × ℝ) :
    parabolicCesaroKernel a b δ n x y = (Ring.choose (δ + (n : ℝ)) n)⁻¹ *
      ∑ m ∈ Finset.range (n + 1),
        Ring.choose (δ - 1 + ((n - m : ℕ) : ℝ)) (n - m) * parabolicSumKernel a b m x y := (rfl)

/-- Symmetry of `parabolicCesaroKernel`. -/
theorem parabolicCesaroKernel_symm (a b δ : ℝ) (n : ℕ) (x y : ℝ × ℝ) :
    parabolicCesaroKernel a b δ n x y = parabolicCesaroKernel a b δ n y x := by
  rw [parabolicCesaroKernel_def, parabolicCesaroKernel_def]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [parabolicSumKernel_symm]

@[simp] theorem parabolicCesaroKernel_zero {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    (δ : ℝ) (x y : ℝ × ℝ) : parabolicCesaroKernel a b δ 0 x y = 1 := by
  rw [parabolicCesaroKernel_def, Finset.sum_range_one]; simp [parabolicSumKernel_zero ha hb]

private lemma sum_ring_choose_hockey_stick (δ : ℝ) (N : ℕ) :
    ∑ r ∈ Finset.range (N + 1), Ring.choose (δ - 1 + (r : ℝ)) r =
      Ring.choose (δ + (N : ℝ)) N := by
  induction N with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ,
      show δ + ((M : ℝ) + 1) = (δ + (M : ℝ)) + 1 by ring,
      Ring.choose_succ_succ (δ + (M : ℝ)) M,
      show δ - 1 + ((M : ℝ) + 1) = δ + (M : ℝ) by ring, add_comm]

/-- Direct expansion of `parabolicCesaroKernel` in terms of `parabolicReprodKernel`. -/
theorem parabolicCesaroKernel_eq_sum_reprodKernel (a b δ : ℝ) (n : ℕ) (x y : ℝ × ℝ) :
    parabolicCesaroKernel a b δ n x y = (Ring.choose (δ + (n : ℝ)) n)⁻¹ *
      ∑ m ∈ Finset.range (n + 1),
        Ring.choose (δ + ((n - m : ℕ) : ℝ)) (n - m) * parabolicReprodKernel a b m x y := by
  rw [parabolicCesaroKernel_def]; congr 1
  simp_rw [parabolicSumKernel_def, Finset.mul_sum, Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_Ico_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.sum_mul]; congr 1
  rw [← sum_ring_choose_hockey_stick δ (n - k), Finset.range_eq_Ico]
  exact Finset.sum_bij' (fun m _ ↦ n - m) (fun r _ ↦ n - r)
    (fun m hm ↦ by simp only [Finset.mem_Ico] at hm ⊢; omega)
    (fun r hr ↦ by simp only [Finset.mem_Ico] at hk hr ⊢; omega)
    (fun m hm ↦ by simp only [Finset.mem_Ico] at hm; omega)
    (fun r hr ↦ by simp only [Finset.mem_Ico] at hr; omega) (fun _ _ ↦ rfl)

/-- Cesàro `(C, δ)` mean operator of degree `n` on `parabolicMeasure a b`. -/
def parabolicCesaroMean (a b δ : ℝ) (n : ℕ) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ y, f y * parabolicCesaroKernel a b δ n x y ∂(parabolicMeasure a b)

/-- Definitional unfolding of `parabolicCesaroMean`. -/
theorem parabolicCesaroMean_def (a b δ : ℝ) (n : ℕ) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    parabolicCesaroMean a b δ n f x =
      ∫ y, f y * parabolicCesaroKernel a b δ n x y ∂(parabolicMeasure a b) := (rfl)

/-- Exact weighted $L^1$ norm of the degree-zero Cesàro kernel on `parabolicBiangle`. -/
theorem integral_abs_parabolicCesaroKernel_zero {a b : ℝ} (ha : -1 < a) (hb : -1 / 2 < b)
    (δ : ℝ) (x : ℝ × ℝ) :
    ∫ y in parabolicBiangle, |parabolicCesaroKernel a b δ 0 x y| * parabolicWeight a b y =
      (parabolicNormConst a b)⁻¹ := by
  simp_rw [parabolicCesaroKernel_zero ha hb δ x, abs_one, one_mul]
  exact integral_parabolicBiangle_parabolicWeight ha hb

end ReproducingAndCesaroKernels

end ParabolicBiangle
