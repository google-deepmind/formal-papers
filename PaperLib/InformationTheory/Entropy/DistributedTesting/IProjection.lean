module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Finite-Alphabet Exponential-Family Information Projections

This module formalizes Csiszár's finite-alphabet exponential-family $I$-projection theorem
and its product-alphabet marginal factorization corollary (Csiszár and Shields, *Information Theory
and Statistics: A Tutorial*, Foundations and Trends in Communications and Information Theory,
2004):

1. **Finite-alphabet relative entropy for `PMF`s**: explicit log-ratio representation
   (`PaperLib.InformationTheory.klDiv_pmf_eq_ofReal_sum`,
   `PaperLib.InformationTheory.toReal_klDiv_pmf`) when the support of `P` is contained in the
   support of `Q`.
2. **Pythagorean identity and sufficiency for exponential families**: Csiszár's Pythagorean
   identity (`PaperLib.InformationTheory.klDiv_pythagorean_of_exponentialFamily`), optimality of
   exponential-family members (`PaperLib.InformationTheory.isMinOn_klDiv_of_exponentialFamily`),
   and uniqueness of the $I$-projection
   (`PaperLib.InformationTheory.eq_of_isMinOn_klDiv_exponentialFamily`).
3. **Necessary exponential-family condition**:
   `PaperLib.InformationTheory.exists_exponentialFamily_of_isMinOn_klDiv` shows that if `P`
   minimizes `klDiv · Q` among all distributions supported in `P.support` matching a finite family
   of linear expectations `∑ a, (P a).toReal * f i a`, then on `P.support` the log-likelihood ratio
   `Real.log ((P a).toReal / (Q a).toReal)` lies in the linear span of `1` and `f i`, proved via
   linear perturbations in the orthogonal complement inside `EuclideanSpace ℝ A` and
   `Submodule.orthogonal_orthogonal`.
4. **Product-alphabet marginal specialization**:
   `PaperLib.InformationTheory.log_div_eq_add_of_isMinOn_klDiv_marginals` shows that when `P` on
   `U × X × Y` minimizes `klDiv · Q` subject to fixed `(U, X)` and `(U, Y)` marginals,
   `Real.log ((P (u, x, y)).toReal / (Q (u, x, y)).toReal)` decomposes additively as
   `g₁ (u, x) + g₂ (u, y)` on `P.support`, yielding multiplicative conditional-independence
   factorization (`PaperLib.InformationTheory.ratio_eq_mul_of_isMinOn_klDiv_marginals`).

## Main declarations

- `PaperLib.InformationTheory.pmf_absolutelyContinuous_of_support_subset`
- `PaperLib.InformationTheory.klDiv_pmf_eq_ofReal_sum`
- `PaperLib.InformationTheory.toReal_klDiv_pmf`
- `PaperLib.InformationTheory.klDiv_pythagorean_of_exponentialFamily`
- `PaperLib.InformationTheory.isMinOn_klDiv_of_exponentialFamily`
- `PaperLib.InformationTheory.eq_of_isMinOn_klDiv_exponentialFamily`
- `PaperLib.InformationTheory.exists_exponentialFamily_of_isMinOn_klDiv`
- `PaperLib.InformationTheory.log_div_eq_add_of_isMinOn_klDiv_marginals`
- `PaperLib.InformationTheory.ratio_eq_mul_of_isMinOn_klDiv_marginals`

## Source correspondence

Formalizes Csiszár's finite-alphabet exponential-family $I$-projection theorem and its
three-variable marginal specialization from I. Csiszár and P. C. Shields (2004), *Information
Theory and Statistics: A Tutorial*.

## References

* Shun Watanabe, *On Sub-optimality of Random Binning for Distributed Hypothesis Testing*,
  arXiv:2201.13005 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter InformationTheory
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace

namespace PaperLib.InformationTheory

/-! ### Finite-alphabet relative entropy for probability mass functions -/

section FinitePMF

private lemma pmf_toReal_pos {A : Type*} {P : PMF A} {a : A} (ha : P a ≠ 0) :
    0 < (P a).toReal := by
  refine lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm fun h0 ↦ ?_)
  rcases (ENNReal.toReal_eq_zero_iff (P a)).mp h0 with h | h
  · exact ha h
  · exact P.apply_ne_top a h

private lemma pmf_sum_toReal_eq_one {A : Type*} [Fintype A] (P : PMF A) :
    ∑ a : A, (P a).toReal = 1 := by
  have hsum : ∑ a : A, P a = 1 := (tsum_fintype (fun a : A ↦ P a)).symm.trans P.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ P.apply_ne_top a), hsum, ENNReal.toReal_one]

/-- If the support of `P` is contained in the support of `Q`, then `P.toMeasure` is absolutely
continuous with respect to `Q.toMeasure`. -/
theorem pmf_absolutelyContinuous_of_support_subset {A : Type*} [MeasurableSpace A]
    {P Q : PMF A} (hPQ : ∀ a, P a ≠ 0 → Q a ≠ 0) : P.toMeasure ≪ Q.toMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
  rw [P.toMeasure_apply_eq_zero_iff hs]
  rw [Q.toMeasure_apply_eq_zero_iff hs] at hQs
  exact hQs.mono_left fun a ha ↦ hPQ a ha

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

private lemma sum_mul_log_div_nonneg {P Q : PMF A} (hPQ : ∀ a, P a ≠ 0 → Q a ≠ 0) :
    0 ≤ ∑ a : A, (P a).toReal * Real.log ((P a).toReal / (Q a).toReal) := by
  have hac : P.toMeasure ≪ Q.toMeasure := pmf_absolutelyContinuous_of_support_subset hPQ
  have hint : Integrable (llr P.toMeasure Q.toMeasure) P.toMeasure := Integrable.of_finite
  have hnonneg := integral_llr_add_sub_measure_univ_nonneg hac hint
  have hunivP : P.toMeasure.real Set.univ = 1 := by simp [Measure.real]
  have hunivQ : Q.toMeasure.real Set.univ = 1 := by simp [Measure.real]
  rw [hunivP, hunivQ, add_sub_cancel_right, integral_fintype Integrable.of_finite] at hnonneg
  convert hnonneg using 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [smul_eq_mul]
  by_cases hPa : P a = 0
  · have hPreal : P.toMeasure.real {a} = 0 := by
      rw [Measure.real, P.toMeasure_apply_singleton a (measurableSet_singleton a), hPa,
        ENNReal.toReal_zero]
    simp [hPa, hPreal]
  · have hQa : Q a ≠ 0 := hPQ a hPa
    have hQmeas : Q.toMeasure {a} ≠ 0 := by
      rw [Q.toMeasure_apply_singleton a (measurableSet_singleton a)]
      exact hQa
    have hQtop : Q.toMeasure {a} ≠ ∞ := measure_ne_top Q.toMeasure {a}
    rw [Measure.llr_eq_log_real_div_real_singleton P.toMeasure Q.toMeasure a hQmeas hQtop]
    simp only [Measure.real, P.toMeasure_apply_singleton a (measurableSet_singleton a),
      Q.toMeasure_apply_singleton a (measurableSet_singleton a)]

/-- On a finite alphabet with measurable singletons, if `∀ a, P a ≠ 0 → Q a ≠ 0`, then
`klDiv P.toMeasure Q.toMeasure` equals `ENNReal.ofReal` of the finite log-likelihood sum. -/
theorem klDiv_pmf_eq_ofReal_sum {P Q : PMF A} (hPQ : ∀ a, P a ≠ 0 → Q a ≠ 0) :
    klDiv P.toMeasure Q.toMeasure =
      ENNReal.ofReal (∑ a : A, (P a).toReal * Real.log ((P a).toReal / (Q a).toReal)) := by
  have hac : P.toMeasure ≪ Q.toMeasure := pmf_absolutelyContinuous_of_support_subset hPQ
  have hint : Integrable (llr P.toMeasure Q.toMeasure) P.toMeasure := Integrable.of_finite
  rw [klDiv_of_ac_of_integrable hac hint]
  have hunivP : P.toMeasure.real Set.univ = 1 := by simp [Measure.real]
  have hunivQ : Q.toMeasure.real Set.univ = 1 := by simp [Measure.real]
  rw [hunivP, hunivQ, add_sub_cancel_right, integral_fintype Integrable.of_finite]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [smul_eq_mul]
  by_cases hPa : P a = 0
  · have hPreal : P.toMeasure.real {a} = 0 := by
      rw [Measure.real, P.toMeasure_apply_singleton a (measurableSet_singleton a), hPa,
        ENNReal.toReal_zero]
    simp [hPa, hPreal]
  · have hQa : Q a ≠ 0 := hPQ a hPa
    have hQmeas : Q.toMeasure {a} ≠ 0 := by
      rw [Q.toMeasure_apply_singleton a (measurableSet_singleton a)]
      exact hQa
    have hQtop : Q.toMeasure {a} ≠ ∞ := measure_ne_top Q.toMeasure {a}
    rw [Measure.llr_eq_log_real_div_real_singleton P.toMeasure Q.toMeasure a hQmeas hQtop]
    simp only [Measure.real, P.toMeasure_apply_singleton a (measurableSet_singleton a),
      Q.toMeasure_apply_singleton a (measurableSet_singleton a)]

/-- Real-valued relative entropy between finite-alphabet `PMF`s when `P.support ⊆ Q.support`. -/
theorem toReal_klDiv_pmf {P Q : PMF A} (hPQ : ∀ a, P a ≠ 0 → Q a ≠ 0) :
    (klDiv P.toMeasure Q.toMeasure).toReal =
      ∑ a : A, (P a).toReal * Real.log ((P a).toReal / (Q a).toReal) := by
  rw [klDiv_pmf_eq_ofReal_sum hPQ, ENNReal.toReal_ofReal (sum_mul_log_div_nonneg hPQ)]

end FinitePMF

/-! ### Pythagorean identity and optimality for exponential families -/

section Pythagorean

private lemma sum_mul_affine_eq {A ι : Type*} [Fintype A] [Fintype ι]
    {P' P : PMF A} {f : ι → A → ℝ} {θ₀ : ℝ} {θ : ι → ℝ}
    (hMom : ∀ i, ∑ a, (P' a).toReal * f i a = ∑ a, (P a).toReal * f i a) :
    (∑ a : A, (P' a).toReal * (θ₀ + ∑ i, θ i * f i a)) =
      θ₀ + ∑ i, θ i * (∑ a, (P a).toReal * f i a) := by
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, pmf_sum_toReal_eq_one P', one_mul,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ x, (P' x).toReal * (θ i * f i x) = θ i * ((P' x).toReal * f i x) :=
    fun x ↦ mul_left_comm _ _ _
  simp_rw [hterm, ← Finset.mul_sum, hMom i]

variable {A ι : Type*} [Fintype A] [Fintype ι] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- **Csiszár's Pythagorean identity** for exponential-family $I$-projections: if `P` has
exponential form relative to `Q` with features `f` on `P.support`, then every `P'` supported in
`P.support` with matching `f`-expectations satisfies `klDiv P'.toMeasure Q.toMeasure` equal to
`klDiv P'.toMeasure P.toMeasure + klDiv P.toMeasure Q.toMeasure`. -/
theorem klDiv_pythagorean_of_exponentialFamily {P Q P' : PMF A}
    {f : ι → A → ℝ} {θ₀ : ℝ} {θ : ι → ℝ} (hPQ : ∀ a, P a ≠ 0 → Q a ≠ 0)
    (hExp : ∀ a, P a ≠ 0 →
      Real.log ((P a).toReal / (Q a).toReal) = θ₀ + ∑ i, θ i * f i a)
    (hP'P : ∀ a, P' a ≠ 0 → P a ≠ 0)
    (hMom : ∀ i, ∑ a, (P' a).toReal * f i a = ∑ a, (P a).toReal * f i a) :
    klDiv P'.toMeasure Q.toMeasure =
      klDiv P'.toMeasure P.toMeasure + klDiv P.toMeasure Q.toMeasure := by
  have hP'Q : ∀ a, P' a ≠ 0 → Q a ≠ 0 := fun a ha ↦ hPQ a (hP'P a ha)
  rw [klDiv_pmf_eq_ofReal_sum hP'Q, klDiv_pmf_eq_ofReal_sum hP'P, klDiv_pmf_eq_ofReal_sum hPQ,
    ← ENNReal.ofReal_add (sum_mul_log_div_nonneg hP'P) (sum_mul_log_div_nonneg hPQ)]
  congr 1
  have hsplit :
      (∑ a : A, (P' a).toReal * Real.log ((P' a).toReal / (Q a).toReal)) =
        (∑ a : A, (P' a).toReal * Real.log ((P' a).toReal / (P a).toReal)) +
          ∑ a : A, (P' a).toReal * (θ₀ + ∑ i, θ i * f i a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hP'a : P' a = 0
    · simp [hP'a]
    · have hPa : P a ≠ 0 := hP'P a hP'a
      have hQa : Q a ≠ 0 := hPQ a hPa
      have hp'pos : (P' a).toReal ≠ 0 := (pmf_toReal_pos hP'a).ne'
      have hppos : (P a).toReal ≠ 0 := (pmf_toReal_pos hPa).ne'
      have hqpos : (Q a).toReal ≠ 0 := (pmf_toReal_pos hQa).ne'
      have hdiv : (P' a).toReal / (Q a).toReal =
          ((P' a).toReal / (P a).toReal) * ((P a).toReal / (Q a).toReal) := by
        field_simp
      rw [hdiv, Real.log_mul (div_ne_zero hp'pos hppos) (div_ne_zero hppos hqpos),
        hExp a hPa, mul_add]
  have hlinP : (∑ a : A, (P a).toReal * Real.log ((P a).toReal / (Q a).toReal)) =
      θ₀ + ∑ i, θ i * (∑ a, (P a).toReal * f i a) := by
    calc (∑ a : A, (P a).toReal * Real.log ((P a).toReal / (Q a).toReal))
        = ∑ a : A, (P a).toReal * (θ₀ + ∑ i, θ i * f i a) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases hPa : P a = 0
            · simp [hPa]
            · rw [hExp a hPa]
      _ = θ₀ + ∑ i, θ i * (∑ a, (P a).toReal * f i a) :=
            sum_mul_affine_eq (fun _ ↦ rfl)
  rw [hsplit, sum_mul_affine_eq hMom, hlinP]

/-- **Sufficient condition for $I$-projection**: any distribution `P` in the exponential family
through `Q` with features `f` minimizes `klDiv · Q` over all `P'` supported in `P.support`
with the same `f`-expectations. -/
theorem isMinOn_klDiv_of_exponentialFamily {P Q : PMF A} {f : ι → A → ℝ}
    {θ₀ : ℝ} {θ : ι → ℝ} (hPQ : ∀ a, P a ≠ 0 → Q a ≠ 0)
    (hExp : ∀ a, P a ≠ 0 →
      Real.log ((P a).toReal / (Q a).toReal) = θ₀ + ∑ i, θ i * f i a) :
    ∀ P' : PMF A, (∀ a, P' a ≠ 0 → P a ≠ 0) →
      (∀ i, ∑ a, (P' a).toReal * f i a = ∑ a, (P a).toReal * f i a) →
      klDiv P.toMeasure Q.toMeasure ≤ klDiv P'.toMeasure Q.toMeasure := by
  intro P' hP'P hMom
  rw [klDiv_pythagorean_of_exponentialFamily hPQ hExp hP'P hMom]
  exact le_add_self

/-- **Uniqueness of the exponential-family $I$-projection**: if `P` has exponential form relative
to `Q` on `P.support`, then any `P'` supported in `P.support` with matching `f`-expectations and
`klDiv P'.toMeasure Q.toMeasure ≤ klDiv P.toMeasure Q.toMeasure` equals `P`. -/
theorem eq_of_isMinOn_klDiv_exponentialFamily {P Q P' : PMF A} {f : ι → A → ℝ}
    {θ₀ : ℝ} {θ : ι → ℝ} (hPQ : ∀ a, P a ≠ 0 → Q a ≠ 0)
    (hExp : ∀ a, P a ≠ 0 →
      Real.log ((P a).toReal / (Q a).toReal) = θ₀ + ∑ i, θ i * f i a)
    (hP'P : ∀ a, P' a ≠ 0 → P a ≠ 0)
    (hMom : ∀ i, ∑ a, (P' a).toReal * f i a = ∑ a, (P a).toReal * f i a)
    (hle : klDiv P'.toMeasure Q.toMeasure ≤ klDiv P.toMeasure Q.toMeasure) : P' = P := by
  have hpyth := klDiv_pythagorean_of_exponentialFamily hPQ hExp hP'P hMom
  have hne : klDiv P.toMeasure Q.toMeasure ≠ ∞ := by
    rw [klDiv_pmf_eq_ofReal_sum hPQ]
    exact ENNReal.ofReal_ne_top
  have hkl0 : klDiv P'.toMeasure P.toMeasure = 0 := by
    rw [hpyth] at hle
    exact le_antisymm (ENNReal.le_of_add_le_add_right hne (by simpa using hle)) bot_le
  exact PMF.toMeasure_injective ((klDiv_eq_zero_iff).mp hkl0)

end Pythagorean

/-! ### Necessary exponential-family condition via orthogonal perturbations -/

section Perturbation

private lemma inner_toLp_eq_sum {A : Type*} [Fintype A] (g : A → ℝ) (v : EuclideanSpace ℝ A) :
    ⟪WithLp.toLp 2 g, v⟫_ℝ = ∑ a : A, v a * g a := by
  simp [PiLp.inner_apply, mul_comm]

private lemma mem_orthogonal_span_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {v : E} : v ∈ (Submodule.span ℝ S)ᗮ ↔ ∀ u ∈ S, ⟪u, v⟫_ℝ = 0 := by
  refine ⟨fun hv u hu ↦ hv u (Submodule.subset_span hu), fun hv u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem x hx => exact hv x hx
  | zero => exact inner_zero_left v
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, conj_trivial, hx, mul_zero]

private lemma hasDerivAt_klDiv_perturbation {A : Type*} [Fintype A] {P Q : PMF A}
    (hPQ : ∀ a, P a ≠ 0 → Q a ≠ 0) {v : A → ℝ} (hv_sum : ∑ a : A, v a = 0)
    (hv_supp : ∀ a, P a = 0 → v a = 0) :
    HasDerivAt
      (fun t : ℝ ↦
        ∑ a : A, ((P a).toReal + t * v a) * Real.log (((P a).toReal + t * v a) / (Q a).toReal))
      (∑ a : A, v a * Real.log ((P a).toReal / (Q a).toReal)) 0 := by
  have hterm : ∀ a : A, HasDerivAt
      (fun t : ℝ ↦
        ((P a).toReal + t * v a) * Real.log (((P a).toReal + t * v a) / (Q a).toReal))
      (v a * Real.log ((P a).toReal / (Q a).toReal) + v a) 0 := by
    intro a
    by_cases hPa : P a = 0
    · have hva : v a = 0 := hv_supp a hPa
      have hconst :
          (fun t : ℝ ↦
            ((P a).toReal + t * v a) * Real.log (((P a).toReal + t * v a) / (Q a).toReal)) =
          fun _ : ℝ ↦ (0 : ℝ) := by
        ext t
        simp [hPa, hva]
      rw [hconst, hva, zero_mul, add_zero]
      exact hasDerivAt_const 0 (0 : ℝ)
    · have hppos : 0 < (P a).toReal := pmf_toReal_pos hPa
      have hqpos : 0 < (Q a).toReal := pmf_toReal_pos (hPQ a hPa)
      have hlin : HasDerivAt (fun t : ℝ ↦ (P a).toReal + t * v a) (v a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v a)).const_add (P a).toReal
      have hdiv :
          HasDerivAt (fun t : ℝ ↦ ((P a).toReal + t * v a) / (Q a).toReal)
            (v a / (Q a).toReal) 0 :=
        hlin.div_const (Q a).toReal
      have hne0 : ((P a).toReal + (0 : ℝ) * v a) / (Q a).toReal ≠ 0 := by
        simp only [zero_mul, add_zero]
        exact div_ne_zero hppos.ne' hqpos.ne'
      have hlog :
          HasDerivAt (fun t : ℝ ↦ Real.log (((P a).toReal + t * v a) / (Q a).toReal))
            ((v a / (Q a).toReal) / (((P a).toReal + (0 : ℝ) * v a) / (Q a).toReal)) 0 :=
        hdiv.log hne0
      have hderiv_simp :
          v a * Real.log (((P a).toReal + (0 : ℝ) * v a) / (Q a).toReal) +
            ((P a).toReal + (0 : ℝ) * v a) *
              ((v a / (Q a).toReal) / (((P a).toReal + (0 : ℝ) * v a) / (Q a).toReal)) =
          v a * Real.log ((P a).toReal / (Q a).toReal) + v a := by
        simp only [zero_mul, add_zero]
        have hpne : (P a).toReal ≠ 0 := hppos.ne'
        have hqne : (Q a).toReal ≠ 0 := hqpos.ne'
        field_simp
      rw [← hderiv_simp]
      exact hlin.mul hlog
  have hderiv_eq :
      (∑ a : A, (v a * Real.log ((P a).toReal / (Q a).toReal) + v a)) =
        ∑ a : A, v a * Real.log ((P a).toReal / (Q a).toReal) := by
    rw [Finset.sum_add_distrib, hv_sum, add_zero]
  have hsum : HasDerivAt
      (fun t : ℝ ↦
        ∑ a : A, ((P a).toReal + t * v a) * Real.log (((P a).toReal + t * v a) / (Q a).toReal))
      (∑ a : A, (v a * Real.log ((P a).toReal / (Q a).toReal) + v a)) 0 := by
    convert HasDerivAt.sum (u := Finset.univ) fun a _ ↦ hterm a using 1
    ext t
    simp
  rwa [hderiv_eq] at hsum

private lemma eventually_perturbation_pos {A : Type*} [Finite A] {P : PMF A} {v : A → ℝ} :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ a : A, P a ≠ 0 → 0 < (P a).toReal + t * v a := by
  let _ : Fintype A := Fintype.ofFinite A
  rw [eventually_all]
  intro a
  by_cases hPa : P a = 0
  · exact Eventually.of_forall fun _ h ↦ absurd hPa h
  · have hppos : 0 < (P a).toReal := pmf_toReal_pos hPa
    have hcont : Continuous fun t : ℝ ↦ (P a).toReal + t * v a := by fun_prop
    have hmem : {t : ℝ | 0 < (P a).toReal + t * v a} ∈ 𝓝 (0 : ℝ) :=
      hcont.isOpen_preimage _ isOpen_Ioi |>.mem_nhds (by simpa using hppos)
    filter_upwards [hmem] with t ht _
    exact ht

private def perturbationPMF {A : Type*} [Fintype A] (P : PMF A) (v : A → ℝ)
    (hv_sum : ∑ a : A, v a = 0) (hv_supp : ∀ a, P a = 0 → v a = 0) (t : ℝ)
    (ht : ∀ a : A, P a ≠ 0 → 0 < (P a).toReal + t * v a) : PMF A :=
  ⟨fun a ↦ ENNReal.ofReal ((P a).toReal + t * v a), by
    have hnonneg : ∀ a : A, 0 ≤ (P a).toReal + t * v a := by
      intro a
      by_cases hPa : P a = 0
      · simp [hPa, hv_supp a hPa]
      · exact (ht a hPa).le
    have hsum1 : ∑ a : A, ENNReal.ofReal ((P a).toReal + t * v a) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hnonneg a), Finset.sum_add_distrib,
        pmf_sum_toReal_eq_one P, ← Finset.mul_sum, hv_sum, mul_zero, add_zero, ENNReal.ofReal_one]
    exact hsum1 ▸ hasSum_fintype _⟩

private lemma perturbationPMF_toReal {A : Type*} [Fintype A] {P : PMF A} {v : A → ℝ}
    {hv_sum : ∑ a : A, v a = 0} {hv_supp : ∀ a, P a = 0 → v a = 0} {t : ℝ}
    {ht : ∀ a : A, P a ≠ 0 → 0 < (P a).toReal + t * v a} (a : A) :
    (perturbationPMF P v hv_sum hv_supp t ht a).toReal = (P a).toReal + t * v a := by
  change (ENNReal.ofReal ((P a).toReal + t * v a)).toReal = (P a).toReal + t * v a
  rw [ENNReal.toReal_ofReal]
  by_cases hPa : P a = 0
  · simp [hPa, hv_supp a hPa]
  · exact (ht a hPa).le

private lemma perturbationPMF_support {A : Type*} [Fintype A] {P : PMF A} {v : A → ℝ}
    {hv_sum : ∑ a : A, v a = 0} {hv_supp : ∀ a, P a = 0 → v a = 0} {t : ℝ}
    {ht : ∀ a : A, P a ≠ 0 → 0 < (P a).toReal + t * v a} (a : A) :
    perturbationPMF P v hv_sum hv_supp t ht a ≠ 0 → P a ≠ 0 := by
  intro hne hPa
  apply hne
  change ENNReal.ofReal ((P a).toReal + t * v a) = 0
  simp only [hPa, hv_supp a hPa, ENNReal.toReal_zero, mul_zero, add_zero, ENNReal.ofReal_zero]

private lemma sum_mul_log_div_eq_zero_of_orth
    {A ι : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P Q : PMF A} (f : ι → A → ℝ) (hPQ : ∀ a, P a ≠ 0 → Q a ≠ 0)
    (hMin : ∀ P' : PMF A, (∀ a, P' a ≠ 0 → P a ≠ 0) →
      (∀ i, ∑ a, (P' a).toReal * f i a = ∑ a, (P a).toReal * f i a) →
      klDiv P.toMeasure Q.toMeasure ≤ klDiv P'.toMeasure Q.toMeasure)
    {v : A → ℝ} (hv_sum : ∑ a : A, v a = 0)
    (hv_f : ∀ i, ∑ a : A, v a * f i a = 0)
    (hv_supp : ∀ a, P a = 0 → v a = 0) :
    ∑ a : A, v a * Real.log ((P a).toReal / (Q a).toReal) = 0 := by
  let φ : ℝ → ℝ := fun t ↦
    ∑ a : A, ((P a).toReal + t * v a) * Real.log (((P a).toReal + t * v a) / (Q a).toReal)
  have hmin : IsLocalMin φ 0 := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [eventually_perturbation_pos (P := P) (v := v)] with t ht
    let P' := perturbationPMF P v hv_sum hv_supp t ht
    have hP'P : ∀ a, P' a ≠ 0 → P a ≠ 0 := perturbationPMF_support
    have hP'Q : ∀ a, P' a ≠ 0 → Q a ≠ 0 := fun a ha ↦ hPQ a (hP'P a ha)
    have hpt : ∀ a, (P' a).toReal = (P a).toReal + t * v a :=
      fun a ↦ perturbationPMF_toReal a
    have hMom : ∀ i, ∑ a, (P' a).toReal * f i a = ∑ a, (P a).toReal * f i a := by
      intro i
      simp_rw [hpt, add_mul, Finset.sum_add_distrib, mul_assoc]
      rw [← Finset.mul_sum, hv_f i, mul_zero, add_zero]
    have hkl : klDiv P.toMeasure Q.toMeasure ≤ klDiv P'.toMeasure Q.toMeasure :=
      hMin P' hP'P hMom
    rw [klDiv_pmf_eq_ofReal_sum hPQ, klDiv_pmf_eq_ofReal_sum hP'Q] at hkl
    have hφt_eq :
        (∑ a : A, (P' a).toReal * Real.log ((P' a).toReal / (Q a).toReal)) = φ t := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hpt]
    have hφt_nonneg : 0 ≤ φ t := by
      rw [← hφt_eq]
      exact sum_mul_log_div_nonneg hP'Q
    rw [hφt_eq, ENNReal.ofReal_le_ofReal_iff hφt_nonneg] at hkl
    simpa [φ] using hkl
  exact hmin.hasDerivAt_eq_zero (hasDerivAt_klDiv_perturbation hPQ hv_sum hv_supp)

/-- **Csiszár's finite-alphabet exponential-family $I$-projection theorem**: if `P` minimizes
`klDiv · Q` among all distributions supported in `P.support` matching the expectations of
`f i` for all `i : ι`, then on `P.support` the log-likelihood ratio
`Real.log ((P a).toReal / (Q a).toReal)` has the exponential-family form `θ₀ + ∑ i, θ i * f i a`. -/
theorem exists_exponentialFamily_of_isMinOn_klDiv
    {A ι : Type*} [Fintype A] [Fintype ι] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P Q : PMF A) (f : ι → A → ℝ) (hPQ : ∀ a, P a ≠ 0 → Q a ≠ 0)
    (hMin : ∀ P' : PMF A, (∀ a, P' a ≠ 0 → P a ≠ 0) →
      (∀ i, ∑ a, (P' a).toReal * f i a = ∑ a, (P a).toReal * f i a) →
      klDiv P.toMeasure Q.toMeasure ≤ klDiv P'.toMeasure Q.toMeasure) :
    ∃ (θ₀ : ℝ) (θ : ι → ℝ), ∀ a, P a ≠ 0 →
      Real.log ((P a).toReal / (Q a).toReal) = θ₀ + ∑ i, θ i * f i a := by
  classical
  let u₀ : EuclideanSpace ℝ A := WithLp.toLp 2 (fun _ : A ↦ (1 : ℝ))
  let uᵢ : ι → EuclideanSpace ℝ A := fun i ↦ WithLp.toLp 2 (f i)
  let e₀ : Set (EuclideanSpace ℝ A) :=
    {x | ∃ a : A, P a = 0 ∧ x = EuclideanSpace.single a (1 : ℝ)}
  let S : Set (EuclideanSpace ℝ A) := insert u₀ (Set.range uᵢ ∪ e₀)
  let K : Submodule ℝ (EuclideanSpace ℝ A) := Submodule.span ℝ S
  let w₀ : EuclideanSpace ℝ A :=
    WithLp.toLp 2 (fun a : A ↦ Real.log ((P a).toReal / (Q a).toReal))
  have hw₀_orth : w₀ ∈ Kᗮᗮ := by
    intro v hv
    rw [mem_orthogonal_span_iff] at hv
    have hv_sum : ∑ a : A, v a = 0 := by
      have h0 := hv u₀ (Set.mem_insert u₀ _)
      rw [inner_toLp_eq_sum] at h0
      simpa using h0
    have hv_f : ∀ i, ∑ a : A, v a * f i a = 0 := by
      intro i
      have hi := hv (uᵢ i) (Set.mem_insert_of_mem u₀ (Set.mem_union_left _ ⟨i, rfl⟩))
      rwa [inner_toLp_eq_sum] at hi
    have hv_supp : ∀ a, P a = 0 → v a = 0 := by
      intro a hPa
      have ha := hv (EuclideanSpace.single a (1 : ℝ))
        (Set.mem_insert_of_mem u₀ (Set.mem_union_right _ ⟨a, hPa, rfl⟩))
      rwa [EuclideanSpace.inner_single_left, map_one, one_mul] at ha
    have hsum0 := sum_mul_log_div_eq_zero_of_orth f hPQ hMin hv_sum hv_f hv_supp
    rw [inner_eq_zero_symm, inner_toLp_eq_sum]
    exact hsum0
  have hw₀_mem : w₀ ∈ K := by
    rwa [Submodule.orthogonal_orthogonal] at hw₀_orth
  have hdecomp : ∀ x ∈ K,
      ∃ (θ₀ : ℝ) (θ : ι → ℝ), ∀ a, P a ≠ 0 → x a = θ₀ + ∑ i, θ i * f i a := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨i, rfl⟩ | ⟨a₀, hPa₀, rfl⟩
      · refine ⟨1, 0, fun a _ ↦ ?_⟩
        simp [u₀]
      · refine ⟨0, fun i' ↦ if i' = i then 1 else 0, fun a _ ↦ ?_⟩
        simp [uᵢ]
      · refine ⟨0, 0, fun a hPa ↦ ?_⟩
        have hne : a ≠ a₀ := fun h ↦ hPa (h ▸ hPa₀)
        simp [hne]
    | zero =>
      refine ⟨0, 0, fun a _ ↦ ?_⟩
      simp
    | add x y _ _ hx hy =>
      rcases hx with ⟨θ₀, θ, hx⟩
      rcases hy with ⟨θ₀', θ', hy⟩
      refine ⟨θ₀ + θ₀', fun i ↦ θ i + θ' i, fun a hPa ↦ ?_⟩
      simp only [PiLp.add_apply, hx a hPa, hy a hPa, add_mul, Finset.sum_add_distrib]
      ring
    | smul c x _ hx =>
      rcases hx with ⟨θ₀, θ, hx⟩
      refine ⟨c * θ₀, fun i ↦ c * θ i, fun a hPa ↦ ?_⟩
      simp only [PiLp.smul_apply, smul_eq_mul, hx a hPa, mul_add, mul_assoc, Finset.mul_sum]
  exact hdecomp w₀ hw₀_mem

end Perturbation

/-! ### Product-alphabet marginal specialization and conditional independence -/

section ProductMarginals

private lemma pmf_map_apply_toReal {A B : Type*} [Fintype A] [DecidableEq B]
    (P : PMF A) (g : A → B) (b : B) :
    ((P.map g) b).toReal = ∑ a : A, (P a).toReal * (if g a = b then (1 : ℝ) else 0) := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [P.apply_ne_top a])]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : g a = b
  · simp [h]
  · simp [h, Ne.symm h]

/-- **Product-alphabet $I$-projection marginal factorization**: if `P` on `U × X × Y` minimizes
`klDiv · Q` among all distributions supported in `P.support` sharing the `(U, X)` and `(U, Y)`
marginals of `P`, then on `P.support` the log-likelihood ratio
`Real.log ((P (u, x, y)).toReal / (Q (u, x, y)).toReal)` decomposes additively as
`g₁ (u, x) + g₂ (u, y)`. -/
theorem log_div_eq_add_of_isMinOn_klDiv_marginals
    {U X Y : Type*} [Finite U] [Finite X] [Finite Y]
    [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass U] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P Q : PMF (U × X × Y)) (hSupp : ∀ z, P z ≠ 0 ↔ Q z ≠ 0)
    (hMin : ∀ P' : PMF (U × X × Y), (∀ z, P' z ≠ 0 → P z ≠ 0) →
      P'.map (fun z ↦ (z.1, z.2.1)) = P.map (fun z ↦ (z.1, z.2.1)) →
      P'.map (fun z ↦ (z.1, z.2.2)) = P.map (fun z ↦ (z.1, z.2.2)) →
      klDiv P.toMeasure Q.toMeasure ≤ klDiv P'.toMeasure Q.toMeasure) :
    ∃ (g₁ : U × X → ℝ) (g₂ : U × Y → ℝ), ∀ u x y, P (u, x, y) ≠ 0 →
      Real.log ((P (u, x, y)).toReal / (Q (u, x, y)).toReal) = g₁ (u, x) + g₂ (u, y) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let f : (U × X) ⊕ (U × Y) → U × X × Y → ℝ
    | Sum.inl ux, z => if (z.1, z.2.1) = ux then 1 else 0
    | Sum.inr uy, z => if (z.1, z.2.2) = uy then 1 else 0
  have hMin' : ∀ P' : PMF (U × X × Y), (∀ z, P' z ≠ 0 → P z ≠ 0) →
      (∀ i, ∑ z, (P' z).toReal * f i z = ∑ z, (P z).toReal * f i z) →
      klDiv P.toMeasure Q.toMeasure ≤ klDiv P'.toMeasure Q.toMeasure := by
    intro P' hP'P hMom
    refine hMin P' hP'P ?_ ?_
    · ext ux
      have h1 := hMom (Sum.inl ux)
      have hne1 : (P'.map (fun z ↦ (z.1, z.2.1))) ux ≠ ∞ := PMF.apply_ne_top _ _
      have hne2 : (P.map (fun z ↦ (z.1, z.2.1))) ux ≠ ∞ := PMF.apply_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne1, ← ENNReal.ofReal_toReal hne2]
      congr 1
      rw [pmf_map_apply_toReal, pmf_map_apply_toReal]
      exact h1
    · ext uy
      have h2 := hMom (Sum.inr uy)
      have hne1 : (P'.map (fun z ↦ (z.1, z.2.2))) uy ≠ ∞ := PMF.apply_ne_top _ _
      have hne2 : (P.map (fun z ↦ (z.1, z.2.2))) uy ≠ ∞ := PMF.apply_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne1, ← ENNReal.ofReal_toReal hne2]
      congr 1
      rw [pmf_map_apply_toReal, pmf_map_apply_toReal]
      exact h2
  obtain ⟨θ₀, θ, hExp⟩ :=
    exists_exponentialFamily_of_isMinOn_klDiv P Q f (fun z hz ↦ (hSupp z).mp hz) hMin'
  refine ⟨fun ux ↦ θ₀ + θ (Sum.inl ux), fun uy ↦ θ (Sum.inr uy), fun u x y hP ↦ ?_⟩
  have hlog := hExp (u, x, y) hP
  rw [Fintype.sum_sum_type] at hlog
  have hsum1 :
      (∑ ux : U × X, θ (Sum.inl ux) * f (Sum.inl ux) (u, x, y)) = θ (Sum.inl (u, x)) := by
    simp [f]
  have hsum2 :
      (∑ uy : U × Y, θ (Sum.inr uy) * f (Sum.inr uy) (u, x, y)) = θ (Sum.inr (u, y)) := by
    simp [f]
  rw [hsum1, hsum2] at hlog
  linarith

/-- Multiplicative likelihood-ratio factorization for product-alphabet $I$-projections: under the
hypotheses of `log_div_eq_add_of_isMinOn_klDiv_marginals`, there exist positive functions
`h₁ : U × X → ℝ` and `h₂ : U × Y → ℝ` such that
`(P (u, x, y)).toReal = (Q (u, x, y)).toReal * h₁ (u, x) * h₂ (u, y)` on `P.support`. -/
theorem ratio_eq_mul_of_isMinOn_klDiv_marginals
    {U X Y : Type*} [Finite U] [Finite X] [Finite Y]
    [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass U] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P Q : PMF (U × X × Y)) (hSupp : ∀ z, P z ≠ 0 ↔ Q z ≠ 0)
    (hMin : ∀ P' : PMF (U × X × Y), (∀ z, P' z ≠ 0 → P z ≠ 0) →
      P'.map (fun z ↦ (z.1, z.2.1)) = P.map (fun z ↦ (z.1, z.2.1)) →
      P'.map (fun z ↦ (z.1, z.2.2)) = P.map (fun z ↦ (z.1, z.2.2)) →
      klDiv P.toMeasure Q.toMeasure ≤ klDiv P'.toMeasure Q.toMeasure) :
    ∃ (h₁ : U × X → ℝ) (h₂ : U × Y → ℝ),
      (∀ ux, 0 < h₁ ux) ∧ (∀ uy, 0 < h₂ uy) ∧
      ∀ u x y, P (u, x, y) ≠ 0 →
        (P (u, x, y)).toReal = (Q (u, x, y)).toReal * h₁ (u, x) * h₂ (u, y) := by
  obtain ⟨g₁, g₂, hadd⟩ := log_div_eq_add_of_isMinOn_klDiv_marginals P Q hSupp hMin
  refine ⟨fun ux ↦ Real.exp (g₁ ux), fun uy ↦ Real.exp (g₂ uy),
    fun ux ↦ Real.exp_pos (g₁ ux), fun uy ↦ Real.exp_pos (g₂ uy), fun u x y hP ↦ ?_⟩
  have hQ : Q (u, x, y) ≠ 0 := (hSupp (u, x, y)).mp hP
  have hppos : 0 < (P (u, x, y)).toReal := pmf_toReal_pos hP
  have hqpos : 0 < (Q (u, x, y)).toReal := pmf_toReal_pos hQ
  have hexp : Real.exp (Real.log ((P (u, x, y)).toReal / (Q (u, x, y)).toReal)) =
      Real.exp (g₁ (u, x)) * Real.exp (g₂ (u, y)) := by
    rw [hadd u x y hP, Real.exp_add]
  rw [Real.exp_log (div_pos hppos hqpos), div_eq_iff hqpos.ne'] at hexp
  linarith

/- Non-vacuity witness on `Bool` showing that the hypotheses of
`exists_exponentialFamily_of_isMinOn_klDiv` are jointly satisfied with `P ≠ Q` and full support. -/
example :
    ∃ (P Q : PMF Bool) (f : Unit → Bool → ℝ),
      P ≠ Q ∧ (∀ a, P a ≠ 0) ∧ (∀ a, P a ≠ 0 → Q a ≠ 0) ∧
      (∀ P' : PMF Bool, (∀ a, P' a ≠ 0 → P a ≠ 0) →
        (∀ i, ∑ a, (P' a).toReal * f i a = ∑ a, (P a).toReal * f i a) →
        klDiv P.toMeasure Q.toMeasure ≤ klDiv P'.toMeasure Q.toMeasure) := by
  let P : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)
  let Q : PMF Bool :=
    PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 / 3 else 2 / 3)) (by
      rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
  let f : Unit → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  refine ⟨P, Q, f, ?_, ?_, ?_, ?_⟩
  · intro h
    have htrue := congrArg ENNReal.toReal (PMF.ext_iff.mp h true)
    norm_num [P, Q] at htrue
  · intro a
    simp [P]
  · intro a _
    cases a <;> simp [Q]
  · intro P' _ hMom
    have hEq : P' = P := by
      have htrue : (P' true).toReal = (P true).toReal := by
        simpa [f] using hMom ()
      have hsumP' : (P' true).toReal + (P' false).toReal = 1 := by
        simpa using pmf_sum_toReal_eq_one P'
      have hsumP : (P true).toReal + (P false).toReal = 1 := by
        simpa using pmf_sum_toReal_eq_one P
      have hfalse : (P' false).toReal = (P false).toReal := by linarith
      ext b
      rw [← ENNReal.ofReal_toReal (P'.apply_ne_top b), ← ENNReal.ofReal_toReal (P.apply_ne_top b)]
      cases b
      · rw [hfalse]
      · rw [htrue]
    rw [hEq]

/- Non-vacuity witness on `Bool × Bool × Bool` showing that the hypotheses of
`log_div_eq_add_of_isMinOn_klDiv_marginals` are jointly inhabited and satisfied by the full-support
uniform distribution. -/
example :
    ∃ P Q : PMF (Bool × Bool × Bool),
      (∀ z, P z ≠ 0) ∧ (∀ z, P z ≠ 0 ↔ Q z ≠ 0) ∧
      (∀ P' : PMF (Bool × Bool × Bool), (∀ z, P' z ≠ 0 → P z ≠ 0) →
        P'.map (fun z ↦ (z.1, z.2.1)) = P.map (fun z ↦ (z.1, z.2.1)) →
        P'.map (fun z ↦ (z.1, z.2.2)) = P.map (fun z ↦ (z.1, z.2.2)) →
        klDiv P.toMeasure Q.toMeasure ≤ klDiv P'.toMeasure Q.toMeasure) := by
  let P : PMF (Bool × Bool × Bool) :=
    PMF.ofFintype (fun _ : Bool × Bool × Bool ↦ ENNReal.ofReal (1 / 8)) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_bool, ← ENNReal.ofReal_nsmul]
      norm_num)
  refine ⟨P, P, fun z ↦ by simp [P], fun _ ↦ Iff.rfl, fun P' _ _ _ ↦ ?_⟩
  rw [klDiv_self]
  exact bot_le

end ProductMarginals

end PaperLib.InformationTheory
