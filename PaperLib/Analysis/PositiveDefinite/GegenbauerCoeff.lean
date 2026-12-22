/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MvPolynomial.FunkHeckeGeneral
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import TauCeti.Analysis.PositiveDefinite.Basic

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fourier--Gegenbauer Expansions and Gasper--Schoenberg Convergence

This file develops the Hilbert/Fourier--Gegenbauer coefficient calculus on $[-1, 1]$ with weight
$(1 - t^2)^{\lambda - 1/2}$ ($\lambda > 0$), double-integral nonnegativity of positive-semidefinite
real kernels, the Gegenbauer Poisson kernel identity, and Gasper--Schoenberg summability and
uniform convergence of nonnegative Fourier--Gegenbauer expansions.

## Main declarations

* `Matrix.PosSemidef.double_integral_nonneg`,
  `Matrix.PosSemidef.double_integral_nonneg_of_continuous`: double-integral nonnegativity of
  measurable bounded and compactly continuous positive-semidefinite real kernels.
* `Polynomial.gegenbauerCoeff`, `Polynomial.gegenbauerCoeff_def`,
  `Polynomial.gegenbauerCoeff_zero_right`, `Polynomial.gegenbauerCoeff_const_mul`,
  `Polynomial.gegenbauerCoeff_neg`, `Polynomial.gegenbauerCoeff_add`,
  `Polynomial.gegenbauerCoeff_sub`, `Polynomial.gegenbauerCoeff_finsetSum`,
  `Polynomial.gegenbauerCoeff_gegenbauerPoly`, `Polynomial.gegenbauerCoeff_eq_zero_of_even_odd`,
  `Polynomial.gegenbauerCoeff_eq_zero_of_odd_even`, `Polynomial.gegenbauerCoeff_eq_integral_cos`,
  `Polynomial.gegenbauerCoeff_eq_integral_toSphere`,
  `MvPolynomial.funkHeckeEigenvalueGeneral_eq_mul_gegenbauerCoeff`: normalized Fourier--Gegenbauer
  coefficients and spherical / Funk--Hecke bridges.
* `Polynomial.gegenbauerPoly_add_one_sub`, `Polynomial.hasSum_gegenbauer_poisson`,
  `Polynomial.tsum_gegenbauer_poisson`, `Polynomial.gegenbauerNormSq_inv_eq`,
  `Polynomial.summable_gegenbauerCoeff_mul_eval_one`,
  `Polynomial.tendstoUniformlyOn_gegenbauer_series`,
  `Polynomial.tendstoUniformlyOn_gegenbauerCoeff_series`,
  `Polynomial.hasSum_gegenbauerCoeff_mul_gegenbauerPoly`: Gegenbauer Poisson kernel and
  Gasper--Schoenberg uniform convergence.

## References

* Martin Buhmann, Yuan Xu, *Positive definite functions on a regular domain*, arXiv:2204.05696
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix Nat RealInnerProductSpace Topology

/-! ### Section 1: Double-integral nonnegativity of positive-semidefinite kernels -/

namespace Matrix.PosSemidef

section DoubleIntegral

private lemma double_integral_nonneg_of_prob {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hmeas : Measurable (Function.uncurry K)) (hbound : ∃ B : ℝ, ∀ x y : X, |K x y| ≤ B) :
    0 ≤ ∫ x, ∫ y, K x y ∂ν ∂ν := by
  obtain ⟨B, hB⟩ := hbound
  set M : ℝ := max B 0
  have hM_le (x y : X) : ‖K x y‖ ≤ M :=
    (Real.norm_eq_abs _).trans_le ((hB x y).trans (le_max_left _ _))
  set I : ℝ := ∫ x, ∫ y, K x y ∂ν ∂ν
  set D : ℝ := ∫ x, K x x ∂ν
  have hstep (m : ℕ) : 0 ≤ D + ((m : ℝ) + 1) * I := by
    let μN : Measure (Fin (m + 2) → X) := Measure.pi fun _ ↦ ν
    have hp (i j : Fin (m + 2)) : Integrable (fun ω : Fin (m + 2) → X ↦ K (ω i) (ω j)) μN :=
      (integrable_const M).mono'
        ((hmeas.comp ((measurable_pi_apply i).prodMk
          (measurable_pi_apply j))).aestronglyMeasurable.congr (ae_of_all _ fun _ ↦ rfl))
        (ae_of_all _ fun ω ↦ hM_le (ω i) (ω j))
    have hdiag (i : Fin (m + 2)) : ∫ ω, K (ω i) (ω i) ∂μN = D :=
      integral_comp_eval (μ := fun _ : Fin (m + 2) ↦ ν) (i := i) (f := fun x ↦ K x x)
        ((hmeas.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable.congr
          (ae_of_all _ fun _ ↦ rfl))
    have hoff {i j : Fin (m + 2)} (hij : i ≠ j) : ∫ ω, K (ω i) (ω j) ∂μN = I := by
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
      subst hk
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ X) i
      have hmp := (measurePreserving_piFinSuccAbove (α := fun _ : Fin (m + 2) ↦ X)
        (fun _ ↦ ν) i).symm
      let g : X × (Fin (m + 1) → X) → ℝ := fun p ↦ K p.1 (p.2 k)
      have hg_meas : Measurable g :=
        hmeas.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
      have hg_int : Integrable g (ν.prod (Measure.pi fun _ : Fin (m + 1) ↦ ν)) :=
        (integrable_const M).mono' hg_meas.aestronglyMeasurable
          (ae_of_all _ fun p ↦ hM_le p.1 (p.2 k))
      rw [show (fun ω : Fin (m + 2) → X ↦ K (ω i) (ω (i.succAbove k))) = g ∘ e from rfl,
        ← hmp.integral_comp']
      change ∫ p, (g ∘ (e ∘ e.symm)) p ∂_ = I
      rw [show g ∘ (e ∘ e.symm) = g by funext p; simp, integral_prod g hg_int]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      exact integral_comp_eval (μ := fun _ : Fin (m + 1) ↦ ν) (i := k) (f := fun y ↦ K x y)
        ((hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
          (ae_of_all _ fun _ ↦ rfl))
    have hint_sum : 0 ≤ ∫ ω, (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), K (ω i) (ω j)) ∂μN :=
      integral_nonneg fun ω ↦ by
        simpa using (TauCeti.posSemidef_iff_finite_sum.mp hK).2 ω (fun _ ↦ (1 : ℝ))
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hp i j] at hint_sum
    have hrow (i : Fin (m + 2)) :
        ∫ ω, (∑ j : Fin (m + 2), K (ω i) (ω j)) ∂μN = D + ((m : ℝ) + 1) * I := by
      rw [integral_finsetSum _ fun j _ ↦ hp i j, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        hdiag i, Finset.sum_congr rfl fun j hj ↦ hoff (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
        nsmul_eq_mul]
      push_cast; ring
    simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hint_sum
    exact nonneg_of_mul_nonneg_right hint_sum (by positivity : (0 : ℝ) < ((m + 2 : ℕ) : ℝ))
  by_contra hneg
  push Not at hneg
  obtain ⟨m, hm⟩ := exists_nat_gt (D / (-I))
  have hIpos : 0 < -I := neg_pos.mpr hneg
  have hlt : D < ((m : ℝ) + 1) * (-I) := calc
    D = (D / (-I)) * (-I) := (div_mul_cancel₀ D hIpos.ne').symm
    _ < (m : ℝ) * (-I) := mul_lt_mul_of_pos_right hm hIpos
    _ < ((m : ℝ) + 1) * (-I) := mul_lt_mul_of_pos_right (by linarith) hIpos
  linarith [hstep m]

/-- **Double-integral nonnegativity of positive-semidefinite kernels**: for any finite measure `μ`
and any jointly measurable, uniformly bounded, positive-semidefinite real kernel `K : X → X → ℝ`,
`0 ≤ ∫ x, ∫ y, K x y ∂μ ∂μ`. -/
theorem double_integral_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (hmeas : Measurable (Function.uncurry K)) (hbound : ∃ B : ℝ, ∀ x y : X, |K x y| ≤ B) :
    0 ≤ ∫ x, ∫ y, K x y ∂μ ∂μ := by
  by_cases h0 : μ univ = 0
  · rw [Measure.measure_univ_eq_zero.mp h0]; simp
  · set c : ℝ≥0∞ := (μ univ)⁻¹
    have htop : μ univ ≠ ⊤ := measure_ne_top μ univ
    let ν : Measure X := c • μ
    have hprob : IsProbabilityMeasure ν := ⟨by simp [ν, c, ENNReal.inv_mul_cancel h0 htop]⟩
    have hc_pos : 0 < c.toReal :=
      ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr h0)
    have hν := double_integral_nonneg_of_prob ν hK hmeas hbound
    simp only [ν, integral_smul_measure, smul_eq_mul, integral_const_mul] at hν
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hν hc_pos) hc_pos

/-- **Compact-space continuous double-integral nonnegativity**: on any compact topological space
`X` with `[OpensMeasurableSpace (X × X)]`, every jointly continuous positive-semidefinite kernel
`K : X → X → ℝ` satisfies `0 ≤ ∫ x, ∫ y, K x y ∂μ ∂μ` for every finite measure `μ`. -/
theorem double_integral_nonneg_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace (X × X)] (μ : Measure X) [IsFiniteMeasure μ]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K) (hcont : Continuous (Function.uncurry K)) :
    0 ≤ ∫ x, ∫ y, K x y ∂μ ∂μ := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact hK.double_integral_nonneg μ hcont.measurable
    ⟨B, fun x y ↦ by simpa [Real.norm_eq_abs] using hB (x, y) (mem_univ _)⟩

end DoubleIntegral

end Matrix.PosSemidef

/-! ### Section 2: Normalized Fourier--Gegenbauer coefficients and spherical bridges -/

namespace Polynomial

section GegenbauerCoeff

/-- The `n`-th **normalized Fourier--Gegenbauer coefficient** of `f : ℝ → ℝ` at parameter
`lam : ℝ`, normalized so that `gegenbauerCoeff lam (fun t ↦ (gegenbauerPoly ℝ lam m).eval t) n`
equals the Kronecker delta `δ_{m, n}` for `0 < lam`. -/
noncomputable def gegenbauerCoeff (lam : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (gegenbauerNormSq lam n)⁻¹ *
    ∫ t in (-1 : ℝ)..1, f t * (gegenbauerPoly ℝ lam n).eval t * (1 - t ^ 2) ^ (lam - 1 / 2)

/-- Definitional unfolding of `Polynomial.gegenbauerCoeff`. -/
theorem gegenbauerCoeff_def (lam : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    gegenbauerCoeff lam f n =
      (gegenbauerNormSq lam n)⁻¹ *
        ∫ t in (-1 : ℝ)..1, f t * (gegenbauerPoly ℝ lam n).eval t * (1 - t ^ 2) ^ (lam - 1 / 2) :=
  rfl

@[simp, grind =]
theorem gegenbauerCoeff_zero_right (lam : ℝ) (n : ℕ) :
    gegenbauerCoeff lam (fun _ ↦ 0) n = 0 := by
  simp [gegenbauerCoeff_def]

/-- Scalar-multiplication linearity of `Polynomial.gegenbauerCoeff`. -/
theorem gegenbauerCoeff_const_mul (lam c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    gegenbauerCoeff lam (fun t ↦ c * f t) n = c * gegenbauerCoeff lam f n := by
  rw [gegenbauerCoeff_def, gegenbauerCoeff_def,
    show (fun t : ℝ ↦ c * f t * (gegenbauerPoly ℝ lam n).eval t * (1 - t ^ 2) ^ (lam - 1 / 2)) =
      fun t ↦ c * (f t * (gegenbauerPoly ℝ lam n).eval t * (1 - t ^ 2) ^ (lam - 1 / 2))
      by ext t; ring,
    intervalIntegral.integral_const_mul]
  ring

/-- Negation linearity of `Polynomial.gegenbauerCoeff`. -/
theorem gegenbauerCoeff_neg (lam : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    gegenbauerCoeff lam (fun t ↦ -f t) n = -gegenbauerCoeff lam f n := by
  simpa using gegenbauerCoeff_const_mul lam (-1) f n

/-- Additivity of `Polynomial.gegenbauerCoeff` on weighted interval-integrable functions. -/
theorem gegenbauerCoeff_add (lam : ℝ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun t : ℝ ↦ f t * (1 - t ^ 2) ^ (lam - 1 / 2)) volume (-1) 1)
    (hg : IntervalIntegrable (fun t : ℝ ↦ g t * (1 - t ^ 2) ^ (lam - 1 / 2)) volume (-1) 1)
    (n : ℕ) :
    gegenbauerCoeff lam (fun t ↦ f t + g t) n =
      gegenbauerCoeff lam f n + gegenbauerCoeff lam g n := by
  have hC : ContinuousOn (fun t : ℝ ↦ (gegenbauerPoly ℝ lam n).eval t) (uIcc (-1 : ℝ) 1) :=
    (gegenbauerPoly ℝ lam n).continuous.continuousOn
  have hfi : IntervalIntegrable
      (fun t : ℝ ↦ f t * (gegenbauerPoly ℝ lam n).eval t * (1 - t ^ 2) ^ (lam - 1 / 2))
      volume (-1) 1 :=
    (hf.continuousOn_mul hC).congr fun t _ ↦ by ring
  have hgi : IntervalIntegrable
      (fun t : ℝ ↦ g t * (gegenbauerPoly ℝ lam n).eval t * (1 - t ^ 2) ^ (lam - 1 / 2))
      volume (-1) 1 :=
    (hg.continuousOn_mul hC).congr fun t _ ↦ by ring
  simp only [gegenbauerCoeff_def, add_mul]
  rw [intervalIntegral.integral_add hfi hgi, mul_add]

/-- Subtraction linearity of `Polynomial.gegenbauerCoeff` on weighted interval-integrable
functions. -/
theorem gegenbauerCoeff_sub (lam : ℝ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun t : ℝ ↦ f t * (1 - t ^ 2) ^ (lam - 1 / 2)) volume (-1) 1)
    (hg : IntervalIntegrable (fun t : ℝ ↦ g t * (1 - t ^ 2) ^ (lam - 1 / 2)) volume (-1) 1)
    (n : ℕ) :
    gegenbauerCoeff lam (fun t ↦ f t - g t) n =
      gegenbauerCoeff lam f n - gegenbauerCoeff lam g n := by
  have hg' : IntervalIntegrable (fun t : ℝ ↦ (-g t) * (1 - t ^ 2) ^ (lam - 1 / 2)) volume (-1) 1 :=
    hg.neg.congr fun t _ ↦ by simp [neg_mul]
  simpa [sub_eq_add_neg, gegenbauerCoeff_neg] using gegenbauerCoeff_add lam hf hg' n

/-- Finite-sum linearity of `Polynomial.gegenbauerCoeff`. -/
theorem gegenbauerCoeff_finsetSum {ι : Type*} (lam : ℝ) (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s,
      IntervalIntegrable (fun t : ℝ ↦ f i t * (1 - t ^ 2) ^ (lam - 1 / 2)) volume (-1) 1)
    (n : ℕ) :
    gegenbauerCoeff lam (fun t ↦ ∑ i ∈ s, f i t) n =
      ∑ i ∈ s, gegenbauerCoeff lam (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum : IntervalIntegrable
        (fun t : ℝ ↦ (∑ i ∈ s, f i t) * (1 - t ^ 2) ^ (lam - 1 / 2)) volume (-1) 1 :=
      (IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).congr
        fun t _ ↦ by simp [Finset.sum_apply, Finset.sum_mul]
    rw [gegenbauerCoeff_add lam (hf a (Finset.mem_insert_self a s)) hsum n,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Biorthogonality of `Polynomial.gegenbauerCoeff` on the Gegenbauer basis for `0 < lam`. -/
@[simp]
theorem gegenbauerCoeff_gegenbauerPoly {lam : ℝ} (hlam : 0 < lam) (m n : ℕ) :
    gegenbauerCoeff lam (fun t ↦ (gegenbauerPoly ℝ lam m).eval t) n =
      if m = n then 1 else 0 := by
  rw [gegenbauerCoeff_def]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    rw [show (fun t : ℝ ↦ (gegenbauerPoly ℝ lam m).eval t * (gegenbauerPoly ℝ lam m).eval t *
          (1 - t ^ 2) ^ (lam - 1 / 2)) =
        fun t ↦ (1 - t ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam m).eval t ^ 2 by ext; ring,
      ← gegenbauerNormSq_def, inv_mul_cancel₀ (gegenbauerNormSq_pos hlam m).ne']
  · simp only [hmn, ↓reduceIte]
    rw [show (fun t : ℝ ↦ (gegenbauerPoly ℝ lam m).eval t * (gegenbauerPoly ℝ lam n).eval t *
          (1 - t ^ 2) ^ (lam - 1 / 2)) =
        fun t ↦ (1 - t ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam m).eval t *
          (gegenbauerPoly ℝ lam n).eval t by ext; ring,
      integral_gegenbauerPoly_mul_eq_zero hlam hmn, mul_zero]

private lemma gegenbauerCoeff_eq_zero_of_neg_eq (lam sgn : ℝ) {f : ℝ → ℝ} {n : ℕ}
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, f (-t) = sgn * f t) (hsgn : sgn * (-1 : ℝ) ^ n = -1) :
    gegenbauerCoeff lam f n = 0 := by
  rw [gegenbauerCoeff_def]
  set I : ℝ := ∫ t in (-1 : ℝ)..1,
    f t * (gegenbauerPoly ℝ lam n).eval t * (1 - t ^ 2) ^ (lam - 1 / 2)
  have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun t ↦ f t * (gegenbauerPoly ℝ lam n).eval t * (1 - t ^ 2) ^ (lam - 1 / 2))
  rw [show -(-1 : ℝ) = 1 by norm_num, show -(1 : ℝ) = -1 by norm_num] at hcomp
  have hneg : I = -I := calc
    I = ∫ t in (-1 : ℝ)..1,
          f (-t) * (gegenbauerPoly ℝ lam n).eval (-t) * (1 - (-t) ^ 2) ^ (lam - 1 / 2) :=
        hcomp.symm
    _ = ∫ t in (-1 : ℝ)..1,
          -(f t * (gegenbauerPoly ℝ lam n).eval t * (1 - t ^ 2) ^ (lam - 1 / 2)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        rw [hf t ht, gegenbauerPoly_eval_neg, neg_sq]
        linear_combination (f t * (gegenbauerPoly ℝ lam n).eval t *
          (1 - t ^ 2) ^ (lam - 1 / 2)) * hsgn
    _ = -I := intervalIntegral.integral_neg
  rw [show I = 0 by linarith, mul_zero]

/-- **Parity vanishing (even function, odd degree)**: if `f` is even on `[-1, 1]` and `n` is odd,
then `gegenbauerCoeff lam f n = 0`. -/
theorem gegenbauerCoeff_eq_zero_of_even_odd (lam : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, f (-t) = f t) {n : ℕ} (hn : Odd n) :
    gegenbauerCoeff lam f n = 0 :=
  gegenbauerCoeff_eq_zero_of_neg_eq lam 1 (fun t ht ↦ by simp [hf t ht])
    (by rw [one_mul, hn.neg_one_pow])

/-- **Parity vanishing (odd function, even degree)**: if `f` is odd on `[-1, 1]` and `n` is even,
then `gegenbauerCoeff lam f n = 0`. -/
theorem gegenbauerCoeff_eq_zero_of_odd_even (lam : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, f (-t) = -f t) {n : ℕ} (hn : Even n) :
    gegenbauerCoeff lam f n = 0 :=
  gegenbauerCoeff_eq_zero_of_neg_eq lam (-1) (fun t ht ↦ by simp [hf t ht])
    (by rw [hn.neg_one_pow, mul_one])

/-- **Trigonometric representation** of `Polynomial.gegenbauerCoeff` on `[0, π]`. -/
theorem gegenbauerCoeff_eq_integral_cos (lam : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    gegenbauerCoeff lam f n =
      (gegenbauerNormSq lam n)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi,
          f (Real.cos θ) * (gegenbauerPoly ℝ lam n).eval (Real.cos θ) *
            (Real.sin θ) ^ (2 * lam) := by
  rw [gegenbauerCoeff_def]
  congr 1
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
    (g := fun t ↦ f t * (gegenbauerPoly ℝ lam n).eval t * (1 - t ^ 2) ^ (lam - 1 / 2))
    Real.continuous_cos.continuousOn (fun θ _ ↦ Real.hasDerivAt_cos θ)
    (fun θ hθ ↦ by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
      exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  dsimp only [Function.comp_apply] at hsub
  have hneg : ∫ θ in (0 : ℝ)..Real.pi,
        (f (Real.cos θ) * (gegenbauerPoly ℝ lam n).eval (Real.cos θ) *
          (1 - Real.cos θ ^ 2) ^ (lam - 1 / 2)) * (-Real.sin θ) =
      -(∫ θ in (0 : ℝ)..Real.pi,
        f (Real.cos θ) * (gegenbauerPoly ℝ lam n).eval (Real.cos θ) *
          (Real.sin θ) ^ (2 * lam)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ θ ∂volume, θ ≠ Real.pi by rw [ae_iff]; simp] with θ hθpi hθ
    rw [uIoc_of_le Real.pi_pos.le] at hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_ne hθ.2 hθpi)
    have hrp : (1 - Real.cos θ ^ 2) ^ (lam - 1 / 2) * Real.sin θ = (Real.sin θ) ^ (2 * lam) := by
      rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
        ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin.le,
        show (2 : ℕ) * (lam - 1 / 2) = 2 * lam - 1 by push_cast; ring]
      conv_lhs => rhs; rw [← Real.rpow_one (Real.sin θ)]
      rw [← Real.rpow_add hsin, sub_add_cancel]
    linear_combination -(f (Real.cos θ) * (gegenbauerPoly ℝ lam n).eval (Real.cos θ)) * hrp
  linarith

/-- **Spherical zonal integral representation** of `Polynomial.gegenbauerCoeff` on
$\mathbb{S}^d \subset \mathbb{R}^{d+1}$ ($d \ge 1$) for any pole `e ∈ 𝕊^d`. -/
theorem gegenbauerCoeff_eq_integral_toSphere {d : ℕ} (hd : 1 ≤ d)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {f : ℝ → ℝ}
    (hf : IntervalIntegrable (fun t : ℝ ↦ f t * (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2)) volume (-1) 1)
    (n : ℕ) :
    gegenbauerCoeff (((d : ℝ) - 1) / 2) f n =
      (TauCeti.roundSphereVolume (d - 1) * gegenbauerNormSq (((d : ℝ) - 1) / 2) n)⁻¹ *
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          f ⟪(e : EuclideanSpace ℝ (Fin (d + 1))), (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ *
            (gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
              ⟪(e : EuclideanSpace ℝ (Fin (d + 1))), (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
  set lam : ℝ := ((d : ℝ) - 1) / 2
  have hC : ContinuousOn (fun t : ℝ ↦ (gegenbauerPoly ℝ lam n).eval t) (uIcc (-1 : ℝ) 1) :=
    (gegenbauerPoly ℝ lam n).continuous.continuousOn
  have hprod : IntervalIntegrable
      (fun t : ℝ ↦ f t * (gegenbauerPoly ℝ lam n).eval t * (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2))
      volume (-1) 1 :=
    (hf.continuousOn_mul hC).congr fun t _ ↦ by ring
  rw [MvPolynomial.integral_toSphere_comp_inner hd e
    (K := fun t ↦ f t * (gegenbauerPoly ℝ lam n).eval t) hprod,
    gegenbauerCoeff_def, show lam - 1 / 2 = ((d : ℝ) - 2) / 2 by dsimp only [lam]; ring,
    mul_inv, mul_comm (TauCeti.roundSphereVolume (d - 1))⁻¹, mul_assoc,
    inv_mul_cancel_left₀ (TauCeti.roundSphereVolume_pos (d - 1)).ne']

end GegenbauerCoeff

end Polynomial

namespace MvPolynomial

/-- Bridge between the degree-`n` Funk--Hecke eigenvalue `funkHeckeEigenvalueGeneral d n f` on
$\mathbb{S}^d$ ($d \ge 2$) and `Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n`. -/
theorem funkHeckeEigenvalueGeneral_eq_mul_gegenbauerCoeff {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (f : ℝ → ℝ) :
    funkHeckeEigenvalueGeneral d n f =
      (TauCeti.roundSphereVolume (d - 1) *
        Polynomial.gegenbauerNormSq (((d : ℝ) - 1) / 2) n /
        (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval 1) *
      Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  rw [funkHeckeEigenvalueGeneral_eq_roundSphereVolume_mul hd n f, Polynomial.gegenbauerCoeff_def,
    show ((d : ℝ) - 1) / 2 - 1 / 2 = ((d : ℝ) - 2) / 2 by ring]
  have hnorm := (Polynomial.gegenbauerNormSq_pos hlam n).ne'
  have hev := (Polynomial.eval_one_gegenbauerPoly_pos hlam n).ne'
  field_simp [hnorm, hev]

end MvPolynomial

/-! ### Section 3: Gegenbauer Poisson kernel and Gasper--Schoenberg uniform convergence -/

namespace Polynomial

section PoissonAndSummability

private lemma gegenbauerPoly_add_one_sub_mul (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ∀ lam : K,
      C lam * (gegenbauerPoly K (lam + 1) (n + 2) - gegenbauerPoly K (lam + 1) n) =
        C ((n : K) + 2 + lam) * gegenbauerPoly K lam (n + 2) := by
  induction n with
  | zero =>
    intro lam
    rw [gegenbauerPoly_add_two, gegenbauerPoly_add_two, gegenbauerPoly_one, gegenbauerPoly_one,
      gegenbauerPoly_zero, gegenbauerPoly_zero]
    simp only [Nat.cast_zero, zero_add, mul_one,
      mul_div_cancel_left₀ _ (two_ne_zero : (2 : K) ≠ 0), map_add, map_mul, map_ofNat, map_one]
    ring
  | succ m ih =>
    intro lam
    set P : K[X] := C lam * (gegenbauerPoly K (lam + 1) (m + 3) -
      gegenbauerPoly K (lam + 1) (m + 1))
    set Q : K[X] := C (((m + 1 : ℕ) : K) + 2 + lam) * gegenbauerPoly K lam (m + 3)
    have hderiv : (P - Q).derivative = 0 := by
      dsimp only [P, Q]
      rw [derivative_sub, derivative_C_mul, derivative_C_mul, derivative_sub,
        derivative_gegenbauerPoly (lam + 1) (m + 2), derivative_gegenbauerPoly (lam + 1) m,
        derivative_gegenbauerPoly lam (m + 2)]
      have hstep := ih (lam + 1)
      rw [show ((m : K) + 2 + (lam + 1)) = ((m + 1 : ℕ) : K) + 2 + lam by push_cast; ring]
        at hstep
      calc C lam * (C (2 * (lam + 1)) * gegenbauerPoly K (lam + 1 + 1) (m + 2) -
              C (2 * (lam + 1)) * gegenbauerPoly K (lam + 1 + 1) m) -
            C (((m + 1 : ℕ) : K) + 2 + lam) * (C (2 * lam) * gegenbauerPoly K (lam + 1) (m + 2))
          = C (2 * lam) * (C (lam + 1) * (gegenbauerPoly K (lam + 1 + 1) (m + 2) -
              gegenbauerPoly K (lam + 1 + 1) m)) -
            C (((m + 1 : ℕ) : K) + 2 + lam) * (C (2 * lam) *
              gegenbauerPoly K (lam + 1) (m + 2)) := by
              simp only [map_mul, map_add, map_ofNat, map_one]; ring
        _ = 0 := by rw [hstep]; ring
    have hconst : P - Q = C ((P - Q).coeff 0) :=
      eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hderiv)
    have hev1 : (P - Q).eval 1 = 0 := by
      dsimp only [P, Q]
      simp only [eval_sub, eval_mul, eval_C, eval_one_gegenbauerPoly]
      set r : K := (m : K) + 2 * lam + 2
      rw [show ((m + 3 : ℕ) : K) + 2 * (lam + 1) - 1 = r + 1 + 1 by dsimp only [r]; push_cast; ring,
        show ((m + 1 : ℕ) : K) + 2 * (lam + 1) - 1 = r by dsimp only [r]; push_cast; ring,
        show ((m + 3 : ℕ) : K) + 2 * lam - 1 = r by dsimp only [r]; push_cast; ring,
        show m + 3 = (m + 2) + 1 by omega, Ring.choose_succ_succ (r + 1) (m + 2),
        show m + 2 = (m + 1) + 1 by omega, Ring.choose_succ_succ r (m + 1)]
      have hsmul1 : (((m + 1) + 1 + 1 : ℕ) : K) * Ring.choose (r + 1) (((m + 1) + 1) + 1) =
          (r + 1) * Ring.choose r ((m + 1) + 1) := by
        have h := Ring.choose_smul_choose (r + 1) (show 1 ≤ ((m + 1) + 1) + 1 by omega)
        rw [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul,
          show r + 1 - ((1 : ℕ) : K) = r by push_cast; ring,
          show ((m + 1) + 1) + 1 - 1 = (m + 1) + 1 by omega] at h
        linear_combination h
      have hsmul2 : (((m + 1) + 1 + 1 : ℕ) : K) * Ring.choose r (((m + 1) + 1) + 1) =
          Ring.choose r ((m + 1) + 1) * (2 * lam) := by
        have h := Ring.choose_smul_choose r (show (m + 1) + 1 ≤ ((m + 1) + 1) + 1 by omega)
        rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
          nsmul_eq_mul, show r - (((m + 1) + 1 : ℕ) : K) = 2 * lam by
            dsimp only [r]; push_cast; ring] at h
        exact h
      apply mul_left_cancel₀ (show (((m + 1) + 1 + 1 : ℕ) : K) ≠ 0 by
        exact_mod_cast Nat.succ_ne_zero (m + 2))
      have hr_eq : r + 1 = (m : K) + 2 * lam + 3 := by dsimp only [r]; ring
      push_cast at hsmul1 hsmul2 ⊢
      linear_combination lam * hsmul1 - ((m : K) + 3 + lam) * hsmul2 +
        lam * Ring.choose r (m + 2) * hr_eq
    have hc0 : (P - Q).coeff 0 = 0 := by
      have h := congrArg (eval 1) hconst; rw [hev1, eval_C] at h; exact h.symm
    rw [hc0, map_zero] at hconst
    exact sub_eq_zero.mp hconst

/-- **Gegenbauer parameter-shift identity**: over any characteristic-zero field `K`, for
`lam ≠ 0` and `n : ℕ`,
`C_{n + 2}^{λ + 1}(X) - C_n^{λ + 1}(X) = ((n + 2 + λ) / λ) * C_{n + 2}^λ(X)`. -/
theorem gegenbauerPoly_add_one_sub (K : Type*) [Field K] [CharZero K] {lam : K} (hlam : lam ≠ 0)
    (n : ℕ) :
    gegenbauerPoly K (lam + 1) (n + 2) - gegenbauerPoly K (lam + 1) n =
      C (((n : K) + 2 + lam) / lam) * gegenbauerPoly K lam (n + 2) := by
  apply mul_left_cancel₀ (show (C lam : K[X]) ≠ 0 by rw [Ne, C_eq_zero]; exact hlam)
  rw [gegenbauerPoly_add_one_sub_mul K n lam, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hlam]

/-- **Gegenbauer Poisson kernel identity (`HasSum` form)** for `0 < lam`, `t ∈ [-1, 1]`, and
`|r| < 1`. -/
theorem hasSum_gegenbauer_poisson {lam t r : ℝ} (hlam : 0 < lam) (ht : t ∈ Icc (-1 : ℝ) 1)
    (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + lam) / lam * (gegenbauerPoly ℝ lam n).eval t * r ^ n)
      ((1 - r ^ 2) * (1 - 2 * t * r + r ^ 2) ^ (-(lam + 1))) := by
  have hgen := hasSum_gegenbauerPoly_mul_pow (by linarith : 0 < lam + 1) ht hr
  let g : ℕ → ℝ := fun n ↦
    if n < 2 then 0 else (gegenbauerPoly ℝ (lam + 1) (n - 2)).eval t * r ^ n
  have hg : HasSum g ((1 - 2 * t * r + r ^ 2) ^ (-(lam + 1)) * r ^ 2) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, g,
      show 0 < 2 by omega, show 1 < 2 by omega, ↓reduceIte, add_zero, sub_zero,
      show ∀ m : ℕ, ¬ (m + 2 < 2) by omega, Nat.add_sub_cancel]
    exact (hgen.mul_right (r ^ 2)).congr_fun fun m ↦ by rw [pow_add]; ring
  rw [show (1 - r ^ 2) * (1 - 2 * t * r + r ^ 2) ^ (-(lam + 1)) =
      (1 - 2 * t * r + r ^ 2) ^ (-(lam + 1)) - (1 - 2 * t * r + r ^ 2) ^ (-(lam + 1)) * r ^ 2
      by ring]
  refine (hgen.sub hg).congr_fun fun n ↦ ?_
  rcases n with _ | _ | m
  · simp [g, hlam.ne']
  · dsimp only [g]
    rw [ite_eq_left (by omega : 1 < 2), sub_zero, gegenbauerPoly_one, gegenbauerPoly_one]
    simp only [eval_mul, eval_C, eval_X]
    field_simp [hlam.ne']; ring
  · change (((m + 2 : ℕ) : ℝ) + lam) / lam * (gegenbauerPoly ℝ lam (m + 2)).eval t * r ^ (m + 2) =
      ((gegenbauerPoly ℝ (lam + 1) (m + 2)).eval t * r ^ (m + 2) -
        if m + 2 < 2 then 0 else (gegenbauerPoly ℝ (lam + 1) m).eval t * r ^ (m + 2))
    rw [ite_eq_right (by omega : ¬ (m + 2 < 2)), ← sub_mul]
    have hsub := congrArg (eval t) (gegenbauerPoly_add_one_sub ℝ hlam.ne' m)
    simp only [eval_sub, eval_mul, eval_C] at hsub
    rw [hsub, show ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 by push_cast; ring]

/-- **Gegenbauer Poisson kernel identity (`tsum` form)** for `0 < lam`, `t ∈ [-1, 1]`, and
`|r| < 1`. -/
theorem tsum_gegenbauer_poisson {lam t r : ℝ} (hlam : 0 < lam) (ht : t ∈ Icc (-1 : ℝ) 1)
    (hr : |r| < 1) :
    ∑' n : ℕ, ((n : ℝ) + lam) / lam * (gegenbauerPoly ℝ lam n).eval t * r ^ n =
      (1 - r ^ 2) * (1 - 2 * t * r + r ^ 2) ^ (-(lam + 1)) :=
  (hasSum_gegenbauer_poisson hlam ht hr).tsum_eq

/-- Exact reciprocal norm-square ratio for `0 < lam`:
`(gegenbauerNormSq lam n)⁻¹ = ((n + lam) / lam) * (gegenbauerNormSq lam 0)⁻¹ / C_n^λ(1)`. -/
theorem gegenbauerNormSq_inv_eq {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (gegenbauerNormSq lam n)⁻¹ =
      ((n : ℝ) + lam) / lam * (gegenbauerNormSq lam 0)⁻¹ /
        (gegenbauerPoly ℝ lam n).eval 1 := by
  have hΓlam := (Real.Gamma_pos_of_pos hlam).ne'
  have hΓ2lam := (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * lam)).ne'
  have hΓn2lam := (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n] :
    0 < (n : ℝ) + 2 * lam)).ne'
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnlam : (n : ℝ) + lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2pow : (2 : ℝ) ^ (1 - 2 * lam) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  rw [gegenbauerNormSq_eq hlam n, gegenbauerNormSq_eq hlam 0,
    eval_one_gegenbauerPoly_eq_gamma hlam n]
  simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul]
  field_simp [hΓlam, hΓ2lam, hΓn2lam, hnf, hnlam, hlam.ne', Real.pi_pos.ne', h2pow]

/-- Weighted interval integrability of `(1 - t ^ 2) ^ (lam - 1 / 2) * g t` on `[-1, 1]` for any
continuous `g` on `[-1, 1]` and `0 < lam`. -/
theorem intervalIntegrable_gegenbauerWeight_mul_of_continuousOn {lam : ℝ} (hlam : 0 < lam)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (lam - 1 / 2) * g t) volume (-1) 1 := by
  refine (intervalIntegrable_jacobiWeight_mul (by linarith : -1 < lam - 1 / 2)
    (by linarith : -1 < lam - 1 / 2) hg).congr fun t ht ↦ ?_
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1])]

/-- Dominated series-interchange identity for `Polynomial.gegenbauerCoeff` on `[-1, 1]`. -/
theorem hasSum_gegenbauerCoeff_of_norm_bound {lam : ℝ} (hlam : 0 < lam)
    {g : ℕ → ℝ → ℝ} {b : ℕ → ℝ} (hg : ∀ k : ℕ, ContinuousOn (g k) (Icc (-1 : ℝ) 1))
    (hb : Summable b) (hle : ∀ (k : ℕ) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 → |g k t| ≤ b k) (m : ℕ) :
    HasSum (fun k : ℕ ↦ gegenbauerCoeff lam (g k) m)
      (gegenbauerCoeff lam (fun t ↦ ∑' k : ℕ, g k t) m) := by
  let w (t : ℝ) : ℝ := (gegenbauerPoly ℝ lam m).eval t * (1 - t ^ 2) ^ (lam - 1 / 2)
  let F (k : ℕ) (t : ℝ) : ℝ := g k t * w t
  have hF_Ioc (k : ℕ) : IntegrableOn (F k) (Ioc (-1 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      ((intervalIntegrable_gegenbauerWeight_mul_of_continuousOn hlam
        ((hg k).mul (gegenbauerPoly ℝ lam m).continuous.continuousOn)).congr fun t _ ↦ by
          simp only [Pi.mul_apply, F, w]; ring)
  have hw_Ioc : IntegrableOn (fun t ↦ ‖w t‖) (Ioc (-1 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      ((intervalIntegrable_gegenbauerWeight_mul_of_continuousOn hlam
        (gegenbauerPoly ℝ lam m).continuous.continuousOn).congr fun t _ ↦ by
          dsimp only [w]; ring)).norm
  have hnorm_sum : Summable fun k : ℕ ↦ ∫ t in Ioc (-1 : ℝ) 1, ‖F k t‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hb.mul_right (∫ t in Ioc (-1 : ℝ) 1, ‖w t‖))
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hF_Ioc k).norm (hw_Ioc.const_mul _) measurableSet_Ioc fun t ht ↦ ?_
    dsimp only [F]; rw [norm_mul, Real.norm_eq_abs (g k t)]
    exact mul_le_mul_of_nonneg_right (hle k t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
  have hint_sum : Summable fun k : ℕ ↦ ∫ t in (-1 : ℝ)..1, F k t := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      hnorm_sum)
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact norm_integral_le_integral_norm _
  have hswap : gegenbauerCoeff lam (fun t ↦ ∑' k : ℕ, g k t) m =
      (gegenbauerNormSq lam m)⁻¹ * ∑' k : ℕ, ∫ t in (-1 : ℝ)..1, F k t := by
    rw [gegenbauerCoeff_def]
    congr 1
    have hcongr : ∫ t in (-1 : ℝ)..1, (∑' k : ℕ, g k t) * (gegenbauerPoly ℝ lam m).eval t *
          (1 - t ^ 2) ^ (lam - 1 / 2) = ∫ t in (-1 : ℝ)..1, ∑' k : ℕ, F k t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hs : Summable fun k : ℕ ↦ g k t := Summable.of_norm_bounded hb fun k ↦
        (Real.norm_eq_abs _).trans_le (hle k t ht)
      rw [mul_assoc, ← (hs.hasSum.mul_right (w t)).tsum_eq]
    rw [hcongr]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hF_Ioc hnorm_sum).symm
  rw [hswap]
  exact (hint_sum.hasSum.mul_left (gegenbauerNormSq lam m)⁻¹).congr_fun fun k ↦ by
    simp only [gegenbauerCoeff_def, F, w, mul_assoc]

private lemma hasSum_poisson_gegenbauerCoeff {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 ≤ r)
    (hr1 : r < 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    HasSum (fun n : ℕ ↦ gegenbauerCoeff lam f n * (gegenbauerPoly ℝ lam n).eval 1 * r ^ n)
      (gegenbauerCoeff lam (fun t ↦
        (1 - r ^ 2) * (1 - 2 * t * r + r ^ 2) ^ (-(lam + 1)) * f t) 0) := by
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  set M : ℝ := max B 0
  have hM_le : ∀ t ∈ Icc (-1 : ℝ) 1, |f t| ≤ M := fun t ht ↦
    (Real.norm_eq_abs _).symm.trans_le ((hB t ht).trans (le_max_left _ _))
  let g (n : ℕ) (t : ℝ) : ℝ :=
    (((n : ℝ) + lam) / lam * (gegenbauerPoly ℝ lam n).eval t * r ^ n) * f t
  let b (n : ℕ) : ℝ := (((n : ℝ) + lam) / lam * (gegenbauerPoly ℝ lam n).eval 1 * r ^ n) * M
  have hb_sum : Summable b :=
    (hasSum_gegenbauer_poisson hlam (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
      hr_abs).summable.mul_right M
  have hhas := hasSum_gegenbauerCoeff_of_norm_bound hlam (g := g)
    (fun n ↦ (((continuousOn_const.mul (gegenbauerPoly ℝ lam n).continuous.continuousOn).mul
      continuousOn_const).mul hf))
    hb_sum (fun n t ht ↦ by
      have hnlam : 0 ≤ ((n : ℝ) + lam) / lam := by positivity
      dsimp only [g, b]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hnlam, abs_pow, abs_of_nonneg hr0]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_gegenbauerPoly_eval_le_eval_one hlam n ht) hnlam)
          (pow_nonneg hr0 n))
        (hM_le t ht) (abs_nonneg _)
        (mul_nonneg (mul_nonneg hnlam (eval_one_gegenbauerPoly_pos hlam n).le)
          (pow_nonneg hr0 n)))
    0
  have hfun_eq : gegenbauerCoeff lam (fun t ↦ ∑' k : ℕ, g k t) 0 =
      gegenbauerCoeff lam (fun t ↦
        (1 - r ^ 2) * (1 - 2 * t * r + r ^ 2) ^ (-(lam + 1)) * f t) 0 := by
    simp only [gegenbauerCoeff_def]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    rw [← ((hasSum_gegenbauer_poisson hlam ht hr_abs).mul_right (f t)).tsum_eq]
  rw [← hfun_eq]
  refine hhas.congr_fun fun n ↦ ?_
  have hterm : gegenbauerCoeff lam (g n) 0 =
      ((gegenbauerNormSq lam 0)⁻¹ * (((n : ℝ) + lam) / lam * r ^ n) * gegenbauerNormSq lam n) *
        gegenbauerCoeff lam f n := by
    rw [gegenbauerCoeff_def, gegenbauerCoeff_def]
    simp only [gegenbauerPoly_zero, eval_one, mul_one]
    have hpull : ∫ t in (-1 : ℝ)..1, g n t * (1 - t ^ 2) ^ (lam - 1 / 2) =
        (((n : ℝ) + lam) / lam * r ^ n) * ∫ t in (-1 : ℝ)..1,
          f t * (gegenbauerPoly ℝ lam n).eval t * (1 - t ^ 2) ^ (lam - 1 / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [g]; ring
    rw [hpull]
    have hnorm : gegenbauerNormSq lam n ≠ 0 := (gegenbauerNormSq_pos hlam n).ne'
    field_simp [hnorm]
  rw [hterm]
  have hinv := gegenbauerNormSq_inv_eq hlam n
  have h0_ne := (gegenbauerNormSq_pos hlam 0).ne'
  have hn_ne := (gegenbauerNormSq_pos hlam n).ne'
  have hev_ne := (eval_one_gegenbauerPoly_pos hlam n).ne'
  have h1 : (gegenbauerNormSq lam 0)⁻¹ * (((n : ℝ) + lam) / lam) * gegenbauerNormSq lam n =
      (gegenbauerPoly ℝ lam n).eval 1 := by
    have hmul := congrArg (· * (gegenbauerNormSq lam n * (gegenbauerPoly ℝ lam n).eval 1)) hinv
    field_simp [h0_ne, hn_ne, hev_ne, hlam.ne'] at hmul ⊢
    linarith
  rw [show (gegenbauerNormSq lam 0)⁻¹ * (((n : ℝ) + lam) / lam * r ^ n) * gegenbauerNormSq lam n *
      gegenbauerCoeff lam f n =
      ((gegenbauerNormSq lam 0)⁻¹ * (((n : ℝ) + lam) / lam) * gegenbauerNormSq lam n) *
        (gegenbauerCoeff lam f n * r ^ n) by ring, h1]
  ring

/-- **Gasper--Schoenberg Gegenbauer summability**: for `0 < lam`, if `f : ℝ → ℝ` is continuous on
`[-1, 1]` and `∀ n, 0 ≤ gegenbauerCoeff lam f n`, then
`∑' n, gegenbauerCoeff lam f n * C_n^λ(1)` converges. -/
theorem summable_gegenbauerCoeff_mul_eval_one {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hnonneg : ∀ n : ℕ, 0 ≤ gegenbauerCoeff lam f n) :
    Summable (fun n : ℕ ↦ gegenbauerCoeff lam f n * (gegenbauerPoly ℝ lam n).eval 1) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  set M : ℝ := max B 0
  have hM_le : ∀ t ∈ Icc (-1 : ℝ) 1, f t ≤ M := fun t ht ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((hB t ht).trans (le_max_left _ _)))
  set b : ℕ → ℝ := fun n ↦ gegenbauerCoeff lam f n * (gegenbauerPoly ℝ lam n).eval 1
  have hb_nn : ∀ n : ℕ, 0 ≤ b n := fun n ↦
    mul_nonneg (hnonneg n) (eval_one_gegenbauerPoly_pos hlam n).le
  have hbound_r {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
      ∑ n ∈ Finset.range N, b n * r ^ n ≤ M := by
    let Pr (t : ℝ) : ℝ := (1 - r ^ 2) * (1 - 2 * t * r + r ^ 2) ^ (-(lam + 1))
    have hPr_cont : ContinuousOn Pr (Icc (-1 : ℝ) 1) := by
      refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_)
      have htr : t * r ≤ r := (mul_le_mul_of_nonneg_right ht.2 hr0).trans_eq (one_mul r)
      exact (by nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)] : 0 < 1 - 2 * t * r + r ^ 2).ne'
    have hunit : gegenbauerCoeff lam (fun t ↦ Pr t * (gegenbauerPoly ℝ lam 0).eval t) 0 = 1 := by
      have h0 := (hasSum_poisson_gegenbauerCoeff hlam hr0 hr1
        (gegenbauerPoly ℝ lam 0).continuous.continuousOn).tsum_eq
      rw [← h0, tsum_eq_single 0 fun n hn ↦ by
        rw [gegenbauerCoeff_gegenbauerPoly hlam 0 n, ite_eq_right hn.symm, zero_mul, zero_mul]]
      rw [gegenbauerCoeff_gegenbauerPoly hlam 0 0]; simp
    have hle_coeff : gegenbauerCoeff lam (fun t ↦ Pr t * f t) 0 ≤ M := by
      rw [← mul_one M, ← hunit, ← gegenbauerCoeff_const_mul]
      simp only [gegenbauerCoeff_def]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (gegenbauerNormSq_pos hlam 0).le)
      have hint1 : IntervalIntegrable
          (fun t : ℝ ↦ Pr t * f t * (gegenbauerPoly ℝ lam 0).eval t * (1 - t ^ 2) ^ (lam - 1 / 2))
          volume (-1) 1 :=
        (intervalIntegrable_gegenbauerWeight_mul_of_continuousOn hlam
          (g := fun t ↦ Pr t * f t) (hPr_cont.mul hf)).congr fun t _ ↦ by
            simp only [gegenbauerPoly_zero, eval_one, mul_one]; ring
      have hint2 : IntervalIntegrable
          (fun t : ℝ ↦ M * (Pr t * (gegenbauerPoly ℝ lam 0).eval t) *
            (gegenbauerPoly ℝ lam 0).eval t * (1 - t ^ 2) ^ (lam - 1 / 2))
          volume (-1) 1 :=
        (intervalIntegrable_gegenbauerWeight_mul_of_continuousOn hlam
          (g := fun t ↦ M * Pr t) (continuousOn_const.mul hPr_cont)).congr fun t _ ↦ by
            simp only [gegenbauerPoly_zero, eval_one, mul_one]; ring
      refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hint1 hint2 fun t ht ↦ ?_
      have ht_cc : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      have htr : t * r ≤ r := (mul_le_mul_of_nonneg_right ht_cc.2 hr0).trans_eq (one_mul r)
      have hPr_nn : 0 ≤ Pr t := mul_nonneg (by nlinarith)
        (Real.rpow_nonneg (by nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]) _)
      have hw_nn : 0 ≤ (1 - t ^ 2) ^ (lam - 1 / 2) :=
        Real.rpow_nonneg (by nlinarith [ht_cc.1, ht_cc.2]) _
      simp only [gegenbauerPoly_zero, eval_one, mul_one]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hM_le t ht_cc]) hw_nn
    have hhas := hasSum_poisson_gegenbauerCoeff hlam hr0 hr1 hf
    exact (hhas.summable.sum_le_tsum (Finset.range N) fun n _ ↦
      mul_nonneg (hb_nn n) (pow_nonneg hr0 n)).trans (hhas.tsum_eq.trans_le hle_coeff)
  refine summable_of_sum_range_le (c := M) hb_nn fun N ↦ ?_
  let rseq (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)
  have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      dsimp only [Function.comp_apply]; push_cast; congr 1; ring
  have hrseq : Tendsto rseq atTop (𝓝 1) := by
    simpa [rseq] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hsum_tend : Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.range N, b n * (rseq k) ^ n) atTop
      (𝓝 (∑ n ∈ Finset.range N, b n)) := by
    simpa using tendsto_finsetSum (Finset.range N) fun n _ ↦ (hrseq.pow n).const_mul (b n)
  refine le_of_tendsto hsum_tend (Eventually.of_forall fun k ↦ hbound_r ?_ ?_ N)
  · dsimp only [rseq]
    linarith [div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ k + 2)
      (by positivity)]
  · dsimp only [rseq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]

/-- **Weierstrass M-test for Gegenbauer series**: for `0 < lam`, any `a : ℕ → ℝ` with
`Summable (fun n ↦ |a n| * C_n^λ(1))` defines a Gegenbauer series converging uniformly on
`[-1, 1]` to a continuous function with Fourier--Gegenbauer coefficients `a`. -/
theorem tendstoUniformlyOn_gegenbauer_series {lam : ℝ} (hlam : 0 < lam) {a : ℕ → ℝ}
    (ha : Summable (fun n : ℕ ↦ |a n| * (gegenbauerPoly ℝ lam n).eval 1)) :
    TendstoUniformlyOn
        (fun N t ↦ ∑ n ∈ Finset.range N, a n * (gegenbauerPoly ℝ lam n).eval t)
        (fun t ↦ ∑' n : ℕ, a n * (gegenbauerPoly ℝ lam n).eval t) atTop (Icc (-1 : ℝ) 1) ∧
      ContinuousOn (fun t ↦ ∑' n : ℕ, a n * (gegenbauerPoly ℝ lam n).eval t) (Icc (-1 : ℝ) 1) ∧
      ∀ m : ℕ, gegenbauerCoeff lam (fun t ↦ ∑' n : ℕ, a n * (gegenbauerPoly ℝ lam n).eval t) m =
        a m := by
  have hbound : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
      ‖a n * (gegenbauerPoly ℝ lam n).eval t‖ ≤ |a n| * (gegenbauerPoly ℝ lam n).eval 1 := by
    intro n t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_gegenbauerPoly_eval_le_eval_one hlam n ht) (abs_nonneg _)
  refine ⟨tendstoUniformlyOn_tsum_nat ha hbound,
    continuousOn_tsum (fun n ↦ continuousOn_const.mul
      (gegenbauerPoly ℝ lam n).continuous.continuousOn) ha hbound, fun m ↦ ?_⟩
  have hhas := hasSum_gegenbauerCoeff_of_norm_bound hlam
    (g := fun n t ↦ a n * (gegenbauerPoly ℝ lam n).eval t)
    (fun n ↦ continuousOn_const.mul (gegenbauerPoly ℝ lam n).continuous.continuousOn) ha
    (fun n t ht ↦ (Real.norm_eq_abs _).symm.trans_le (hbound n t ht)) m
  rw [← hhas.tsum_eq, tsum_eq_single m fun n hnm ↦ by
    rw [gegenbauerCoeff_const_mul, gegenbauerCoeff_gegenbauerPoly hlam n m, ite_eq_right hnm,
      mul_zero]]
  rw [gegenbauerCoeff_const_mul, gegenbauerCoeff_gegenbauerPoly hlam m m, ite_eq_left rfl, mul_one]

private lemma eqOn_Icc_of_continuousOn_of_ae_eq_Ioo {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (hh : ContinuousOn h (Icc (-1 : ℝ) 1))
    (hae : (fun t ↦ g t - h t) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] 0) :
    EqOn g h (Icc (-1 : ℝ) 1) := by
  have hopen : EqOn g h (Ioo (-1 : ℝ) 1) := fun t₀ ht₀ ↦ by
    by_contra hne
    have hcont_d : ContinuousAt (fun t ↦ g t - h t) t₀ :=
      (hg.sub hh).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hcont_d.eventually_ne (sub_ne_zero.mpr hne)).and (isOpen_Ioo.mem_nhds ht₀))
    have hsub : Ioo (t₀ - δ) (t₀ + δ) ⊆ {t : ℝ | g t - h t ≠ 0} ∩ Ioo (-1 : ℝ) 1 := fun t ht ↦
      hball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hzero : volume ({t : ℝ | g t - h t ≠ 0} ∩ Ioo (-1 : ℝ) 1) = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Ioo]; exact ae_iff.mp hae
    have hpos : 0 < volume (Ioo (t₀ - δ) (t₀ + δ)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact (hpos.trans_le (measure_mono hsub)).ne' hzero
  exact EqOn.of_subset_closure hopen hg hh Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)])

/-- **Uniform convergence of the Fourier--Gegenbauer expansion** on `[-1, 1]` for `0 < lam`. -/
theorem tendstoUniformlyOn_gegenbauerCoeff_series {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hsum : Summable (fun n : ℕ ↦ |gegenbauerCoeff lam f n| * (gegenbauerPoly ℝ lam n).eval 1)) :
    TendstoUniformlyOn
      (fun N t ↦ ∑ n ∈ Finset.range N, gegenbauerCoeff lam f n * (gegenbauerPoly ℝ lam n).eval t)
      f atTop (Icc (-1 : ℝ) 1) := by
  obtain ⟨hunif, hcont_g, hcoeff_g⟩ := tendstoUniformlyOn_gegenbauer_series hlam hsum
  set g : ℝ → ℝ := fun t ↦ ∑' n : ℕ, gegenbauerCoeff lam f n * (gegenbauerPoly ℝ lam n).eval t
  have hmemLp : MemLp (fun t ↦ f t - g t) 2 (jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)) := by
    have hcont_sub : ContinuousOn (fun t ↦ f t - g t) (Icc (-1 : ℝ) 1) := hf.sub hcont_g
    have hint : IntegrableOn
        (fun x : ℝ ↦ jacobiWeight (lam - 1 / 2) (lam - 1 / 2) x * (f x - g x) ^ 2)
        (Ioo (-1 : ℝ) 1) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← IntegrableOn,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (intervalIntegrable_jacobiWeight_mul (α := lam - 1 / 2) (β := lam - 1 / 2)
        (by linarith) (by linarith) (hcont_sub.pow 2)).congr fun x _ ↦ by
          rw [jacobiWeight_def]; rfl
    exact (memLp_two_jacobiMeasure_iff (lam - 1 / 2) (lam - 1 / 2)
      ((hcont_sub.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mpr hint
  have horth (n : ℕ) :
      ∫ t in (-1 : ℝ)..1,
        (f t - g t) * (gegenbauerPoly ℝ lam n).eval t * (1 - t ^ 2) ^ (lam - 1 / 2) = 0 := by
    have hf_int := (intervalIntegrable_gegenbauerWeight_mul_of_continuousOn hlam hf).congr
      fun t _ ↦ mul_comm _ _
    have hg_int := (intervalIntegrable_gegenbauerWeight_mul_of_continuousOn hlam hcont_g).congr
      fun t _ ↦ mul_comm _ _
    have hsub := gegenbauerCoeff_sub lam hf_int hg_int n
    rw [hcoeff_g n, sub_self, gegenbauerCoeff_def] at hsub
    exact (mul_eq_zero.mp hsub).resolve_left (inv_ne_zero (gegenbauerNormSq_pos hlam n).ne')
  have hae := ae_eq_zero_on_Ioo_of_forall_intervalIntegral_gegenbauerPoly_mul_eq_zero
    hlam hmemLp horth
  exact hunif.congr_right (eqOn_Icc_of_continuousOn_of_ae_eq_Ioo hf hcont_g hae).symm

/-- **Pointwise `HasSum` Fourier--Gegenbauer expansion** on `[-1, 1]` for `0 < lam`. -/
theorem hasSum_gegenbauerCoeff_mul_gegenbauerPoly {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hsum : Summable (fun n : ℕ ↦ |gegenbauerCoeff lam f n| * (gegenbauerPoly ℝ lam n).eval 1))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ gegenbauerCoeff lam f n * (gegenbauerPoly ℝ lam n).eval t) (f t) := by
  have hpt : Summable (fun n : ℕ ↦ gegenbauerCoeff lam f n * (gegenbauerPoly ℝ lam n).eval t) :=
    Summable.of_norm_bounded hsum fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_gegenbauerPoly_eval_le_eval_one hlam n ht)
        (abs_nonneg _)
  have htend := (tendstoUniformlyOn_gegenbauerCoeff_series hlam hf hsum).tendsto_at ht
  exact (tendsto_nhds_unique hpt.hasSum.tendsto_sum_nat htend) ▸ hpt.hasSum

end PoissonAndSummability

end Polynomial

end
