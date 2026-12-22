module

public import PaperLib.Probability.Moments.StieltjesContinuedFraction

import PaperLib.Probability.Moments.ShohatTamarkin
import PaperLib.RingTheory.PowerSeries.StieltjesHankel

/-!
# Markov–Stieltjes Alternating Continued-Fraction Inequalities

This module establishes positivity and alternating gap formulas for evaluated Stieltjes
continued-fraction continuants at `-t` (`t ≥ 0`) together with the classical Markov–Stieltjes
alternating inequalities for the kernel `(1 + t x)⁻¹` under standard Lean axioms.

## Main declarations

* `PowerSeries.sFracNum_eval_neg_pos`, `PowerSeries.sFracDen_eval_neg_pos`,
  `PowerSeries.sFracDen_div_sFracNum_sub`
* `MeasureTheory.integrable_inv_one_add_mul`,
  `MeasureTheory.sFracDen_div_sFracNum_le_integral_inv_one_add`,
  `MeasureTheory.integral_inv_one_add_le_sFracDen_div_sFracNum`

## References

* Alan D. Sokal, James Walrad, *Continued-fraction characterization of Stieltjes moment
  sequences with support in $[\xi, \infty)$*, arXiv:2404.12131 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open PaperLib.Polynomial

open scoped BigOperators ENNReal NNReal Polynomial

section EvaluatedContinuants

namespace PowerSeries

/-- Positivity (`≥ 1`) of evaluated numerator continuants `(sFracNum α m).eval (-t)` for
nonnegative `α` and `t ≥ 0`. -/
theorem sFracNum_eval_neg_pos {α : ℕ → ℝ} (hα : ∀ k : ℕ, 0 ≤ α k) {t : ℝ} (ht : 0 ≤ t)
    (m : ℕ) : 1 ≤ (sFracNum α m).eval (-t) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [sFracNum_one, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, mul_neg, sub_neg_eq_add]
    linarith [mul_nonneg (hα 0) ht]
  | more m ih0 _ =>
    simp only [sFracNum_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_neg]
    have hnonneg : 0 ≤ α (m + 1) * (t * (sFracNum α m).eval (-t)) :=
      mul_nonneg (hα (m + 1)) (mul_nonneg ht (zero_le_one.trans ih0))
    linarith

/-- Positivity (`≥ 1`) of evaluated denominator continuants `(sFracDen α m).eval (-t)` for
nonnegative `α` and `t ≥ 0`. -/
theorem sFracDen_eval_neg_pos {α : ℕ → ℝ} (hα : ∀ k : ℕ, 0 ≤ α k) {t : ℝ} (ht : 0 ≤ t)
    (m : ℕ) : 1 ≤ (sFracDen α m).eval (-t) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 _ =>
    simp only [sFracDen_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_neg]
    have hnonneg : 0 ≤ α (m + 1) * (t * (sFracDen α m).eval (-t)) :=
      mul_nonneg (hα (m + 1)) (mul_nonneg ht (zero_le_one.trans ih0))
    linarith

/-- Alternating consecutive difference of evaluated Stieltjes continued-fraction convergents at
`X = -t`. -/
theorem sFracDen_div_sFracNum_sub {α : ℕ → ℝ} (hα : ∀ k : ℕ, 0 ≤ α k) {t : ℝ} (ht : 0 ≤ t)
    (m : ℕ) :
    (sFracDen α m).eval (-t) / (sFracNum α m).eval (-t) -
        (sFracDen α (m + 1)).eval (-t) / (sFracNum α (m + 1)).eval (-t) =
      (-1 : ℝ) ^ m * (∏ k ∈ Finset.range (m + 1), α k) * t ^ (m + 1) /
        ((sFracNum α m).eval (-t) * (sFracNum α (m + 1)).eval (-t)) := by
  have hp0 : (sFracNum α m).eval (-t) ≠ 0 :=
    (zero_lt_one.trans_le (sFracNum_eval_neg_pos hα ht m)).ne'
  have hp1 : (sFracNum α (m + 1)).eval (-t) ≠ 0 :=
    (zero_lt_one.trans_le (sFracNum_eval_neg_pos hα ht (m + 1))).ne'
  have hdet := congrArg (Polynomial.eval (-t)) (sFracNum_succ_mul_sFracDen_sub α m)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_prod,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hdet
  have hpow : (-t) ^ (m + 1) = -((-1 : ℝ) ^ m * t ^ (m + 1)) := by
    rw [neg_pow, pow_succ']
    ring
  have hlhs : (sFracDen α m).eval (-t) * (sFracNum α (m + 1)).eval (-t) -
      (sFracNum α m).eval (-t) * (sFracDen α (m + 1)).eval (-t) =
      (-1 : ℝ) ^ m * (∏ k ∈ Finset.range (m + 1), α k) * t ^ (m + 1) := by
    calc
      (sFracDen α m).eval (-t) * (sFracNum α (m + 1)).eval (-t) -
          (sFracNum α m).eval (-t) * (sFracDen α (m + 1)).eval (-t)
        = (sFracNum α (m + 1)).eval (-t) * (sFracDen α m).eval (-t) -
            (sFracNum α m).eval (-t) * (sFracDen α (m + 1)).eval (-t) := by ring
      _ = (-∏ x ∈ Finset.range (m + 1), α x) * (-t) ^ (m + 1) := hdet
      _ = (-1 : ℝ) ^ m * (∏ k ∈ Finset.range (m + 1), α k) * t ^ (m + 1) := by
            rw [hpow]; ring
  rw [div_sub_div _ _ hp0 hp1, hlhs]

end PowerSeries

end EvaluatedContinuants

section MarkovStieltjesInequalities

open MeasureTheory PowerSeries PaperLib.PowerSeries

private lemma representsStieltjesMoment_ae_nonneg_msi {ρ : Measure ℝ} {b : ℕ → ℝ}
    (hρ : RepresentsStieltjesMoment ρ b) : ∀ᵐ x ∂ρ, (0 : ℝ) ≤ x := by
  rw [ae_iff]
  convert hρ.measure_Iio_zero using 2
  ext x
  simp

/-- Integrability of `x ↦ (1 + t * x)⁻¹` (`t ≥ 0`) with respect to any finite Borel measure
representing a Stieltjes moment sequence on `[0, ∞)`. -/
theorem MeasureTheory.integrable_inv_one_add_mul {ρ : Measure ℝ} {b : ℕ → ℝ}
    (hρ : RepresentsStieltjesMoment ρ b) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : ℝ ↦ (1 + t * x)⁻¹) ρ := by
  have := hρ.isFiniteMeasure
  refine Integrable.of_bound
    ((measurable_const.add (measurable_const.mul measurable_id)).inv.aestronglyMeasurable) 1 ?_
  filter_upwards [representsStieltjesMoment_ae_nonneg_msi hρ] with x hx
  have h1 : (1 : ℝ) ≤ 1 + t * x := by linarith [mul_nonneg ht hx]
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h1))]
  exact inv_le_one_of_one_le₀ h1

private noncomputable def evalQuotPoly (t : ℝ) (d : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.C (P.coeff j * (-t) ^ j) *
      ∑ i ∈ Finset.range (d - j), Polynomial.C ((-t) ^ i) * Polynomial.X ^ i

private lemma natDegree_sum_lt_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) {d : ℕ}
    (hd : 0 < d) (hf : ∀ x ∈ s, (f x).natDegree < d) :
    (∑ x ∈ s, f x).natDegree < d := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hd
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (hf x (Finset.mem_insert_self x s))
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)))

private lemma natDegree_evalQuotPoly_lt {t : ℝ} {d : ℕ} (hd : 1 ≤ d) (P : ℝ[X]) :
    (evalQuotPoly t d P).natDegree < d := by
  refine natDegree_sum_lt_of_forall _ _ hd fun j _ ↦ ?_
  refine (Polynomial.natDegree_mul_le).trans_lt ?_
  have hC : (Polynomial.C (P.coeff j * (-t) ^ j)).natDegree = 0 := Polynomial.natDegree_C _
  rw [hC, zero_add]
  refine natDegree_sum_lt_of_forall _ _ hd fun i hi ↦ ?_
  have hij : i < d - j := Finset.mem_range.mp hi
  refine (Polynomial.natDegree_mul_le).trans_lt ?_
  have hCi : (Polynomial.C ((-t) ^ i)).natDegree = 0 := Polynomial.natDegree_C _
  rw [hCi, zero_add]
  exact (Polynomial.natDegree_X_pow_le i).trans_lt (by omega)

private lemma mul_evalQuotPoly_eq (t : ℝ) {d : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ d) :
    (1 + Polynomial.C t * Polynomial.X) * evalQuotPoly t d P =
      Polynomial.C (P.eval (-t)) - Polynomial.C ((-t) ^ d) * Polynomial.recipPoly d P := by
  rw [evalQuotPoly, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      (1 + Polynomial.C t * Polynomial.X) *
          (Polynomial.C (P.coeff j * (-t) ^ j) *
            ∑ i ∈ Finset.range (d - j), Polynomial.C ((-t) ^ i) * Polynomial.X ^ i) =
        Polynomial.C (P.coeff j * (-t) ^ j) -
          Polynomial.C ((-t) ^ d) * (Polynomial.C (P.coeff j) * Polynomial.X ^ (d - j)) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    let U : ℝ[X] := Polynomial.C (-t) * Polynomial.X
    have h1U : 1 + Polynomial.C t * Polynomial.X = 1 - U := by
      simp [U, Polynomial.C_neg, sub_eq_add_neg]
    have hgeom : (1 - U) * ∑ i ∈ Finset.range (d - j), U ^ i = 1 - U ^ (d - j) := by
      rw [mul_comm]
      exact geom_sum_mul_neg U (d - j)
    have hUsum : ∑ i ∈ Finset.range (d - j), Polynomial.C ((-t) ^ i) * Polynomial.X ^ i =
        ∑ i ∈ Finset.range (d - j), U ^ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [U]
      rw [mul_pow, ← map_pow]
    rw [hUsum, mul_left_comm, h1U, hgeom]
    have hpow : Polynomial.C (P.coeff j * (-t) ^ j) * U ^ (d - j) =
        Polynomial.C ((-t) ^ d) * (Polynomial.C (P.coeff j) * Polynomial.X ^ (d - j)) := by
      dsimp only [U]
      rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
      have hc_eq : P.coeff j * (-t) ^ j * (-t) ^ (d - j) = (-t) ^ d * P.coeff j := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hjd, mul_comm]
      rw [hc_eq, map_mul, mul_assoc]
    rw [mul_sub, mul_one, hpow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Polynomial.recipPoly_def, ← map_sum]
  congr 2
  rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]

private lemma momentLinearMap_trunc_sum {b : ℕ → ℝ} {P Q : ℝ[X]} {t : ℝ} {k M : ℕ}
    (hkM : k ≤ M) (hQdeg : Q.natDegree ≤ k)
    (hmatch : ∀ s ≤ M, ∑ j ∈ Finset.range (s + 1), P.coeff j * b (s - j) = Q.coeff s) :
    ∑ j ∈ Finset.range (k + 1),
        P.coeff j * (-t) ^ j * ∑ i ∈ Finset.range (k + 1 - j), (-t) ^ i * b i =
      Q.eval (-t) := by
  let S : Finset (Σ _j : ℕ, ℕ) :=
    Finset.sigma (Finset.range (k + 1)) fun j ↦ Finset.range (k + 1 - j)
  let T : Finset (Σ _s : ℕ, ℕ) :=
    Finset.sigma (Finset.range (k + 1)) fun s ↦ Finset.range (s + 1)
  have hrewrite : ∑ j ∈ Finset.range (k + 1),
        P.coeff j * (-t) ^ j * ∑ i ∈ Finset.range (k + 1 - j), (-t) ^ i * b i =
      ∑ x ∈ S, P.coeff x.1 * b x.2 * (-t) ^ (x.1 + x.2) := by
    have hinner : ∑ j ∈ Finset.range (k + 1),
          P.coeff j * (-t) ^ j * ∑ i ∈ Finset.range (k + 1 - j), (-t) ^ i * b i =
        ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1 - j),
          P.coeff j * b i * (-t) ^ (j + i) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_add]
      ring
    rw [hinner]
    dsimp only [S]
    rw [Finset.sum_sigma' (Finset.range (k + 1)) (fun j ↦ Finset.range (k + 1 - j))
      (fun j i ↦ P.coeff j * b i * (-t) ^ (j + i))]
  have hbij : ∑ x ∈ S, P.coeff x.1 * b x.2 * (-t) ^ (x.1 + x.2) =
      ∑ y ∈ T, P.coeff y.2 * b (y.1 - y.2) * (-t) ^ y.1 := by
    refine Finset.sum_bij (s := S) (t := T)
      (fun x _ ↦ ⟨x.1 + x.2, x.1⟩)
      (fun x hx ↦ by
        simp only [S, T, Finset.mem_sigma, Finset.mem_range] at hx ⊢
        omega)
      (fun x₁ _ x₂ _ h ↦ by
        rcases x₁ with ⟨a₁, b₁⟩
        rcases x₂ with ⟨a₂, b₂⟩
        simp only [Sigma.mk.inj_iff] at h
        obtain ⟨hs, hq⟩ := h
        have ha : a₁ = a₂ := eq_of_heq hq
        have hb : b₁ = b₂ := by omega
        subst ha hb
        rfl)
      (fun y hy ↦ by
        rcases y with ⟨s, j⟩
        simp only [T, Finset.mem_sigma, Finset.mem_range] at hy
        refine ⟨⟨j, s - j⟩, ?_, ?_⟩
        · simp only [S, Finset.mem_sigma, Finset.mem_range]
          omega
        · exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl))
      (fun x _ ↦ by dsimp only; rw [Nat.add_sub_cancel_left])
  rw [hrewrite, hbij]
  dsimp only [T]
  rw [← Finset.sum_sigma' (Finset.range (k + 1)) (fun s ↦ Finset.range (s + 1))
    (fun s j ↦ P.coeff j * b (s - j) * (-t) ^ s)]
  have hsum_match : ∑ s ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.range (s + 1), P.coeff j * b (s - j) * (-t) ^ s =
      ∑ s ∈ Finset.range (k + 1), Q.coeff s * (-t) ^ s := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsM : s ≤ M := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)).trans hkM
    rw [← Finset.sum_mul, hmatch s hsM]
  rw [hsum_match, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQdeg)]

private lemma momentLinearMap_evalQuotPoly_eq {b : ℕ → ℝ} {P Q : ℝ[X]} {t : ℝ} {k M : ℕ}
    (hkM : k ≤ M) (hQdeg : Q.natDegree ≤ k)
    (hmatch : ∀ s ≤ M, ∑ j ∈ Finset.range (s + 1), P.coeff j * b (s - j) = Q.coeff s) :
    momentLinearMap b (evalQuotPoly t (k + 1) P) = Q.eval (-t) := by
  rw [evalQuotPoly, map_sum, Finset.sum_range_succ]
  have hlast : momentLinearMap b (Polynomial.C (P.coeff (k + 1) * (-t) ^ (k + 1)) *
      ∑ i ∈ Finset.range (k + 1 - (k + 1)), Polynomial.C ((-t) ^ i) * Polynomial.X ^ i) = 0 := by
    simp
  rw [hlast, add_zero]
  have hsum : ∑ j ∈ Finset.range (k + 1), momentLinearMap b (Polynomial.C (P.coeff j * (-t) ^ j) *
        ∑ i ∈ Finset.range (k + 1 - j), Polynomial.C ((-t) ^ i) * Polynomial.X ^ i) =
      ∑ j ∈ Finset.range (k + 1),
        P.coeff j * (-t) ^ j * ∑ i ∈ Finset.range (k + 1 - j), (-t) ^ i * b i := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← Polynomial.C_mul, ← Polynomial.smul_eq_C_mul, map_smul,
      momentLinearMap_X_pow, smul_eq_mul]
    ring
  rw [hsum]
  exact momentLinearMap_trunc_sum hkM hQdeg hmatch

private lemma momentLinearMap_sub_X_mul_evalQuotPoly_eq {b : ℕ → ℝ} {P Q : ℝ[X]} {t : ℝ}
    {k M : ℕ} (hkM : k ≤ M) (hPdeg : P.natDegree ≤ k) (hQdeg : Q.natDegree ≤ k)
    (hmatch : ∀ s ≤ M, ∑ j ∈ Finset.range (s + 1), P.coeff j * b (s - j) = Q.coeff s) :
    momentLinearMap b (Polynomial.C (P.eval (-t)) -
        Polynomial.C t * Polynomial.X * evalQuotPoly t k P) =
      Q.eval (-t) := by
  rw [map_sub, ← mul_one (Polynomial.C (P.eval (-t))), ← pow_zero (Polynomial.X : ℝ[X]),
    ← Polynomial.smul_eq_C_mul, map_smul, momentLinearMap_X_pow, smul_eq_mul,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPdeg), Finset.sum_mul,
    evalQuotPoly, Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib]
  have hsum : ∑ j ∈ Finset.range (k + 1), (P.coeff j * (-t) ^ j * b 0 -
        momentLinearMap b (Polynomial.C t * Polynomial.X *
          (Polynomial.C (P.coeff j * (-t) ^ j) *
            ∑ i ∈ Finset.range (k - j), Polynomial.C ((-t) ^ i) * Polynomial.X ^ i))) =
      ∑ j ∈ Finset.range (k + 1),
        P.coeff j * (-t) ^ j * ∑ i ∈ Finset.range (k + 1 - j), (-t) ^ i * b i := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : momentLinearMap b (Polynomial.C t * Polynomial.X *
          (Polynomial.C (P.coeff j * (-t) ^ j) *
            ∑ i ∈ Finset.range (k - j), Polynomial.C ((-t) ^ i) * Polynomial.X ^ i)) =
        P.coeff j * (-t) ^ j *
          ∑ i ∈ Finset.range (k - j), -((-t) ^ (i + 1) * b (i + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : Polynomial.C t * Polynomial.X *
            (Polynomial.C (P.coeff j * (-t) ^ j) *
              (Polynomial.C ((-t) ^ i) * Polynomial.X ^ i)) =
          (t * (P.coeff j * (-t) ^ j * (-t) ^ i)) • Polynomial.X ^ (i + 1) := by
        rw [Polynomial.smul_eq_C_mul, pow_succ']
        simp only [Polynomial.C_mul]
        ring
      rw [hterm, map_smul, momentLinearMap_X_pow, smul_eq_mul, pow_succ']
      ring
    rw [h1, Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add,
      show k + 1 - j = k - j + 1 by omega, Finset.sum_range_succ', mul_add, pow_zero, one_mul,
      add_comm]
  rw [hsum]
  exact momentLinearMap_trunc_sum hkM hQdeg hmatch

private lemma sFraction_mul_sFracNum_coeff_match {α b : ℕ → ℝ}
    (hmk : mk b = sFraction α) (M s : ℕ) (hs : s ≤ M) :
    ∑ j ∈ Finset.range (s + 1), (sFracNum α M).coeff j * b (s - j) =
      (sFracDen α M).coeff s := by
  have hc := coeff_stieltjesUnit_mul_sFracNum_sub_sFracDen_eq_zero α hs
  rw [map_sub, sub_eq_zero, stieltjesUnit_eq_sFraction, ← hmk, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Polynomial.coeff_coe] at hc
  rw [← hc]
  have hswap : ∑ x ∈ Finset.range (s + 1), coeff x (mk b) *
        coeff (s - x) (sFracNum α M : ℝ⟦X⟧) =
      ∑ j ∈ Finset.range (s + 1), coeff j (sFracNum α M : ℝ⟦X⟧) *
        coeff (s - j) (mk b) :=
    Finset.sum_bij (fun x _ ↦ s - x)
      (fun x hx ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        have h1 := Finset.mem_range.mp hx₁
        have h2 := Finset.mem_range.mp hx₂
        omega)
      (fun y hy ↦ ⟨s - y, Finset.mem_range.mpr (by have := Finset.mem_range.mp hy; omega), by
        have := Finset.mem_range.mp hy; omega⟩)
      (fun x hx ↦ by
        have := Finset.mem_range.mp hx
        rw [Nat.sub_sub_self (by omega), mul_comm])
  rw [hswap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coeff_coe, coeff_mk]

private lemma single_neg_mul_poly_coeff_zero {Q : ℝ[X]} {M : ℕ} (hQdeg : Q.natDegree < M)
    {d : ℕ} {t : ℕ} (hne : ∀ j < M, -(d : ℤ) + (j : ℤ) ≠ (t : ℤ)) :
    (HahnSeries.single (-(d : ℤ)) (1 : ℝ) * ((Q : ℝ⟦X⟧) : LaurentSeries ℝ)).coeff
        (t : ℤ) = 0 := by
  rw [Polynomial.as_sum_range_C_mul_X_pow' Q hQdeg]
  have hcoe : ((∑ j ∈ Finset.range M,
      Polynomial.C (Q.coeff j) * Polynomial.X ^ j : ℝ[X]) : ℝ⟦X⟧) =
      ∑ j ∈ Finset.range M, C (Q.coeff j) * X ^ j := by
    change (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  rw [hcoe]
  clear hcoe
  suffices hfin : ∀ s : Finset ℕ, (∀ j ∈ s, j < M) →
      (HahnSeries.single (-(d : ℤ)) (1 : ℝ) *
        ((∑ j ∈ s, C (Q.coeff j) * X ^ j : ℝ⟦X⟧) : LaurentSeries ℝ)).coeff (t : ℤ) = 0 by
    exact hfin (Finset.range M) fun j hj ↦ Finset.mem_range.mp hj
  intro s hs
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, PowerSeries.coe_add, mul_add, HahnSeries.coeff_add,
      ih (fun u hu ↦ hs u (Finset.mem_insert_of_mem hu)), add_zero, PowerSeries.coe_mul,
      PowerSeries.coe_C, PowerSeries.coe_pow, PowerSeries.coe_X, HahnSeries.single_pow,
      one_pow, nsmul_eq_mul, mul_one, ← mul_assoc,
      mul_comm (HahnSeries.single _ (1 : ℝ)) (HahnSeries.C _), mul_assoc,
      HahnSeries.single_mul_single, one_mul, HahnSeries.C_apply, HahnSeries.single_mul_single,
      HahnSeries.coeff_single]
    split_ifs with heq
    · exfalso
      apply hne j (hs j (Finset.mem_insert_self j s))
      omega
    · rfl

private lemma sFracOrthogOdd_orthog {b α : ℕ → ℝ} (hmk : mk b = sFraction α) (k : ℕ)
    {q : ℝ[X]} (hq : q.natDegree ≤ k) :
    momentLinearMap b (sFracOrthogOdd (fun j ↦ match j with | 0 => 1 | j' + 1 => α j') (k + 1) *
      q) = 0 := by
  let c : ℕ → ℝ := fun j ↦ match j with | 0 => 1 | j' + 1 => α j'
  have hshift_c : (fun j ↦ c (j + 1)) = α := rfl
  let P : ℝ[X] := sFracNum α (2 * k + 1)
  let Q : ℝ[X] := sFracDen α (2 * k + 1)
  have hPdeg : P.natDegree ≤ k + 1 := (natDegree_sFracNum_le α (2 * k + 1)).trans (by omega)
  have hQdeg : Q.natDegree < k + 1 := (natDegree_sFracDen_le α (2 * k + 1)).trans_lt (by omega)
  have heval := Polynomial.evalAtInf_recipPoly_eq hPdeg
  have hp : ∀ m < k + 1,
      ((mk b : LaurentSeries ℝ) * PaperLib.Polynomial.evalAtInf (sFracOrthogOdd c (k + 1))).coeff
        ((0 + m : ℕ) : ℤ) = 0 := fun m hm ↦ by
    rw [sFracOrthogOdd_succ, hshift_c]
    change ((mk b : LaurentSeries ℝ) * evalAtInf (Polynomial.recipPoly (k + 1) P)).coeff
      ((0 + m : ℕ) : ℤ) = 0
    rw [heval, ← mul_assoc, mul_comm (mk b : LaurentSeries ℝ) (HahnSeries.single _ _), mul_assoc,
      ← PowerSeries.coe_mul]
    let E : ℝ⟦X⟧ := stieltjesUnit α * (P : ℝ⟦X⟧) - (Q : ℝ⟦X⟧)
    have hmul : mk b * (P : ℝ⟦X⟧) = E + (Q : ℝ⟦X⟧) := by
      dsimp only [E]
      rw [stieltjesUnit_eq_sFraction, ← hmk]
      ring
    rw [hmul, PowerSeries.coe_add, mul_add, HahnSeries.coeff_add]
    have hE0 : (HahnSeries.single (-((k + 1 : ℕ) : ℤ)) (1 : ℝ) * (E : LaurentSeries ℝ)).coeff
        ((0 + m : ℕ) : ℤ) = 0 := by
      have hc := HahnSeries.coeff_mul_single_add (x := (E : LaurentSeries ℝ)) (r := (1 : ℝ))
        (a := ((k + 1 + m : ℕ) : ℤ)) (b := -((k + 1 : ℕ) : ℤ))
      rw [show ((k + 1 + m : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ) = ((0 + m : ℕ) : ℤ) by omega,
        mul_one] at hc
      rw [mul_comm, hc, HahnSeries.ofPowerSeries_apply_coeff]
      exact coeff_stieltjesUnit_mul_sFracNum_sub_sFracDen_eq_zero α (by omega)
    have hQ0 : (HahnSeries.single (-((k + 1 : ℕ) : ℤ)) (1 : ℝ) *
        ((Q : ℝ⟦X⟧) : LaurentSeries ℝ)).coeff ((0 + m : ℕ) : ℤ) = 0 :=
      single_neg_mul_poly_coeff_zero hQdeg fun j hj ↦ by omega
    rw [hE0, hQ0, add_zero]
  have h0 := shiftedMomentFunctional_mul_eq_zero_of_coeff_lt (mk b) 0 (i := k + 1) hp
    (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq)))
  have hG_eq : shiftedMomentFunctional (mk b) 0 = momentLinearMap b := by
    rw [shiftedMomentFunctional_zero_eq, PaperLib.Polynomial.seriesFunctional_def,
      PaperLib.Polynomial.linearMap_ext_X_pow]
    intro n
    rw [PaperLib.Polynomial.momentFunctional_X_pow, momentLinearMap_X_pow, coeff_mk]
  rwa [hG_eq] at h0

private lemma sFracOrthogEven_orthog {b α : ℕ → ℝ} (hmk : mk b = sFraction α) {k : ℕ}
    {q : ℝ[X]} (hq : q.natDegree < k) :
    momentLinearMap b (Polynomial.X * sFracOrthogEven
        (fun j ↦ match j with | 0 => 1 | j' + 1 => α j') k * q) = 0 := by
  let c : ℕ → ℝ := fun j ↦ match j with | 0 => 1 | j' + 1 => α j'
  have hshift_c : (fun j ↦ c (j + 1)) = α := rfl
  let P : ℝ[X] := sFracNum α (2 * k)
  let Q : ℝ[X] := sFracDen α (2 * k)
  have hPdeg : P.natDegree ≤ k := (natDegree_sFracNum_le α (2 * k)).trans (by omega)
  have hQdeg : Q.natDegree < k + 1 := (natDegree_sFracDen_le α (2 * k)).trans_lt (by omega)
  have heval := Polynomial.evalAtInf_recipPoly_eq hPdeg
  have hp : ∀ m < k,
      ((mk b : LaurentSeries ℝ) * PaperLib.Polynomial.evalAtInf (sFracOrthogEven c k)).coeff
        ((1 + m : ℕ) : ℤ) = 0 := fun m hm ↦ by
    rw [sFracOrthogEven_def, hshift_c]
    change ((mk b : LaurentSeries ℝ) * evalAtInf (Polynomial.recipPoly k P)).coeff
      ((1 + m : ℕ) : ℤ) = 0
    rw [heval, ← mul_assoc, mul_comm (mk b : LaurentSeries ℝ) (HahnSeries.single _ _), mul_assoc,
      ← PowerSeries.coe_mul]
    let E : ℝ⟦X⟧ := stieltjesUnit α * (P : ℝ⟦X⟧) - (Q : ℝ⟦X⟧)
    have hmul : mk b * (P : ℝ⟦X⟧) = E + (Q : ℝ⟦X⟧) := by
      dsimp only [E]
      rw [stieltjesUnit_eq_sFraction, ← hmk]
      ring
    rw [hmul, PowerSeries.coe_add, mul_add, HahnSeries.coeff_add]
    have hE0 : (HahnSeries.single (-(k : ℤ)) (1 : ℝ) * (E : LaurentSeries ℝ)).coeff
        ((1 + m : ℕ) : ℤ) = 0 := by
      have hc := HahnSeries.coeff_mul_single_add (x := (E : LaurentSeries ℝ)) (r := (1 : ℝ))
        (a := ((k + 1 + m : ℕ) : ℤ)) (b := -(k : ℤ))
      rw [show ((k + 1 + m : ℕ) : ℤ) + -(k : ℤ) = ((1 + m : ℕ) : ℤ) by omega,
        mul_one] at hc
      rw [mul_comm, hc, HahnSeries.ofPowerSeries_apply_coeff]
      exact coeff_stieltjesUnit_mul_sFracNum_sub_sFracDen_eq_zero α (by omega)
    have hQ0 : (HahnSeries.single (-(k : ℤ)) (1 : ℝ) *
        ((Q : ℝ⟦X⟧) : LaurentSeries ℝ)).coeff ((1 + m : ℕ) : ℤ) = 0 :=
      single_neg_mul_poly_coeff_zero hQdeg fun j hj ↦ by omega
    rw [hE0, hQ0, add_zero]
  have h1 := shiftedMomentFunctional_mul_eq_zero_of_coeff_lt (mk b) 1 (i := k) hp
    (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hq))
  have hG_eq : shiftedMomentFunctional (mk b) 1 =
      (momentLinearMap b).comp (LinearMap.mulLeft ℝ Polynomial.X) := by
    rw [PaperLib.Polynomial.linearMap_ext_X_pow]
    intro n
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      shiftedMomentFunctional_X_pow, coeff_mk, ← pow_succ', momentLinearMap_X_pow]
    congr 1
    omega
  rw [hG_eq, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc] at h1
  exact h1

/-- **Markov–Stieltjes lower inequality**: for `t > 0` and any `k : ℕ`,
`q_{2k+1}(t) / p_{2k+1}(t) ≤ ∫ (1 + t * x)⁻¹ dρ(x)`. -/
theorem MeasureTheory.sFracDen_div_sFracNum_le_integral_inv_one_add {ρ : Measure ℝ}
    {b α : ℕ → ℝ} (hρ : RepresentsStieltjesMoment ρ b) (hα : ∀ k : ℕ, 0 ≤ α k)
    (hmk : mk b = sFraction α) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (sFracDen α (2 * k + 1)).eval (-t) / (sFracNum α (2 * k + 1)).eval (-t) ≤
      ∫ x : ℝ, (1 + t * x)⁻¹ ∂ρ := by
  let P : ℝ[X] := sFracNum α (2 * k + 1)
  let Q : ℝ[X] := sFracDen α (2 * k + 1)
  let p : ℝ := P.eval (-t)
  let q : ℝ := Q.eval (-t)
  have hp_pos : 0 < p := zero_lt_one.trans_le (sFracNum_eval_neg_pos hα ht.le (2 * k + 1))
  let c : ℕ → ℝ := fun j ↦ match j with | 0 => 1 | j' + 1 => α j'
  let S : ℝ[X] := sFracOrthogOdd c (k + 1)
  let R : ℝ[X] := evalQuotPoly t (k + 1) P
  have hPdeg : P.natDegree ≤ k + 1 := (natDegree_sFracNum_le α (2 * k + 1)).trans (by omega)
  have hQdeg : Q.natDegree ≤ k := (natDegree_sFracDen_le α (2 * k + 1)).trans (by omega)
  have hRdeg : R.natDegree ≤ k := Nat.lt_succ_iff.mp (natDegree_evalQuotPoly_lt (by omega) P)
  have hS_eq : S = Polynomial.recipPoly (k + 1) P := sFracOrthogOdd_succ c k
  have hdiv : (1 + Polynomial.C t * Polynomial.X) * R =
      Polynomial.C p - Polynomial.C ((-t) ^ (k + 1)) * S := by
    rw [hS_eq]
    exact mul_evalQuotPoly_eq t hPdeg
  let U : ℝ[X] := Polynomial.C p⁻¹ * R +
    Polynomial.C (p⁻¹ ^ 2 * (-t) ^ (k + 1)) * (S * R)
  have hU_id : (1 + Polynomial.C t * Polynomial.X) * U =
      1 - (Polynomial.C (p⁻¹ * (-t) ^ (k + 1)) * S) ^ 2 := by
    calc
      (1 + Polynomial.C t * Polynomial.X) * U
        = Polynomial.C p⁻¹ * ((1 + Polynomial.C t * Polynomial.X) * R) +
            Polynomial.C (p⁻¹ ^ 2) * (((1 + Polynomial.C t * Polynomial.X) * R) *
              (Polynomial.C ((-t) ^ (k + 1)) * S)) := by
          dsimp only [U]
          rw [map_mul]
          ring
      _ = Polynomial.C p⁻¹ * (Polynomial.C p - Polynomial.C ((-t) ^ (k + 1)) * S) +
            Polynomial.C (p⁻¹ ^ 2) * ((Polynomial.C p - Polynomial.C ((-t) ^ (k + 1)) * S) *
              (Polynomial.C ((-t) ^ (k + 1)) * S)) := by rw [hdiv]
      _ = (Polynomial.C p⁻¹ * Polynomial.C p) -
            Polynomial.C p⁻¹ * (Polynomial.C ((-t) ^ (k + 1)) * S) +
            (Polynomial.C p⁻¹ * Polynomial.C p) * Polynomial.C p⁻¹ *
              (Polynomial.C ((-t) ^ (k + 1)) * S) -
            (Polynomial.C p⁻¹ * Polynomial.C ((-t) ^ (k + 1)) * S) ^ 2 := by
          rw [map_pow Polynomial.C p⁻¹ 2]
          ring
      _ = 1 - (Polynomial.C (p⁻¹ * (-t) ^ (k + 1)) * S) ^ 2 := by
          have hpp : Polynomial.C p⁻¹ * Polynomial.C p = (1 : ℝ[X]) := by
            rw [← map_mul, inv_mul_cancel₀ hp_pos.ne', map_one]
          rw [hpp, map_mul Polynomial.C p⁻¹ ((-t) ^ (k + 1))]
          ring
  have hle_ae : ∀ᵐ x ∂ρ, U.eval x ≤ (1 + t * x)⁻¹ := by
    filter_upwards [representsStieltjesMoment_ae_nonneg_msi hρ] with x hx
    have hpos : 0 < 1 + t * x := by linarith [mul_nonneg ht.le hx]
    have hev := congrArg (Polynomial.eval x) hU_id
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow] at hev
    rw [← one_div, le_div_iff₀ hpos, mul_comm, hev]
    nlinarith [sq_nonneg (p⁻¹ * (-t) ^ (k + 1) * S.eval x)]
  have hint_U : Integrable (fun x : ℝ ↦ U.eval x) ρ :=
    hρ.representsHamburgerMoment.integrable_eval U
  have hint_inv : Integrable (fun x : ℝ ↦ (1 + t * x)⁻¹) ρ :=
    integrable_inv_one_add_mul hρ ht.le
  have hint_le : ∫ x : ℝ, U.eval x ∂ρ ≤ ∫ x : ℝ, (1 + t * x)⁻¹ ∂ρ :=
    integral_mono_ae hint_U hint_inv hle_ae
  have heq_moment : ∫ x : ℝ, U.eval x ∂ρ = q / p := by
    rw [hρ.representsHamburgerMoment.integral_eval_eq U]
    dsimp only [U]
    rw [map_add, ← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, sFracOrthogOdd_orthog hmk k hRdeg, mul_zero, add_zero,
      momentLinearMap_evalQuotPoly_eq (M := 2 * k + 1) (by omega) hQdeg
        (fun s hs ↦ sFraction_mul_sFracNum_coeff_match hmk (2 * k + 1) s hs)]
    exact (div_eq_inv_mul q p).symm
  exact heq_moment ▸ hint_le

/-- **Markov–Stieltjes upper inequality**: for `t > 0` and any `k : ℕ`,
`∫ (1 + t * x)⁻¹ dρ(x) ≤ q_{2k}(t) / p_{2k}(t)`. -/
theorem MeasureTheory.integral_inv_one_add_le_sFracDen_div_sFracNum {ρ : Measure ℝ}
    {b α : ℕ → ℝ} (hρ : RepresentsStieltjesMoment ρ b) (hα : ∀ k : ℕ, 0 ≤ α k)
    (hmk : mk b = sFraction α) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∫ x : ℝ, (1 + t * x)⁻¹ ∂ρ ≤
      (sFracDen α (2 * k)).eval (-t) / (sFracNum α (2 * k)).eval (-t) := by
  have := hρ.isFiniteMeasure
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · have hb0 : b 0 = 1 := by simpa using congrArg (coeff 0) hmk
    have hρ1 : ∫ x : ℝ, (1 : ℝ) ∂ρ = 1 := by
      simpa [hb0] using hρ.integral_pow_eq 0
    have hle1 : ∫ x : ℝ, (1 + t * x)⁻¹ ∂ρ ≤ ∫ x : ℝ, (1 : ℝ) ∂ρ := by
      refine integral_mono_ae (integrable_inv_one_add_mul hρ ht.le) (integrable_const 1) ?_
      filter_upwards [representsStieltjesMoment_ae_nonneg_msi hρ] with x hx
      have h1 : (1 : ℝ) ≤ 1 + t * x := by linarith [mul_nonneg ht.le hx]
      exact inv_le_one_of_one_le₀ h1
    simpa [hρ1] using hle1
  · let P : ℝ[X] := sFracNum α (2 * k)
    let Q : ℝ[X] := sFracDen α (2 * k)
    let p : ℝ := P.eval (-t)
    let q : ℝ := Q.eval (-t)
    have hp_pos : 0 < p := zero_lt_one.trans_le (sFracNum_eval_neg_pos hα ht.le (2 * k))
    let c : ℕ → ℝ := fun j ↦ match j with | 0 => 1 | j' + 1 => α j'
    let S : ℝ[X] := sFracOrthogEven c k
    let R : ℝ[X] := evalQuotPoly t k P
    have hPdeg : P.natDegree ≤ k := (natDegree_sFracNum_le α (2 * k)).trans (by omega)
    have hQdeg : Q.natDegree ≤ k := (natDegree_sFracDen_le α (2 * k)).trans (by omega)
    have hRdeg : R.natDegree < k := natDegree_evalQuotPoly_lt hk P
    have hS_eq : S = Polynomial.recipPoly k P := sFracOrthogEven_def c k
    have hdiv : (1 + Polynomial.C t * Polynomial.X) * R =
        Polynomial.C p - Polynomial.C ((-t) ^ k) * S := by
      rw [hS_eq]
      exact mul_evalQuotPoly_eq t hPdeg
    let U : ℝ[X] := Polynomial.C (p⁻¹ ^ 2) *
      (Polynomial.C p * (Polynomial.C p - Polynomial.C t * Polynomial.X * R) -
        Polynomial.C ((-t) ^ k * t) * (Polynomial.X * S * R))
    have hU_id : (1 + Polynomial.C t * Polynomial.X) * U =
        1 + Polynomial.C t * Polynomial.X * (Polynomial.C (p⁻¹ * (-t) ^ k) * S) ^ 2 := by
      have hSR : Polynomial.C ((-t) ^ k) * S =
          Polynomial.C p - (1 + Polynomial.C t * Polynomial.X) * R := by
        rw [hdiv]
        ring
      calc
        (1 + Polynomial.C t * Polynomial.X) * U
          = Polynomial.C (p⁻¹ ^ 2) *
              ((1 + Polynomial.C t * Polynomial.X) *
                (Polynomial.C p * (Polynomial.C p - Polynomial.C t * Polynomial.X * R)) -
                Polynomial.C t * Polynomial.X * (((1 + Polynomial.C t * Polynomial.X) * R) *
                  (Polynomial.C ((-t) ^ k) * S))) := by
            dsimp only [U]
            rw [map_mul (Polynomial.C : ℝ →+* ℝ[X]) ((-t) ^ k) t]
            ring
        _ = Polynomial.C (p⁻¹ ^ 2) *
              ((1 + Polynomial.C t * Polynomial.X) *
                (Polynomial.C p * (Polynomial.C p - Polynomial.C t * Polynomial.X * R)) -
                Polynomial.C t * Polynomial.X *
                  ((Polynomial.C p - Polynomial.C ((-t) ^ k) * S) *
                    (Polynomial.C ((-t) ^ k) * S))) := by rw [hdiv]
        _ = Polynomial.C (p⁻¹ ^ 2) *
              (Polynomial.C p ^ 2 + Polynomial.C t * Polynomial.X *
                (Polynomial.C p * (Polynomial.C p - (1 + Polynomial.C t * Polynomial.X) * R) -
                  (Polynomial.C p - Polynomial.C ((-t) ^ k) * S) *
                    (Polynomial.C ((-t) ^ k) * S))) := by ring
        _ = Polynomial.C (p⁻¹ ^ 2) *
              (Polynomial.C p ^ 2 + Polynomial.C t * Polynomial.X *
                (Polynomial.C ((-t) ^ k) * S) ^ 2) := by
            rw [← hSR]
            ring
        _ = (Polynomial.C p⁻¹ * Polynomial.C p) ^ 2 +
              Polynomial.C t * Polynomial.X * (Polynomial.C (p⁻¹ * (-t) ^ k) * S) ^ 2 := by
            simp only [map_mul, map_pow]
            ring
        _ = 1 + Polynomial.C t * Polynomial.X * (Polynomial.C (p⁻¹ * (-t) ^ k) * S) ^ 2 := by
            rw [← map_mul, inv_mul_cancel₀ hp_pos.ne', map_one, one_pow]
    have hle_ae : ∀ᵐ x ∂ρ, (1 + t * x)⁻¹ ≤ U.eval x := by
      filter_upwards [representsStieltjesMoment_ae_nonneg_msi hρ] with x hx
      have hpos : 0 < 1 + t * x := by linarith [mul_nonneg ht.le hx]
      have hev := congrArg (Polynomial.eval x) hU_id
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow] at hev
      rw [← one_div, div_le_iff₀ hpos, mul_comm, hev]
      have hnonneg : 0 ≤ t * x * (p⁻¹ * (-t) ^ k * S.eval x) ^ 2 :=
        mul_nonneg (mul_nonneg ht.le hx) (sq_nonneg _)
      linarith
    have hint_U : Integrable (fun x : ℝ ↦ U.eval x) ρ :=
      hρ.representsHamburgerMoment.integrable_eval U
    have hint_inv : Integrable (fun x : ℝ ↦ (1 + t * x)⁻¹) ρ :=
      integrable_inv_one_add_mul hρ ht.le
    have hint_le : ∫ x : ℝ, (1 + t * x)⁻¹ ∂ρ ≤ ∫ x : ℝ, U.eval x ∂ρ :=
      integral_mono_ae hint_inv hint_U hle_ae
    have heq_moment : ∫ x : ℝ, U.eval x ∂ρ = q / p := by
      rw [hρ.representsHamburgerMoment.integral_eval_eq U]
      have h1 : momentLinearMap b (Polynomial.C p - Polynomial.C t * Polynomial.X * R) = q :=
        momentLinearMap_sub_X_mul_evalQuotPoly_eq (M := 2 * k) (by omega) hPdeg hQdeg
          (fun s hs ↦ sFraction_mul_sFracNum_coeff_match hmk (2 * k) s hs)
      have h2 : momentLinearMap b (Polynomial.X * S * R) = 0 :=
        sFracOrthogEven_orthog hmk hRdeg
      dsimp only [U]
      rw [← Polynomial.smul_eq_C_mul (p⁻¹ ^ 2), map_smul, smul_eq_mul, map_sub,
        ← Polynomial.smul_eq_C_mul p, map_smul, smul_eq_mul,
        ← Polynomial.smul_eq_C_mul ((-t) ^ k * t), map_smul, smul_eq_mul, h1, h2, mul_zero,
        sub_zero]
      field_simp [hp_pos.ne']
    exact hint_le.trans_eq heq_moment

end MarkovStieltjesInequalities
