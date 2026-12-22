/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Variational Mutual Information Bounds (MINE and CLUB)

This module develops the Donsker–Varadhan / Mutual Information Neural Estimation (MINE) variational
lower bound on general measurable spaces and the Contrastive Log-Ratio Upper Bound (CLUB)
Kullback–Leibler difference identity and variational/exact upper bounds on finite product alphabets,
together with strict non-vacuity witnesses on `Bool × Bool`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `InformationTheory.mineLowerBound`: Donsker–Varadhan / MINE variational lower bound
  $\mathbb{E}_\rho[T] - \log \mathbb{E}_{\rho_1 \otimes \rho_2}[\exp T]$.
- `InformationTheory.mutualInfoSum`: discrete mutual information sum on a finite product alphabet.
- `InformationTheory.clubUpperBound`: Contrastive Log-Ratio Upper Bound (CLUB) objective
  $\mathbb{E}_{p(x, y)}[\log q(x, y)] - \mathbb{E}_{p(x) p(y)}[\log q(x, y)]$.

## Main results

- `InformationTheory.ofReal_mineLowerBound_le_mutualInfo`,
  `InformationTheory.mineLowerBound_le_toReal_mutualInfo`: MINE variational lower bounds in `ℝ≥0∞`
  and `ℝ`.
- `InformationTheory.clubUpperBound_sub_mutualInfoSum_eq_klDiv_diff`,
  `InformationTheory.mutualInfoSum_le_clubUpperBound_of_klDiv_le`,
  `InformationTheory.mutualInfoSum_le_clubUpperBound_exact`: exact CLUB KL-difference identity and
  variational/exact discrete mutual-information upper bounds.
- `InformationTheory.exists_bool_mine_and_club_witness`: strict `Bool × Bool` witnesses for MINE
  and CLUB.

## References

- M. D. Donsker and S. R. S. Varadhan, "Asymptotic evaluation of certain Markov process
  expectations for large time, II", *Communications on Pure and Applied Mathematics* **28** (1975),
  279–301, `doi:10.1002/cpa.3160280206`.
- M. I. Belghazi, A. Baratin, S. Rajeswar, S. Ozair, Y. Bengio, A. Courville, and R. D. Hjelm,
  "MINE: Mutual Information Neural Estimation", 2018, `doi:10.48550/arxiv.1801.04062`.
- P. Cheng, W. Hao, S. Dai, J. Liu, Z. Gan, and L. Carin, "CLUB: A Contrastive Log-ratio Upper
  Bound of Mutual Information", 2020, `doi:10.48550/arxiv.2006.12013`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, `ISBN 978-0-471-24195-9`, `doi:10.1002/047174882x`.
- M. J. Wainwright and M. I. Jordan, "Graphical Models, Exponential Families, and Variational
  Inference", *Foundations and Trends in Machine Learning* **1** (2008), no. 1–2, 1–305,
  `doi:10.1561/9781601981851`.
* Fangfang Liu, Wanjie Tong, Yang Yang, Zhengfen Sun, Caili Guo, *Task-Oriented Image Semantic
  Communication Based on Rate-Distortion Theory*, arXiv:2201.10929 (2022) (source licensed under
  CC BY 4.0).

## Tags

mutual information, Donsker-Varadhan, MINE, CLUB, variational bounds, Kullback-Leibler divergence
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace InformationTheory

section MineAndClub

variable {α β ιX ιY : Type*}

/-- Donsker–Varadhan / MINE variational mutual-information lower bound
`E_ρ[T] - log E_{ρ_1 ⊗ ρ_2}[exp T]`. -/
def mineLowerBound [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure (α × β))
    (T : α × β → ℝ) : ℝ :=
  (∫ z, T z ∂ρ) - Real.log (∫ z, Real.exp (T z) ∂(ρ.fst.prod ρ.snd))

/-- Definitional unfolding of `mineLowerBound`. -/
lemma mineLowerBound_def [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure (α × β))
    (T : α × β → ℝ) :
    mineLowerBound ρ T =
      (∫ z, T z ∂ρ) - Real.log (∫ z, Real.exp (T z) ∂(ρ.fst.prod ρ.snd)) := by
  unfold mineLowerBound; rfl

/-- `mineLowerBound` vanishes on the zero measure. -/
@[simp]
lemma mineLowerBound_zero [MeasurableSpace α] [MeasurableSpace β] (T : α × β → ℝ) :
    mineLowerBound (0 : Measure (α × β)) T = 0 := by
  simp [mineLowerBound_def]

/-- **MINE (Donsker–Varadhan) variational lower bound** in `ℝ≥0∞`. -/
theorem ofReal_mineLowerBound_le_mutualInfo [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (T : α × β → ℝ)
    (hT : Integrable T ρ) (hexp : Integrable (fun z ↦ Real.exp (T z)) (ρ.fst.prod ρ.snd)) :
    ENNReal.ofReal (mineLowerBound ρ T) ≤ mutualInfo ρ := by
  rw [mineLowerBound_def, mutualInfo_def]
  exact TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hT hexp

/-- **MINE (Donsker–Varadhan) variational lower bound** in `ℝ` when `mutualInfo ρ ≠ ∞`. -/
theorem mineLowerBound_le_toReal_mutualInfo [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (T : α × β → ℝ)
    (hT : Integrable T ρ) (hexp : Integrable (fun z ↦ Real.exp (T z)) (ρ.fst.prod ρ.snd))
    (hfin : mutualInfo ρ ≠ ∞) : mineLowerBound ρ T ≤ (mutualInfo ρ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).1 (ofReal_mineLowerBound_le_mutualInfo ρ T hT hexp)

/-- Discrete mutual information sum on `ιX × ιY`. -/
def mutualInfoSum [Fintype ιX] [Fintype ιY] (p : ιX × ιY → ℝ) : ℝ :=
  ∑ x : ιX, ∑ y : ιY, p (x, y) * Real.log (p (x, y) / ((∑ y', p (x, y')) * (∑ x', p (x', y))))

/-- Definitional unfolding of `mutualInfoSum`. -/
lemma mutualInfoSum_def [Fintype ιX] [Fintype ιY] (p : ιX × ιY → ℝ) :
    mutualInfoSum p = ∑ x : ιX, ∑ y : ιY,
      p (x, y) * Real.log (p (x, y) / ((∑ y', p (x, y')) * (∑ x', p (x', y)))) := by
  unfold mutualInfoSum; rfl

/-- `mutualInfoSum` vanishes on the zero weight table. -/
@[simp]
lemma mutualInfoSum_zero [Fintype ιX] [Fintype ιY] :
    mutualInfoSum (0 : ιX × ιY → ℝ) = 0 := by
  simp [mutualInfoSum_def]

/-- Contrastive Log-Ratio Upper Bound (CLUB) objective
`E_{p(x, y)}[log q(x, y)] - E_{p(x) p(y)}[log q(x, y)]`. -/
def clubUpperBound [Fintype ιX] [Fintype ιY] (p : ιX × ιY → ℝ) (q : ιX → ιY → ℝ) : ℝ :=
  (∑ x : ιX, ∑ y : ιY, p (x, y) * Real.log (q x y)) -
    (∑ x : ιX, ∑ y : ιY, (∑ y', p (x, y')) * (∑ x', p (x', y)) * Real.log (q x y))

/-- Definitional unfolding of `clubUpperBound`. -/
lemma clubUpperBound_def [Fintype ιX] [Fintype ιY] (p : ιX × ιY → ℝ) (q : ιX → ιY → ℝ) :
    clubUpperBound p q = (∑ x : ιX, ∑ y : ιY, p (x, y) * Real.log (q x y)) -
      (∑ x : ιX, ∑ y : ιY, (∑ y', p (x, y')) * (∑ x', p (x', y)) * Real.log (q x y)) := by
  unfold clubUpperBound; rfl

/-- `clubUpperBound` vanishes on the zero joint weight table. -/
@[simp]
lemma clubUpperBound_zero [Fintype ιX] [Fintype ιY] (q : ιX → ιY → ℝ) :
    clubUpperBound (0 : ιX × ιY → ℝ) q = 0 := by
  simp [clubUpperBound_def]

private lemma eq_zero_of_sum_eq_zero {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hsum : (∑ i, f i) = 0) (i : ι) : f i = 0 :=
  le_antisymm ((Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_univ i)).trans_eq hsum) (hf i)

private lemma clubUpperBound_pointwise_identity [Fintype ιX] [Fintype ιY]
    (p : ιX × ιY → ℝ) (q : ιX → ιY → ℝ) (hp₀ : ∀ z, 0 ≤ p z)
    (hq : ∀ x y, q x y = 0 → (∑ y', p (x, y')) * (∑ x', p (x', y)) = 0)
    (x : ιX) (y : ιY) :
    (p (x, y) * Real.log (q x y) -
        (∑ y', p (x, y')) * (∑ x', p (x', y)) * Real.log (q x y) -
        p (x, y) * Real.log (p (x, y) / ((∑ y', p (x, y')) * (∑ x', p (x', y))))) -
      ((∑ y', p (x, y')) * (∑ x', p (x', y)) *
          Real.log (((∑ y', p (x, y')) * (∑ x', p (x', y))) / ((∑ y', p (x, y')) * q x y)) -
        p (x, y) * Real.log (p (x, y) / ((∑ y', p (x, y')) * q x y))) =
      p (x, y) * Real.log (∑ x', p (x', y)) -
        (∑ y', p (x, y')) * (∑ x', p (x', y)) * Real.log (∑ x', p (x', y)) := by
  by_cases hx0 : (∑ y', p (x, y')) = 0
  · simp [hx0, eq_zero_of_sum_eq_zero (fun y' ↦ hp₀ (x, y')) hx0 y]
  · by_cases hy0 : (∑ x', p (x', y)) = 0
    · simp [hy0, eq_zero_of_sum_eq_zero (fun x' ↦ hp₀ (x', y)) hy0 x]
    · have hq_ne : q x y ≠ 0 := fun hq0 ↦ mul_ne_zero hx0 hy0 (hq x y hq0)
      have hx_pos : 0 < ∑ y', p (x, y') :=
        lt_of_le_of_ne (Finset.sum_nonneg fun y' _ ↦ hp₀ (x, y')) (Ne.symm hx0)
      have hy_pos : 0 < ∑ x', p (x', y) :=
        lt_of_le_of_ne (Finset.sum_nonneg fun x' _ ↦ hp₀ (x', y)) (Ne.symm hy0)
      have hdiv1 : ((∑ y', p (x, y')) * (∑ x', p (x', y))) / ((∑ y', p (x, y')) * q x y) =
          (∑ x', p (x', y)) / q x y := by field_simp
      rw [hdiv1, Real.log_div hy_pos.ne' hq_ne]
      by_cases hp0 : p (x, y) = 0
      · simp only [hp0, zero_mul, zero_div, Real.log_zero, mul_zero, sub_zero, zero_sub]
        ring
      · have hp_pos : 0 < p (x, y) := lt_of_le_of_ne (hp₀ (x, y)) (Ne.symm hp0)
        rw [Real.log_div hp_pos.ne' (mul_pos hx_pos hy_pos).ne',
          Real.log_div hp_pos.ne' (mul_ne_zero hx_pos.ne' hq_ne),
          Real.log_mul hx_pos.ne' hy_pos.ne', Real.log_mul hx_pos.ne' hq_ne]
        ring

/-- **CLUB KL-difference identity**: `clubUpperBound p q - mutualInfoSum p =
D(p_X ⊗ p_Y || p_X * q) - D(p || p_X * q)`. -/
theorem clubUpperBound_sub_mutualInfoSum_eq_klDiv_diff [Fintype ιX] [Fintype ιY]
    (p : ιX × ιY → ℝ) (q : ιX → ιY → ℝ) (hp₀ : ∀ z, 0 ≤ p z) (hp₁ : (∑ z, p z) = 1)
    (hq : ∀ x y, q x y = 0 → (∑ y', p (x, y')) * (∑ x', p (x', y)) = 0) :
    clubUpperBound p q - mutualInfoSum p =
      discreteKLDiv (fun z : ιX × ιY ↦ (∑ y', p (z.1, y')) * (∑ x', p (x', z.2)))
        (fun z : ιX × ιY ↦ (∑ y', p (z.1, y')) * q z.1 z.2) -
        discreteKLDiv p (fun z : ιX × ιY ↦ (∑ y', p (z.1, y')) * q z.1 z.2) := by
  let pX : ιX → ℝ := fun x ↦ ∑ y', p (x, y')
  let pY : ιY → ℝ := fun y ↦ ∑ x', p (x', y)
  -- Step 1: Unfold the discrete sums and reduce to the pointwise difference over `(x, y)`.
  rw [clubUpperBound_def, mutualInfoSum_def, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  change (∑ x : ιX, ∑ y : ιY, p (x, y) * Real.log (q x y)) -
      (∑ x : ιX, ∑ y : ιY, pX x * pY y * Real.log (q x y)) -
      (∑ x : ιX, ∑ y : ιY, p (x, y) * Real.log (p (x, y) / (pX x * pY y))) =
    (∑ x : ιX, ∑ y : ιY, pX x * pY y * Real.log ((pX x * pY y) / (pX x * q x y))) -
      (∑ x : ιX, ∑ y : ιY, p (x, y) * Real.log (p (x, y) / (pX x * q x y)))
  rw [← sub_eq_zero]
  simp_rw [← Finset.sum_sub_distrib]
  have hpoint_sum :
      (∑ x : ιX, ∑ y : ιY,
          ((p (x, y) * Real.log (q x y) - pX x * pY y * Real.log (q x y) -
              p (x, y) * Real.log (p (x, y) / (pX x * pY y))) -
            (pX x * pY y * Real.log ((pX x * pY y) / (pX x * q x y)) -
              p (x, y) * Real.log (p (x, y) / (pX x * q x y))))) =
        ∑ x : ιX, ∑ y : ιY, (p (x, y) * Real.log (pY y) - pX x * pY y * Real.log (pY y)) :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      clubUpperBound_pointwise_identity p q hp₀ hq x y
  rw [hpoint_sum]
  simp_rw [Finset.sum_sub_distrib]
  -- Step 2: Sum over `x` using `∑ x, p (x, y) = pY y` and `∑ x, pX x = 1` to cancel.
  have hsum_pX : (∑ x : ιX, pX x) = 1 := by simpa [pX, Fintype.sum_prod_type] using hp₁
  have h1 : (∑ x : ιX, ∑ y : ιY, p (x, y) * Real.log (pY y)) =
      ∑ y : ιY, pY y * Real.log (pY y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.sum_mul]
  have h2 : (∑ x : ιX, ∑ y : ιY, pX x * pY y * Real.log (pY y)) =
      ∑ y : ιY, pY y * Real.log (pY y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ by simp_rw [mul_assoc, ← Finset.sum_mul, hsum_pX, one_mul]
  rw [h1, h2, sub_self]

/-- **Variational CLUB upper bound**: `mutualInfoSum p ≤ clubUpperBound p q` whenever
`D(p || p_X * q) ≤ D(p_X ⊗ p_Y || p_X * q)`. -/
theorem mutualInfoSum_le_clubUpperBound_of_klDiv_le [Fintype ιX] [Fintype ιY]
    (p : ιX × ιY → ℝ) (q : ιX → ιY → ℝ) (hp₀ : ∀ z, 0 ≤ p z) (hp₁ : (∑ z, p z) = 1)
    (hq : ∀ x y, q x y = 0 → (∑ y', p (x, y')) * (∑ x', p (x', y)) = 0)
    (hkl : discreteKLDiv p (fun z : ιX × ιY ↦ (∑ y', p (z.1, y')) * q z.1 z.2) ≤
      discreteKLDiv (fun z : ιX × ιY ↦ (∑ y', p (z.1, y')) * (∑ x', p (x', z.2)))
        (fun z : ιX × ιY ↦ (∑ y', p (z.1, y')) * q z.1 z.2)) :
    mutualInfoSum p ≤ clubUpperBound p q := by
  linarith [clubUpperBound_sub_mutualInfoSum_eq_klDiv_diff p q hp₀ hp₁ hq]

/-- **Exact CLUB upper bound**: when `q x y = p (x, y) / ∑ y', p (x, y')` and
`supp(p_X ⊗ p_Y) ⊆ supp(p)`, `mutualInfoSum p ≤ clubUpperBound p q`. -/
theorem mutualInfoSum_le_clubUpperBound_exact [Fintype ιX] [Fintype ιY]
    (p : ιX × ιY → ℝ) (q : ιX → ιY → ℝ) (hp₀ : ∀ z, 0 ≤ p z) (hp₁ : (∑ z, p z) = 1)
    (hsupp : ∀ x y, p (x, y) = 0 → (∑ y', p (x, y')) * (∑ x', p (x', y)) = 0)
    (hq : ∀ x y, q x y = p (x, y) / ∑ y', p (x, y')) :
    mutualInfoSum p ≤ clubUpperBound p q := by
  have hq_supp : ∀ x y, q x y = 0 → (∑ y', p (x, y')) * (∑ x', p (x', y)) = 0 := fun x y hq0 ↦ by
    rw [hq, div_eq_zero_iff] at hq0
    rcases hq0 with hp0 | hx0
    · exact hsupp x y hp0
    · rw [hx0, zero_mul]
  have hprod_eq : (fun z : ιX × ιY ↦ (∑ y', p (z.1, y')) * q z.1 z.2) = p := by
    ext ⟨x, y⟩
    rw [hq]
    by_cases hx0 : (∑ y', p (x, y')) = 0
    · rw [hx0, zero_mul]
      exact (eq_zero_of_sum_eq_zero (fun y' ↦ hp₀ (x, y')) hx0 y).symm
    · exact mul_div_cancel₀ _ hx0
  refine mutualInfoSum_le_clubUpperBound_of_klDiv_le p q hp₀ hp₁ hq_supp ?_
  rw [hprod_eq, discreteKLDiv_self]
  refine discreteKLDiv_nonneg
    (fun z ↦ mul_nonneg (Finset.sum_nonneg fun y' _ ↦ hp₀ (z.1, y'))
      (Finset.sum_nonneg fun x' _ ↦ hp₀ (x', z.2)))
    hp₀ ?_ hp₁ (fun ⟨x, y⟩ hpxy ↦ hsupp x y hpxy)
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hsumX : (∑ x : ιX, ∑ y' : ιY, p (x, y')) = 1 := by simpa [Fintype.sum_prod_type] using hp₁
  have hsumY : (∑ y : ιY, ∑ x' : ιX, p (x', y)) = 1 := by
    rw [Finset.sum_comm]
    simpa [Fintype.sum_prod_type] using hp₁
  rw [hsumX, hsumY, mul_one]

private lemma bool_mine_integral_T :
    (∫ z, (if z.1 = z.2 then Real.log 2 else (0 : ℝ)) ∂diagonalBoolMeasure) = Real.log 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp only [smul_eq_mul, Measure.real, diagonalBoolMeasure_singleton]
  norm_num
  ring

private lemma bool_mine_integral_exp_T :
    (∫ z, Real.exp (if z.1 = z.2 then Real.log 2 else 0)
        ∂(diagonalBoolMeasure.fst.prod diagonalBoolMeasure.snd)) = 3 / 2 := by
  rw [integral_fintype Integrable.of_finite, fst_diagonalBoolMeasure, snd_diagonalBoolMeasure,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  have hprod : ∀ a b : Bool,
      (uniformBoolMeasure.prod uniformBoolMeasure).real {(a, b)} = 4⁻¹ := fun a b ↦ by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
      ← ENNReal.mul_inv (by simp) (by simp), ENNReal.toReal_inv]
    norm_num
  simp only [smul_eq_mul, hprod]
  norm_num
  rw [Real.exp_log zero_lt_two]
  norm_num

private lemma bool_club_mutualInfoSum_pos :
    0 < mutualInfoSum (fun z : Bool × Bool ↦ if z.1 = z.2 then (3 / 8 : ℝ) else 1 / 8) := by
  rw [mutualInfoSum_def]
  simp_rw [Fintype.sum_bool]
  norm_num
  have hcomb : (3 / 8 : ℝ) * Real.log (3 / 2) + (1 / 8 : ℝ) * Real.log (1 / 2) +
      ((1 / 8 : ℝ) * Real.log (1 / 2) + (3 / 8 : ℝ) * Real.log (3 / 2)) =
      (1 / 4 : ℝ) * Real.log (27 / 16) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one,
      show (27 : ℝ) = 3 ^ 3 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
      Real.log_pow, Real.log_pow]
    ring
  rw [hcomb]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Concrete non-vacuity witness on `Bool × Bool` for MINE and CLUB variational bounds. -/
theorem exists_bool_mine_and_club_witness :
    (∃ (ρ : Measure (Bool × Bool)) (T : Bool × Bool → ℝ),
      IsProbabilityMeasure ρ ∧ Integrable T ρ ∧
        Integrable (fun z ↦ Real.exp (T z)) (ρ.fst.prod ρ.snd) ∧
        0 < mineLowerBound ρ T ∧ mineLowerBound ρ T ≤ (mutualInfo ρ).toReal) ∧
    (∃ (p : Bool × Bool → ℝ) (q : Bool → Bool → ℝ),
      (∀ z, 0 ≤ p z) ∧ (∑ z, p z) = 1 ∧
        0 < mutualInfoSum p ∧ mutualInfoSum p ≤ clubUpperBound p q) := by
  let T : Bool × Bool → ℝ := fun z ↦ if z.1 = z.2 then Real.log 2 else 0
  let p : Bool × Bool → ℝ := fun z ↦ if z.1 = z.2 then 3 / 8 else 1 / 8
  let q : Bool → Bool → ℝ := fun x y ↦ p (x, y) / ∑ y', p (x, y')
  have hp₀ : ∀ z, 0 ≤ p z := fun z ↦ by dsimp only [p]; split_ifs <;> norm_num
  have hp₁ : (∑ z, p z) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    dsimp only [p]
    norm_num
  refine ⟨⟨diagonalBoolMeasure, T, inferInstance, Integrable.of_finite, Integrable.of_finite, ?_,
      mineLowerBound_le_toReal_mutualInfo diagonalBoolMeasure T Integrable.of_finite
        Integrable.of_finite (by rw [mutualInfo_diagonalBoolMeasure]; exact ENNReal.ofReal_ne_top)⟩,
    ⟨p, q, hp₀, hp₁, bool_club_mutualInfoSum_pos, ?_⟩⟩
  · -- Step 1: Evaluate the MINE objective on `diagonalBoolMeasure` to get `log (4 / 3) > 0`.
    rw [mineLowerBound_def, bool_mine_integral_T, bool_mine_integral_exp_T,
      ← Real.log_div zero_lt_two.ne' (by norm_num)]
    exact Real.log_pos (by norm_num)
  · -- Step 2: Apply the exact CLUB bound to the asymmetric binary joint table `p`.
    exact mutualInfoSum_le_clubUpperBound_exact p q hp₀ hp₁
      (fun x y hxy ↦ by dsimp only [p] at hxy; split_ifs at hxy <;> norm_num at hxy)
      (fun _ _ ↦ rfl)

end MineAndClub

end InformationTheory

end
