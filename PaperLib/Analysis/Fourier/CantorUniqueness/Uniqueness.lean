module

public import PaperLib.Analysis.Fourier.CantorUniqueness.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import PaperLib.Analysis.Calculus.SymmetricDeriv.Convexity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Riemann's Formal Second Integral, Localization Lemma, and Cantor's Uniqueness Theorem

This module builds on `PaperLib.Analysis.Fourier.CantorUniqueness.Basic` to prove:

1. **Riemann's formal second integral**: `Fourier.formalSecondOscillatory`,
   `Fourier.formalSecondIntegral`, and `Fourier.sincSq`, together with uniform convergence,
   continuity, `2 * l`-periodicity of the oscillatory part, and term-by-term Fourier coefficients.
2. **Uniform variation of the `sinc²` kernel and Riemann's first localization lemma**:
   `Fourier.sum_abs_sincSq_sub_le` establishes the uniform variation bound `≤ 5`, and
   `Fourier.hasSchwarzDerivAt_formalSecondIntegral` proves Riemann's first lemma via Abel
   summation by parts.
3. **Cantor's uniqueness theorem and $\ell^1$ identification**:
   `Fourier.eq_zero_of_tendsto_trigPartialSum_Ioo`,
   `Fourier.eq_zero_of_tendsto_trigPartialSum_Ico`,
   `Fourier.eq_of_tendsto_trigPartialSum_Ioo`,
   `Fourier.eq_of_tendsto_trigPartialSum_Ico`,
   `Fourier.fourierCosCoeff_eq_of_tendsto_trigPartialSum_of_summable`,
   `Fourier.fourierSinCoeff_eq_of_tendsto_trigPartialSum_of_summable`, and
   `Fourier.eqOn_Icc_trigSeries_of_continuousOn_of_summable`.
4. **Sharpness and benchmark witnesses**:
   `Fourier.not_forall_mem_Ioo_tendsto_cos_const`, `Fourier.not_summable_fourierCoeff_id`, and
   `Fourier.witness_pi_one_half_add_cos`.

## References

* Gogi Pantsulaia, Khatuna Chargazia, Givi Giorgadze, *On a linear non-homogeneous ordinary
  differential equation of the higher order whose coefficients are real-valued simple step
  functions*, arXiv:1505.06247 (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Interval Real

namespace Fourier

/-! ### 1. Riemann's Formal Second Integral and Term-by-Term Fourier Coefficients -/

section RiemannSecondIntegral

/-- Oscillatory series part of Riemann's formal second integral:
`-∑' k, (l / ((k + 1) * π)) ^ 2 * (c (k + 1) * cos(...) + d (k + 1) * sin(...))`. -/
def formalSecondOscillatory (l : ℝ) (c d : ℕ → ℝ) (x : ℝ) : ℝ :=
  -∑' k : ℕ,
      (l / ((k + 1 : ℕ) * π)) ^ 2 *
        (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
          d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l))

/-- Riemann's formal second integral `c₀ * x ^ 2 / 4 + formalSecondOscillatory l c d x`. -/
def formalSecondIntegral (l c₀ : ℝ) (c d : ℕ → ℝ) (x : ℝ) : ℝ :=
  c₀ * x ^ 2 / 4 + formalSecondOscillatory l c d x

/-- Definitional formula for `Fourier.formalSecondOscillatory`. -/
theorem formalSecondOscillatory_def (l : ℝ) (c d : ℕ → ℝ) (x : ℝ) :
    formalSecondOscillatory l c d x =
      -∑' k : ℕ,
          (l / ((k + 1 : ℕ) * π)) ^ 2 *
            (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
              d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l)) :=
  rfl

/-- Definitional formula for `Fourier.formalSecondIntegral`. -/
theorem formalSecondIntegral_def (l c₀ : ℝ) (c d : ℕ → ℝ) (x : ℝ) :
    formalSecondIntegral l c₀ c d x =
      c₀ * x ^ 2 / 4 -
        ∑' k : ℕ,
          (l / ((k + 1 : ℕ) * π)) ^ 2 *
            (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
              d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l)) := by
  rw [formalSecondIntegral, formalSecondOscillatory_def, sub_eq_add_neg]

private lemma exists_abs_add_le_of_tendsto_zero {c d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, |c k| + |d k| ≤ M := by
  obtain ⟨Mc, hMc⟩ := ((tendsto_zero_iff_norm_tendsto_zero).mp hc).bddAbove_range
  obtain ⟨Md, hMd⟩ := ((tendsto_zero_iff_norm_tendsto_zero).mp hd).bddAbove_range
  refine ⟨max Mc 0 + max Md 0, add_nonneg (le_max_right _ _) (le_max_right _ _), fun k ↦ ?_⟩
  exact add_le_add
    ((show |c k| ≤ Mc from by simpa only [Real.norm_eq_abs] using hMc ⟨k, rfl⟩).trans
      (le_max_left _ _))
    ((show |d k| ≤ Md from by simpa only [Real.norm_eq_abs] using hMd ⟨k, rfl⟩).trans
      (le_max_left _ _))

private lemma summable_inv_succ_sq : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
  (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))

private lemma summable_formalSecond_majorant (l M : ℝ) :
    Summable (fun k : ℕ ↦ (M * (l / π) ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
  summable_inv_succ_sq.mul_left _

private lemma norm_formalSecondTerm_le {c d : ℕ → ℝ} {l M : ℝ}
    (hM : ∀ k : ℕ, |c (k + 1)| + |d (k + 1)| ≤ M) (k : ℕ) (x : ℝ) :
    ‖(l / ((k + 1 : ℕ) * π)) ^ 2 *
        (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
          d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l))‖ ≤
      (M * (l / π) ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have htrig :
      |c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
          d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l)| ≤ M := by
    have h0 := norm_trigTerm_le l c d k x
    rw [Real.norm_eq_abs] at h0
    exact h0.trans (hM k)
  calc
    (l / ((k + 1 : ℕ) * π)) ^ 2 *
        |c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
          d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l)|
      ≤ (l / ((k + 1 : ℕ) * π)) ^ 2 * M := by gcongr
    _ = (M * (l / π) ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring

/-- Summability of the terms of `formalSecondOscillatory l c d x` whenever `c, d → 0`. -/
theorem summable_formalSecondOscillatory (l : ℝ) {c d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) (x : ℝ) :
    Summable fun k : ℕ ↦
      (l / ((k + 1 : ℕ) * π)) ^ 2 *
        (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
          d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l)) := by
  obtain ⟨M, _, hM⟩ := exists_abs_add_le_of_tendsto_zero hc hd
  exact .of_norm_bounded (summable_formalSecond_majorant l M) fun k ↦
    norm_formalSecondTerm_le (fun j ↦ hM (j + 1)) k x

/-- Uniform convergence of the partial sums of `formalSecondOscillatory l c d` on `ℝ` whenever
`c k → 0` and `d k → 0`. -/
theorem tendstoUniformly_formalSecondOscillatory (l : ℝ) {c d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) :
    TendstoUniformly
      (fun N x ↦ -∑ k ∈ Finset.range N,
        (l / ((k + 1 : ℕ) * π)) ^ 2 *
          (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
            d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l)))
      (formalSecondOscillatory l c d) atTop := by
  obtain ⟨M, _, hM⟩ := exists_abs_add_le_of_tendsto_zero hc hd
  have ht := tendstoUniformly_tsum_nat (summable_formalSecond_majorant l M)
    (norm_formalSecondTerm_le (fun j ↦ hM (j + 1)))
  rw [Metric.tendstoUniformly_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with N hN x
  rw [formalSecondOscillatory_def, Real.dist_eq]
  have hx := hN x
  rw [Real.dist_eq, abs_sub_comm] at hx
  simpa only [neg_sub_neg] using hx

/-- Continuity of `formalSecondOscillatory l c d` on `ℝ` when `c k → 0` and `d k → 0`. -/
theorem continuous_formalSecondOscillatory (l : ℝ) {c d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) :
    Continuous (formalSecondOscillatory l c d) :=
  (tendstoUniformly_formalSecondOscillatory l hc hd).continuous
    (Frequently.of_forall fun _ ↦ (continuous_finsetSum _ fun _ _ ↦ by fun_prop).neg)

/-- Continuity of Riemann's formal second integral `formalSecondIntegral l c₀ c d` on `ℝ` when
`c k → 0` and `d k → 0`. -/
theorem continuous_formalSecondIntegral (l c₀ : ℝ) {c d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) :
    Continuous (formalSecondIntegral l c₀ c d) :=
  ((continuous_const.mul (continuous_pow 2)).div_const 4).add
    (continuous_formalSecondOscillatory l hc hd)

/-- `2 * l`-periodicity of `formalSecondOscillatory l c d` whenever `l ≠ 0`. -/
theorem periodic_formalSecondOscillatory {l : ℝ} (hl : l ≠ 0) (c d : ℕ → ℝ) :
    Function.Periodic (formalSecondOscillatory l c d) (2 * l) := by
  intro x; simp only [formalSecondOscillatory_def]; congr 1
  refine tsum_congr fun k ↦ ?_
  have harg : ((k + 1 : ℕ) : ℝ) * π * (x + 2 * l) / l =
      ((k + 1 : ℕ) : ℝ) * π * x / l + (k + 1 : ℕ) * (2 * π) := by field_simp [hl]
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private lemma fourierCoeff_formalSecondOscillatory_aux {l : ℝ} (hl : 0 < l) {c d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (m : ℝ → ℝ) (hm_cont : Continuous m) (hm_le : ∀ x : ℝ, |m x| ≤ 1)
    (v : ℕ → ℝ)
    (heval : ∀ k : ℕ,
      (∫ x in (-l)..l,
        -((l / ((k + 1 : ℕ) * π)) ^ 2 *
          (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
            d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l))) * m x) = v k)
    (j : ℕ) (hv : ∀ k : ℕ, k ≠ j → v k = 0) :
    (1 / l) * ∫ x in (-l)..l, formalSecondOscillatory l c d x * m x = v j / l := by
  have _ := hl
  obtain ⟨M, _, hM⟩ := exists_abs_add_le_of_tendsto_zero hc hd
  let F : ℕ → ℝ → ℝ := fun k x ↦
    -((l / ((k + 1 : ℕ) * π)) ^ 2 *
      (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
        d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l))) * m x
  have hbound (k : ℕ) : ∀ᵐ x ∂volume, x ∈ Ι (-l) l →
      ‖F k x‖ ≤ (M * (l / π) ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    filter_upwards with x _
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    have hnorm := norm_formalSecondTerm_le (l := l) (fun s ↦ hM (s + 1)) k x
    rw [Real.norm_eq_abs] at hnorm
    have hmul := mul_le_mul hnorm (hm_le x) (abs_nonneg _) (by positivity)
    simpa only [mul_one] using hmul
  have hsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ (M * (l / π) ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2))
    (fun k ↦ by
      have hcF : Continuous (F k) :=
        ((continuous_const.mul ((continuous_const.mul (Real.continuous_cos.comp (by fun_prop))).add
          (continuous_const.mul (Real.continuous_sin.comp (by fun_prop))))).neg).mul hm_cont
      exact hcF.aestronglyMeasurable)
    hbound (ae_of_all _ fun _ _ ↦ summable_formalSecond_majorant l M)
    intervalIntegrable_const
    (ae_of_all _ fun x _ ↦ by
      simpa only [F, formalSecondOscillatory_def] using
        ((summable_formalSecondOscillatory l hc hd x).hasSum.neg).mul_right (m x))
  have htsum : (∑' k : ℕ, ∫ x in (-l)..l, F k x) = v j := by
    rw [tsum_eq_single j]
    · exact heval j
    · intro k hk; rw [heval k, hv k hk]
  have hint_eq :
      (∫ x in (-l)..l, formalSecondOscillatory l c d x * m x) =
        ∑' k : ℕ, ∫ x in (-l)..l, F k x := by
    simpa only [formalSecondOscillatory_def] using hsum_int.tsum_eq.symm
  rw [hint_eq, htsum, one_div, mul_comm, div_eq_mul_inv]

/-- Term-by-term Fourier cosine coefficient of `formalSecondOscillatory l c d` on `(-l)..l`. -/
theorem fourierCosCoeff_formalSecondOscillatory {l : ℝ} (hl : 0 < l) {c d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) (j : ℕ) :
    fourierCosCoeff l (formalSecondOscillatory l c d) (j + 1) =
      -(l / ((j + 1 : ℕ) * π)) ^ 2 * c (j + 1) := by
  let v : ℕ → ℝ := fun k ↦ if k = j then -(l / ((j + 1 : ℕ) * π)) ^ 2 * c (j + 1) * l else 0
  have h := fourierCoeff_formalSecondOscillatory_aux hl hc hd
    (fun x ↦ Real.cos ((j + 1 : ℕ) * π * x / l)) (by fun_prop) (fun _ ↦ Real.abs_cos_le_one _)
    v (fun k ↦ ?_) j (fun k hk ↦ ite_eq_right hk)
  · rw [fourierCosCoeff_def, h]
    dsimp [v]; rw [ite_eq_left rfl]; field_simp [hl.ne']
  · have hfun :
        (fun x : ℝ ↦ -((l / ((k + 1 : ℕ) * π)) ^ 2 *
            (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
              d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l))) *
            Real.cos ((j + 1 : ℕ) * π * x / l)) =
          fun x ↦ (-(l / ((k + 1 : ℕ) * π)) ^ 2 * c (k + 1)) *
              (Real.cos ((k + 1 : ℕ) * π * x / l) * Real.cos ((j + 1 : ℕ) * π * x / l)) +
            (-(l / ((k + 1 : ℕ) * π)) ^ 2 * d (k + 1)) *
              (Real.sin ((k + 1 : ℕ) * π * x / l) * Real.cos ((j + 1 : ℕ) * π * x / l)) := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_mul_cos_Icc hl.ne' (k + 1) (j + 1),
      show ∫ x in (-l)..l,
          Real.sin ((k + 1 : ℕ) * π * x / l) * Real.cos ((j + 1 : ℕ) * π * x / l) = 0 from by
        simpa only [mul_comm (Real.sin _)] using integral_cos_mul_sin_Icc hl.ne' (j + 1) (k + 1),
      mul_zero, add_zero]
    dsimp [v]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hkj1 : k + 1 ≠ j + 1 := by omega
      rw [ite_eq_right hkj1, ite_eq_right hkj]; ring

/-- Term-by-term Fourier sine coefficient of `formalSecondOscillatory l c d` on `(-l)..l`. -/
theorem fourierSinCoeff_formalSecondOscillatory {l : ℝ} (hl : 0 < l) {c d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) (j : ℕ) :
    fourierSinCoeff l (formalSecondOscillatory l c d) (j + 1) =
      -(l / ((j + 1 : ℕ) * π)) ^ 2 * d (j + 1) := by
  let v : ℕ → ℝ := fun k ↦ if k = j then -(l / ((j + 1 : ℕ) * π)) ^ 2 * d (j + 1) * l else 0
  have h := fourierCoeff_formalSecondOscillatory_aux hl hc hd
    (fun x ↦ Real.sin ((j + 1 : ℕ) * π * x / l)) (by fun_prop) (fun _ ↦ Real.abs_sin_le_one _)
    v (fun k ↦ ?_) j (fun k hk ↦ ite_eq_right hk)
  · rw [fourierSinCoeff_def, h]
    dsimp [v]; rw [ite_eq_left rfl]; field_simp [hl.ne']
  · have hfun :
        (fun x : ℝ ↦ -((l / ((k + 1 : ℕ) * π)) ^ 2 *
            (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
              d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l))) *
            Real.sin ((j + 1 : ℕ) * π * x / l)) =
          fun x ↦ (-(l / ((k + 1 : ℕ) * π)) ^ 2 * c (k + 1)) *
              (Real.cos ((k + 1 : ℕ) * π * x / l) * Real.sin ((j + 1 : ℕ) * π * x / l)) +
            (-(l / ((k + 1 : ℕ) * π)) ^ 2 * d (k + 1)) *
              (Real.sin ((k + 1 : ℕ) * π * x / l) * Real.sin ((j + 1 : ℕ) * π * x / l)) := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_mul_sin_Icc hl.ne' (k + 1) (j + 1), mul_zero, zero_add,
      integral_sin_mul_sin_Icc hl.ne' (k + 1) (j + 1)]
    dsimp [v]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hkj1 : k + 1 ≠ j + 1 := by omega
      rw [ite_eq_right hkj1, ite_eq_right hkj]; ring

/-- Squared cardinal-sine multiplier `sincSq t = (Real.sinc t) ^ 2`. -/
def sincSq (t : ℝ) : ℝ :=
  Real.sinc t ^ 2

/-- Definitional formula for `Fourier.sincSq`. -/
theorem sincSq_def (t : ℝ) : sincSq t = Real.sinc t ^ 2 := rfl

/-- At `t = 0`, `sincSq 0 = 1`. -/
@[simp, grind =]
theorem sincSq_zero : sincSq 0 = 1 := by
  simp [sincSq]

/-- For `t ≠ 0`, `sincSq t = (Real.sin t / t) ^ 2`. -/
theorem sincSq_of_ne_zero {t : ℝ} (ht : t ≠ 0) : sincSq t = (Real.sin t / t) ^ 2 := by
  rw [sincSq_def, Real.sinc_of_ne_zero ht]

/-- Continuity of `sincSq` on `ℝ`. -/
@[fun_prop]
theorem continuous_sincSq : Continuous sincSq :=
  Real.continuous_sinc.pow 2

/-- Nonnegativity of `sincSq`. -/
theorem sincSq_nonneg (t : ℝ) : 0 ≤ sincSq t :=
  sq_nonneg _

/-- Upper bound `sincSq t ≤ 1`. -/
theorem sincSq_le_one (t : ℝ) : sincSq t ≤ 1 := by
  rw [sincSq_def, sq_le_one_iff_abs_le_one]
  exact Real.abs_sinc_le_one t

/-- Tail decay bound `sincSq t ≤ t⁻¹ ^ 2` for `t ≠ 0`. -/
theorem sincSq_le_inv_sq {t : ℝ} (ht : t ≠ 0) : sincSq t ≤ t⁻¹ ^ 2 := by
  rw [sincSq_of_ne_zero ht, div_eq_mul_inv, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.sin_sq_le_one t)

private lemma hasDerivAt_sincSq_of_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt sincSq (2 * Real.sin t * (t * Real.cos t - Real.sin t) / t ^ 3) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin s / s) ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
    (Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht.ne'
  have h2 : HasDerivAt (fun s : ℝ ↦ (Real.sin s / s) ^ 2)
      (2 * (Real.sin t / t) ^ (2 - 1) * ((Real.cos t * t - Real.sin t * 1) / t ^ 2)) t :=
    h1.pow 2
  have heq : 2 * (Real.sin t / t) ^ (2 - 1) * ((Real.cos t * t - Real.sin t * 1) / t ^ 2) =
      2 * Real.sin t * (t * Real.cos t - Real.sin t) / t ^ 3 := by
    norm_num; field_simp [ht.ne']
  rw [heq] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
  exact sincSq_of_ne_zero hs.ne'

private lemma abs_sub_mul_cos_sin_le {t : ℝ} (ht : 0 ≤ t) :
    |t * Real.cos t - Real.sin t| ≤ t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun s ↦ s * Real.cos s - Real.sin s
  have hint : ∫ s in (0 : ℝ)..t, (-s * Real.sin s) = g t - g 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    exact (((hasDerivAt_id s).mul (Real.hasDerivAt_cos s)).sub (Real.hasDerivAt_sin s)).congr_deriv
      (by simp only [id_eq]; ring)
  rw [show g 0 = 0 from by simp [g], sub_zero] at hint
  have habs : |g t| ≤ ∫ s in (0 : ℝ)..t, s := by
    rw [← hint, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
    refine intervalIntegral.integral_mono_on ht
      (Continuous.intervalIntegrable (Continuous.norm (by fun_prop)) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_right hs.1 (Real.abs_sin_le_one s)
  rwa [show ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 from by simp] at habs

private lemma abs_deriv_sincSq_le {t : ℝ} (ht : 0 < t) :
    |2 * Real.sin t * (t * Real.cos t - Real.sin t) / t ^ 3| ≤ min 1 (4 / t ^ 2) := by
  have h1 : |2 * Real.sin t * (t * Real.cos t - Real.sin t) / t ^ 3| ≤ 1 := by
    rw [abs_div, abs_of_pos (pow_pos ht 3), abs_mul, abs_mul, abs_of_pos two_pos]
    have hsin : |Real.sin t| ≤ t := Real.abs_sin_le_abs.trans_eq (abs_of_pos ht)
    have hsub := abs_sub_mul_cos_sin_le ht.le
    calc 2 * |Real.sin t| * |t * Real.cos t - Real.sin t| / t ^ 3
        ≤ 2 * t * (t ^ 2 / 2) / t ^ 3 := by gcongr
      _ = 1 := by field_simp [ht.ne']
  refine le_min h1 ?_
  by_cases ht1 : t < 1
  · exact h1.trans ((one_le_div (sq_pos_of_pos ht)).mpr (by nlinarith))
  · push Not at ht1
    rw [abs_div, abs_of_pos (pow_pos ht 3), abs_mul, abs_mul, abs_of_pos two_pos]
    have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
    have hsub : |t * Real.cos t - Real.sin t| ≤ 2 * t := by
      calc |t * Real.cos t - Real.sin t| ≤ |t * Real.cos t| + |Real.sin t| := abs_sub _ _
        _ = t * |Real.cos t| + |Real.sin t| := by rw [abs_mul, abs_of_pos ht]
        _ ≤ t * 1 + 1 := by gcongr; exact Real.abs_cos_le_one t
        _ ≤ 2 * t := by linarith
    calc 2 * |Real.sin t| * |t * Real.cos t - Real.sin t| / t ^ 3
        ≤ 2 * 1 * (2 * t) / t ^ 3 := by gcongr
      _ = 4 / t ^ 2 := by field_simp [ht.ne']; norm_num

/-- Uniform variation bound for `sincSq` on arithmetic progressions `{(j + 1) * δ}`:
`∑ j ∈ Finset.range M, |sincSq ((j + 1) * δ) - sincSq ((j + 2) * δ)| ≤ 5` for every `δ > 0` and
`M : ℕ`. -/
theorem sum_abs_sincSq_sub_le {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∑ j ∈ Finset.range M, |sincSq ((j + 1 : ℕ) * δ) - sincSq ((j + 2 : ℕ) * δ)| ≤ 5 := by
  let ψ' : ℝ → ℝ := fun t ↦ 2 * Real.sin t * (t * Real.cos t - Real.sin t) / t ^ 3
  let Φ : ℝ → ℝ := fun t ↦ min 1 (4 / t ^ 2)
  have hΦ_cont : ContinuousOn Φ (Set.Ioi 0) :=
    ContinuousOn.inf continuousOn_const
      (continuousOn_const.div (continuousOn_id.pow 2) fun t (ht : 0 < t) ↦ pow_ne_zero 2 ht.ne')
  have hψ'_cont : ContinuousOn ψ' (Set.Ioi 0) :=
    ((continuousOn_const.mul Real.continuousOn_sin).mul
      ((continuousOn_id.mul Real.continuousOn_cos).sub Real.continuousOn_sin)).div
        (continuousOn_id.pow 3) fun t (ht : 0 < t) ↦ pow_ne_zero 3 ht.ne'
  have hstep (j : ℕ) :
      |sincSq ((j + 1 : ℕ) * δ) - sincSq ((j + 2 : ℕ) * δ)| ≤
        ∫ t in ((j + 1 : ℕ) * δ)..((j + 2 : ℕ) * δ), Φ t := by
    set a : ℝ := (j + 1 : ℕ) * δ
    set b : ℝ := (j + 2 : ℕ) * δ
    have ha : 0 < a := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) hδ
    have hab : a ≤ b := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hδ.le
    have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ ht ↦ lt_of_lt_of_le ha ht.1
    have hint : ∫ t in a..b, ψ' t = sincSq b - sincSq a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_)
        ((hψ'_cont.mono hsub).intervalIntegrable_of_Icc hab)
      rw [Set.uIcc_of_le hab] at ht
      exact hasDerivAt_sincSq_of_pos (lt_of_lt_of_le ha ht.1)
    rw [abs_sub_comm, ← hint, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    refine intervalIntegral.integral_mono_on hab
      ((hψ'_cont.norm.mono hsub).intervalIntegrable_of_Icc hab)
      ((hΦ_cont.mono hsub).intervalIntegrable_of_Icc hab) fun t ht ↦ ?_
    rw [Real.norm_eq_abs]; exact abs_deriv_sincSq_le (lt_of_lt_of_le ha ht.1)
  have htele :
      (∑ j ∈ Finset.range M, ∫ t in ((j + 1 : ℕ) * δ)..((j + 2 : ℕ) * δ), Φ t) =
        ∫ t in δ..((M + 1 : ℕ) * δ), Φ t := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((hΦ_cont.mono fun _ (ht : _ ∈ Set.Icc _ _) ↦
          lt_of_lt_of_le hδ ht.1).intervalIntegrable_of_Icc
          (le_mul_of_one_le_left hδ.le (by exact_mod_cast Nat.succ_pos M)))
        ((hΦ_cont.mono fun _ (ht : _ ∈ Set.Icc _ _) ↦
            lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos M)) hδ)
              ht.1).intervalIntegrable_of_Icc
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hδ.le))
  refine (Finset.sum_le_sum fun j _ ↦ hstep j).trans (htele.le.trans ?_)
  set A : ℝ := δ
  set B : ℝ := (M + 1 : ℕ) * δ
  have hAB : A ≤ B := le_mul_of_one_le_left hδ.le (by exact_mod_cast Nat.succ_pos M)
  set T : ℝ := max 1 B
  have hBT : B ≤ T := le_max_right _ _
  have h1T : 1 ≤ T := le_max_left _ _
  have hAT : A ≤ T := hAB.trans hBT
  have hle_split :
      ∫ t in A..B, Φ t ≤ (∫ t in A..max 1 A, Φ t) + ∫ t in max 1 A..T, Φ t := by
    have hΦ_nn : ∀ᵐ t ∂volume.restrict (Set.Ioc A T), 0 ≤ Φ t :=
      ae_of_all _ fun _ ↦ le_min zero_le_one (div_nonneg (by norm_num) (sq_nonneg _))
    have hsplit1 := intervalIntegral.integral_mono_interval le_rfl hAB hBT hΦ_nn
      ((hΦ_cont.mono fun _ (ht : _ ∈ Set.Icc _ _) ↦
        lt_of_lt_of_le hδ ht.1).intervalIntegrable_of_Icc hAT)
    have hAm : A ≤ max 1 A := le_max_right _ _
    rwa [← intervalIntegral.integral_add_adjacent_intervals
      ((hΦ_cont.mono fun _ (ht : _ ∈ Set.Icc _ _) ↦
        lt_of_lt_of_le hδ ht.1).intervalIntegrable_of_Icc hAm)
      ((hΦ_cont.mono fun _ (ht : _ ∈ Set.Icc _ _) ↦
        lt_of_lt_of_le (lt_of_lt_of_le hδ hAm) ht.1).intervalIntegrable_of_Icc
          (max_le h1T hAT))] at hsplit1
  have htail_bound {C : ℝ} (hC1 : 1 ≤ C) (hCT : C ≤ T) : ∫ t in C..T, Φ t ≤ 4 * C⁻¹ := by
    have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
    have hi4 : IntervalIntegrable (fun t : ℝ ↦ 4 * t ^ (-2 : ℤ)) volume C T :=
      (continuousOn_const.mul (ContinuousOn.zpow₀ continuousOn_id (-2)
        fun _ (ht : _ ∈ Set.Icc _ _) ↦
          Or.inl (lt_of_lt_of_le hC0 ht.1).ne')).intervalIntegrable_of_Icc hCT
    calc ∫ t in C..T, Φ t
        ≤ ∫ t in C..T, 4 * t ^ (-2 : ℤ) := by
          refine intervalIntegral.integral_mono_on hCT
            ((hΦ_cont.mono fun _ (ht : _ ∈ Set.Icc _ _) ↦
              lt_of_lt_of_le hC0 ht.1).intervalIntegrable_of_Icc hCT)
            hi4 fun t _ ↦ ?_
          change min 1 (4 / t ^ 2) ≤ 4 * t ^ (-2 : ℤ)
          rw [zpow_neg, zpow_two, ← div_eq_mul_inv]
          change min 1 (4 / t ^ 2) ≤ 4 / (t * t)
          rw [← sq]; exact min_le_right 1 (4 / t ^ 2)
      _ = 4 * ∫ t in C..T, t ^ (-2 : ℤ) := intervalIntegral.integral_const_mul _ _
      _ = 4 * (C⁻¹ - T⁻¹) := by
          rw [integral_zpow (Or.inr ⟨by omega, by
            rw [Set.uIcc_of_le hCT]; rintro ⟨h1, _⟩; linarith⟩)]
          norm_num; ring
      _ ≤ 4 * C⁻¹ := by nlinarith [inv_nonneg.mpr (le_trans zero_le_one h1T)]
  by_cases hA1 : A ≤ 1
  · rw [max_eq_left hA1] at hle_split
    have hleft : ∫ t in A..1, Φ t ≤ 1 := by
      calc ∫ t in A..1, Φ t
          ≤ ∫ _t in A..1, (1 : ℝ) := intervalIntegral.integral_mono_on hA1
            ((hΦ_cont.mono fun _ (ht : _ ∈ Set.Icc _ _) ↦
              lt_of_lt_of_le hδ ht.1).intervalIntegrable_of_Icc hA1)
            intervalIntegrable_const fun _ _ ↦ min_le_left _ _
        _ = 1 - A := by simp
        _ ≤ 1 := by linarith [hδ]
    have hright : ∫ t in (1 : ℝ)..T, Φ t ≤ 4 := by
      have h1 := htail_bound le_rfl h1T
      norm_num at h1; exact h1
    linarith
  · push Not at hA1
    rw [max_eq_right hA1.le, intervalIntegral.integral_same, zero_add] at hle_split
    have hright : ∫ t in A..T, Φ t ≤ 4 := by
      have h1 := htail_bound hA1.le hAT
      have h2 : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA1.le
      linarith
    linarith

private lemma schwarzDiffQuot_sq_const (c₀ x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    schwarzDiffQuot (fun t : ℝ ↦ c₀ * t ^ 2 / 4) x h = c₀ / 2 := by
  rw [schwarzDiffQuot_apply, smul_eq_mul, smul_eq_mul]
  field_simp [pow_ne_zero 2 hh]; ring

private lemma schwarzDiffQuot_cos_add_sin {ω : ℝ} (hω : ω ≠ 0) (c₁ d₁ x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    schwarzDiffQuot (fun t : ℝ ↦ -(1 / ω ^ 2) * (c₁ * Real.cos (ω * t) + d₁ * Real.sin (ω * t)))
        x h =
      (c₁ * Real.cos (ω * x) + d₁ * Real.sin (ω * x)) * sincSq (ω * h / 2) := by
  have hcos :
      Real.cos (ω * (x + h)) + Real.cos (ω * (x - h)) - 2 * Real.cos (ω * x) =
        -4 * Real.cos (ω * x) * Real.sin (ω * h / 2) ^ 2 := by
    have h3 : Real.cos (ω * h) = 1 - 2 * Real.sin (ω * h / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (ω * h / 2)
      have h2 := Real.cos_sq_add_sin_sq (ω * h / 2)
      rw [show 2 * (ω * h / 2) = ω * h from by ring] at h1
      linarith
    rw [show ω * (x + h) = ω * x + ω * h from by ring,
      show ω * (x - h) = ω * x - ω * h from by ring, Real.cos_add, Real.cos_sub, h3]
    ring
  have hsin :
      Real.sin (ω * (x + h)) + Real.sin (ω * (x - h)) - 2 * Real.sin (ω * x) =
        -4 * Real.sin (ω * x) * Real.sin (ω * h / 2) ^ 2 := by
    have h3 : Real.cos (ω * h) = 1 - 2 * Real.sin (ω * h / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (ω * h / 2)
      have h2 := Real.cos_sq_add_sin_sq (ω * h / 2)
      rw [show 2 * (ω * h / 2) = ω * h from by ring] at h1
      linarith
    rw [show ω * (x + h) = ω * x + ω * h from by ring,
      show ω * (x - h) = ω * x - ω * h from by ring, Real.sin_add, Real.sin_sub, h3]
    ring
  rw [schwarzDiffQuot_apply, smul_eq_mul, smul_eq_mul,
    sincSq_of_ne_zero (div_ne_zero (mul_ne_zero hω hh) two_ne_zero)]
  have hcomb :
      -(1 / ω ^ 2) * (c₁ * Real.cos (ω * (x + h)) + d₁ * Real.sin (ω * (x + h))) +
          -(1 / ω ^ 2) * (c₁ * Real.cos (ω * (x - h)) + d₁ * Real.sin (ω * (x - h))) -
          2 * (-(1 / ω ^ 2) * (c₁ * Real.cos (ω * x) + d₁ * Real.sin (ω * x))) =
        (4 / ω ^ 2) * (c₁ * Real.cos (ω * x) + d₁ * Real.sin (ω * x)) *
          Real.sin (ω * h / 2) ^ 2 := by
    linear_combination -(1 / ω ^ 2) * c₁ * hcos - (1 / ω ^ 2) * d₁ * hsin
  rw [hcomb]
  field_simp [hω, pow_ne_zero 2 hh]; ring

private lemma schwarzDiffQuot_formalSecondIntegral_eq {l : ℝ} (hl : 0 < l) (c₀ : ℝ) {c d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    schwarzDiffQuot (formalSecondIntegral l c₀ c d) x h =
      c₀ / 2 +
        ∑' k : ℕ,
          (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
            d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l)) *
            sincSq ((k + 1 : ℕ) * (π * h / (2 * l))) := by
  have hsp := summable_formalSecondOscillatory l hc hd (x + h)
  have hsm := summable_formalSecondOscillatory l hc hd (x - h)
  have hs0 := summable_formalSecondOscillatory l hc hd x
  have hG_quot :
      schwarzDiffQuot (formalSecondOscillatory l c d) x h =
        ∑' k : ℕ,
          (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
            d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l)) *
            sincSq ((k + 1 : ℕ) * (π * h / (2 * l))) := by
    rw [schwarzDiffQuot_apply, smul_eq_mul, smul_eq_mul,
      formalSecondOscillatory_def, formalSecondOscillatory_def, formalSecondOscillatory_def]
    let f : ℕ → ℝ → ℝ := fun k t ↦
      (l / ((k + 1 : ℕ) * π)) ^ 2 *
        (c (k + 1) * Real.cos ((k + 1 : ℕ) * π * t / l) +
          d (k + 1) * Real.sin ((k + 1 : ℕ) * π * t / l))
    have hlhs :
        (h ^ 2)⁻¹ * (-∑' k, f k (x + h) + -∑' k, f k (x - h) - 2 * -∑' k, f k x) =
          -(h ^ 2)⁻¹ * ((∑' k, f k (x + h) + ∑' k, f k (x - h)) - 2 * ∑' k, f k x) := by ring
    change (h ^ 2)⁻¹ * (-∑' k, f k (x + h) + -∑' k, f k (x - h) - 2 * -∑' k, f k x) = _
    have hadd_f : ∑' k, f k (x + h) + ∑' k, f k (x - h) = ∑' k, (f k (x + h) + f k (x - h)) :=
      (hsp.tsum_add hsm).symm
    have hmul_f : 2 * ∑' k, f k x = ∑' k, (2 * f k x) := tsum_mul_left.symm
    have hsub_f : (∑' k, (f k (x + h) + f k (x - h))) - ∑' k, (2 * f k x) =
        ∑' k, (f k (x + h) + f k (x - h) - 2 * f k x) :=
      ((hsp.add hsm).tsum_sub (hs0.mul_left 2)).symm
    rw [hlhs, hadd_f, hmul_f, hsub_f, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    set ω : ℝ := (k + 1 : ℕ) * π / l
    have hω : ω ≠ 0 := by
      have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      dsimp [ω]; positivity
    have hmode := schwarzDiffQuot_cos_add_sin hω (c (k + 1)) (d (k + 1)) x hh.ne'
    rw [schwarzDiffQuot_apply, smul_eq_mul, smul_eq_mul] at hmode
    have hfk (t : ℝ) : f k t = (1 / ω ^ 2) * (c (k + 1) * Real.cos (ω * t) +
        d (k + 1) * Real.sin (ω * t)) := by
      dsimp [f, ω]; field_simp [hl.ne']
    rw [hfk (x + h), hfk (x - h), hfk x,
      show ((k + 1 : ℕ) : ℝ) * (π * h / (2 * l)) = ω * h / 2 from by dsimp [ω]; ring,
      show ((k + 1 : ℕ) : ℝ) * π * x / l = ω * x from by dsimp [ω]; ring]
    have hneg :
        -(h ^ 2)⁻¹ * (1 / ω ^ 2 * (c (k + 1) * Real.cos (ω * (x + h)) +
            d (k + 1) * Real.sin (ω * (x + h))) +
          1 / ω ^ 2 * (c (k + 1) * Real.cos (ω * (x - h)) +
            d (k + 1) * Real.sin (ω * (x - h))) -
          2 * (1 / ω ^ 2 * (c (k + 1) * Real.cos (ω * x) +
            d (k + 1) * Real.sin (ω * x)))) =
        (h ^ 2)⁻¹ * (-(1 / ω ^ 2) * (c (k + 1) * Real.cos (ω * (x + h)) +
            d (k + 1) * Real.sin (ω * (x + h))) +
          -(1 / ω ^ 2) * (c (k + 1) * Real.cos (ω * (x - h)) +
            d (k + 1) * Real.sin (ω * (x - h))) -
          2 * (-(1 / ω ^ 2) * (c (k + 1) * Real.cos (ω * x) +
            d (k + 1) * Real.sin (ω * x)))) := by ring
    exact hneg.trans hmode
  have hadd : schwarzDiffQuot (formalSecondIntegral l c₀ c d) x h =
      schwarzDiffQuot (fun t ↦ c₀ * t ^ 2 / 4) x h +
        schwarzDiffQuot (formalSecondOscillatory l c d) x h := by
    have heq_f : formalSecondIntegral l c₀ c d =
        fun t ↦ (c₀ * t ^ 2 / 4) + formalSecondOscillatory l c d t := rfl
    rw [heq_f, schwarzDiffQuot_add]
  rw [hadd, schwarzDiffQuot_sq_const c₀ x hh.ne', hG_quot]

/-- **Riemann's First Localization Lemma**: if `0 < l`, `c k → 0`, `d k → 0`, and
`trigPartialSum l c₀ c d N x → s` as `N → ∞`, then Riemann's formal second integral
`formalSecondIntegral l c₀ c d` has Schwarz second derivative `s` at `x`. -/
theorem hasSchwarzDerivAt_formalSecondIntegral {l c₀ s x : ℝ} (hl : 0 < l) {c d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (htend : Tendsto (fun N ↦ trigPartialSum l c₀ c d N x) atTop (𝓝 s)) :
    HasSchwarzDerivAt (formalSecondIntegral l c₀ c d) s x := by
  rw [hasSchwarzDerivAt_iff_tendsto_nhdsGT, Metric.tendsto_nhds]
  intro ε hε
  let a : ℕ → ℝ := fun k ↦
    c (k + 1) * Real.cos ((k + 1 : ℕ) * π * x / l) +
      d (k + 1) * Real.sin ((k + 1 : ℕ) * π * x / l)
  let R : ℕ → ℝ := fun N ↦ trigPartialSum l c₀ c d N x - s
  have hR0 : Tendsto R atTop (𝓝 0) := by
    simpa only [R, sub_self] using htend.sub (tendsto_const_nhds (x := s))
  obtain ⟨B₀, hB₀⟩ := ((tendsto_zero_iff_norm_tendsto_zero).mp hR0).bddAbove_range
  let B : ℝ := max B₀ 0
  have hB : ∀ N : ℕ, |R N| ≤ B := fun N ↦
    (show |R N| ≤ B₀ from by simpa only [Real.norm_eq_abs] using hB₀ ⟨N, rfl⟩).trans
      (le_max_left _ _)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hR0) (ε / 15) (by positivity)
  have hK' : ∀ j : ℕ, K ≤ j → |R (j + 1)| ≤ ε / 15 := fun j hj ↦ by
    have hlt := hK (j + 1) (by omega); rw [Real.dist_eq, sub_zero] at hlt; exact hlt.le
  have hlim_pref :
      Tendsto (fun h : ℝ ↦
        |R 0| * |1 - sincSq (π * h / (2 * l))| +
          ∑ j ∈ Finset.range K,
            |R (j + 1)| * |sincSq ((j + 1 : ℕ) * (π * h / (2 * l))) -
              sincSq ((j + 2 : ℕ) * (π * h / (2 * l)))|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc_sum : Continuous (fun h : ℝ ↦
        |R 0| * |1 - sincSq (π * h / (2 * l))| +
          ∑ j ∈ Finset.range K,
            |R (j + 1)| * |sincSq ((j + 1 : ℕ) * (π * h / (2 * l))) -
              sincSq ((j + 2 : ℕ) * (π * h / (2 * l)))|) :=
      (continuous_const.mul ((continuous_const.sub (continuous_sincSq.comp (by fun_prop))).abs)).add
        (continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
          (((continuous_sincSq.comp (by fun_prop)).sub
            (continuous_sincSq.comp (by fun_prop))).abs))
    have h0 :
        (|R 0| * |1 - sincSq (π * 0 / (2 * l))| +
          ∑ j ∈ Finset.range K,
            |R (j + 1)| * |sincSq ((j + 1 : ℕ) * (π * 0 / (2 * l))) -
              sincSq ((j + 2 : ℕ) * (π * 0 / (2 * l)))|) = 0 := by simp
    simpa only [h0] using (hc_sum.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    (Metric.tendsto_nhds.mp hlim_pref) (ε / 3) (by positivity)] with h (hh : 0 < h) hpref
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)))] at hpref
  set δ : ℝ := π * h / (2 * l)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ha_sum : Summable (fun j : ℕ ↦ a j * sincSq ((j + 1 : ℕ) * δ)) := by
    obtain ⟨M, hM0, hM⟩ := exists_abs_add_le_of_tendsto_zero hc hd
    refine .of_norm_bounded ((summable_inv_succ_sq.mul_left M).div_const (δ ^ 2)) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sincSq_nonneg _)]
    calc |a j| * sincSq ((j + 1 : ℕ) * δ)
        ≤ M * (((j + 1 : ℕ) : ℝ) * δ)⁻¹ ^ 2 := mul_le_mul
          (by
            have h0 := norm_trigTerm_le l c d j x
            rw [Real.norm_eq_abs] at h0
            exact h0.trans (hM (j + 1)))
          (sincSq_le_inv_sq (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) hδ).ne')
          (sincSq_nonneg _) hM0
      _ = M * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) / δ ^ 2 := by ring
  let Δ : ℕ → ℝ := fun j ↦ R (j + 1) * (sincSq ((j + 1 : ℕ) * δ) - sincSq ((j + 2 : ℕ) * δ))
  have hdiff_sum : Summable Δ := by
    refine .of_abs (summable_of_sum_range_le (fun _ ↦ abs_nonneg _) (c := B * 5) fun M ↦ ?_)
    calc ∑ j ∈ Finset.range M, |Δ j|
        = ∑ j ∈ Finset.range M,
            |R (j + 1)| * |sincSq ((j + 1 : ℕ) * δ) - sincSq ((j + 2 : ℕ) * δ)| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j ∈ Finset.range M, B * |sincSq ((j + 1 : ℕ) * δ) - sincSq ((j + 2 : ℕ) * δ)| := by
          gcongr with j; exact hB (j + 1)
      _ = B * ∑ j ∈ Finset.range M, |sincSq ((j + 1 : ℕ) * δ) - sincSq ((j + 2 : ℕ) * δ)| := by
          rw [Finset.mul_sum]
      _ ≤ B * 5 := by gcongr; exact sum_abs_sincSq_sub_le hδ M
  have hpart (M : ℕ) :
      c₀ / 2 - s + ∑ j ∈ Finset.range M, a j * sincSq ((j + 1 : ℕ) * δ) =
        R 0 * (1 - sincSq δ) + ∑ j ∈ Finset.range M, Δ j +
          R M * sincSq ((M + 1 : ℕ) * δ) := by
    induction M with
    | zero =>
      have hR0' : R 0 = c₀ / 2 - s := by simp [R]
      simp only [Finset.sum_range_zero, add_zero, zero_add, Nat.cast_one, one_mul]
      rw [hR0']
      ring
    | succ M ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ]
      have haM : a M = R (M + 1) - R M := by dsimp [R, a]; rw [trigPartialSum_succ]; ring
      dsimp only [Δ]
      rw [haM]
      have h12 : ((M + 1 + 1 : ℕ) : ℝ) = ((M + 2 : ℕ) : ℝ) := by norm_cast
      rw [h12]
      ring
  have htail_lim : Tendsto (fun M : ℕ ↦ R M * sincSq ((M + 1 : ℕ) * δ)) atTop (𝓝 0) := by
    refine (tendsto_zero_iff_norm_tendsto_zero).mpr ?_
    have hm_top : Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ) * δ) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hδ
    have hp : Tendsto (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ) * δ)⁻¹ ^ 2) atTop (𝓝 0) := by
      have hp0 := (tendsto_inv_atTop_zero.comp hm_top).pow 2
      simpa only [Function.comp_apply, zero_pow two_ne_zero] using hp0
    have hinv : Tendsto (fun M : ℕ ↦ B * (((M + 1 : ℕ) : ℝ) * δ)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero] using hp.const_mul B
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hinv
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sincSq_nonneg _)]
    exact mul_le_mul (hB M)
      (sincSq_le_inv_sq (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos M)) hδ).ne')
      (sincSq_nonneg _) (le_trans (abs_nonneg _) (hB 0))
  have htsum_id :
      schwarzDiffQuot (formalSecondIntegral l c₀ c d) x h - s =
        R 0 * (1 - sincSq δ) + ∑' j : ℕ, Δ j := by
    have heq := tendsto_nhds_unique
      ((tendsto_const_nhds.add ha_sum.hasSum.tendsto_sum_nat).congr hpart)
      (by
        simpa only [add_zero] using
          (tendsto_const_nhds.add hdiff_sum.hasSum.tendsto_sum_nat).add htail_lim)
    rw [schwarzDiffQuot_formalSecondIntegral_eq hl c₀ hc hd x hh]
    dsimp [a] at heq; linarith
  have htail_bound : |∑' j : ℕ, Δ (j + K)| ≤ ε / 3 := by
    have hts_abs : Summable (fun j : ℕ ↦ |Δ (j + K)|) := (summable_nat_add_iff K).mpr hdiff_sum.abs
    have hle1 : |∑' j : ℕ, Δ (j + K)| ≤ ∑' j : ℕ, |Δ (j + K)| := by
      have hnt := norm_tsum_le_tsum_norm (f := fun j : ℕ ↦ Δ (j + K))
        (by simpa [Real.norm_eq_abs] using hts_abs)
      simpa only [Real.norm_eq_abs] using hnt
    refine hle1.trans (hts_abs.tsum_le_of_sum_range_le fun M ↦ ?_)
    calc ∑ j ∈ Finset.range M, |Δ (j + K)|
        = ∑ j ∈ Finset.range M, |R (j + K + 1)| *
            |sincSq ((j + K + 1 : ℕ) * δ) - sincSq ((j + K + 2 : ℕ) * δ)| :=
          Finset.sum_congr rfl fun j _ ↦ by dsimp [Δ]; rw [abs_mul]
      _ ≤ ∑ j ∈ Finset.range M, (ε / 15) *
            |sincSq ((j + K + 1 : ℕ) * δ) - sincSq ((j + K + 2 : ℕ) * δ)| := by
          gcongr with j; exact hK' (j + K) (by omega)
      _ = (ε / 15) * ∑ j ∈ Finset.range M,
            |sincSq ((j + K + 1 : ℕ) * δ) - sincSq ((j + K + 2 : ℕ) * δ)| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / 15) * ∑ j ∈ Finset.range (M + K),
            |sincSq ((j + 1 : ℕ) * δ) - sincSq ((j + 2 : ℕ) * δ)| := by
          gcongr
          rw [add_comm M K, Finset.sum_range_add]
          exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (le_of_eq (Finset.sum_congr rfl fun j _ ↦ by
              rw [show ((j + K + 1 : ℕ) : ℝ) = ((K + j + 1 : ℕ) : ℝ) from by norm_cast; omega,
                show ((j + K + 2 : ℕ) : ℝ) = ((K + j + 2 : ℕ) : ℝ) from by norm_cast; omega]))
      _ ≤ (ε / 15) * 5 := by gcongr; exact sum_abs_sincSq_sub_le hδ (M + K)
      _ = ε / 3 := by ring
  rw [Real.dist_eq, htsum_id, ← hdiff_sum.sum_add_tsum_nat_add K]
  have hsum_k : (∑ j ∈ Finset.range K, |Δ j|) =
      ∑ j ∈ Finset.range K, |R (j + 1)| * |sincSq ((j + 1 : ℕ) * δ) - sincSq ((j + 2 : ℕ) * δ)| :=
    Finset.sum_congr rfl fun j _ ↦ by dsimp [Δ]; rw [abs_mul]
  calc |R 0 * (1 - sincSq δ) + (∑ j ∈ Finset.range K, Δ j + ∑' j : ℕ, Δ (j + K))|
      ≤ |R 0 * (1 - sincSq δ)| + |∑ j ∈ Finset.range K, Δ j + ∑' j : ℕ, Δ (j + K)| := abs_add_le _ _
    _ ≤ |R 0 * (1 - sincSq δ)| + (|∑ j ∈ Finset.range K, Δ j| + |∑' j : ℕ, Δ (j + K)|) := by
        gcongr; exact abs_add_le _ _
    _ ≤ |R 0| * |1 - sincSq δ| + ((∑ j ∈ Finset.range K, |Δ j|) + ε / 3) := by
        gcongr
        · exact (abs_mul _ _).le
        · exact Finset.abs_sum_le_sum_abs _ _
    _ < ε / 3 + ε / 3 := by rw [hsum_k]; linarith [hpref]
    _ < ε := by linarith

private lemma integral_sq_mul_cos_Icc {l : ℝ} (hl : 0 < l) (k : ℕ) (hk : 1 ≤ k) :
    ∫ x in (-l)..l, x ^ 2 * Real.cos (k * π * x / l) =
      4 * l ^ 3 * (-1 : ℝ) ^ k / ((k : ℝ) * π) ^ 2 := by
  let ω : ℝ := (k : ℝ) * π / l
  have hω : ω ≠ 0 := by
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk); dsimp [ω]; positivity
  let Φ : ℝ → ℝ := fun x ↦
    x ^ 2 * Real.sin (ω * x) / ω + 2 * x * Real.cos (ω * x) / ω ^ 2 -
      2 * Real.sin (ω * x) / ω ^ 3
  have hderiv : ∀ x ∈ Set.uIcc (-l) l, HasDerivAt Φ (x ^ 2 * Real.cos (ω * x)) x := fun x _ ↦ by
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (ω * Real.cos (ω * x)) x := by
      have hc := (Real.hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)
      exact hc.congr_deriv (by simp [mul_comm])
    have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-ω * Real.sin (ω * x)) x := by
      have hd := (Real.hasDerivAt_cos (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)
      exact hd.congr_deriv (by simp [mul_comm])
    have h1 := (((hasDerivAt_pow 2 x).mul hs).div_const ω)
    have h2 := ((((hasDerivAt_id x).const_mul 2).mul hc).div_const (ω ^ 2))
    have h3 := ((hs.const_mul 2).div_const (ω ^ 3))
    refine ((h1.add h2).sub h3).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]; field_simp [hω]; ring
  rw [show (fun x : ℝ ↦ x ^ 2 * Real.cos (k * π * x / l)) =
        fun x : ℝ ↦ x ^ 2 * Real.cos (ω * x) from by ext x; dsimp [ω]; ring_nf,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hωl : ω * l = (k : ℝ) * π := by dsimp [ω]; field_simp [hl.ne']
  have hωnl : ω * (-l) = -((k : ℝ) * π) := by dsimp [ω]; field_simp [hl.ne']
  dsimp [Φ]
  rw [hωl, hωnl, Real.sin_neg, Real.sin_nat_mul_pi, Real.cos_neg, Real.cos_nat_mul_pi]
  dsimp [ω]
  field_simp [hl.ne', Real.pi_ne_zero, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)]; ring

/-- **Cantor's Uniqueness Theorem on `(-l, l)`** (`0 < l`): if
`trigPartialSum l c₀ c d N x → 0` for every `x ∈ Set.Ioo (-l) l`, then `c₀ = 0` and
`c k = 0 ∧ d k = 0` for all `k ≥ 1`. -/
theorem eq_zero_of_tendsto_trigPartialSum_Ioo {l c₀ : ℝ} (hl : 0 < l) {c d : ℕ → ℝ}
    (htend : ∀ x ∈ Set.Ioo (-l) l, Tendsto (fun N ↦ trigPartialSum l c₀ c d N x) atTop (𝓝 0)) :
    c₀ = 0 ∧ ∀ k : ℕ, 1 ≤ k → c k = 0 ∧ d k = 0 := by
  have hml : -l < l := neg_lt_self hl
  obtain ⟨hc, hd⟩ := tendsto_zero_of_tendsto_trigPartialSum_Ioo hl hml htend
  have hF_aff := (PaperLib.eqOn_affine_Icc_iff_hasSchwarzDerivAt_zero hml
    (continuous_formalSecondIntegral l c₀ hc hd).continuousOn).mpr
    (fun x hx ↦ hasSchwarzDerivAt_formalSecondIntegral hl hc hd (htend x hx))
  have hG_per : formalSecondOscillatory l c d (-l) = formalSecondOscillatory l c d l := by
    simpa [sub_eq_add_neg, neg_add_eq_sub, two_mul] using
      (periodic_formalSecondOscillatory hl.ne' c d (-l)).symm
  have hF_eq : formalSecondIntegral l c₀ c d (-l) = formalSecondIntegral l c₀ c d l := by
    simp only [formalSecondIntegral, neg_sq, hG_per]
  have hG_Icc : ∀ x ∈ Set.Icc (-l) l,
      formalSecondOscillatory l c d x = formalSecondIntegral l c₀ c d (-l) - c₀ * x ^ 2 / 4 := by
    intro x hx
    have hFx := hF_aff hx
    dsimp only at hFx
    rw [hF_eq, sub_self, zero_div, zero_mul, add_zero] at hFx
    have hdef : formalSecondIntegral l c₀ c d x =
        c₀ * x ^ 2 / 4 + formalSecondOscillatory l c d x := rfl
    linarith
  have hc_alt (j : ℕ) : c (j + 1) = c₀ * (-1 : ℝ) ^ (j + 1) := by
    have h1 := fourierCosCoeff_formalSecondOscillatory hl hc hd j
    have h2 : fourierCosCoeff l (formalSecondOscillatory l c d) (j + 1) =
        -(l / ((j + 1 : ℕ) * π)) ^ 2 * (c₀ * (-1 : ℝ) ^ (j + 1)) := by
      have hint_eq :
          (∫ x in (-l)..l, formalSecondOscillatory l c d x * Real.cos ((j + 1 : ℕ) * π * x / l)) =
            ∫ x in (-l)..l, (formalSecondIntegral l c₀ c d (-l) - c₀ * x ^ 2 / 4) *
              Real.cos ((j + 1 : ℕ) * π * x / l) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le hml.le] at hx; rw [hG_Icc x hx]
      rw [fourierCosCoeff_def, hint_eq,
        show (fun x : ℝ ↦ (formalSecondIntegral l c₀ c d (-l) - c₀ * x ^ 2 / 4) *
            Real.cos ((j + 1 : ℕ) * π * x / l)) =
          fun x ↦ formalSecondIntegral l c₀ c d (-l) * Real.cos ((j + 1 : ℕ) * π * x / l) -
            (c₀ / 4) * (x ^ 2 * Real.cos ((j + 1 : ℕ) * π * x / l)) from by ext x; ring,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        show ∫ x in (-l)..l, Real.cos ((j + 1 : ℕ) * π * x / l) = 0 from by
          simpa using integral_cos_int_mul_pi_div hl.ne' (m := ((j + 1 : ℕ) : ℤ)) (by omega),
        mul_zero, zero_sub, integral_sq_mul_cos_Icc hl (j + 1) (by omega)]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      field_simp [hl.ne', Real.pi_ne_zero, hj1]
    have hne : -(l / ((j + 1 : ℕ) * π)) ^ 2 ≠ 0 := by
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      exact neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero hl.ne' (mul_ne_zero hj1 Real.pi_ne_zero)))
    exact mul_left_cancel₀ hne (h1.symm.trans h2)
  have hc0 : c₀ = 0 := by
    have hca := (tendsto_zero_iff_norm_tendsto_zero).mp (hc.comp (tendsto_add_atTop_nat 1))
    have hconst : Tendsto (fun _ : ℕ ↦ |c₀|) atTop (𝓝 0) := hca.congr fun j ↦ by
      rw [Function.comp_apply, Real.norm_eq_abs, hc_alt j, abs_mul, abs_neg_one_pow, mul_one]
    exact abs_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst)
  refine ⟨hc0, fun k hk ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  refine ⟨by rw [hc_alt j, hc0, zero_mul], ?_⟩
  have hG_sin : fourierSinCoeff l (formalSecondOscillatory l c d) (j + 1) = 0 := by
    have hint_eq :
        (∫ x in (-l)..l, formalSecondOscillatory l c d x * Real.sin ((j + 1 : ℕ) * π * x / l)) =
          ∫ x in (-l)..l, formalSecondIntegral l c₀ c d (-l) *
            Real.sin ((j + 1 : ℕ) * π * x / l) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hml.le] at hx
        rw [hG_Icc x hx, hc0, zero_mul, zero_div, sub_zero]
    rw [fourierSinCoeff_def, hint_eq, intervalIntegral.integral_const_mul,
      show ∫ x in (-l)..l, Real.sin ((j + 1 : ℕ) * π * x / l) = 0 from by
        simpa using integral_sin_int_mul_pi_div hl.ne' (m := ((j + 1 : ℕ) : ℤ)),
      mul_zero, mul_zero]
  have h1 := fourierSinCoeff_formalSecondOscillatory hl hc hd j
  rw [hG_sin] at h1
  have hne : -(l / ((j + 1 : ℕ) * π)) ^ 2 ≠ 0 := by
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    exact neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero hl.ne' (mul_ne_zero hj1 Real.pi_ne_zero)))
  exact (mul_eq_zero.mp h1.symm).resolve_left hne

/-- **Cantor's Uniqueness Theorem on `[-l, l)`** (`0 < l`). -/
theorem eq_zero_of_tendsto_trigPartialSum_Ico {l c₀ : ℝ} (hl : 0 < l) {c d : ℕ → ℝ}
    (htend : ∀ x ∈ Set.Ico (-l) l, Tendsto (fun N ↦ trigPartialSum l c₀ c d N x) atTop (𝓝 0)) :
    c₀ = 0 ∧ ∀ k : ℕ, 1 ≤ k → c k = 0 ∧ d k = 0 :=
  eq_zero_of_tendsto_trigPartialSum_Ioo hl fun x hx ↦ htend x (Set.Ioo_subset_Ico_self hx)

/-- **Two-Series Uniqueness on `(-l, l)`**. -/
theorem eq_of_tendsto_trigPartialSum_Ioo {l c₀₁ c₀₂ : ℝ} (hl : 0 < l)
    {c₁ c₂ d₁ d₂ : ℕ → ℝ} {f : ℝ → ℝ}
    (h₁ : ∀ x ∈ Set.Ioo (-l) l, Tendsto (fun N ↦ trigPartialSum l c₀₁ c₁ d₁ N x) atTop (𝓝 (f x)))
    (h₂ : ∀ x ∈ Set.Ioo (-l) l, Tendsto (fun N ↦ trigPartialSum l c₀₂ c₂ d₂ N x) atTop (𝓝 (f x))) :
    c₀₁ = c₀₂ ∧ ∀ k : ℕ, 1 ≤ k → c₁ k = c₂ k ∧ d₁ k = d₂ k := by
  have hdiff : ∀ x ∈ Set.Ioo (-l) l, Tendsto (fun N ↦
      trigPartialSum l (c₀₁ - c₀₂) (fun k ↦ c₁ k - c₂ k) (fun k ↦ d₁ k - d₂ k) N x)
      atTop (𝓝 0) := fun x hx ↦ by
    have hs := (h₁ x hx).sub (h₂ x hx)
    rw [sub_self] at hs
    exact hs.congr fun N ↦ (trigPartialSum_sub l c₀₁ c₀₂ c₁ c₂ d₁ d₂ N x).symm
  obtain ⟨hc0, hk⟩ := eq_zero_of_tendsto_trigPartialSum_Ioo hl hdiff
  exact ⟨sub_eq_zero.mp hc0, fun k hk1 ↦ ⟨sub_eq_zero.mp (hk k hk1).1, sub_eq_zero.mp (hk k hk1).2⟩⟩

/-- **Two-Series Uniqueness on `[-l, l)`**. -/
theorem eq_of_tendsto_trigPartialSum_Ico {l c₀₁ c₀₂ : ℝ} (hl : 0 < l)
    {c₁ c₂ d₁ d₂ : ℕ → ℝ} {f : ℝ → ℝ}
    (h₁ : ∀ x ∈ Set.Ico (-l) l, Tendsto (fun N ↦ trigPartialSum l c₀₁ c₁ d₁ N x) atTop (𝓝 (f x)))
    (h₂ : ∀ x ∈ Set.Ico (-l) l, Tendsto (fun N ↦ trigPartialSum l c₀₂ c₂ d₂ N x) atTop (𝓝 (f x))) :
    c₀₁ = c₀₂ ∧ ∀ k : ℕ, 1 ≤ k → c₁ k = c₂ k ∧ d₁ k = d₂ k :=
  eq_of_tendsto_trigPartialSum_Ioo hl
    (fun x hx ↦ h₁ x (Set.Ioo_subset_Ico_self hx)) (fun x hx ↦ h₂ x (Set.Ioo_subset_Ico_self hx))

end RiemannSecondIntegral

/-! ### 2. $\ell^1$ Fourier Coefficient Identification and Sharpness / Benchmark Witnesses -/

section L1BridgeAndWitnesses

private lemma eqOn_Ioo_ae_integral_congr {l : ℝ} (hl : 0 < l) {f g m : ℝ → ℝ}
    (heq : ∀ x ∈ Set.Ioo (-l) l, f x = g x) :
    ∫ x in (-l)..l, f x * m x = ∫ x in (-l)..l, g x * m x := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le (neg_lt_self hl).le]
  have hne : ({l} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr Real.volume_singleton
  filter_upwards [hne] with x (hxne : x ≠ l) hxIoc
  rw [heq x ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hxne⟩]

/-- If `trigPartialSum l c₀ c d N x → f x` pointwise on `Set.Ioo (-l) l` and
`Summable (fun k ↦ |c (k + 1)| + |d (k + 1)|)`, then `fourierCosCoeff l f 0 = c₀` and
`fourierCosCoeff l f (k + 1) = c (k + 1)` for all `k : ℕ`. -/
theorem fourierCosCoeff_eq_of_tendsto_trigPartialSum_of_summable {l c₀ : ℝ} (hl : 0 < l)
    {c d : ℕ → ℝ} {f : ℝ → ℝ}
    (hsum : Summable fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|)
    (htend : ∀ x ∈ Set.Ioo (-l) l, Tendsto (fun N ↦ trigPartialSum l c₀ c d N x) atTop (𝓝 (f x))) :
    fourierCosCoeff l f 0 = c₀ ∧ ∀ k : ℕ, fourierCosCoeff l f (k + 1) = c (k + 1) := by
  have heq : ∀ x ∈ Set.Ioo (-l) l, f x = trigSeries l c₀ c d x := fun x hx ↦
    tendsto_nhds_unique (htend x hx)
      ((tendstoUniformly_trigPartialSum_of_summable l c₀ hsum).tendsto_at x)
  have hcongr (k : ℕ) : fourierCosCoeff l f k = fourierCosCoeff l (trigSeries l c₀ c d) k := by
    rw [fourierCosCoeff_def, fourierCosCoeff_def, eqOn_Ioo_ae_integral_congr hl heq]
  exact ⟨(hcongr 0).trans (fourierCosCoeff_trigSeries_zero hl c₀ hsum),
    fun k ↦ (hcongr (k + 1)).trans (fourierCosCoeff_trigSeries_succ hl c₀ hsum k)⟩

/-- If `trigPartialSum l c₀ c d N x → f x` pointwise on `Set.Ioo (-l) l` and
`Summable (fun k ↦ |c (k + 1)| + |d (k + 1)|)`, then
`fourierSinCoeff l f (k + 1) = d (k + 1)` for all `k : ℕ`. -/
theorem fourierSinCoeff_eq_of_tendsto_trigPartialSum_of_summable {l c₀ : ℝ} (hl : 0 < l)
    {c d : ℕ → ℝ} {f : ℝ → ℝ}
    (hsum : Summable fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|)
    (htend : ∀ x ∈ Set.Ioo (-l) l, Tendsto (fun N ↦ trigPartialSum l c₀ c d N x) atTop (𝓝 (f x)))
    (k : ℕ) :
    fourierSinCoeff l f (k + 1) = d (k + 1) := by
  have heq : ∀ x ∈ Set.Ioo (-l) l, f x = trigSeries l c₀ c d x := fun x hx ↦
    tendsto_nhds_unique (htend x hx)
      ((tendstoUniformly_trigPartialSum_of_summable l c₀ hsum).tendsto_at x)
  have hcongr : fourierSinCoeff l f (k + 1) = fourierSinCoeff l (trigSeries l c₀ c d) (k + 1) := by
    rw [fourierSinCoeff_def, fourierSinCoeff_def, eqOn_Ioo_ae_integral_congr hl heq]
  exact hcongr.trans (fourierSinCoeff_trigSeries_succ hl c₀ hsum k)

private lemma fourierCoeffOn_ofReal_eq_fourierCoeffs {l : ℝ} (hl : 0 < l) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume (-l) l) (n : ℤ) :
    AddCircle.fourierCoeffOn (neg_lt_self hl) (fun x : ℝ ↦ (h x : ℂ)) n =
      (1 / 2 : ℂ) * ((fourierCosCoeff l h n.natAbs : ℝ) : ℂ) -
        Complex.I * ((n.sign : ℝ) / 2 : ℂ) * ((fourierSinCoeff l h n.natAbs : ℝ) : ℂ) := by
  rw [AddCircle.fourierCoeffOn_eq_integral, Complex.real_smul]
  simp only [smul_eq_mul]
  have hperiod : l - (-l) = 2 * l := by ring
  have harg (x : ℝ) :
      AddCircle.fourier (-n) (x : AddCircle (l - (-l))) * (h x : ℂ) =
        ((h x * Real.cos (n.natAbs * π * x / l) : ℝ) : ℂ) -
          Complex.I * (n.sign : ℝ) * ((h x * Real.sin (n.natAbs * π * x / l) : ℝ) : ℂ) := by
    rw [AddCircle.fourier_coe_apply, hperiod,
      show 2 * π * Complex.I * (-n : ℤ) * x / ((2 * l : ℝ) : ℂ) =
          ((-(n * π * x / l) : ℝ) : ℂ) * Complex.I from by
        push_cast; field_simp [hl.ne'],
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    rcases le_or_gt 0 n with hn | hn
    · have hnat : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn
      have hsign : (n.sign : ℝ) = if n = 0 then 0 else 1 := by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · simp [Int.sign_eq_one_iff_pos.mpr (lt_of_le_of_ne hn hn0.symm), hn0]
      have hnr : (n : ℝ) = (n.natAbs : ℝ) := by
        rw [← Int.cast_natCast n.natAbs, hnat]
      rw [hnr, hsign]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [hn0, ↓reduceIte, Complex.ofReal_one, mul_one, Complex.ofReal_neg,
          Complex.ofReal_mul]
        ring
    · have hnat : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hn.le
      have hsign : (n.sign : ℝ) = -1 := by
        exact_mod_cast Int.sign_eq_neg_one_iff_neg.mpr hn
      have hcos_eq : Real.cos (-(n.natAbs : ℝ) * π * x / l) =
          Real.cos ((n.natAbs : ℝ) * π * x / l) := by
        rw [show -(n.natAbs : ℝ) * π * x / l = -((n.natAbs : ℝ) * π * x / l) from by ring,
          Real.cos_neg]
      have hsin_eq : Real.sin (-(n.natAbs : ℝ) * π * x / l) =
          -Real.sin ((n.natAbs : ℝ) * π * x / l) := by
        rw [show -(n.natAbs : ℝ) * π * x / l = -((n.natAbs : ℝ) * π * x / l) from by ring,
          Real.sin_neg]
      have hnr : (n : ℝ) = -(n.natAbs : ℝ) := by
        have : n = -(n.natAbs : ℤ) := by omega
        exact_mod_cast this
      rw [hnr, hsign, hcos_eq, hsin_eq]
      simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_mul]; ring
  have hcos_int : IntervalIntegrable
      (fun x : ℝ ↦ ((h x * Real.cos (n.natAbs * π * x / l) : ℝ) : ℂ)) volume (-l) l := by
    have h0 := hh.mul_continuousOn
      (Continuous.continuousOn (f := fun x : ℝ ↦ Real.cos (n.natAbs * π * x / l)) (by fun_prop))
    exact ⟨Complex.ofRealCLM.integrable_comp h0.1, Complex.ofRealCLM.integrable_comp h0.2⟩
  have hsin_int : IntervalIntegrable
      (fun x : ℝ ↦ ((h x * Real.sin (n.natAbs * π * x / l) : ℝ) : ℂ)) volume (-l) l := by
    have h0 := hh.mul_continuousOn
      (Continuous.continuousOn (f := fun x : ℝ ↦ Real.sin (n.natAbs * π * x / l)) (by fun_prop))
    exact ⟨Complex.ofRealCLM.integrable_comp h0.1, Complex.ofRealCLM.integrable_comp h0.2⟩
  simp_rw [harg]
  rw [intervalIntegral.integral_sub hcos_int (hsin_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hperiod, fourierCosCoeff_def, fourierSinCoeff_def]
  push_cast; field_simp [hl.ne']

/-- **Continuous $\ell^1$ Fourier Representation on `[-l, l]`**: if `0 < l`, `f` is continuous
on `[-l, l]`, and its real Fourier coefficients `c k := fourierCosCoeff l f k`,
`d k := fourierSinCoeff l f k` satisfy `Summable (fun k ↦ |c (k + 1)| + |d (k + 1)|)`, then `f`
agrees everywhere on `[-l, l]` with `trigSeries l (c 0) c d`. -/
theorem eqOn_Icc_trigSeries_of_continuousOn_of_summable {l : ℝ} (hl : 0 < l) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-l) l))
    (hsum : Summable fun k : ℕ ↦
      |fourierCosCoeff l f (k + 1)| + |fourierSinCoeff l f (k + 1)|) :
    Set.EqOn f (trigSeries l (fourierCosCoeff l f 0) (fourierCosCoeff l f) (fourierSinCoeff l f))
      (Set.Icc (-l) l) := by
  let c₀ := fourierCosCoeff l f 0
  let g := trigSeries l c₀ (fourierCosCoeff l f) (fourierSinCoeff l f)
  have hg_cont : Continuous g := continuous_trigSeries_of_summable l c₀ hsum
  have hml : -l < l := neg_lt_self hl
  have hcoeff_eq (n : ℤ) :
      AddCircle.fourierCoeffOn hml (fun x : ℝ ↦ (f x : ℂ)) n =
        AddCircle.fourierCoeffOn hml (fun x : ℝ ↦ (g x : ℂ)) n := by
    rw [fourierCoeffOn_ofReal_eq_fourierCoeffs hl (hf.intervalIntegrable_of_Icc hml.le) n,
      fourierCoeffOn_ofReal_eq_fourierCoeffs hl (hg_cont.intervalIntegrable (-l) l) n]
    have hcos_eq : fourierCosCoeff l f n.natAbs = fourierCosCoeff l g n.natAbs := by
      cases hn : n.natAbs with
      | zero => exact (fourierCosCoeff_trigSeries_zero hl c₀ hsum).symm
      | succ k => exact (fourierCosCoeff_trigSeries_succ hl c₀ hsum k).symm
    have hsin_eq : fourierSinCoeff l f n.natAbs = fourierSinCoeff l g n.natAbs := by
      cases hn : n.natAbs with
      | zero => simp
      | succ k => exact (fourierSinCoeff_trigSeries_succ hl c₀ hsum k).symm
    rw [hcos_eq, hsin_eq]
  have hfC : ContinuousOn (fun x : ℝ ↦ (f x : ℂ)) (Set.uIcc (-l) l) := by
    rw [Set.uIcc_of_le hml.le]; exact Complex.continuous_ofReal.comp_continuousOn hf
  have heqC := TauCeti.eqOn_Icc_of_fourierCoeffOn_eq hml hfC
    (Complex.continuous_ofReal.comp hg_cont).continuousOn hcoeff_eq
  intro x hx; exact Complex.ofReal_injective (heqC hx)

/-- **Hypothesis-Sharpness Witness (Non-decaying Cosine Series)**: for any `l > 0` and `u < v`,
the constant-coefficient cosine series `trigPartialSum l 0 (fun _ ↦ 1) (fun _ ↦ 0) N x` fails to
converge on `Set.Ioo u v`. -/
theorem not_forall_mem_Ioo_tendsto_cos_const {l u v : ℝ} (hl : 0 < l) (huv : u < v) :
    ¬∃ f : ℝ → ℝ, ∀ x ∈ Set.Ioo u v,
      Tendsto (fun N ↦ trigPartialSum l 0 (fun _ ↦ 1) (fun _ ↦ 0) N x) atTop (𝓝 (f x)) := by
  rintro ⟨f, hf⟩
  obtain ⟨hc, _⟩ := tendsto_zero_of_tendsto_trigPartialSum_Ioo hl huv hf
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hc
  norm_num at h10

/-- **Hypothesis-Sharpness Witness (Endpoint Jump on `[-l, l]`)**: for any `l > 0`, the Fourier
coefficients of `id` on `[-l, l]` cannot satisfy `Summable (fun k ↦ |a_{k+1}| + |b_{k+1}|)`
because `(-l) ≠ l`. -/
theorem not_summable_fourierCoeff_id {l : ℝ} (hl : 0 < l) :
    ¬Summable fun k : ℕ ↦
      |fourierCosCoeff l id (k + 1)| + |fourierSinCoeff l id (k + 1)| := by
  intro hsum
  have heq := eqOn_Icc_trigSeries_of_continuousOn_of_summable hl continuous_id.continuousOn hsum
  have hml : -l ≤ l := (neg_lt_self hl).le
  have hper := (periodic_trigSeries hl.ne' (fourierCosCoeff l id 0) (fourierCosCoeff l id)
    (fourierSinCoeff l id) (-l)).symm
  rw [show -l + 2 * l = l from by ring] at hper
  have hid : (-l : ℝ) = l := (heq (Set.left_mem_Icc.mpr hml)).trans
    (hper.trans (heq (Set.right_mem_Icc.mpr hml)).symm)
  linarith

/-- **Non-degenerate Positive Witness on `[-π, π]`** for `1 / 2 + Real.cos x`. -/
theorem witness_pi_one_half_add_cos (x : ℝ) :
    let c : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
    let d : ℕ → ℝ := fun _ ↦ 0
    trigSeries π 1 c d x = 1 / 2 + Real.cos x ∧
      fourierCosCoeff π (fun t ↦ 1 / 2 + Real.cos t) 0 = 1 ∧
      fourierCosCoeff π (fun t ↦ 1 / 2 + Real.cos t) 1 = 1 ∧
      fourierSinCoeff π (fun t ↦ 1 / 2 + Real.cos t) 1 = 0 ∧
      formalSecondIntegral π 1 c d x = x ^ 2 / 4 - Real.cos x ∧
      HasSchwarzDerivAt (formalSecondIntegral π 1 c d) (1 / 2 + Real.cos x) x := by
  intro c d
  have hsum : Summable fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)| := by
    have hfun' :
        (fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|) = fun k ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k; cases k <;> simp [c, d]
    rw [hfun']
    exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      have hk0 : k ≠ 0 := by simpa using hk
      simp [hk0]
  have htrig (t : ℝ) : trigSeries π 1 c d t = 1 / 2 + Real.cos t := by
    rw [trigSeries_def, tsum_eq_single 0]
    · simp [c, d, Real.pi_ne_zero]
    · intro k hk; simp [c, d, hk]
  have hfun : (fun t : ℝ ↦ 1 / 2 + Real.cos t) = trigSeries π 1 c d :=
    funext fun t ↦ (htrig t).symm
  have hF : formalSecondIntegral π 1 c d x = x ^ 2 / 4 - Real.cos x := by
    rw [formalSecondIntegral_def, tsum_eq_single 0]
    · simp [c, d, Real.pi_ne_zero]
    · intro k hk; simp [c, d, hk]
  have hc0 : Tendsto c atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ ite_eq_right (by omega)
  have hpt : Tendsto (fun N ↦ trigPartialSum π 1 c d N x) atTop (𝓝 (1 / 2 + Real.cos x)) := by
    rw [← htrig x]; exact (tendstoUniformly_trigPartialSum_of_summable π 1 hsum).tendsto_at x
  refine ⟨htrig x, ?_, ?_, ?_, hF,
    hasSchwarzDerivAt_formalSecondIntegral Real.pi_pos hc0 tendsto_const_nhds hpt⟩
  · rw [hfun]; exact fourierCosCoeff_trigSeries_zero Real.pi_pos 1 hsum
  · rw [hfun]; exact fourierCosCoeff_trigSeries_succ Real.pi_pos 1 hsum 0
  · rw [hfun]; exact fourierSinCoeff_trigSeries_succ Real.pi_pos 1 hsum 0

end L1BridgeAndWitnesses

end Fourier
