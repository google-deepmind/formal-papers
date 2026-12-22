module

public import PaperLib.InformationTheory.DifferentialPrivacy.RenyiMoments

import PaperLib.InformationTheory.Renyi.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Non-Asymptotic Subsampled Gaussian Moments Bound

This module proves the non-asymptotic privacy-amplification-by-subsampling moments bounds for
isotropic Euclidean Gaussian mechanisms together with concrete positive and negative differential
privacy witnesses:

1. **Elementary binomial exponential-moment recursion**:
   `binomial_exp_moment_le` bounds $\sum_{j=0}^{N} \binom{N}{j} (1 - q)^{N - j} q^j
   \exp(b j (j - 1)) \le \exp(6 b N (N - 1) q^2)$ whenever $2 b (N - 1) \le 1$.
2. **Subsampled Gaussian Hellinger integral and reflection symmetry**:
   exact binomial expansion `hellingerIntegral_subsampled_eq_sum`, the Abadi et al. /
   Mironov–Talwar–Zhang upper bound `hellingerIntegral_subsampled_multivariateGaussian_le`, and the
   pointwise reflection-symmetry inequality `hellingerIntegral_multivariateGaussian_subsampled_le`
   for $H_{n+1}(P_0 \Vert (1 - q) P_0 + q P_1) \le H_{n+1}((1 - q) P_0 + q P_1 \Vert P_0)$.
3. **Replacement-adjacency mixture moments bound**:
   finite convex combination convexity `hellingerIntegral_sum_smul_le` and the Cauchy–Schwarz +
   convexity privacy loss log-MGF bound
   `privacyLogMGF_subsampled_multivariateGaussian_replacement_le` for
   $(1 - q) M + q P_1$ vs.\ $(1 - q) M + q P_2$.
4. **Positive and negative witnesses**:
   exact evaluation `renyiDiv_two_gaussianReal_one_zero` at $(m_1, m_2, v, \alpha) = (1, 0, 1, 2)$,
   positive Gaussian mechanism DP witness `isDifferentiallyPrivate_bool_multivariateGaussian_pos` on
   `Fin 2 → Bool`, and negative witnesses
   `not_isApproxIndistinguishable_gaussianReal_zero_var_forall` and
   `not_isApproxIndistinguishable_gaussianReal_small_var` showing that zero variance and
   insufficiently large variance fail approximate differential privacy.

## Main declarations

- `InformationTheory.binomial_exp_moment_le`.
- `InformationTheory.hellingerIntegral_subsampled_eq_sum`,
  `InformationTheory.hellingerIntegral_subsampled_multivariateGaussian_le`,
  `InformationTheory.hellingerIntegral_multivariateGaussian_subsampled_le`,
  `InformationTheory.hellingerIntegral_sum_smul_le`,
  `InformationTheory.privacyLogMGF_subsampled_multivariateGaussian_replacement_le`.
- `InformationTheory.renyiDiv_two_gaussianReal_one_zero`,
  `InformationTheory.isDifferentiallyPrivate_bool_multivariateGaussian_pos`,
  `InformationTheory.not_isApproxIndistinguishable_gaussianReal_zero_var_forall`,
  `InformationTheory.not_isApproxIndistinguishable_gaussianReal_small_var`.

## References

* Qiang Li, Michal Yemini, Hoi-To Wai, *Clipped SGD Algorithms for Performative Prediction:
  Tight Bounds for Clipping Bias and Remedies*, arXiv:2404.10995 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### Elementary binomial exponential-moment recursion -/

section BinomialRecursion

private lemma exp_le_one_add_two_mul_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + 2 * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.2 hu1) hu0 (sub_add_cancel 1 u)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  nlinarith [Real.exp_one_lt_three]

private noncomputable def binomTerm (q b : ℝ) (k j : ℕ) : ℝ :=
  (k.choose j : ℝ) * (1 - q) ^ (k - j) * q ^ j * Real.exp (b * (j : ℝ) * ((j : ℝ) - 1))

private noncomputable def binomExpMoment (q b : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), binomTerm q b k j

private lemma binomTerm_nonneg {q b : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (k j : ℕ) :
    0 ≤ binomTerm q b k j := by
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 hq.2; have hq0 : 0 ≤ q := hq.1
  dsimp [binomTerm]; positivity

private lemma binomExpMoment_one (q b : ℝ) : binomExpMoment q b 1 = 1 := by
  simp [binomExpMoment, binomTerm, Finset.sum_range_succ]

private lemma binomExpMoment_succ (q b : ℝ) (k : ℕ) :
    binomExpMoment q b (k + 1) =
      (1 - q) * binomExpMoment q b k +
        q * ∑ j ∈ Finset.range (k + 1), binomTerm q b k j * Real.exp (2 * b * (j : ℝ)) := by
  unfold binomExpMoment
  rw [Finset.sum_range_succ']
  have hsplit : ∑ m ∈ Finset.range (k + 1), binomTerm q b (k + 1) (m + 1) =
      (∑ m ∈ Finset.range (k + 1),
        (k.choose (m + 1) : ℝ) * (1 - q) ^ (k + 1 - (m + 1)) * q ^ (m + 1) *
          Real.exp (b * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1))) +
      q * ∑ m ∈ Finset.range (k + 1), binomTerm q b k m * Real.exp (2 * b * (m : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : Real.exp (b * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) =
        Real.exp (b * (m : ℝ) * ((m : ℝ) - 1)) * Real.exp (2 * b * (m : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    dsimp [binomTerm]
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ, pow_succ', hexp]; ring
  have hfirst : (1 - q) * ∑ j ∈ Finset.range (k + 1), binomTerm q b k j =
      (∑ m ∈ Finset.range (k + 1),
        (k.choose (m + 1) : ℝ) * (1 - q) ^ (k + 1 - (m + 1)) * q ^ (m + 1) *
          Real.exp (b * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1))) +
      binomTerm q b (k + 1) 0 := by
    rw [Finset.sum_range_succ' (binomTerm q b k) k, mul_add, Finset.mul_sum,
      Finset.sum_range_succ (n := k)]
    simp only [binomTerm, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m + 1 ≤ k := Finset.mem_range.1 hm
      rw [Nat.succ_sub_succ, show k - m = (k - (m + 1)) + 1 by omega, pow_succ']; ring
    · simp [pow_succ']
  rw [hsplit, hfirst]; ring

private lemma binomExpMoment_le_succ {q b : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b) (k : ℕ) :
    binomExpMoment q b k ≤ binomExpMoment q b (k + 1) := by
  rw [binomExpMoment_succ]
  have hle : binomExpMoment q b k ≤
      ∑ j ∈ Finset.range (k + 1), binomTerm q b k j * Real.exp (2 * b * (j : ℝ)) :=
    Finset.sum_le_sum fun j _ ↦
      le_mul_of_one_le_right (binomTerm_nonneg hq k j) (Real.one_le_exp (by positivity))
  nlinarith [hq.1]

private lemma binomExpMoment_succ_le {q b : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b)
    {k : ℕ} (hk1 : 1 ≤ k) (hbk : 2 * b * (k : ℝ) ≤ 1) :
    binomExpMoment q b (k + 1) ≤ Real.exp (12 * b * (k : ℝ) * q ^ 2) * binomExpMoment q b k := by
  have hdiff : binomExpMoment q b (k + 1) - binomExpMoment q b k =
      q * ∑ j ∈ Finset.range (k + 1), binomTerm q b k j * (Real.exp (2 * b * (j : ℝ)) - 1) := by
    rw [binomExpMoment_succ, Finset.mul_sum]
    unfold binomExpMoment
    rw [show (1 - q) * ∑ j ∈ Finset.range (k + 1), binomTerm q b k j +
        (∑ j ∈ Finset.range (k + 1), q * (binomTerm q b k j * Real.exp (2 * b * (j : ℝ)))) -
        ∑ j ∈ Finset.range (k + 1), binomTerm q b k j =
        (∑ j ∈ Finset.range (k + 1), q * (binomTerm q b k j * Real.exp (2 * b * (j : ℝ)))) -
        q * ∑ j ∈ Finset.range (k + 1), binomTerm q b k j by ring,
      Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hstep1 : ∑ j ∈ Finset.range (k + 1), binomTerm q b k j * (Real.exp (2 * b * (j : ℝ)) - 1) ≤
      ∑ j ∈ Finset.range (k + 1), binomTerm q b k j * (4 * b * (j : ℝ)) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjle : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    have hexp := exp_le_one_add_two_mul_of_mem_Icc (by positivity)
      ((mul_le_mul_of_nonneg_left hjle (by positivity)).trans hbk)
    exact mul_le_mul_of_nonneg_left (by linarith) (binomTerm_nonneg hq k j)
  have hk_range : Finset.range k = Finset.range ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk1]
  have hshift : ∑ j ∈ Finset.range (k + 1), binomTerm q b k j * (4 * b * (j : ℝ)) ≤
      12 * b * (k : ℝ) * q * binomExpMoment q b (k - 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero, hk_range]
    calc
      ∑ m ∈ Finset.range ((k - 1) + 1), binomTerm q b k (m + 1) * (4 * b * ((m + 1 : ℕ) : ℝ))
          = ∑ m ∈ Finset.range ((k - 1) + 1),
              (4 * b * (k : ℝ) * q) * (binomTerm q b (k - 1) m * Real.exp (2 * b * (m : ℝ))) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hch : (k : ℝ) * ((k - 1).choose m : ℝ) =
                (k.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
              have h := Nat.add_one_mul_choose_eq (k - 1) m
              rw [Nat.sub_add_cancel hk1] at h; exact_mod_cast h
            have hexp : Real.exp (b * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) =
                Real.exp (b * (m : ℝ) * ((m : ℝ) - 1)) * Real.exp (2 * b * (m : ℝ)) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            dsimp [binomTerm]
            rw [hexp, pow_succ, show k - (m + 1) = (k - 1) - m by omega]
            calc
              (k.choose (m + 1) : ℝ) * (1 - q) ^ ((k - 1) - m) * (q ^ m * q) *
                  (Real.exp (b * (m : ℝ) * ((m : ℝ) - 1)) * Real.exp (2 * b * (m : ℝ))) *
                    (4 * b * ((m + 1 : ℕ) : ℝ))
                  = 4 * b * ((k.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) * q *
                      ((1 - q) ^ ((k - 1) - m) * q ^ m *
                        Real.exp (b * (m : ℝ) * ((m : ℝ) - 1)) * Real.exp (2 * b * (m : ℝ))) := by
                    ring
              _ = (4 * b * (k : ℝ) * q) * (((k - 1).choose m : ℝ) * (1 - q) ^ ((k - 1) - m) *
                    q ^ m * Real.exp (b * (m : ℝ) * ((m : ℝ) - 1)) *
                      Real.exp (2 * b * (m : ℝ))) := by
                    rw [← hch]; ring
      _ ≤ ∑ m ∈ Finset.range ((k - 1) + 1),
            (4 * b * (k : ℝ) * q) * (binomTerm q b (k - 1) m * 3) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hmle : (m : ℝ) ≤ (k : ℝ) := by
              have hmk : m < (k - 1) + 1 := Finset.mem_range.1 hm
              exact_mod_cast (by omega : m ≤ k)
            have hu1 : 2 * b * (m : ℝ) ≤ 1 :=
              (mul_le_mul_of_nonneg_left hmle (by positivity)).trans hbk
            have hexp3 : Real.exp (2 * b * (m : ℝ)) ≤ 3 := by
              linarith [exp_le_one_add_two_mul_of_mem_Icc (by positivity) hu1]
            have hcoef : 0 ≤ 4 * b * (k : ℝ) * q * binomTerm q b (k - 1) m :=
              mul_nonneg (by have := hq.1; positivity) (binomTerm_nonneg hq (k - 1) m)
            nlinarith
      _ = 12 * b * (k : ℝ) * q * binomExpMoment q b (k - 1) := by
            unfold binomExpMoment; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hmono : binomExpMoment q b (k - 1) ≤ binomExpMoment q b k := by
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
    simpa [hk_eq] using binomExpMoment_le_succ hq hb (k - 1)
  have hsum_le : ∑ j ∈ Finset.range (k + 1), binomTerm q b k j * (Real.exp (2 * b * (j : ℝ)) - 1) ≤
      12 * b * (k : ℝ) * q * binomExpMoment q b k :=
    hstep1.trans (hshift.trans (mul_le_mul_of_nonneg_left hmono (by have := hq.1; positivity)))
  have h1 : binomExpMoment q b (k + 1) ≤ (1 + 12 * b * (k : ℝ) * q ^ 2) * binomExpMoment q b k := by
    have hqmul := mul_le_mul_of_nonneg_left hsum_le hq.1
    linarith [hdiff]
  have hnonneg : 0 ≤ binomExpMoment q b k :=
    Finset.sum_nonneg fun j _ ↦ binomTerm_nonneg hq k j
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hnonneg)
  linarith [Real.add_one_le_exp (12 * b * (k : ℝ) * q ^ 2)]

/-- **Elementary binomial exponential-moment bound**: for $q \in [0, 1]$, $b \ge 0$, and
$N \ge 1$ satisfying $2 b (N - 1) \le 1$,
$\sum_{j=0}^{N} \binom{N}{j} (1 - q)^{N - j} q^j \exp(b j (j - 1)) \le
\exp\bigl(6 b N (N - 1) q^2\bigr)$. -/
theorem binomial_exp_moment_le {q b : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b)
    {N : ℕ} (hN : 1 ≤ N) (hbN : 2 * b * (N - 1 : ℝ) ≤ 1) :
    ∑ j ∈ Finset.range (N + 1),
        (N.choose j : ℝ) * (1 - q) ^ (N - j) * q ^ j * Real.exp (b * (j : ℝ) * ((j : ℝ) - 1)) ≤
      Real.exp (6 * b * (N : ℝ) * ((N : ℝ) - 1) * q ^ 2) := by
  change binomExpMoment q b N ≤ Real.exp (6 * b * (N : ℝ) * ((N : ℝ) - 1) * q ^ 2)
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      binomExpMoment q b k ≤ Real.exp (6 * b * (k : ℝ) * ((k : ℝ) - 1) * q ^ 2) := by
    intro k hk1 hkN
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [binomExpMoment_one]
      · have hk1' : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hkm : (k : ℝ) ≤ (N : ℝ) - 1 := by
          have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hkN
          linarith
        have hstep := binomExpMoment_succ_le hq hb hk1'
          ((mul_le_mul_of_nonneg_left hkm (by positivity)).trans hbN)
        calc
          binomExpMoment q b (k + 1)
              ≤ Real.exp (12 * b * (k : ℝ) * q ^ 2) * binomExpMoment q b k := hstep
          _ ≤ Real.exp (12 * b * (k : ℝ) * q ^ 2) *
                Real.exp (6 * b * (k : ℝ) * ((k : ℝ) - 1) * q ^ 2) :=
              mul_le_mul_of_nonneg_left (ih hk1' (Nat.le_of_succ_le hkN)) (Real.exp_pos _).le
          _ = Real.exp (6 * b * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * q ^ 2) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
  exact hind N hN le_rfl

end BinomialRecursion

/-! ### Subsampled Gaussian bounds, reflection symmetry, and replacement mixture bound -/

section SubsampledGaussianBounds

private lemma rnDeriv_subsampled_ae {X : Type*} [MeasurableSpace X]
    {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (q : ℝ) :
    (ENNReal.ofReal (1 - q) • P₀ + ENNReal.ofReal q • P₁).rnDeriv P₀ =ᵐ[P₀]
      fun x ↦ ENNReal.ofReal (1 - q) + ENNReal.ofReal q * P₁.rnDeriv P₀ x := by
  have _ : SFinite P₀ := inferInstance; have _ : SigmaFinite P₀ := inferInstance
  have _ : SFinite P₁ := inferInstance
  have _ := Measure.haveLebesgueDecomposition_of_sigmaFinite P₀ P₀
  have _ := Measure.haveLebesgueDecomposition_of_sigmaFinite P₁ P₀
  have _ : IsFiniteMeasure (ENNReal.ofReal (1 - q) • P₀) := ⟨by simp⟩
  have _ : IsFiniteMeasure (ENNReal.ofReal q • P₁) := ⟨by simp⟩
  have ha1 := Measure.rnDeriv_add (ENNReal.ofReal (1 - q) • P₀) (ENNReal.ofReal q • P₁) P₀
  have ha2 := Measure.rnDeriv_smul_left_of_ne_top P₀ P₀
    (r := ENNReal.ofReal (1 - q)) ENNReal.ofReal_ne_top
  have ha3 := Measure.rnDeriv_smul_left_of_ne_top P₁ P₀
    (r := ENNReal.ofReal q) ENNReal.ofReal_ne_top
  filter_upwards [ha1, ha2, ha3, P₀.rnDeriv_self] with x hx1 hx2 hx3 hx4
  rw [hx1, Pi.add_apply, hx2, hx3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hx4, mul_one]

/-- **Exact binomial expansion of the subsampled Hellinger integral**: for probability measures
$P_0, P_1$ with $P_1 \ll P_0$, $q \in [0, 1]$, and $n \in \mathbb{N}$,
$H_{n+1}\bigl((1 - q) P_0 + q P_1 \Vert P_0\bigr) =
\sum_{j=0}^{n+1} \binom{n+1}{j} (1 - q)^{n + 1 - j} q^j \int (dP_1 / dP_0)^j \, dP_0$. -/
theorem hellingerIntegral_subsampled_eq_sum {X : Type*} [MeasurableSpace X]
    {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hP₁₀ : P₁ ≪ P₀) (q : ℝ) (n : ℕ) :
    hellingerIntegral (n + 1 : ℝ) (ENNReal.ofReal (1 - q) • P₀ + ENNReal.ofReal q • P₁) P₀ =
      ∑ j ∈ Finset.range (n + 2),
        ((n + 1).choose j : ℝ≥0∞) * ENNReal.ofReal (1 - q) ^ (n + 1 - j) *
          ENNReal.ofReal q ^ j * ∫⁻ x, P₁.rnDeriv P₀ x ^ j ∂P₀ := by
  let Pq : Measure X := ENNReal.ofReal (1 - q) • P₀ + ENNReal.ofReal q • P₁
  have hPq0 : Pq ≪ P₀ := Measure.AbsolutelyContinuous.mk fun E _ hP₀E ↦ by
    simp [Pq, hP₀E, hP₁₀ hP₀E]
  rw [hellingerIntegral_of_pos_of_ac (by positivity) hPq0]
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hpow : ∫⁻ x, Pq.rnDeriv P₀ x ^ ((n : ℝ) + 1) ∂P₀ =
      ∫⁻ x, ∑ j ∈ Finset.range (n + 2),
        ((n + 1).choose j : ℝ≥0∞) * ENNReal.ofReal (1 - q) ^ (n + 1 - j) *
          ENNReal.ofReal q ^ j * P₁.rnDeriv P₀ x ^ j ∂P₀ := by
    refine lintegral_congr_ae ((rnDeriv_subsampled_ae (P₀ := P₀) (P₁ := P₁) q).mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [← hcast, ENNReal.rpow_natCast, hx, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]; ring
  rw [hpow, lintegral_finsetSum _ fun j _ ↦ by fun_prop]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← lintegral_const_mul _ ((Measure.measurable_rnDeriv P₁ P₀).pow_const j)]

/-- **Abadi et al. / Mironov–Talwar–Zhang subsampled Gaussian upper bound**: for $n \in \mathbb{N}$,
$q \in [0, 1]$, $v > 0$, and $m_0, m_1 \in \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ satisfying
$n \Vert m_1 - m_0 \Vert^2 / v \le 1$,
$H_{n+1}\bigl((1 - q)\mathcal{N}(m_0, v I) + q\mathcal{N}(m_1, v I) \Vert
\mathcal{N}(m_0, v I)\bigr) \le \exp\bigl(3 n (n + 1) q^2 \Vert m_1 - m_0 \Vert^2 / v\bigr)$. -/
theorem hellingerIntegral_subsampled_multivariateGaussian_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : ℕ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {v : ℝ≥0} (hv : 0 < v)
    (m₀ m₁ : EuclideanSpace ℝ ι) (hΔ : (n : ℝ) * ‖m₁ - m₀‖ ^ 2 / (v : ℝ) ≤ 1) :
    hellingerIntegral (n + 1 : ℝ)
      (ENNReal.ofReal (1 - q) • multivariateGaussian m₀ ((v : ℝ) • (1 : Matrix ι ι ℝ)) +
        ENNReal.ofReal q • multivariateGaussian m₁ ((v : ℝ) • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian m₀ ((v : ℝ) • (1 : Matrix ι ι ℝ))) ≤
        ENNReal.ofReal (Real.exp
          (3 * (n : ℝ) * ((n : ℝ) + 1) * q ^ 2 * ‖m₁ - m₀‖ ^ 2 / (v : ℝ))) := by
  set P₀ := multivariateGaussian m₀ ((v : ℝ) • (1 : Matrix ι ι ℝ))
  set P₁ := multivariateGaussian m₁ ((v : ℝ) • (1 : Matrix ι ι ℝ))
  have hP₁₀ : P₁ ≪ P₀ := multivariateGaussian_smul_one_absolutelyContinuous m₁ m₀ hv
  rw [hellingerIntegral_subsampled_eq_sum hP₁₀ q n]
  let b : ℝ := ‖m₁ - m₀‖ ^ 2 / (2 * (v : ℝ))
  have hterm : ∀ j : ℕ, ∫⁻ x, P₁.rnDeriv P₀ x ^ j ∂P₀ =
      ENNReal.ofReal (Real.exp (b * (j : ℝ) * ((j : ℝ) - 1))) := fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hj0)
      have hH := hellingerIntegral_multivariateGaussian_smul_one m₁ m₀ hv hjpos
      rw [hellingerIntegral_of_pos_of_ac hjpos hP₁₀] at hH
      simp_rw [ENNReal.rpow_natCast] at hH
      rw [hH]; congr 2; dsimp [b]; ring
  simp_rw [hterm]
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 hq.2; have hq0 : 0 ≤ q := hq.1
  have hrew : ∀ j ∈ Finset.range (n + 2),
      ((n + 1).choose j : ℝ≥0∞) * ENNReal.ofReal (1 - q) ^ (n + 1 - j) * ENNReal.ofReal q ^ j *
          ENNReal.ofReal (Real.exp (b * (j : ℝ) * ((j : ℝ) - 1))) =
        ENNReal.ofReal (((n + 1).choose j : ℝ) * (1 - q) ^ (n + 1 - j) * q ^ j *
          Real.exp (b * (j : ℝ) * ((j : ℝ) - 1))) := fun j _ ↦ by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow h1q, ← ENNReal.ofReal_pow hq0,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1q _)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1q _))
        (pow_nonneg hq0 _))]
  rw [Finset.sum_congr rfl hrew, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbN : 2 * b * ((n + 1 : ℕ) - 1 : ℝ) ≤ 1 := by
    have hcalc : 2 * b * ((n + 1 : ℕ) - 1 : ℝ) = (n : ℝ) * ‖m₁ - m₀‖ ^ 2 / (v : ℝ) := by
      dsimp [b]; push_cast; field_simp [(hv : (0 : ℝ) < v).ne']; ring
    rwa [hcalc]
  refine (binomial_exp_moment_le hq (by positivity) (N := n + 1) (Nat.succ_pos n) hbN).trans_eq ?_
  congr 1; dsimp [b]; push_cast; field_simp [(hv : (0 : ℝ) < v).ne']; ring

private lemma symm_sum_pow_add_inv_pow_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) :
    1 + ∑ j ∈ Finset.Icc 1 n, (a ^ j + (a⁻¹) ^ j) ≤
      1 + ∑ j ∈ Finset.Icc 1 n, (b ^ j + (b⁻¹) ^ j) := by
  refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) 1
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha; have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hinv : (a * b)⁻¹ ^ j ≤ 1 := by
    rw [inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))
  have hid : (b ^ j + (b⁻¹) ^ j) - (a ^ j + (a⁻¹) ^ j) =
      (b ^ j - a ^ j) * (1 - (a * b)⁻¹ ^ j) := by
    rw [inv_pow, inv_pow, inv_pow, mul_pow, mul_inv]; field_simp [ha0.ne', hb0.ne']; ring
  linarith [mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ ha0.le hab j)) (sub_nonneg.2 hinv)]

private lemma pow_succ_sub_inv_pow_eq {u : ℝ} (hu : 0 < u) (n : ℕ) :
    u ^ (n + 1) - (u⁻¹) ^ n =
      (u - 1) * (1 + ∑ j ∈ Finset.Icc 1 n, (u ^ j + (u⁻¹) ^ j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]
    have hsplit : (u - 1) * (1 + (∑ j ∈ Finset.Icc 1 n, (u ^ j + (u⁻¹) ^ j) +
        (u ^ (n + 1) + (u⁻¹) ^ (n + 1)))) =
        (u - 1) * (1 + ∑ j ∈ Finset.Icc 1 n, (u ^ j + (u⁻¹) ^ j)) +
          (u - 1) * (u ^ (n + 1) + (u⁻¹) ^ (n + 1)) := by ring
    rw [hsplit, ← ih, pow_succ u (n + 1), pow_succ (u⁻¹) n]; field_simp [hu.ne']; ring

private lemma pointwise_reflection_ineq_of_one_lt {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) (hr : 1 < r) (n : ℕ) :
    ((p + q * r)⁻¹) ^ n + r * ((p + q / r)⁻¹) ^ n ≤
      (p + q * r) ^ (n + 1) + r * (p + q / r) ^ (n + 1) := by
  set x : ℝ := p + q * r; set y : ℝ := p + q / r
  have hr0 : 0 < r := zero_lt_one.trans hr; have hx1 : 1 < x := by dsimp [x]; nlinarith
  have hy0 : 0 < y := by dsimp [y]; positivity
  have hy1 : y < 1 := by
    dsimp [y]; have hq_lt : q / r < q := (div_lt_iff₀ hr0).2 (by nlinarith); linarith
  have hyinv1 : 1 < y⁻¹ := (one_lt_inv₀ hy0).2 hy1
  have hxy : 1 ≤ x * y := by
    dsimp [x, y]
    have hdiff : (p + q * r) * (p + q / r) - 1 = p * q * (r - 1) ^ 2 / r := by
      have hpq2 : (p + q) ^ 2 = 1 := by rw [hpq, one_pow]
      field_simp [hr0.ne']; nlinarith
    linarith [show 0 ≤ p * q * (r - 1) ^ 2 / r by positivity]
  have hx_sub : x - 1 = r * (1 - y) := by dsimp [x, y]; field_simp [hr0.ne']; nlinarith
  have hS_mono := symm_sum_pow_add_inv_pow_mono hyinv1.le ((inv_le_iff_one_le_mul₀ hy0).2 hxy) n
  have hLx := pow_succ_sub_inv_pow_eq (zero_lt_one.trans hx1) n
  have hLy := pow_succ_sub_inv_pow_eq (zero_lt_one.trans hyinv1) n
  have hLy' : (y⁻¹) ^ n - y ^ (n + 1) =
      (1 - y) * (1 + ∑ j ∈ Finset.Icc 1 n, ((y⁻¹) ^ j + (y⁻¹⁻¹) ^ j)) := by
    have hmul := congrArg (y * ·) hLy
    have hlhs : y * ((y⁻¹) ^ (n + 1) - (y⁻¹⁻¹) ^ n) = (y⁻¹) ^ n - y ^ (n + 1) := by
      rw [inv_inv, pow_succ (y⁻¹) n]; field_simp [hy0.ne']; ring
    have hrhs : y * ((y⁻¹ - 1) * (1 + ∑ j ∈ Finset.Icc 1 n, ((y⁻¹) ^ j + (y⁻¹⁻¹) ^ j))) =
        (1 - y) * (1 + ∑ j ∈ Finset.Icc 1 n, ((y⁻¹) ^ j + (y⁻¹⁻¹) ^ j)) := by
      have hy' : y * (y⁻¹ - 1) = 1 - y := by field_simp [hy0.ne']
      rw [← mul_assoc, hy']
    exact hlhs.symm.trans (hmul.trans hrhs)
  have hdiff_le : r * ((y⁻¹) ^ n - y ^ (n + 1)) ≤ x ^ (n + 1) - (x⁻¹) ^ n := by
    rw [hLx, hLy', ← mul_assoc, ← hx_sub]
    exact mul_le_mul_of_nonneg_left hS_mono (sub_nonneg.2 hx1.le)
  linarith

private lemma pointwise_reflection_ineq {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) (hr : 0 < r) (n : ℕ) :
    ((p + q * r)⁻¹) ^ n + r * ((p + q / r)⁻¹) ^ n ≤
      (p + q * r) ^ (n + 1) + r * (p + q / r) ^ (n + 1) := by
  rcases hp.eq_or_lt with rfl | hp0
  · have hq1 : q = 1 := by linarith
    subst hq1; simp only [zero_add, one_mul, one_div, inv_inv]
    rw [show r * (r⁻¹) ^ (n + 1) = (r⁻¹) ^ n by rw [pow_succ']; field_simp [hr.ne'],
      show r * r ^ n = r ^ (n + 1) by rw [pow_succ']]
    linarith
  rcases hq.eq_or_lt with rfl | hq0
  · have hp1 : p = 1 := by linarith
    subst hp1; simp
  rcases lt_trichotomy r 1 with hr_lt | rfl | hr_gt
  · have hineq := pointwise_reflection_ineq_of_one_lt hp0 hq0 hpq ((one_lt_inv₀ hr).2 hr_lt) n
    have hmul := mul_le_mul_of_nonneg_left hineq hr.le
    have h1 : r * ((p + q * r⁻¹)⁻¹ ^ n + r⁻¹ * (p + q / r⁻¹)⁻¹ ^ n) =
        (p + q * r)⁻¹ ^ n + r * (p + q / r)⁻¹ ^ n := by
      simp only [div_eq_mul_inv, inv_inv]; field_simp [hr.ne']; ring
    have h2 : r * ((p + q * r⁻¹) ^ (n + 1) + r⁻¹ * (p + q / r⁻¹) ^ (n + 1)) =
        (p + q * r) ^ (n + 1) + r * (p + q / r) ^ (n + 1) := by
      simp only [div_eq_mul_inv, inv_inv]; field_simp [hr.ne']; ring
    linarith
  · rw [mul_one, div_one, hpq]; simp
  · exact pointwise_reflection_ineq_of_one_lt hp0 hq0 hpq hr_gt n

/-- **Pointwise reflection symmetry inequality for subsampled Gaussians**: for $n \in \mathbb{N}$,
$q \in [0, 1]$, $v > 0$, and $m_0, m_1 \in \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$,
$H_{n+1}\bigl(\mathcal{N}(m_0, v I) \Vert (1 - q)\mathcal{N}(m_0, v I) +
q\mathcal{N}(m_1, v I)\bigr) \le H_{n+1}\bigl((1 - q)\mathcal{N}(m_0, v I) +
q\mathcal{N}(m_1, v I) \Vert \mathcal{N}(m_0, v I)\bigr)$. -/
theorem hellingerIntegral_multivariateGaussian_subsampled_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : ℕ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {v : ℝ≥0} (hv : 0 < v)
    (m₀ m₁ : EuclideanSpace ℝ ι) :
    hellingerIntegral (n + 1 : ℝ)
      (multivariateGaussian m₀ ((v : ℝ) • (1 : Matrix ι ι ℝ)))
      (ENNReal.ofReal (1 - q) • multivariateGaussian m₀ ((v : ℝ) • (1 : Matrix ι ι ℝ)) +
        ENNReal.ofReal q • multivariateGaussian m₁ ((v : ℝ) • (1 : Matrix ι ι ℝ))) ≤
      hellingerIntegral (n + 1 : ℝ)
        (ENNReal.ofReal (1 - q) • multivariateGaussian m₀ ((v : ℝ) • (1 : Matrix ι ι ℝ)) +
          ENNReal.ofReal q • multivariateGaussian m₁ ((v : ℝ) • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian m₀ ((v : ℝ) • (1 : Matrix ι ι ℝ))) := by
  set P₀ := multivariateGaussian m₀ ((v : ℝ) • (1 : Matrix ι ι ℝ))
  set P₁ := multivariateGaussian m₁ ((v : ℝ) • (1 : Matrix ι ι ℝ))
  let p : ℝ := 1 - q
  have hp0 : 0 ≤ p := sub_nonneg.2 hq.2; have hq0 : 0 ≤ q := hq.1
  let Pq : Measure (EuclideanSpace ℝ ι) := ENNReal.ofReal p • P₀ + ENNReal.ofReal q • P₁
  have _ : IsProbabilityMeasure P₀ := inferInstance
  have _ : IsProbabilityMeasure P₁ := inferInstance
  have _ : IsFiniteMeasure Pq := ⟨by simp [Pq, ENNReal.add_lt_top]⟩
  have _ : SFinite P₀ := inferInstance; have _ : SigmaFinite P₀ := inferInstance
  have _ : SFinite P₁ := inferInstance; have _ : SigmaFinite P₁ := inferInstance
  have _ : SFinite Pq := inferInstance; have _ : SigmaFinite Pq := inferInstance
  have _ := Measure.haveLebesgueDecomposition_of_sigmaFinite P₀ P₁
  have _ := Measure.haveLebesgueDecomposition_of_sigmaFinite P₁ P₀
  have _ := Measure.haveLebesgueDecomposition_of_sigmaFinite P₀ Pq
  have _ := Measure.haveLebesgueDecomposition_of_sigmaFinite Pq P₀
  have hP₁₀ : P₁ ≪ P₀ := multivariateGaussian_smul_one_absolutelyContinuous m₁ m₀ hv
  have hP₀₁ : P₀ ≪ P₁ := multivariateGaussian_smul_one_absolutelyContinuous m₀ m₁ hv
  have hPq₀ : Pq ≪ P₀ := Measure.AbsolutelyContinuous.mk fun E _ hP₀E ↦ by
    simp [Pq, hP₀E, hP₁₀ hP₀E]
  have h₀Pq : P₀ ≪ Pq := by
    rcases eq_or_lt_of_le hq.2 with hq1 | hq1
    · have hPq_eq : Pq = P₁ := by simp [Pq, p, hq1]
      rwa [hPq_eq]
    · exact Measure.AbsolutelyContinuous.mk fun E _ hPqE ↦ by
        have hsmul : (ENNReal.ofReal p • P₀) E = 0 :=
          nonpos_iff_eq_zero.1 (le_self_add.trans_eq hPqE)
        rw [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero] at hsmul
        exact hsmul.resolve_left (not_le.2 (sub_pos.2 hq1))
  let φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ (m₀ + m₁) - z
  have hφ_meas : Measurable φ := by fun_prop
  have hφ_invol : ∀ z, φ (φ z) = z := fun z ↦ by simp [φ]
  have hP₀_map : P₀.map φ = P₁ := by
    simpa [φ, P₀, P₁] using multivariateGaussian_smul_one_map_const_sub m₀ (m₀ + m₁) v
  have hP₁_map : P₁.map φ = P₀ := by
    simpa [φ, P₀, P₁] using multivariateGaussian_smul_one_map_const_sub m₁ (m₀ + m₁) v
  let r : EuclideanSpace ℝ ι → ℝ≥0∞ := P₁.rnDeriv P₀
  have hr_meas : Measurable r := Measure.measurable_rnDeriv P₁ P₀
  have hr_phi_eq : (fun z ↦ P₀.rnDeriv P₁ (φ z)) =ᵐ[P₀] r := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      ((Measure.measurable_rnDeriv P₀ P₁).comp hφ_meas) hr_meas fun s hs _ ↦ ?_
    have hind : s.indicator (fun z ↦ P₀.rnDeriv P₁ (φ z)) =
        fun z ↦ (φ ⁻¹' s).indicator (P₀.rnDeriv P₁) (φ z) := by
      ext z; by_cases hz : z ∈ s
      · have hfz : φ z ∈ φ ⁻¹' s := by simp [Set.mem_preimage, hφ_invol, hz]
        simp [hz, hfz]
      · have hfz : φ z ∉ φ ⁻¹' s := by simp [Set.mem_preimage, hφ_invol, hz]
        simp [hz, hfz]
    rw [← lintegral_indicator hs, hind, ← lintegral_map (Measurable.indicator
      (Measure.measurable_rnDeriv P₀ P₁) (hφ_meas hs)) hφ_meas, hP₀_map,
      lintegral_indicator (hφ_meas hs), Measure.setLIntegral_rnDeriv' hP₀₁ (hφ_meas hs),
      ← Measure.map_apply hφ_meas hs, hP₀_map, ← Measure.setLIntegral_rnDeriv' hP₁₀ hs]
  have hr_comp : (fun z ↦ r (φ z)) =ᵐ[P₀] (fun z ↦ (r z)⁻¹) := by
    have hinv : P₀.rnDeriv P₁ =ᵐ[P₁] (fun z ↦ (r z)⁻¹) :=
      hP₁₀.ae_eq (Measure.inv_rnDeriv' hP₀₁).symm
    have hpull : (fun z ↦ P₀.rnDeriv P₁ (φ z)) =ᵐ[P₀] (fun z ↦ (r (φ z))⁻¹) := by
      rw [Filter.EventuallyEq, ae_iff] at hinv ⊢
      have heq : {z | P₀.rnDeriv P₁ (φ z) ≠ (r (φ z))⁻¹} =
          φ ⁻¹' {y | P₀.rnDeriv P₁ y ≠ (r y)⁻¹} := rfl
      rw [heq, ← Measure.map_apply hφ_meas, hP₀_map]
      · exact hinv
      · exact (measurableSet_eq_fun (Measure.measurable_rnDeriv P₀ P₁) hr_meas.inv).compl
    filter_upwards [hr_phi_eq, hpull] with z hz1 hz2
    have h2 : r z = (r (φ z))⁻¹ := hz1.symm.trans hz2
    rw [h2, inv_inv]
  have hsym_int : ∀ {G : ℝ≥0∞ → ℝ≥0∞}, Measurable G →
      ∫⁻ z, G (r z) ∂P₀ = ∫⁻ z, r z * G (r z)⁻¹ ∂P₀ := fun {G} hG ↦ calc
    ∫⁻ z, G (r z) ∂P₀ = ∫⁻ z, G (r z) ∂(P₁.map φ) := by rw [hP₁_map]
    _ = ∫⁻ z, G (r (φ z)) ∂P₁ := lintegral_map (hG.comp hr_meas) hφ_meas
    _ = ∫⁻ z, G (r z)⁻¹ ∂P₁ :=
        lintegral_congr_ae ((hP₁₀.ae_eq hr_comp).mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
    _ = ∫⁻ z, r z * G (r z)⁻¹ ∂P₀ :=
        (lintegral_rnDeriv_mul hP₁₀ (hG.comp hr_meas.inv).aemeasurable).symm
  have hrn_Pq0 := rnDeriv_subsampled_ae (P₀ := P₀) (P₁ := P₁) q
  let gL : ℝ≥0∞ → ℝ≥0∞ := fun t ↦ ((ENNReal.ofReal p + ENNReal.ofReal q * t)⁻¹) ^ n
  let gR : ℝ≥0∞ → ℝ≥0∞ := fun t ↦ (ENNReal.ofReal p + ENNReal.ofReal q * t) ^ (n + 1)
  have hgL_meas : Measurable gL := by dsimp [gL]; fun_prop
  have hgR_meas : Measurable gR := by dsimp [gR]; fun_prop
  have hLHS : hellingerIntegral (n + 1 : ℝ) P₀ Pq = ∫⁻ z, gL (r z) ∂P₀ := by
    rw [hellingerIntegral_of_pos_of_ac (by positivity) h₀Pq]
    have hcast : (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    simp_rw [hcast, ENNReal.rpow_natCast, pow_succ']
    rw [lintegral_rnDeriv_mul h₀Pq ((Measure.measurable_rnDeriv P₀ Pq).pow_const n).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.inv_rnDeriv' h₀Pq, hrn_Pq0] with z hinv hPq
    dsimp only [gL, r]; dsimp only [Pq, p] at hinv ⊢; rw [← hinv]
    exact congrArg (fun t ↦ t⁻¹ ^ n) hPq
  have hRHS : hellingerIntegral (n + 1 : ℝ) Pq P₀ = ∫⁻ z, gR (r z) ∂P₀ := by
    rw [hellingerIntegral_of_pos_of_ac (by positivity) hPq₀]
    have hcast : (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    simp_rw [hcast, ENNReal.rpow_natCast]
    refine lintegral_congr_ae (hrn_Pq0.mono fun z hz ↦ ?_)
    dsimp only [gR]; rw [hz]
  have h2_le : 2 * ∫⁻ z, gL (r z) ∂P₀ ≤ 2 * ∫⁻ z, gR (r z) ∂P₀ := by
    rw [two_mul, two_mul]
    conv_lhs => rhs; rw [hsym_int hgL_meas]
    conv_rhs => rhs; rw [hsym_int hgR_meas]
    rw [← lintegral_add_left (f := fun z ↦ gL (r z)) (hgL_meas.comp hr_meas),
      ← lintegral_add_left (f := fun z ↦ gR (r z)) (hgR_meas.comp hr_meas)]
    refine lintegral_mono_ae ?_
    filter_upwards [hP₀₁.ae_le (Measure.rnDeriv_pos hP₁₀), Measure.rnDeriv_ne_top P₁ P₀]
      with z hz_pos hz_top
    let s : ℝ := (r z).toReal
    have hs0 : 0 < s := ENNReal.toReal_pos hz_pos.ne' hz_top
    have hrs : r z = ENNReal.ofReal s := (ENNReal.ofReal_toReal hz_top).symm
    have hpqs : 0 < p + q * s := by rcases hp0.eq_or_lt with hp_zero | hp' <;> nlinarith
    have hpqsinv : 0 < p + q * s⁻¹ := by
      rcases hp0.eq_or_lt with hp_zero | hp'
      · have hq1 : q = 1 := by linarith
        rw [hq1]; positivity
      · have : 0 ≤ q * s⁻¹ := mul_nonneg hq0 (inv_pos.2 hs0).le
        linarith
    have hineq_r := pointwise_reflection_ineq hp0 hq0 (sub_add_cancel 1 q) hs0 n
    have hineq := ENNReal.ofReal_le_ofReal (by simpa only [div_eq_mul_inv] using hineq_r)
    have hp_add : ENNReal.ofReal p + ENNReal.ofReal q * ENNReal.ofReal s =
        ENNReal.ofReal (p + q * s) := by
      rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_add hp0 (mul_nonneg hq0 hs0.le)]
    have hp_add' : ENNReal.ofReal p + ENNReal.ofReal q * (ENNReal.ofReal s)⁻¹ =
        ENNReal.ofReal (p + q * s⁻¹) := by
      rw [← ENNReal.ofReal_inv_of_pos hs0, ← ENNReal.ofReal_mul hq0,
        ← ENNReal.ofReal_add hp0 (mul_nonneg hq0 (inv_pos.2 hs0).le)]
    have hL_eq : gL (r z) + r z * gL (r z)⁻¹ =
        ENNReal.ofReal ((p + q * s)⁻¹ ^ n + s * (p + q * s⁻¹)⁻¹ ^ n) := by
      dsimp only [gL]
      rw [hrs, hp_add, hp_add', ← ENNReal.ofReal_inv_of_pos hpqs,
        ← ENNReal.ofReal_inv_of_pos hpqsinv, ← ENNReal.ofReal_pow (inv_nonneg.2 hpqs.le),
        ← ENNReal.ofReal_pow (inv_nonneg.2 hpqsinv.le), ← ENNReal.ofReal_mul hs0.le,
        ← ENNReal.ofReal_add (pow_nonneg (inv_nonneg.2 hpqs.le) _)
          (mul_nonneg hs0.le (pow_nonneg (inv_nonneg.2 hpqsinv.le) _))]
    have hR_eq : gR (r z) + r z * gR (r z)⁻¹ =
        ENNReal.ofReal ((p + q * s) ^ (n + 1) + s * (p + q * s⁻¹) ^ (n + 1)) := by
      dsimp only [gR]
      rw [hrs, hp_add, hp_add', ← ENNReal.ofReal_pow hpqs.le, ← ENNReal.ofReal_pow hpqsinv.le,
        ← ENNReal.ofReal_mul hs0.le, ← ENNReal.ofReal_add
          (pow_nonneg hpqs.le _) (mul_nonneg hs0.le (pow_nonneg hpqsinv.le _))]
    rw [hL_eq, hR_eq]
    exact hineq
  change hellingerIntegral (n + 1 : ℝ) P₀ Pq ≤ hellingerIntegral (n + 1 : ℝ) Pq P₀
  rw [hLHS, hRHS]
  rw [mul_comm 2, mul_comm 2] at h2_le
  exact (ENNReal.mul_le_mul_iff_left two_ne_zero ENNReal.ofNat_ne_top).1 h2_le

private lemma finset_sum_measure_apply {X κ : Type*} [MeasurableSpace X] (s : Finset κ)
    (μ : κ → Measure X) (E : Set X) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma smul_finset_sum_measure {X κ : Type*} [MeasurableSpace X] (s : Finset κ)
    (c : ℝ≥0∞) (μ : κ → Measure X) :
    c • ∑ i ∈ s, μ i = ∑ i ∈ s, c • μ i := by
  ext E _
  simp only [smul_apply, finset_sum_measure_apply, smul_eq_mul, Finset.mul_sum]

private lemma isProbabilityMeasure_sum_smul {X κ : Type*} [MeasurableSpace X]
    (s : Finset κ) {A : κ → Measure X} [∀ i, IsProbabilityMeasure (A i)]
    {u : κ → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) (hus : ∑ i ∈ s, u i = 1) :
    IsProbabilityMeasure (∑ i ∈ s, ENNReal.ofReal (u i) • A i) := ⟨by
  simp only [finset_sum_measure_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hu, hus, ENNReal.ofReal_one]⟩

/-- **Finite convex combination convexity of supercritical Hellinger integrals ($\alpha > 1$)**:
for probability measures $(A_i)_{i \in \kappa}$, $(B_i)_{i \in \kappa}$, and convex weights
$w_i \ge 0$ with $\sum_i w_i = 1$,
$H_\alpha\bigl(\sum_i w_i A_i \Vert \sum_i w_i B_i\bigr) \le
\sum_i w_i H_\alpha(A_i \Vert B_i)$. -/
theorem hellingerIntegral_sum_smul_le {X κ : Type*} [MeasurableSpace X] [Fintype κ]
    {α : ℝ} (hα : 1 < α) {A B : κ → Measure X}
    [∀ i, IsProbabilityMeasure (A i)] [∀ i, IsProbabilityMeasure (B i)]
    {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : κ, w i = 1) :
    hellingerIntegral α (∑ i : κ, ENNReal.ofReal (w i) • A i)
        (∑ i : κ, ENNReal.ofReal (w i) • B i) ≤
      ∑ i : κ, ENNReal.ofReal (w i) * hellingerIntegral α (A i) (B i) := by
  classical
  have hfin : ∀ s : Finset κ, ∀ u : κ → ℝ, (∀ i ∈ s, 0 ≤ u i) → (∑ i ∈ s, u i = 1) →
      hellingerIntegral α (∑ i ∈ s, ENNReal.ofReal (u i) • A i)
          (∑ i ∈ s, ENNReal.ofReal (u i) • B i) ≤
        ∑ i ∈ s, ENNReal.ofReal (u i) * hellingerIntegral α (A i) (B i) := by
    intro s
    induction s using Finset.induction with
    | empty => intro u _ hu; simp at hu
    | insert a s ha ih =>
      intro u hu hus
      rw [Finset.sum_insert ha] at hus
      set S : ℝ := ∑ i ∈ s, u i
      have hua : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
      have hS : 0 ≤ S := Finset.sum_nonneg fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      rcases hua.eq_or_lt with hua0 | hua_pos
      · simp only [← hua0, ENNReal.ofReal_zero, zero_smul, zero_mul, zero_add]
        exact ih u (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)) (by linarith)
      rcases hS.eq_or_lt with hS0 | hS_pos
      · have hzero : ∀ i ∈ s, u i = 0 := (Finset.sum_eq_zero_iff_of_nonneg
          fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)).1 hS0.symm
        have hsumA : ∑ i ∈ s, ENNReal.ofReal (u i) • A i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hzero i hi]
        have hsumB : ∑ i ∈ s, ENNReal.ofReal (u i) • B i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hzero i hi]
        have hsumR : ∑ i ∈ s, ENNReal.ofReal (u i) * hellingerIntegral α (A i) (B i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hzero i hi]
        rw [hsumA, hsumB, hsumR, show u a = 1 by linarith]; simp
      · let v : κ → ℝ := fun i ↦ u i / S
        have hv : ∀ i ∈ s, 0 ≤ v i :=
          fun i hi ↦ div_nonneg (hu i (Finset.mem_insert_of_mem hi)) hS_pos.le
        have hvs : ∑ i ∈ s, v i = 1 := by simp_rw [v, ← Finset.sum_div]; exact div_self hS_pos.ne'
        let PA := ∑ i ∈ s, ENNReal.ofReal (v i) • A i
        let PB := ∑ i ∈ s, ENNReal.ofReal (v i) • B i
        have _ := isProbabilityMeasure_sum_smul s (A := A) hv hvs
        have _ := isProbabilityMeasure_sum_smul s (A := B) hv hvs
        have hPA : ∑ i ∈ s, ENNReal.ofReal (u i) • A i = ENNReal.ofReal S • PA := by
          dsimp [PA]; rw [smul_finset_sum_measure]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, ← ENNReal.ofReal_mul hS_pos.le, mul_div_cancel₀ _ hS_pos.ne']
        have hPB : ∑ i ∈ s, ENNReal.ofReal (u i) • B i = ENNReal.ofReal S • PB := by
          dsimp [PB]; rw [smul_finset_sum_measure]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, ← ENNReal.ofReal_mul hS_pos.le, mul_div_cancel₀ _ hS_pos.ne']
        rw [hPA, hPB]
        have hconv := hellingerIntegral_smul_add_smul_le (P₁ := A a) (P₂ := PA) (Q₁ := B a)
          (Q₂ := PB) hua_pos.le hS_pos.le hus hα
        have hS_mul : ENNReal.ofReal S * hellingerIntegral α PA PB ≤
            ∑ i ∈ s, ENNReal.ofReal (u i) * hellingerIntegral α (A i) (B i) := calc
          ENNReal.ofReal S * hellingerIntegral α PA PB
              ≤ ENNReal.ofReal S *
                  ∑ i ∈ s, ENNReal.ofReal (v i) * hellingerIntegral α (A i) (B i) :=
                mul_le_mul_right (ih v hv hvs) _
          _ = ∑ i ∈ s, ENNReal.ofReal (u i) * hellingerIntegral α (A i) (B i) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← mul_assoc, ← ENNReal.ofReal_mul hS_pos.le, mul_div_cancel₀ _ hS_pos.ne']
        exact hconv.trans (add_le_add le_rfl hS_mul)
  exact hfin Finset.univ w (fun i _ ↦ hw i) hw_sum

private lemma subsampled_convex_mix_eq {X κ : Type*} [MeasurableSpace X] [Fintype κ]
    {q : ℝ} {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (Q : κ → Measure X) (P : Measure X) :
    ENNReal.ofReal (1 - q) • (∑ i : κ, ENNReal.ofReal (w i) • Q i) + ENNReal.ofReal q • P =
      ∑ i : κ, ENNReal.ofReal (w i) • (ENNReal.ofReal (1 - q) • Q i + ENNReal.ofReal q • P) := by
  ext E _
  simp only [add_apply, smul_apply, smul_eq_mul, finset_sum_measure_apply, Finset.mul_sum]
  have hq_sum : ENNReal.ofReal q * P E =
      ∑ i : κ, ENNReal.ofReal (w i) * (ENNReal.ofReal q * P E) := by
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i), hw_sum,
      ENNReal.ofReal_one, one_mul]
  conv_lhs => rw [hq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Subsampled Gaussian replacement-adjacency moments bound**: for $n \ge 1$, $q \in [0, 1]$,
$v > 0$, $P_1 = \mathcal{N}(m_1, v I)$, $P_2 = \mathcal{N}(m_2, v I)$, and any finite convex
combination $M = \sum_i w_i \, \mathcal{N}(g_i, v I)$ ($w_i \ge 0$, $\sum_i w_i = 1$) such that
$\Vert m_1 - g_i \Vert \le \Delta$ and $\Vert m_2 - g_i \Vert \le \Delta$ for all $i$ with
$(2 n + 1) \Delta^2 / v \le 1$,
$\mathrm{privacyLogMGF}\bigl(n,\, (1 - q) M + q P_1,\, (1 - q) M + q P_2\bigr) \le
3 (2 n + 1)^2 q^2 \Delta^2 / v$. -/
theorem privacyLogMGF_subsampled_multivariateGaussian_replacement_le {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ]
    {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {v : ℝ≥0} (hv : 0 < v)
    {m₁ m₂ : EuclideanSpace ℝ ι} {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    {g : κ → EuclideanSpace ℝ ι} {Δ : ℝ}
    (hΔ_dist : ∀ i, ‖m₁ - g i‖ ≤ Δ ∧ ‖m₂ - g i‖ ≤ Δ)
    (hΔ : (2 * (n : ℝ) + 1) * Δ ^ 2 / (v : ℝ) ≤ 1) :
    privacyLogMGF (n : ℝ)
      (ENNReal.ofReal (1 - q) •
          (∑ i : κ, ENNReal.ofReal (w i) •
            multivariateGaussian (g i) ((v : ℝ) • (1 : Matrix ι ι ℝ))) +
        ENNReal.ofReal q • multivariateGaussian m₁ ((v : ℝ) • (1 : Matrix ι ι ℝ)))
      (ENNReal.ofReal (1 - q) •
          (∑ i : κ, ENNReal.ofReal (w i) •
            multivariateGaussian (g i) ((v : ℝ) • (1 : Matrix ι ι ℝ))) +
        ENNReal.ofReal q • multivariateGaussian m₂ ((v : ℝ) • (1 : Matrix ι ι ℝ))) ≤
      ENNReal.ofReal (3 * (2 * (n : ℝ) + 1) ^ 2 * q ^ 2 * Δ ^ 2 / (v : ℝ)) := by
  have hi₀ : ∃ i₀ : κ, 0 < w i₀ := by
    by_contra hnot; push Not at hnot
    have hzero : ∀ i : κ, w i = 0 := fun i ↦ le_antisymm (hnot i) (hw i)
    simp [hzero] at hw_sum
  rcases hi₀ with ⟨i₀, hwi₀⟩
  have hΔ0 : 0 ≤ Δ := (norm_nonneg (m₁ - g i₀)).trans (hΔ_dist i₀).1
  let Q : κ → Measure (EuclideanSpace ℝ ι) :=
    fun i ↦ multivariateGaussian (g i) ((v : ℝ) • (1 : Matrix ι ι ℝ))
  let M : Measure (EuclideanSpace ℝ ι) := ∑ i : κ, ENNReal.ofReal (w i) • Q i
  let P₁ := multivariateGaussian m₁ ((v : ℝ) • (1 : Matrix ι ι ℝ))
  let P₂ := multivariateGaussian m₂ ((v : ℝ) • (1 : Matrix ι ι ℝ))
  let μ := ENNReal.ofReal (1 - q) • M + ENNReal.ofReal q • P₁
  let ν := ENNReal.ofReal (1 - q) • M + ENNReal.ofReal q • P₂
  have _ : IsProbabilityMeasure M :=
    isProbabilityMeasure_sum_smul Finset.univ (fun i _ ↦ hw i) hw_sum
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 hq.2; have hq0 : 0 ≤ q := hq.1
  have hprob : ∀ A B : Measure (EuclideanSpace ℝ ι),
      IsProbabilityMeasure A → IsProbabilityMeasure B →
      IsProbabilityMeasure (ENNReal.ofReal (1 - q) • A + ENNReal.ofReal q • B) :=
    fun A B _ _ ↦ ⟨by simp [← ENNReal.ofReal_add h1q hq0]⟩
  have _ : IsProbabilityMeasure μ := hprob M P₁ inferInstance inferInstance
  have _ : IsProbabilityMeasure ν := hprob M P₂ inferInstance inferInstance
  have _ : SFinite μ := inferInstance; have _ : SigmaFinite M := inferInstance
  have _ : SFinite M := inferInstance; have _ : SigmaFinite ν := inferInstance
  have _ := Measure.haveLebesgueDecomposition_of_sigmaFinite μ M
  have _ := Measure.haveLebesgueDecomposition_of_sigmaFinite M ν
  have _ := Measure.haveLebesgueDecomposition_of_sigmaFinite μ ν
  have hM_ac : ∀ m : EuclideanSpace ℝ ι,
      M ≪ multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ)) := fun m ↦
    Measure.AbsolutelyContinuous.mk fun E _ hE ↦ by
      simp only [M, finset_sum_measure_apply, smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [(multivariateGaussian_smul_one_absolutelyContinuous (g i) m hv) hE, mul_zero]
  have hac_M : ∀ m : EuclideanSpace ℝ ι,
      multivariateGaussian m ((v : ℝ) • (1 : Matrix ι ι ℝ)) ≪ M := fun m ↦
    Measure.AbsolutelyContinuous.mk fun E _ hME ↦ by
      simp only [M, finset_sum_measure_apply, smul_apply, smul_eq_mul] at hME
      have hterm : ENNReal.ofReal (w i₀) * Q i₀ E = 0 := nonpos_iff_eq_zero.1 <|
        (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)).trans_eq hME
      exact (multivariateGaussian_smul_one_absolutelyContinuous m (g i₀) hv)
        ((mul_eq_zero.1 hterm).resolve_left (ENNReal.ofReal_pos.2 hwi₀).ne')
  have hμM : μ ≪ M := Measure.AbsolutelyContinuous.mk fun E _ hME ↦ by
    have hP₁0 : P₁ E = 0 := (hac_M m₁) hME
    simp [μ, hME, hP₁0]
  have hMν : M ≪ ν := Measure.AbsolutelyContinuous.mk fun E _ hνE ↦ by
    rcases eq_or_lt_of_le hq.2 with hq1 | hq1
    · have hν_eq : ν = P₂ := by simp [ν, hq1]
      rw [hν_eq] at hνE; exact (hM_ac m₂) hνE
    · have hsmul : (ENNReal.ofReal (1 - q) • M) E = 0 :=
        nonpos_iff_eq_zero.1 (le_self_add.trans_eq hνE)
      rw [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero] at hsmul
      exact hsmul.resolve_left (not_le.2 (sub_pos.2 hq1))
  have hμν : μ ≪ ν := hμM.trans hMν
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hCS : hellingerIntegral ((n : ℝ) + 1) μ ν ≤
      hellingerIntegral ((2 * n + 1 : ℕ) + 1 : ℝ) μ M ^ (1 / 2 : ℝ) *
        hellingerIntegral ((2 * n : ℕ) + 1 : ℝ) M ν ^ (1 / 2 : ℝ) := by
    have hrn := Measure.rnDeriv_mul_rnDeriv (κ := ν) hμM
    have hcast_n1 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have hcast_2n2 : ((2 * n + 1 : ℕ) + 1 : ℝ) = ((2 * n + 2 : ℕ) : ℝ) := by push_cast; ring
    have hcast_2n1 : ((2 * n : ℕ) + 1 : ℝ) = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hellingerIntegral_of_pos_of_ac (by positivity) hμν, hcast_n1]
    simp_rw [ENNReal.rpow_natCast]
    have hrewrite : ∫⁻ z, μ.rnDeriv ν z ^ (n + 1) ∂ν =
        ∫⁻ z, μ.rnDeriv M z ^ (n + 1) * M.rnDeriv ν z ^ n ∂M := by
      rw [← lintegral_rnDeriv_mul hMν (f := fun z ↦ μ.rnDeriv M z ^ (n + 1) * M.rnDeriv ν z ^ n)
        (((Measure.measurable_rnDeriv μ M).pow_const (n + 1)).mul
          ((Measure.measurable_rnDeriv M ν).pow_const n)).aemeasurable]
      refine lintegral_congr_ae (hrn.mono fun z hz ↦ ?_)
      dsimp only at hz ⊢; rw [← hz, Pi.mul_apply, mul_pow, pow_succ' (M.rnDeriv ν z) n]; ring
    have hpow_half : ∀ k : ℕ, ∀ a : ℝ≥0∞, (a ^ (2 * k)) ^ (1 / 2 : ℝ) = a ^ k := fun k a ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((2 * k : ℕ) : ℝ) * (1 / 2 : ℝ) = (k : ℝ) by push_cast; ring, ENNReal.rpow_natCast]
    have hfn : (fun z ↦ μ.rnDeriv M z ^ (n + 1) * M.rnDeriv ν z ^ n) =
        fun z ↦ (μ.rnDeriv M z ^ (2 * (n + 1))) ^ (1 / 2 : ℝ) *
          (M.rnDeriv ν z ^ (2 * n)) ^ (1 / 2 : ℝ) := by
      ext z; rw [hpow_half (n + 1), hpow_half n]
    rw [hrewrite, hfn]
    have hH := ENNReal.lintegral_mul_norm_pow_le (μ := M)
      (f := fun z ↦ μ.rnDeriv M z ^ (2 * (n + 1))) (g := fun z ↦ M.rnDeriv ν z ^ (2 * n))
      (((Measure.measurable_rnDeriv μ M).pow_const (2 * (n + 1))).aemeasurable)
      (((Measure.measurable_rnDeriv M ν).pow_const (2 * n)).aemeasurable)
      (by positivity) (by positivity) (by ring : (1 / 2 : ℝ) + 1 / 2 = 1)
    refine hH.trans_eq ?_
    rw [hellingerIntegral_of_pos_of_ac (by positivity) hμM,
      hellingerIntegral_of_pos_of_ac (by positivity) hMν, hcast_2n2, hcast_2n1]
    simp_rw [ENNReal.rpow_natCast]
    have hleft_eq : ∫⁻ a, μ.rnDeriv M a ^ (2 * (n + 1)) ∂M =
        ∫⁻ a, μ.rnDeriv M a ^ (2 * n + 2) ∂M := by
      simp_rw [show 2 * (n + 1) = 2 * n + 2 by ring]
    have hright_eq : ∫⁻ a, M.rnDeriv ν a ^ (2 * n) ∂M =
        ∫⁻ x, M.rnDeriv ν x ^ (2 * n + 1) ∂ν := by
      rw [← lintegral_rnDeriv_mul hMν
        ((Measure.measurable_rnDeriv M ν).pow_const (2 * n)).aemeasurable]
      exact lintegral_congr fun z ↦ (pow_succ' _ _).symm
    rw [hleft_eq, hright_eq]
  have hsum_const : ∀ (f : κ → ℝ≥0∞) (C : ℝ≥0∞), (∀ i, f i ≤ C) →
      ∑ i : κ, ENNReal.ofReal (w i) * f i ≤ C := fun f C hf ↦ by
    calc
      ∑ i : κ, ENNReal.ofReal (w i) * f i ≤ ∑ i : κ, ENNReal.ofReal (w i) * C :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_right (hf i) _
      _ = C := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i), hw_sum,
          ENNReal.ofReal_one, one_mul]
  have hleft_le : hellingerIntegral ((2 * n + 1 : ℕ) + 1 : ℝ) μ M ≤
      ENNReal.ofReal (Real.exp
        (3 * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) * q ^ 2 * Δ ^ 2 / (v : ℝ))) := by
    have _ : ∀ i : κ, IsProbabilityMeasure (ENNReal.ofReal (1 - q) • Q i + ENNReal.ofReal q • P₁) :=
      fun i ↦ hprob (Q i) P₁ inferInstance inferInstance
    rw [show μ = ∑ i : κ,
        ENNReal.ofReal (w i) • (ENNReal.ofReal (1 - q) • Q i + ENNReal.ofReal q • P₁)
      from subsampled_convex_mix_eq hw hw_sum Q P₁]
    refine (hellingerIntegral_sum_smul_le (α := ((2 * n + 1 : ℕ) + 1 : ℝ))
      (by push_cast; linarith) hw hw_sum).trans (hsum_const _ _ fun i ↦ ?_)
    have hsq : ‖m₁ - g i‖ ^ 2 ≤ Δ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (m₁ - g i), (hΔ_dist i).1]) (hΔ_dist i).1
    have hiΔ : ((2 * n + 1 : ℕ) : ℝ) * ‖m₁ - g i‖ ^ 2 / (v : ℝ) ≤ 1 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity))
        (by positivity)).trans (by push_cast; exact hΔ)
    refine (hellingerIntegral_subsampled_multivariateGaussian_le (2 * n + 1) hq hv (g i) m₁
      hiΔ).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))))
    push_cast
    rw [show 3 * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1 + 1) * q ^ 2 * ‖m₁ - g i‖ ^ 2 =
      3 * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) * q ^ 2 * ‖m₁ - g i‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hright_le : hellingerIntegral ((2 * n : ℕ) + 1 : ℝ) M ν ≤
      ENNReal.ofReal (Real.exp
        (3 * (2 * (n : ℝ)) * (2 * (n : ℝ) + 1) * q ^ 2 * Δ ^ 2 / (v : ℝ))) := by
    have _ : ∀ i : κ, IsProbabilityMeasure (ENNReal.ofReal (1 - q) • Q i + ENNReal.ofReal q • P₂) :=
      fun i ↦ hprob (Q i) P₂ inferInstance inferInstance
    rw [show ν = ∑ i : κ,
        ENNReal.ofReal (w i) • (ENNReal.ofReal (1 - q) • Q i + ENNReal.ofReal q • P₂)
      from subsampled_convex_mix_eq hw hw_sum Q P₂]
    have h2n1 : (1 : ℝ) < ((2 * n : ℕ) + 1 : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith
    refine (hellingerIntegral_sum_smul_le h2n1 hw hw_sum).trans (hsum_const _ _ fun i ↦ ?_)
    have hsq : ‖m₂ - g i‖ ^ 2 ≤ Δ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (m₂ - g i), (hΔ_dist i).2]) (hΔ_dist i).2
    have hiΔ : ((2 * n : ℕ) : ℝ) * ‖m₂ - g i‖ ^ 2 / (v : ℝ) ≤ 1 :=
      (div_le_div_of_nonneg_right (by push_cast; nlinarith [sq_nonneg Δ]) (by positivity)).trans hΔ
    refine ((hellingerIntegral_multivariateGaussian_subsampled_le (2 * n) hq hv (g i) m₂).trans
      (hellingerIntegral_subsampled_multivariateGaussian_le (2 * n) hq hv (g i) m₂ hiΔ)).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))))
    push_cast; exact mul_le_mul_of_nonneg_left hsq (by positivity)
  let B : ℝ := 3 * (2 * (n : ℝ) + 1) ^ 2 * q ^ 2 * Δ ^ 2 / (v : ℝ)
  have hH_final : hellingerIntegral ((n : ℝ) + 1) μ ν ≤ ENNReal.ofReal (Real.exp B) := calc
    hellingerIntegral ((n : ℝ) + 1) μ ν
        ≤ ENNReal.ofReal (Real.exp
              (3 * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) * q ^ 2 * Δ ^ 2 / (v : ℝ))) ^
              (1 / 2 : ℝ) *
            ENNReal.ofReal (Real.exp
              (3 * (2 * (n : ℝ)) * (2 * (n : ℝ) + 1) * q ^ 2 * Δ ^ 2 / (v : ℝ))) ^ (1 / 2 : ℝ) :=
          hCS.trans (mul_le_mul (ENNReal.rpow_le_rpow hleft_le (by positivity))
            (ENNReal.rpow_le_rpow hright_le (by positivity)) zero_le zero_le)
    _ = ENNReal.ofReal (Real.exp B) := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
            ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
            ← Real.exp_mul, ← Real.exp_mul,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; dsimp [B]; ring
  exact (privacyLogMGF_le_ofReal_iff_hellingerIntegral_le hn_pos (by positivity)).2 hH_final

end SubsampledGaussianBounds

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Exact Gaussian Rényi divergence and privacy loss log-MGF witness at
$m_1 = 1$, $m_2 = 0$, $v = 1$, and $\alpha = 2$ ($\lambda = 1$). -/
lemma renyiDiv_two_gaussianReal_one_zero :
    renyiDiv (ENNReal.ofReal 2) (gaussianReal 1 1) (gaussianReal 0 1) = 1 ∧
      privacyLogMGF 1 (gaussianReal 1 1) (gaussianReal 0 1) = 1 := by
  have h1 : renyiDiv (ENNReal.ofReal 2) (gaussianReal 1 1) (gaussianReal 0 1) = 1 := by
    rw [renyiDiv_gaussianReal_same_var 1 0 one_ne_zero (by norm_num)]; norm_num
  refine ⟨h1, ?_⟩
  rw [privacyLogMGF_def, show (1 + 1 : ℝ) = 2 by norm_num, h1, ENNReal.ofReal_one, one_mul]

/-- Positive Gaussian mechanism differential-privacy witness on `Fin 2 → Bool`: the
two-dimensional coordinatewise indicator embedding perturbed by isotropic Gaussian noise of variance
$2$ is $(2, e^{-3 / 2})$-differentially private. -/
lemma isDifferentiallyPrivate_bool_multivariateGaussian_pos :
    IsDifferentiallyPrivate
      (fun (S : Fin 2 → Bool) ↦
        multivariateGaussian
          (WithLp.toLp 2 (fun j : Fin 2 ↦ if S j then (1 : ℝ) else 0))
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      2 (Real.exp (-3 / 2)) := by
  refine isDifferentiallyPrivate_multivariateGaussianMechanism (v := 2) (Δ := 1) (lam := 1)
    (by norm_num) one_pos (fun S S' hAdj ↦ ?_) (by norm_num)
  rw [adjacentDatasets_iff] at hAdj; rcases hAdj with ⟨i₀, hEq⟩
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
  rw [Finset.sum_eq_single i₀]
  · change ((if S i₀ then (1 : ℝ) else 0) - (if S' i₀ then (1 : ℝ) else 0)) ^ 2 ≤ 1 ^ 2
    cases S i₀ <;> cases S' i₀ <;> norm_num
  · intro j _ hj
    change ((if S j then (1 : ℝ) else 0) - (if S' j then (1 : ℝ) else 0)) ^ 2 = 0
    rw [hEq j hj, sub_self, zero_pow two_ne_zero]
  · simp

/-- Negative witness (zero variance): `gaussianReal 1 0` and `gaussianReal 0 0` fail
$(\varepsilon, \delta)$-indistinguishability for every $\varepsilon \in \mathbb{R}$ and
$\delta < 1$. -/
lemma not_isApproxIndistinguishable_gaussianReal_zero_var_forall (ε : ℝ) {δ : ℝ} (hδ : δ < 1) :
    ¬ IsApproxIndistinguishable ε δ (gaussianReal 1 0) (gaussianReal 0 0) := by
  intro h
  have h1 := (h.approxIndistinguishableReal (MeasurableSet.singleton (1 : ℝ))).1
  simp at h1; linarith

/-- Negative witness (insufficiently large variance): `gaussianReal 1 (1 / 16)` and
`gaussianReal 0 (1 / 16)` fail $(1, 1 / 4)$-indistinguishability. -/
lemma not_isApproxIndistinguishable_gaussianReal_small_var :
    ¬ IsApproxIndistinguishable 1 (1 / 4)
      (gaussianReal 1 (1 / 16)) (gaussianReal 0 (1 / 16)) := by
  intro h
  have h1_symm : (gaussianReal 1 (1 / 16)).map (fun x ↦ 2 - x) = gaussianReal 1 (1 / 16) := by
    simpa [show (2 - 1 : ℝ) = 1 by norm_num] using
      gaussianReal_map_const_sub (μ := 1) (v := 1 / 16) 2
  have hIci_eq : gaussianReal 1 (1 / 16) (Set.Ici 1) = gaussianReal 1 (1 / 16) (Set.Iic 1) := by
    conv_lhs => rw [← h1_symm, Measure.map_apply (by fun_prop) measurableSet_Ici]
    congr 1; ext x; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
    constructor <;> intro hx <;> linarith
  have hIci_real : (gaussianReal 1 (1 / 16)).real (Set.Ici 1) = 1 / 2 := by
    have hunion : Set.Ici (1 : ℝ) ∪ Set.Iic (1 : ℝ) = Set.univ := by ext x; simp
    have hinter : Set.Ici (1 : ℝ) ∩ Set.Iic (1 : ℝ) = {1} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic, Set.mem_singleton_iff]
      exact ⟨fun hx ↦ le_antisymm hx.2 hx.1, fun hx ↦ hx ▸ ⟨le_rfl, le_rfl⟩⟩
    have _ := nullSingletonClass_gaussianReal (μ := 1) (by norm_num : (1 / 16 : ℝ≥0) ≠ 0)
    have hadd := measure_union_add_inter (μ := gaussianReal 1 (1 / 16))
      (Set.Ici (1 : ℝ)) (measurableSet_Iic (a := (1 : ℝ)))
    rw [hunion, hinter, measure_univ, measure_singleton, add_zero, ← hIci_eq] at hadd
    have hreal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one,
      ← measureReal_def] at hreal
    linarith
  have h0_bound : (gaussianReal 0 (1 / 16)).real (Set.Ici 1) ≤ Real.exp (-8) := by
    have hint := integrable_exp_mul_gaussianReal (μ := 0) (v := 1 / 16) 16
    have hmgf : ∫ x, Real.exp (16 * x) ∂gaussianReal 0 (1 / 16) = Real.exp 8 := by
      have h0 := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1 / 16)) 16
      change ∫ x, Real.exp (16 * x) ∂gaussianReal 0 (1 / 16) = _ at h0
      rw [h0]; norm_num
    have hset : Real.exp 16 * (gaussianReal 0 (1 / 16)).real (Set.Ici 1) ≤ Real.exp 8 := calc
      Real.exp 16 * (gaussianReal 0 (1 / 16)).real (Set.Ici 1)
          = ∫ _ in Set.Ici 1, Real.exp 16 ∂gaussianReal 0 (1 / 16) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Set.Ici 1, Real.exp (16 * x) ∂gaussianReal 0 (1 / 16) :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              hint.integrableOn measurableSet_Ici fun x hx ↦
                Real.exp_le_exp.2 (by linarith [Set.mem_Ici.1 hx])
      _ ≤ ∫ x, Real.exp (16 * x) ∂gaussianReal 0 (1 / 16) :=
            setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      _ = Real.exp 8 := hmgf
    have hmul := mul_le_mul_of_nonneg_left hset (Real.exp_pos (-16)).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add]
      at hmul
    simpa [show (-16 : ℝ) + 8 = -8 by norm_num] using hmul
  have hind := (h.approxIndistinguishableReal (measurableSet_Ici (a := (1 : ℝ)))).1
  rw [hIci_real] at hind
  have hexp7 : Real.exp (-7) ≤ 1 / 128 := by
    have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact (inv_le_inv₀ (Real.exp_pos 1) zero_lt_two).2 Real.exp_one_gt_two.le
    calc
      Real.exp (-7) = Real.exp ((7 : ℕ) * (-1 : ℝ)) := by norm_num
      _ = ((Real.exp 1)⁻¹) ^ 7 := by rw [Real.exp_natCast_mul, Real.exp_neg]
      _ ≤ (1 / 2 : ℝ) ^ 7 := pow_le_pow_left₀ (inv_nonneg.2 (Real.exp_pos 1).le) hinv 7
      _ = 1 / 128 := by norm_num
  have hcomb : Real.exp 1 * (gaussianReal 0 (1 / 16)).real (Set.Ici 1) + 1 / 4 ≤
      1 / 128 + 1 / 4 := calc
    Real.exp 1 * (gaussianReal 0 (1 / 16)).real (Set.Ici 1) + 1 / 4
        ≤ Real.exp 1 * Real.exp (-8) + 1 / 4 := by gcongr
    _ = Real.exp (-7) + 1 / 4 := by rw [← Real.exp_add]; norm_num
    _ ≤ 1 / 128 + 1 / 4 := by linarith
  linarith

end Witnesses

end InformationTheory
