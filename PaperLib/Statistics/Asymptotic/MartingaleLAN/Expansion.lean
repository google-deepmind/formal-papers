module

public import PaperLib.Statistics.Asymptotic.MartingaleLAN.Lenglart
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Kernel.ProcessCondDensity
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Martingale Quadratic Expansion of Log-Likelihood Ratios (Hallin–van den Akker–Werker)

This module proves the general martingale quadratic expansion of log-likelihood ratios of
Hallin, van den Akker, and Werker (2015, Proposition 1) in both scalar and multivariate
(`EuclideanSpace ℝ ι`) forms under standard Lean axioms, together with non-vacuity and
conditional-unbiasedness sharpness witnesses on `(ℕ → ℝ)` with
`TauCeti.Probability.rademacherMeasure`.

## Main declarations

* `ProbabilityTheory.tendsto_measureReal_sum_log_sub_quad_of_martingaleDiff`: scalar
  Hallin–van den Akker–Werker (2015, Prop. 1) quadratic log-likelihood ratio expansion.
* `ProbabilityTheory.rowPredictableCovMatrix`,
  `ProbabilityTheory.tendsto_measureReal_sum_log_sub_quad_multivariate`: multivariate
  `EuclideanSpace ℝ ι` quadratic log-likelihood expansion with bounded direction sequence `u n`.
* `ProbabilityTheory.exists_martingaleLAN_rademacher_witness`,
  `ProbabilityTheory.exists_not_martingaleLAN_uncentered_likelihood_counterexample`: non-vacuity
  and Display-(5)-sharpness witnesses.

## References

* Ramon van den Akker, Bas J. M. Werker, Bo Zhou, *Local Asymptotic Normality for Multi-Armed
  Bandits*, arXiv:2512.12192 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Deterministic Log-Taylor Bound and Convergence-in-Probability Helpers -/

section Helpers

private lemma abs_log_one_add_sub_quad_le_two_sided {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |Real.log (1 + w) - (w - w ^ 2 / 2)| ≤ |w| * w ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hd : ∀ t : ℝ, -1 < t →
      HasDerivAt g (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have hpos : 0 < 1 + t := by linarith
    exact (((by simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log hpos.ne' :
        HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t).sub
      ((hasDerivAt_id t).sub (by simpa using (hasDerivAt_pow 2 t).div_const 2)))).congr_deriv
      (by field_simp [hpos.ne']; ring)
  have hsign (σ s : ℝ) (hσ : |σ| = 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) : |g (σ * s)| ≤ s ^ 3 := by
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) s, -1 / 2 ≤ σ * t := fun t ht ↦ by
      have habs : |σ * t| ≤ 1 / 2 := by
        rw [abs_mul, hσ, one_mul, abs_of_nonneg ht.1]; linarith [ht.2]
      linarith [(abs_le.mp habs).1]
    have hd_comp : ∀ t ∈ Set.Icc (0 : ℝ) s,
        HasDerivAt (fun x : ℝ ↦ g (σ * x)) (((σ * t) ^ 2 / (1 + σ * t)) * σ) t := fun t ht ↦ by
      have hm : -1 < σ * t := by linarith [hmem t ht]
      simpa [Function.comp_def] using (hd (σ * t) hm).comp t ((hasDerivAt_id t).const_mul σ)
    have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun x ↦ g (σ * x)) (f' := fun t ↦ ((σ * t) ^ 2 / (1 + σ * t)) * σ)
      (B := fun x : ℝ ↦ 2 / 3 * x ^ 3) (B' := fun t : ℝ ↦ 2 * t ^ 2)
      (fun t ht ↦ (hd_comp t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd_comp t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [g])
      (fun t ↦ by convert (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ) using 1; ring)
      (fun t ht ↦ by
        have hmt := hmem t ⟨ht.1, ht.2.le⟩
        have hpos : 0 < 1 + σ * t := by linarith
        rw [Real.norm_eq_abs, abs_mul, hσ, mul_one, abs_div, abs_of_nonneg (sq_nonneg _),
          abs_of_pos hpos, div_le_iff₀ hpos, mul_pow, ← sq_abs σ, hσ, one_pow, one_mul]
        nlinarith [sq_nonneg t]) ⟨hs0, le_rfl⟩
    rw [Real.norm_eq_abs] at hle
    nlinarith [pow_nonneg hs0 3]
  have hpow : |w| ^ 3 = |w| * w ^ 2 := by rw [pow_succ', sq_abs]
  rw [← hpow]
  rcases le_or_gt 0 w with hw0 | hw0
  · simpa [abs_of_nonneg hw0] using
      hsign 1 w (by norm_num) hw0 (by rwa [abs_of_nonneg hw0] at hw)
  · simpa [abs_of_neg hw0] using
      hsign (-1) (-w) (by norm_num) (by linarith) (by linarith [(abs_le.mp hw).1])

private lemma abs_mul_le_young_ml {t a b : ℝ} (ht : 0 < t) :
    |a * b| ≤ (t / 2) * a ^ 2 + (1 / (2 * t)) * b ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt t * |a| - (Real.sqrt t)⁻¹ * |b|) ^ 2 := sq_nonneg _
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ht.le, inv_pow, Real.sq_sqrt ht.le,
    sq_abs, sq_abs] at hsq
  have hsc : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
  have hcross : 2 * (Real.sqrt t * |a|) * ((Real.sqrt t)⁻¹ * |b|) = 2 * |a * b| := by
    rw [abs_mul]
    calc 2 * (Real.sqrt t * |a|) * ((Real.sqrt t)⁻¹ * |b|)
        = 2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * |a| * |b| := by ring
      _ = 2 * (|a| * |b|) := by rw [hsc]; ring
  rw [hcross] at hsq
  have hdiv : |a * b| ≤ (t / 2) * a ^ 2 + (t⁻¹ / 2) * b ^ 2 := by linarith
  have hinv : t⁻¹ / 2 = 1 / (2 * t) := by rw [← one_div]; ring
  rwa [hinv] at hdiv

private lemma measureReal_union5_le_ml {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    (μ : Measure Ω₀) (B₁ B₂ B₃ B₄ B₅ : Set Ω₀) :
    μ.real (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) ≤
      μ.real B₁ + μ.real B₂ + μ.real B₃ + μ.real B₄ + μ.real B₅ := by
  linarith [measureReal_union_le (μ := μ) (B₁ ∪ B₂ ∪ B₃ ∪ B₄) B₅,
    measureReal_union_le (μ := μ) (B₁ ∪ B₂ ∪ B₃) B₄,
    measureReal_union_le (μ := μ) (B₁ ∪ B₂) B₃,
    measureReal_union_le (μ := μ) B₁ B₂]

private lemma tendsto_measureReal_sub_zero_of_add {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {A B : (n : ℕ) → Ω n → ℝ}
    (hA : ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤ |A n ω|}) atTop (𝓝 0))
    (hB : ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤ |B n ω|}) atTop (𝓝 0)) :
    ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤ |A n ω - B n ω|}) atTop (𝓝 0) := by
  intro η hη
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [add_zero] using (hA (η / 2) (half_pos hη)).add (hB (η / 2) (half_pos hη)))
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  linarith [abs_sub (A n ω) (B n ω), hlt.1, hlt.2]

private lemma tendsto_measureReal_add_zero_of_add {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {A B : (n : ℕ) → Ω n → ℝ}
    (hA : ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤ |A n ω|}) atTop (𝓝 0))
    (hB : ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤ |B n ω|}) atTop (𝓝 0)) :
    ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤ |A n ω + B n ω|}) atTop (𝓝 0) := by
  have hnegB : ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤ |-B n ω|}) atTop (𝓝 0) :=
    fun η hη ↦ (hB η hη).congr fun n ↦ by congr 1; ext ω; simp [abs_neg]
  simpa only [sub_neg_eq_add] using tendsto_measureReal_sub_zero_of_add hA hnegB

private lemma tendsto_measureReal_mul_zero_of_bdd_of_zero {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {A B : (n : ℕ) → Ω n → ℝ}
    (hA_bdd : ∀ ζ > 0, ∃ K > 0, ∀ᶠ n in atTop, (P n).real {ω | K ≤ |A n ω|} ≤ ζ)
    (hB : ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤ |B n ω|}) atTop (𝓝 0)) :
    ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤ |A n ω * B n ω|}) atTop (𝓝 0) := by
  intro η hη
  rw [Metric.tendsto_nhds]; intro ζ hζ
  obtain ⟨K, hK, hKA⟩ := hA_bdd (ζ / 2) (half_pos hζ)
  filter_upwards [hKA, (hB (η / K) (div_pos hη hK)).eventually
    (gt_mem_nhds (half_pos hζ))] with n hnA hnB
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | η ≤ |A n ω * B n ω|} ⊆ {ω | K ≤ |A n ω|} ∪ {ω | η / K ≤ |B n ω|} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hmul : |A n ω * B n ω| < η := by
      rw [abs_mul]
      calc |A n ω| * |B n ω| ≤ K * |B n ω| := mul_le_mul_of_nonneg_right hnot.1.le (abs_nonneg _)
        _ < K * (η / K) := mul_lt_mul_of_pos_left hnot.2 hK
        _ = η := mul_div_cancel₀ η hK.ne'
    exact not_le_of_gt hmul hω
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

private lemma abs_sum_log_sub_quad_with_rem_le
    {L ξ R : ℕ → ℝ} {m : ℕ}
    (hL_nn : ∀ j < m, 0 ≤ L j)
    (hsqrt : ∀ j < m, Real.sqrt (L j) = 1 + (ξ j + R j) / 2)
    (hξ_max : (Finset.range m).fold max (0 : ℝ) (fun j ↦ |ξ j|) ≤ 1 / 4)
    (hR_max : (Finset.range m).fold max (0 : ℝ) (fun j ↦ |R j|) ≤ 1 / 4) :
    |∑ j ∈ Finset.range m, Real.log (L j) -
        (∑ j ∈ Finset.range m, ξ j - (1 / 4) * ∑ j ∈ Finset.range m, ξ j ^ 2 +
          ∑ j ∈ Finset.range m, R j)| ≤
      ∑ j ∈ Finset.range m, (|ξ j| * |R j| / 2 + R j ^ 2 / 4) +
      (1 / 2) * ((Finset.range m).fold max (0 : ℝ) (fun j ↦ |ξ j|) +
        (Finset.range m).fold max (0 : ℝ) (fun j ↦ |R j|)) *
        (∑ j ∈ Finset.range m, ξ j ^ 2 + ∑ j ∈ Finset.range m, R j ^ 2) := by
  have hlog_term : ∀ j ∈ Finset.range m,
      |Real.log (L j) - (ξ j + R j - (ξ j + R j) ^ 2 / 4)| ≤
        (|ξ j| + |R j|) * (ξ j ^ 2 + R j ^ 2) / 2 := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hξj : |ξ j| ≤ 1 / 4 := (le_fold_max_zero (fun r ↦ |ξ r|) hj).trans hξ_max
    have hRj : |R j| ≤ 1 / 4 := (le_fold_max_zero (fun r ↦ |R r|) hj).trans hR_max
    let w : ℝ := (ξ j + R j) / 2
    have hw_abs : |w| ≤ (|ξ j| + |R j|) / 2 := by
      simpa [w, abs_div] using div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)
    have hw : |w| ≤ 1 / 2 := by linarith
    have hL_eq : L j = (1 + w) ^ 2 := by rw [← hsqrt j hjm, Real.sq_sqrt (hL_nn j hjm)]
    have hlogL : Real.log (L j) = 2 * Real.log (1 + w) := by rw [hL_eq, Real.log_pow]; norm_num
    have hquad : ξ j + R j - (ξ j + R j) ^ 2 / 4 = 2 * (w - w ^ 2 / 2) := by dsimp only [w]; ring
    rw [hlogL, hquad, ← mul_sub, abs_mul, abs_two]
    have h2 := abs_log_one_add_sub_quad_le_two_sided hw
    have hw_sq : w ^ 2 ≤ (ξ j ^ 2 + R j ^ 2) / 2 := by
      dsimp only [w]
      nlinarith [sq_nonneg (ξ j - R j)]
    calc 2 * |Real.log (1 + w) - (w - w ^ 2 / 2)|
        ≤ 2 * (|w| * w ^ 2) := by linarith
      _ ≤ 2 * (((|ξ j| + |R j|) / 2) * ((ξ j ^ 2 + R j ^ 2) / 2)) := by gcongr
      _ = (|ξ j| + |R j|) * (ξ j ^ 2 + R j ^ 2) / 2 := by ring
  let err₁ : ℝ := ∑ j ∈ Finset.range m, (Real.log (L j) - (ξ j + R j - (ξ j + R j) ^ 2 / 4))
  let err₂ : ℝ := -(∑ j ∈ Finset.range m, (ξ j * R j / 2 + R j ^ 2 / 4))
  have hdiff_eq : ∑ j ∈ Finset.range m, Real.log (L j) -
      (∑ j ∈ Finset.range m, ξ j - (1 / 4) * ∑ j ∈ Finset.range m, ξ j ^ 2 +
        ∑ j ∈ Finset.range m, R j) = err₁ + err₂ := by
    have hstep : err₁ + err₂ = ∑ j ∈ Finset.range m,
        ((Real.log (L j) - (ξ j + R j - (ξ j + R j) ^ 2 / 4)) -
          (ξ j * R j / 2 + R j ^ 2 / 4)) := by
      dsimp only [err₁, err₂]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    have hrhs : ∑ j ∈ Finset.range m,
        ((Real.log (L j) - (ξ j + R j - (ξ j + R j) ^ 2 / 4)) -
          (ξ j * R j / 2 + R j ^ 2 / 4)) =
        ∑ j ∈ Finset.range m, (Real.log (L j) - ξ j + (1 / 4) * ξ j ^ 2 - R j) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hstep, hrhs]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have herr₁_le : |err₁| ≤ (1 / 2) * ((Finset.range m).fold max (0 : ℝ) (fun j ↦ |ξ j|) +
      (Finset.range m).fold max (0 : ℝ) (fun j ↦ |R j|)) *
      (∑ j ∈ Finset.range m, ξ j ^ 2 + ∑ j ∈ Finset.range m, R j ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range m, |Real.log (L j) - (ξ j + R j - (ξ j + R j) ^ 2 / 4)|
        ≤ ∑ j ∈ Finset.range m, (1 / 2) * ((Finset.range m).fold max (0 : ℝ) (fun j ↦ |ξ j|) +
            (Finset.range m).fold max (0 : ℝ) (fun j ↦ |R j|)) * (ξ j ^ 2 + R j ^ 2) := by
          refine Finset.sum_le_sum fun j hj ↦ (hlog_term j hj).trans ?_
          have h1 : |ξ j| ≤ (Finset.range m).fold max (0 : ℝ) (fun r ↦ |ξ r|) :=
            le_fold_max_zero (fun r ↦ |ξ r|) hj
          have h2 : |R j| ≤ (Finset.range m).fold max (0 : ℝ) (fun r ↦ |R r|) :=
            le_fold_max_zero (fun r ↦ |R r|) hj
          calc (|ξ j| + |R j|) * (ξ j ^ 2 + R j ^ 2) / 2
              ≤ ((Finset.range m).fold max (0 : ℝ) (fun r ↦ |ξ r|) +
                  (Finset.range m).fold max (0 : ℝ) (fun r ↦ |R r|)) *
                  (ξ j ^ 2 + R j ^ 2) / 2 := by gcongr
            _ = (1 / 2) * ((Finset.range m).fold max (0 : ℝ) (fun r ↦ |ξ r|) +
                  (Finset.range m).fold max (0 : ℝ) (fun r ↦ |R r|)) *
                  (ξ j ^ 2 + R j ^ 2) := by ring
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have herr₂_le : |err₂| ≤ ∑ j ∈ Finset.range m, (|ξ j| * |R j| / 2 + R j ^ 2 / 4) := by
    rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    calc |ξ j * R j / 2 + R j ^ 2 / 4|
        ≤ |ξ j * R j / 2| + |R j ^ 2 / 4| := abs_add_le _ _
      _ = |ξ j| * |R j| / 2 + R j ^ 2 / 4 := by
          rw [abs_div, abs_mul, abs_two, abs_div, abs_of_nonneg (sq_nonneg (R j)),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  rw [hdiff_eq]
  exact (abs_add_le err₁ err₂).trans ((add_le_add herr₁_le herr₂_le).trans_eq (add_comm _ _))

end Helpers

/-! ### 2. Scalar and Multivariate Martingale Quadratic Log-Likelihood Expansions -/

section Expansion

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}

/-- **Hallin–van den Akker–Werker (2015, Proposition 1) scalar martingale quadratic log-likelihood
ratio expansion**: for almost-everywhere nonnegative likelihood-ratio factors `L n j` admitting
the quadratic-mean expansion `√(L n j) = 1 + (1 / 2) * ξ n j + (1 / 2) * R n j` where `ξ` is a
real square-integrable martingale difference array satisfying `IsCondLindebergArray`,
`rowPredictableQuadVar ξ ℱ k P` is stochastically tight (`O_P(1)`), the conditional remainders
`∑ j < k n, (P n)[R n j ^ 2 | ℱ n j]` vanish in `(P n)`-probability, and the conditional
unbiasedness discrepancy `∑ j < k n, (1 - (P n)[L n j | ℱ n j])` vanishes in `(P n)`-probability,
the log-likelihood sum expands as
`∑ j < k n, log (L n j) = ∑ j < k n, ξ n j - (1 / 2) * rowPredictableQuadVar ξ ℱ k P n + o_P(1)`. -/
theorem tendsto_measureReal_sum_log_sub_quad_of_martingaleDiff
    {L ξ R : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hL_nn : ∀ n, ∀ j < k n, 0 ≤ᵐ[P n] L n j)
    (hR_sm : ∀ n, ∀ j < k n, StronglyMeasurable[ℱ n (j + 1)] (R n j))
    (hR_mem : ∀ n, ∀ j < k n, MemLp (R n j) 2 (P n))
    (hξ : IsMartingaleDiffArray ξ ℱ k P)
    (hsqrt : ∀ n, ∀ j < k n, ∀ᵐ ω ∂P n,
      Real.sqrt (L n j ω) = 1 + (ξ n j ω + R n j ω) / 2)
    (hV_tight : ∀ ζ > 0, ∃ M > 0, ∀ᶠ n in atTop,
      (P n).real {ω | M ≤ rowPredictableQuadVar ξ ℱ k P n ω} ≤ ζ)
    (hL_cond : IsCondLindebergArray ξ ℱ k P)
    (hR_cond : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ ∑ j ∈ Finset.range (k n),
      ((P n)[fun ω' ↦ R n j ω' ^ 2 | ℱ n j]) ω}) atTop (𝓝 0))
    (hbias : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤
      |∑ j ∈ Finset.range (k n), (1 - ((P n)[L n j | ℱ n j]) ω)|}) atTop (𝓝 0)) :
    ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤
      |∑ j ∈ Finset.range (k n), Real.log (L n j ω) -
        (∑ j ∈ Finset.range (k n), ξ n j ω - (1 / 2) * rowPredictableQuadVar ξ ℱ k P n ω)|})
      atTop (𝓝 0) := by
  have hR_int (n : ℕ) {j : ℕ} (hj : j < k n) : Integrable (fun ω ↦ R n j ω ^ 2) (P n) :=
    (hR_mem n j hj).integrable_sq
  have hR_sum_sq : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤
      ∑ j ∈ Finset.range (k n), R n j ω ^ 2}) atTop (𝓝 0) :=
    tendsto_measureReal_sum_nonneg_ge_zero_of_condExp
      (fun n _ hj ↦ hR_int n hj) (fun _ _ _ ↦ .of_forall fun _ ↦ sq_nonneg _) hR_cond
  have hR_max : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤
      (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |R n j ω|)}) atTop (𝓝 0) := by
    intro ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
      (hR_sum_sq ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε)))
    intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    have hfold_lt : (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |R n j ω|) < ε := by
      refine (fold_max_zero_le _ (half_pos hε).le fun j hj ↦ ?_).trans_lt (half_lt_self hε)
      by_contra! hj_gt
      have hj_sq : (ε / 2) ^ 2 < R n j ω ^ 2 := by
        rw [← sq_abs (R n j ω)]; nlinarith [abs_nonneg (R n j ω)]
      have hle_sum : R n j ω ^ 2 ≤ ∑ r ∈ Finset.range (k n), R n r ω ^ 2 :=
        Finset.single_le_sum (f := fun r ↦ R n r ω ^ 2) (fun _ _ ↦ sq_nonneg _) hj
      linarith
    exact not_le_of_gt hfold_lt hω
  have hξ_max : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤
      (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0) :=
    tendsto_measureReal_fold_max_abs_ge_zero_of_condLindeberg hξ hL_cond
  have hQV_eq : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤
      |∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 - rowPredictableQuadVar ξ ℱ k P n ω|})
      atTop (𝓝 0) :=
    tendsto_measureReal_sum_sq_sub_rowPredictableQuadVar_zero hξ hL_cond hV_tight
  have hS_sq_tight : ∀ ζ > 0, ∃ K > 0, ∀ᶠ n in atTop,
      (P n).real {ω | K ≤ |∑ j ∈ Finset.range (k n), ξ n j ω ^ 2|} ≤ ζ := by
    intro ζ hζ
    obtain ⟨M, hM, hMV⟩ := hV_tight (ζ / 2) (half_pos hζ)
    refine ⟨M + 1, by positivity, ?_⟩
    filter_upwards [hMV, (hQV_eq 1 zero_lt_one).eventually
      (gt_mem_nhds (half_pos hζ))] with n hnM hnQ
    have hsub : {ω | M + 1 ≤ |∑ j ∈ Finset.range (k n), ξ n j ω ^ 2|} ⊆
        {ω | M ≤ rowPredictableQuadVar ξ ℱ k P n ω} ∪
          {ω | 1 ≤ |∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 -
            rowPredictableQuadVar ξ ℱ k P n ω|} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      rw [Set.mem_ofPred_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hω
      linarith [hnot.1, (abs_lt.mp hnot.2).2]
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)
  have hξR_zero : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤
      ∑ j ∈ Finset.range (k n), |ξ n j ω * R n j ω|}) atTop (𝓝 0) := by
    intro δ hδ
    rw [Metric.tendsto_nhds]; intro ζ hζ
    obtain ⟨K, hK, hKA⟩ := hS_sq_tight (ζ / 2) (half_pos hζ)
    let t : ℝ := δ / K
    have ht : 0 < t := div_pos hδ hK
    filter_upwards [hKA, (hR_sum_sq (t * δ) (mul_pos ht hδ)).eventually
      (gt_mem_nhds (half_pos hζ))] with n hnKA hnB
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsub : {ω | δ ≤ ∑ j ∈ Finset.range (k n), |ξ n j ω * R n j ω|} ⊆
        {ω | K ≤ |∑ j ∈ Finset.range (k n), ξ n j ω ^ 2|} ∪
          {ω | t * δ ≤ ∑ j ∈ Finset.range (k n), R n j ω ^ 2} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hnot
      have hsum_le : ∑ j ∈ Finset.range (k n), |ξ n j ω * R n j ω| ≤
          (t / 2) * (∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) +
            (1 / (2 * t)) * (∑ j ∈ Finset.range (k n), R n j ω ^ 2) := by
        calc ∑ j ∈ Finset.range (k n), |ξ n j ω * R n j ω|
            ≤ ∑ j ∈ Finset.range (k n),
                ((t / 2) * ξ n j ω ^ 2 + (1 / (2 * t)) * R n j ω ^ 2) :=
              Finset.sum_le_sum fun _ _ ↦ abs_mul_le_young_ml ht
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 : (t / 2) * (∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) < (t / 2) * K :=
        mul_lt_mul_of_pos_left hnot.1 (half_pos ht)
      have h2 : (1 / (2 * t)) * (∑ j ∈ Finset.range (k n), R n j ω ^ 2) <
          (1 / (2 * t)) * (t * δ) := mul_lt_mul_of_pos_left hnot.2 (by positivity)
      have hval1 : (t / 2) * K = δ / 2 := by dsimp [t]; field_simp [hK.ne']
      have hval2 : (1 / (2 * t)) * (t * δ) = δ / 2 := by field_simp [ht.ne']
      have hω' : δ ≤ ∑ j ∈ Finset.range (k n), |ξ n j ω * R n j ω| := hω
      linarith
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)
  have hPartA : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤
      |∑ j ∈ Finset.range (k n), Real.log (L n j ω) -
        (∑ j ∈ Finset.range (k n), ξ n j ω - (1 / 4) * ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 +
          ∑ j ∈ Finset.range (k n), R n j ω)|}) atTop (𝓝 0) := by
    intro δ hδ
    rw [Metric.tendsto_nhds]; intro ζ hζ
    have hsum_sq_tight : ∀ ζ' > 0, ∃ K > 0, ∀ᶠ n in atTop,
        (P n).real {ω | K ≤ |∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 +
          ∑ j ∈ Finset.range (k n), R n j ω ^ 2|} ≤ ζ' := by
      intro ζ' hζ'
      obtain ⟨K, hK, hKA⟩ := hS_sq_tight (ζ' / 2) (half_pos hζ')
      refine ⟨K + 1, by positivity, ?_⟩
      filter_upwards [hKA, (hR_sum_sq 1 zero_lt_one).eventually
        (gt_mem_nhds (half_pos hζ'))] with n hnK hnR
      have hsub : {ω | K + 1 ≤ |∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 +
          ∑ j ∈ Finset.range (k n), R n j ω ^ 2|} ⊆
          {ω | K ≤ |∑ j ∈ Finset.range (k n), ξ n j ω ^ 2|} ∪
            {ω | 1 ≤ ∑ j ∈ Finset.range (k n), R n j ω ^ 2} := by
        intro ω hω; by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
        rw [Set.mem_ofPred_eq, abs_of_nonneg (add_nonneg
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))] at hω
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hnot
        linarith [hnot.1, hnot.2]
      exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)
    have hmax_add_zero : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |(Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|) +
          (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |R n j ω|)|}) atTop (𝓝 0) :=
      tendsto_measureReal_add_zero_of_add
        (fun ε hε ↦ (hξ_max ε hε).congr fun n ↦ by
          congr 1; ext ω; simp [abs_of_nonneg (fold_max_zero_nonneg _ _)])
        (fun ε hε ↦ (hR_max ε hε).congr fun n ↦ by
          congr 1; ext ω; simp [abs_of_nonneg (fold_max_zero_nonneg _ _)])
    have hquad_err : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |((Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|) +
          (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |R n j ω|)) *
          (∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 + ∑ j ∈ Finset.range (k n), R n j ω ^ 2)|})
        atTop (𝓝 0) := fun ε hε ↦
      (tendsto_measureReal_mul_zero_of_bdd_of_zero hsum_sq_tight hmax_add_zero ε hε).congr
        fun n ↦ by congr 1; ext ω; simp [mul_comm]
    filter_upwards [
      (hξ_max (1 / 4) (by norm_num)).eventually (gt_mem_nhds (by positivity : 0 < ζ / 5)),
      (hR_max (1 / 4) (by norm_num)).eventually (gt_mem_nhds (by positivity : 0 < ζ / 5)),
      (hξR_zero (2 * (δ / 3)) (by positivity)).eventually
        (gt_mem_nhds (by positivity : 0 < ζ / 5)),
      (hR_sum_sq (4 * (δ / 3)) (by positivity)).eventually
        (gt_mem_nhds (by positivity : 0 < ζ / 5)),
      (hquad_err (2 * (δ / 3)) (by positivity)).eventually
        (gt_mem_nhds (by positivity : 0 < ζ / 5))] with n h1 h2 h3 h4 h5
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hae : ∀ᵐ ω ∂P n, ∀ j : Fin (k n),
        0 ≤ L n j.val ω ∧ Real.sqrt (L n j.val ω) = 1 + (ξ n j.val ω + R n j.val ω) / 2 :=
      eventually_all.mpr fun j ↦ (hL_nn n j.val j.isLt).and (hsqrt n j.val j.isLt)
    let B₁ := {ω | (1 / 4 : ℝ) ≤ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)}
    let B₂ := {ω | (1 / 4 : ℝ) ≤ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |R n j ω|)}
    let B₃ := {ω | 2 * (δ / 3) ≤ ∑ j ∈ Finset.range (k n), |ξ n j ω * R n j ω|}
    let B₄ := {ω | 4 * (δ / 3) ≤ ∑ j ∈ Finset.range (k n), R n j ω ^ 2}
    let B₅ := {ω | 2 * (δ / 3) ≤
        |((Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|) +
          (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |R n j ω|)) *
          (∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 + ∑ j ∈ Finset.range (k n), R n j ω ^ 2)|}
    have hsub_ae : ∀ᵐ ω ∂P n, ω ∈ {ω | δ ≤
        |∑ j ∈ Finset.range (k n), Real.log (L n j ω) -
          (∑ j ∈ Finset.range (k n), ξ n j ω - (1 / 4) * ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 +
            ∑ j ∈ Finset.range (k n), R n j ω)|} → ω ∈ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ := by
      filter_upwards [hae] with ω hω htarget
      by_contra hnot
      simp only [B₁, B₂, B₃, B₄, B₅, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      rcases hnot with ⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩, hb5⟩
      have hdet := abs_sum_log_sub_quad_with_rem_le
        (L := fun j ↦ L n j ω) (ξ := fun j ↦ ξ n j ω) (R := fun j ↦ R n j ω)
        (fun j hj ↦ (hω ⟨j, hj⟩).1) (fun j hj ↦ (hω ⟨j, hj⟩).2) hb1.le hb2.le
      have hsum_abs_mul : ∑ j ∈ Finset.range (k n), |ξ n j ω| * |R n j ω| / 2 =
          (∑ j ∈ Finset.range (k n), |ξ n j ω * R n j ω|) / 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [abs_mul]
      have hsum_split : ∑ j ∈ Finset.range (k n), (|ξ n j ω| * |R n j ω| / 2 + R n j ω ^ 2 / 4) =
          (∑ j ∈ Finset.range (k n), |ξ n j ω * R n j ω|) / 2 +
          (∑ j ∈ Finset.range (k n), R n j ω ^ 2) / 4 := by
        rw [Finset.sum_add_distrib, ← hsum_abs_mul, Finset.sum_div]
      have hquad_nn : 0 ≤ ((Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|) +
          (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |R n j ω|)) *
          (∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 + ∑ j ∈ Finset.range (k n), R n j ω ^ 2) :=
        mul_nonneg (add_nonneg (fold_max_zero_nonneg _ _) (fold_max_zero_nonneg _ _))
          (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      rw [abs_of_nonneg hquad_nn] at hb5
      linarith
    exact ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans
      (measureReal_union5_le_ml (P n) B₁ B₂ B₃ B₄ B₅)).trans_lt (by linarith)
  have hR_cent_zero : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤
      |∑ j ∈ Finset.range (k n), (R n j ω - ((P n)[R n j | ℱ n j]) ω)|}) atTop (𝓝 0) := by
    let R_c : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦ R n j ω - ((P n)[R n j | ℱ n j]) ω
    have hR_c_mda : IsMartingaleDiffArray R_c ℱ k P :=
      isMartingaleDiffArray_iff.mpr fun n j hj ↦ by
        have hsm_ce : StronglyMeasurable[ℱ n (j + 1)] ((P n)[R n j | ℱ n j]) :=
          stronglyMeasurable_condExp.mono ((ℱ n).mono (Nat.le_succ j))
        have hmem := hR_mem n j hj
        have hmem_ce : MemLp ((P n)[R n j | ℱ n j]) 2 (P n) := hmem.condExp one_le_two
        refine ⟨(hR_sm n j hj).sub hsm_ce, hmem.sub hmem_ce,
          (hmem.integrable one_le_two).sub (hmem_ce.integrable one_le_two), ?_⟩
        have heq_sub : R_c n j = R n j - (P n)[R n j | ℱ n j] := rfl
        rw [heq_sub]
        refine (condExp_sub (hmem.integrable one_le_two) (hmem_ce.integrable one_le_two)
          (ℱ n j)).trans ?_
        filter_upwards [condExp_condExp_of_le (μ := P n) (f := R n j) (le_refl (ℱ n j))
          ((ℱ n).le j)] with ω hω
        simp [Pi.sub_apply, hω]
    refine hR_c_mda.tendsto_measureReal_abs_sum_ge_zero fun δ hδ ↦ ?_
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hR_cond δ hδ)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P n,
        ((P n)[fun ω' ↦ R_c n j.val ω' ^ 2 | ℱ n j.val]) ω ≤
          ((P n)[fun ω' ↦ R n j.val ω' ^ 2 | ℱ n j.val]) ω := fun j ↦
      condExp_sub_condExp_sq_ae_le ((ℱ n).le j.val) (hR_mem n j.val j.isLt)
    filter_upwards [eventually_all.mpr hall] with ω hω hle
    change δ ≤ rowPredictableQuadVar R_c ℱ k P n ω at hle
    rw [rowPredictableQuadVar_def] at hle
    exact hle.trans (Finset.sum_le_sum fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩)
  have hce_ξR_zero : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤
      |∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ ξ n j ω' * R n j ω' | ℱ n j]) ω|})
      atTop (𝓝 0) := by
    intro δ hδ
    rw [Metric.tendsto_nhds]; intro ζ hζ
    obtain ⟨M, hM, hMV⟩ := hV_tight (ζ / 2) (half_pos hζ)
    let t : ℝ := δ / M
    have ht : 0 < t := div_pos hδ hM
    filter_upwards [hMV, (hR_cond (t * δ) (mul_pos ht hδ)).eventually
      (gt_mem_nhds (half_pos hζ))] with n hnM hnR
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hstep (j : Fin (k n)) : ∀ᵐ ω ∂P n,
        |((P n)[fun ω' ↦ ξ n j.val ω' * R n j.val ω' | ℱ n j.val]) ω| ≤
          (t / 2) * ((P n)[fun ω' ↦ ξ n j.val ω' ^ 2 | ℱ n j.val]) ω +
          (1 / (2 * t)) * ((P n)[fun ω' ↦ R n j.val ω' ^ 2 | ℱ n j.val]) ω := by
      have hξR_int : Integrable (fun ω' ↦ ξ n j.val ω' * R n j.val ω') (P n) :=
        (hξ.memLp n j.isLt).integrable_mul (hR_mem n j.val j.isLt)
      have hrhs_int : Integrable
          (((t / 2) • fun ω' ↦ ξ n j.val ω' ^ 2) +
            ((1 / (2 * t)) • fun ω' ↦ R n j.val ω' ^ 2)) (P n) :=
        ((hξ.integrable_sq n j.isLt).smul (t / 2)).add ((hR_int n j.isLt).smul (1 / (2 * t)))
      have hmono := condExp_mono (m := ℱ n j.val) hξR_int.abs hrhs_int
        (.of_forall fun _ ↦ abs_mul_le_young_ml ht)
      filter_upwards [abs_condExp_ae_le_condExp_abs (μ := P n) (m := ℱ n j.val)
          (fun ω' ↦ ξ n j.val ω' * R n j.val ω'), hmono,
        condExp_add ((hξ.integrable_sq n j.isLt).smul (t / 2))
          ((hR_int n j.isLt).smul (1 / (2 * t))) (ℱ n j.val),
        condExp_smul (μ := P n) (t / 2) (fun ω' ↦ ξ n j.val ω' ^ 2) (ℱ n j.val),
        condExp_smul (μ := P n) (1 / (2 * t)) (fun ω' ↦ R n j.val ω' ^ 2) (ℱ n j.val)]
        with ω habs hm hadd hsm1 hsm2
      simp only [Pi.add_apply] at hadd
      simp only [Pi.smul_apply, smul_eq_mul] at hsm1 hsm2
      exact habs.trans (hm.trans_eq (by rw [hadd, hsm1, hsm2]))
    have hsub_ae : ∀ᵐ ω ∂P n, ω ∈ {ω | δ ≤ |∑ j ∈ Finset.range (k n),
        ((P n)[fun ω' ↦ ξ n j ω' * R n j ω' | ℱ n j]) ω|} →
        ω ∈ {ω | M ≤ rowPredictableQuadVar ξ ℱ k P n ω} ∪
          {ω | t * δ ≤ ∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ R n j ω' ^ 2 | ℱ n j]) ω} := by
      filter_upwards [eventually_all.mpr hstep] with ω hω htarget
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hle : |∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ ξ n j ω' * R n j ω' | ℱ n j]) ω| ≤
          (t / 2) * rowPredictableQuadVar ξ ℱ k P n ω +
          (1 / (2 * t)) * ∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ R n j ω' ^ 2 | ℱ n j]) ω := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j ∈ Finset.range (k n),
              |((P n)[fun ω' ↦ ξ n j ω' * R n j ω' | ℱ n j]) ω|
            ≤ ∑ j ∈ Finset.range (k n),
              ((t / 2) * ((P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j]) ω +
                (1 / (2 * t)) * ((P n)[fun ω' ↦ R n j ω' ^ 2 | ℱ n j]) ω) :=
              Finset.sum_le_sum fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
          _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                rowPredictableQuadVar_def]
      have h1 : (t / 2) * rowPredictableQuadVar ξ ℱ k P n ω < (t / 2) * M :=
        mul_lt_mul_of_pos_left hnot.1 (half_pos ht)
      have h2 : (1 / (2 * t)) * ∑ j ∈ Finset.range (k n),
          ((P n)[fun ω' ↦ R n j ω' ^ 2 | ℱ n j]) ω < (1 / (2 * t)) * (t * δ) :=
        mul_lt_mul_of_pos_left hnot.2 (by positivity)
      have hv1 : (t / 2) * M = δ / 2 := by dsimp [t]; field_simp [hM.ne']
      have hv2 : (1 / (2 * t)) * (t * δ) = δ / 2 := by field_simp [ht.ne']
      linarith
    exact ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans
      (measureReal_union_le _ _)).trans_lt (by linarith)
  have hPartB : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤
      |(∑ j ∈ Finset.range (k n), ξ n j ω - (1 / 4) * ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 +
        ∑ j ∈ Finset.range (k n), R n j ω) -
        (∑ j ∈ Finset.range (k n), ξ n j ω - (1 / 2) * rowPredictableQuadVar ξ ℱ k P n ω)|})
      atTop (𝓝 0) := by
    intro δ hδ
    have hce_id (n : ℕ) (j : Fin (k n)) : ∀ᵐ ω ∂P n,
        ((P n)[L n j.val | ℱ n j.val]) ω - 1 =
          ((P n)[R n j.val | ℱ n j.val]) ω +
          (1 / 4 : ℝ) * ((P n)[fun ω' ↦ ξ n j.val ω' ^ 2 | ℱ n j.val]) ω +
          (1 / 2 : ℝ) * ((P n)[fun ω' ↦ ξ n j.val ω' * R n j.val ω' | ℱ n j.val]) ω +
          (1 / 4 : ℝ) * ((P n)[fun ω' ↦ R n j.val ω' ^ 2 | ℱ n j.val]) ω := by
      have hL_eq_ae : L n j.val =ᵐ[P n]
          (((fun _ : Ω n ↦ (1 : ℝ)) + ξ n j.val) + R n j.val) +
            (((fun ω ↦ (1 / 4 : ℝ) * ξ n j.val ω ^ 2) +
              (fun ω ↦ (1 / 2 : ℝ) * (ξ n j.val ω * R n j.val ω))) +
              (fun ω ↦ (1 / 4 : ℝ) * R n j.val ω ^ 2)) := by
        filter_upwards [hL_nn n j.val j.isLt, hsqrt n j.val j.isLt] with ω hnn hsq
        simp only [Pi.add_apply]
        have h1 : L n j.val ω = (1 + (ξ n j.val ω + R n j.val ω) / 2) ^ 2 := by
          rw [← hsq, Real.sq_sqrt hnn]
        rw [h1]; ring
      have hint1 : Integrable (fun _ : Ω n ↦ (1 : ℝ)) (P n) := integrable_const 1
      have hint_ξ : Integrable (ξ n j.val) (P n) := hξ.integrable n j.isLt
      have hint_R : Integrable (R n j.val) (P n) := (hR_mem n j.val j.isLt).integrable one_le_two
      have hint_ξ2 : Integrable (fun ω ↦ (1 / 4 : ℝ) * ξ n j.val ω ^ 2) (P n) :=
        (hξ.integrable_sq n j.isLt).const_mul _
      have hint_ξR : Integrable (fun ω ↦ (1 / 2 : ℝ) * (ξ n j.val ω * R n j.val ω)) (P n) :=
        ((hξ.memLp n j.isLt).integrable_mul (hR_mem n j.val j.isLt)).const_mul _
      have hint_R2 : Integrable (fun ω ↦ (1 / 4 : ℝ) * R n j.val ω ^ 2) (P n) :=
        (hR_int n j.isLt).const_mul _
      have hce_1 : (P n)[fun _ : Ω n ↦ (1 : ℝ) | ℱ n j.val] = fun _ ↦ 1 :=
        condExp_const ((ℱ n).le j.val) 1
      filter_upwards [condExp_congr_ae (m := ℱ n j.val) hL_eq_ae,
        condExp_add ((hint1.add hint_ξ).add hint_R) ((hint_ξ2.add hint_ξR).add hint_R2) (ℱ n j.val),
        condExp_add (hint1.add hint_ξ) hint_R (ℱ n j.val),
        condExp_add hint1 hint_ξ (ℱ n j.val),
        condExp_add (hint_ξ2.add hint_ξR) hint_R2 (ℱ n j.val),
        condExp_add hint_ξ2 hint_ξR (ℱ n j.val),
        condExp_smul (μ := P n) (1 / 4 : ℝ) (fun ω ↦ ξ n j.val ω ^ 2) (ℱ n j.val),
        condExp_smul (μ := P n) (1 / 2 : ℝ) (fun ω ↦ ξ n j.val ω * R n j.val ω) (ℱ n j.val),
        condExp_smul (μ := P n) (1 / 4 : ℝ) (fun ω ↦ R n j.val ω ^ 2) (ℱ n j.val),
        hξ.condExp_ae_eq_zero n j.isLt] with ω hc ha1 ha2 ha3 ha4 ha5 hs1 hs2 hs3 hξ0
      simp only [Pi.add_apply] at ha1 ha2 ha3 ha4 ha5
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs1 hs2 hs3 hξ0
      change ((P n)[(1 / 4 : ℝ) • fun ω' ↦ ξ n j.val ω' ^ 2 | ℱ n j.val]) ω = _ at hs1
      change ((P n)[(1 / 2 : ℝ) • fun ω' ↦ ξ n j.val ω' * R n j.val ω' | ℱ n j.val]) ω = _ at hs2
      change ((P n)[(1 / 4 : ℝ) • fun ω' ↦ R n j.val ω' ^ 2 | ℱ n j.val]) ω = _ at hs3
      rw [hc, ha1, ha2, ha3, ha4, ha5, hce_1, hξ0]
      change (1 + 0 + ((P n)[R n j.val | ℱ n j.val]) ω +
          ((((P n)[(1 / 4 : ℝ) • fun ω' ↦ ξ n j.val ω' ^ 2 | ℱ n j.val]) ω +
            ((P n)[(1 / 2 : ℝ) • fun ω' ↦ ξ n j.val ω' * R n j.val ω' | ℱ n j.val]) ω) +
            ((P n)[(1 / 4 : ℝ) • fun ω' ↦ R n j.val ω' ^ 2 | ℱ n j.val]) ω)) - 1 = _
      rw [hs1, hs2, hs3]
      ring
    rw [Metric.tendsto_nhds]; intro ζ hζ
    filter_upwards [(hR_cent_zero (δ / 5) (by positivity)).eventually
        (gt_mem_nhds (by positivity : 0 < ζ / 5)),
      (hbias (δ / 5) (by positivity)).eventually (gt_mem_nhds (by positivity : 0 < ζ / 5)),
      (hce_ξR_zero (2 * (δ / 5)) (by positivity)).eventually
        (gt_mem_nhds (by positivity : 0 < ζ / 5)),
      (hR_cond (4 * (δ / 5)) (by positivity)).eventually
        (gt_mem_nhds (by positivity : 0 < ζ / 5)),
      (hQV_eq (4 * (δ / 5)) (by positivity)).eventually
        (gt_mem_nhds (by positivity : 0 < ζ / 5))] with n h1 h2 h3 h4 h5
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hR2_nn : ∀ᵐ ω ∂P n, ∀ j : Fin (k n),
        0 ≤ ((P n)[fun ω' ↦ R n j.val ω' ^ 2 | ℱ n j.val]) ω :=
      eventually_all.mpr fun j ↦ condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    let B₁ := {ω | δ / 5 ≤ |∑ j ∈ Finset.range (k n), (R n j ω - ((P n)[R n j | ℱ n j]) ω)|}
    let B₂ := {ω | δ / 5 ≤ |∑ j ∈ Finset.range (k n), (1 - ((P n)[L n j | ℱ n j]) ω)|}
    let B₃ := {ω | 2 * (δ / 5) ≤
        |∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ ξ n j ω' * R n j ω' | ℱ n j]) ω|}
    let B₄ := {ω | 4 * (δ / 5) ≤
        ∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ R n j ω' ^ 2 | ℱ n j]) ω}
    let B₅ := {ω | 4 * (δ / 5) ≤
        |∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 - rowPredictableQuadVar ξ ℱ k P n ω|}
    have hsub_ae : ∀ᵐ ω ∂P n, ω ∈ {ω | δ ≤
        |(∑ j ∈ Finset.range (k n), ξ n j ω - (1 / 4) * ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 +
          ∑ j ∈ Finset.range (k n), R n j ω) -
          (∑ j ∈ Finset.range (k n), ξ n j ω - (1 / 2) * rowPredictableQuadVar ξ ℱ k P n ω)|} →
        ω ∈ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ := by
      filter_upwards [eventually_all.mpr (hce_id n), hR2_nn] with ω hce hRnn htarget
      by_contra hnot
      simp only [B₁, B₂, B₃, B₄, B₅, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      rcases hnot with ⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩, hb5⟩
      have hce_sum : ∑ j ∈ Finset.range (k n), ((P n)[R n j | ℱ n j]) ω +
          (1 / 4 : ℝ) * rowPredictableQuadVar ξ ℱ k P n ω =
          -(∑ j ∈ Finset.range (k n), (1 - ((P n)[L n j | ℱ n j]) ω)) -
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ ξ n j ω' * R n j ω' | ℱ n j]) ω -
          (1 / 4 : ℝ) * ∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ R n j ω' ^ 2 | ℱ n j]) ω := by
        rw [rowPredictableQuadVar_def]
        have hsum_eq : ∑ j ∈ Finset.range (k n), (((P n)[L n j | ℱ n j]) ω - 1) =
            ∑ j ∈ Finset.range (k n), ((P n)[R n j | ℱ n j]) ω +
            (1 / 4 : ℝ) * ∑ j ∈ Finset.range (k n),
              ((P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j]) ω +
            (1 / 2 : ℝ) * ∑ j ∈ Finset.range (k n),
              ((P n)[fun ω' ↦ ξ n j ω' * R n j ω' | ℱ n j]) ω +
            (1 / 4 : ℝ) * ∑ j ∈ Finset.range (k n),
              ((P n)[fun ω' ↦ R n j ω' ^ 2 | ℱ n j]) ω := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j hj ↦ hce ⟨j, Finset.mem_range.mp hj⟩
        have hneg : ∑ j ∈ Finset.range (k n), (1 - ((P n)[L n j | ℱ n j]) ω) =
            -(∑ j ∈ Finset.range (k n), (((P n)[L n j | ℱ n j]) ω - 1)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      have hdecomp : (∑ j ∈ Finset.range (k n), ξ n j ω -
          (1 / 4) * ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 +
          ∑ j ∈ Finset.range (k n), R n j ω) -
          (∑ j ∈ Finset.range (k n), ξ n j ω - (1 / 2) * rowPredictableQuadVar ξ ℱ k P n ω) =
          (∑ j ∈ Finset.range (k n), (R n j ω - ((P n)[R n j | ℱ n j]) ω)) +
          ((∑ j ∈ Finset.range (k n), ((P n)[R n j | ℱ n j]) ω +
            (1 / 4 : ℝ) * rowPredictableQuadVar ξ ℱ k P n ω) +
          (1 / 4 : ℝ) * (rowPredictableQuadVar ξ ℱ k P n ω -
            ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2)) := by
        rw [Finset.sum_sub_distrib]; ring
      have hR2_sum_nn : 0 ≤ ∑ j ∈ Finset.range (k n),
          ((P n)[fun ω' ↦ R n j ω' ^ 2 | ℱ n j]) ω :=
        Finset.sum_nonneg fun j hj ↦ hRnn ⟨j, Finset.mem_range.mp hj⟩
      have htarget' : δ ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω -
          (1 / 4) * ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 +
          ∑ j ∈ Finset.range (k n), R n j ω) -
          (∑ j ∈ Finset.range (k n), ξ n j ω - (1 / 2) * rowPredictableQuadVar ξ ℱ k P n ω)| :=
        htarget
      rw [hdecomp, hce_sum] at htarget'
      have t1 := abs_add_le
        (∑ j ∈ Finset.range (k n), (R n j ω - ((P n)[R n j | ℱ n j]) ω))
        ((-(∑ j ∈ Finset.range (k n), (1 - ((P n)[L n j | ℱ n j]) ω)) -
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ ξ n j ω' * R n j ω' | ℱ n j]) ω -
          (1 / 4 : ℝ) * ∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ R n j ω' ^ 2 | ℱ n j]) ω) +
          (1 / 4 : ℝ) * (rowPredictableQuadVar ξ ℱ k P n ω -
            ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2))
      have t2 := abs_add_le
        (-(∑ j ∈ Finset.range (k n), (1 - ((P n)[L n j | ℱ n j]) ω)) -
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ ξ n j ω' * R n j ω' | ℱ n j]) ω -
          (1 / 4 : ℝ) * ∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ R n j ω' ^ 2 | ℱ n j]) ω)
        ((1 / 4 : ℝ) * (rowPredictableQuadVar ξ ℱ k P n ω -
          ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2))
      have t3 := abs_sub
        (-(∑ j ∈ Finset.range (k n), (1 - ((P n)[L n j | ℱ n j]) ω)) -
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range (k n),
            ((P n)[fun ω' ↦ ξ n j ω' * R n j ω' | ℱ n j]) ω)
        ((1 / 4 : ℝ) * ∑ j ∈ Finset.range (k n),
          ((P n)[fun ω' ↦ R n j ω' ^ 2 | ℱ n j]) ω)
      have t4 := abs_sub
        (-(∑ j ∈ Finset.range (k n), (1 - ((P n)[L n j | ℱ n j]) ω)))
        ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (k n),
          ((P n)[fun ω' ↦ ξ n j ω' * R n j ω' | ℱ n j]) ω)
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at t4
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_nonneg hR2_sum_nn] at t3
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        abs_sub_comm (rowPredictableQuadVar ξ ℱ k P n ω)] at t2
      linarith
    exact ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans
      (measureReal_union5_le_ml (P n) B₁ B₂ B₃ B₄ B₅)).trans_lt (by linarith)
  intro η hη
  refine (tendsto_measureReal_add_zero_of_add hPartA hPartB η hη).congr fun n ↦ ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  ring_nf

/-- The **row predictable covariance matrix** of a multivariate array
`S : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ ι` at row `n` and sample point `ω` is the
`(ι × ι)` real matrix with `(a, b)` entry
`∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ S n j ω' a * S n j ω' b | ℱ n j]) ω`. -/
noncomputable def rowPredictableCovMatrix {ι : Type*}
    (S : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ ι) (ℱ : (n : ℕ) → Filtration ℕ (mΩ n))
    (k : ℕ → ℕ) (P : (n : ℕ) → Measure (Ω n)) (n : ℕ) (ω : Ω n) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦
    ∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ S n j ω' a * S n j ω' b | ℱ n j]) ω

/-- Definitional unfolding of `ProbabilityTheory.rowPredictableCovMatrix`. -/
theorem rowPredictableCovMatrix_def {ι : Type*}
    (S : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ ι) (ℱ : (n : ℕ) → Filtration ℕ (mΩ n))
    (k : ℕ → ℕ) (P : (n : ℕ) → Measure (Ω n)) (n : ℕ) (ω : Ω n) :
    rowPredictableCovMatrix S ℱ k P n ω = Matrix.of fun a b ↦
      ∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ S n j ω' a * S n j ω' b | ℱ n j]) ω := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.rowPredictableCovMatrix`. -/
@[simp, grind =]
theorem rowPredictableCovMatrix_apply {ι : Type*}
    (S : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ ι) (ℱ : (n : ℕ) → Filtration ℕ (mΩ n))
    (k : ℕ → ℕ) (P : (n : ℕ) → Measure (Ω n)) (n : ℕ) (ω : Ω n) (a b : ι) :
    rowPredictableCovMatrix S ℱ k P n ω a b =
      ∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ S n j ω' a * S n j ω' b | ℱ n j]) ω := by rfl

/-- **Hallin–van den Akker–Werker (2015, Proposition 1) multivariate martingale quadratic
log-likelihood ratio expansion**: for a multivariate square-integrable martingale difference array
`S n j : Ω n → EuclideanSpace ℝ ι` and a bounded direction sequence `u : ℕ → EuclideanSpace ℝ ι`,
if the scalar projections `⟪u n, S n j⟫` satisfy `IsCondLindebergArray`,
`rowPredictableCovMatrix S ℱ k P` is entrywise tight (`O_P(1)`), and the quadratic-mean factors
satisfy `√(L n j) = 1 + (1 / 2) * ⟪u n, S n j⟫ + (1 / 2) * R n j` with vanishing conditional
remainders and conditional unbiasedness discrepancy, then
`∑ j ∈ Finset.range (k n), log (L n j ω) = ⟪u n, ∑ j ∈ Finset.range (k n), S n j ω⟫ -
(1 / 2) * ⟪u n, (rowPredictableCovMatrix S ℱ k P n ω).toEuclideanLin (u n)⟫ + o_P(1)`. -/
theorem tendsto_measureReal_sum_log_sub_quad_multivariate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L R : (n : ℕ) → ℕ → Ω n → ℝ}
    {S : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ ι}
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {u : ℕ → EuclideanSpace ℝ ι}
    (hu_bdd : ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B)
    (hL_nn : ∀ n, ∀ j < k n, 0 ≤ᵐ[P n] L n j)
    (hR_sm : ∀ n, ∀ j < k n, StronglyMeasurable[ℱ n (j + 1)] (R n j))
    (hR_mem : ∀ n, ∀ j < k n, MemLp (R n j) 2 (P n))
    (hS : IsMartingaleDiffArray S ℱ k P)
    (hsqrt : ∀ n, ∀ j < k n, ∀ᵐ ω ∂P n,
      Real.sqrt (L n j ω) = 1 + (⟪u n, S n j ω⟫ + R n j ω) / 2)
    (hcov_tight : ∀ a b : ι, ∀ ζ > 0, ∃ M > 0, ∀ᶠ n in atTop,
      (P n).real {ω | M ≤ |rowPredictableCovMatrix S ℱ k P n ω a b|} ≤ ζ)
    (hL_cond : IsCondLindebergArray (fun n j ω ↦ ⟪u n, S n j ω⟫) ℱ k P)
    (hR_cond : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ ∑ j ∈ Finset.range (k n),
      ((P n)[fun ω' ↦ R n j ω' ^ 2 | ℱ n j]) ω}) atTop (𝓝 0))
    (hbias : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤
      |∑ j ∈ Finset.range (k n), (1 - ((P n)[L n j | ℱ n j]) ω)|}) atTop (𝓝 0)) :
    ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤
      |∑ j ∈ Finset.range (k n), Real.log (L n j ω) -
        (⟪u n, ∑ j ∈ Finset.range (k n), S n j ω⟫ -
          (1 / 2) * ⟪u n, (rowPredictableCovMatrix S ℱ k P n ω).toEuclideanLin (u n)⟫)|})
      atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hu_bdd
  let B₀ : ℝ := max B 0
  have hu_le : ∀ n, ‖u n‖ ≤ B₀ := fun n ↦ (hB n).trans (le_max_left B 0)
  let ξ : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦ ⟪u n, S n j ω⟫
  have hS_iff := isMartingaleDiffArray_iff.mp hS
  have hξ_mda : IsMartingaleDiffArray ξ ℱ k P :=
    isMartingaleDiffArray_iff.mpr fun n j hj ↦ by
      obtain ⟨hsm, hmem, hint, hcond⟩ := hS_iff n j hj
      let φ : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ (u n)
      have hφ : ξ n j = φ ∘ S n j := by ext ω; rfl
      rw [hφ]
      exact ⟨φ.continuous.comp_stronglyMeasurable hsm, φ.comp_memLp' hmem,
        φ.integrable_comp hint,
        (φ.comp_condExp_comm hint).symm.trans (hcond.mono fun _ hω ↦ by simp [hω])⟩
  have hlin_quad (n : ℕ) (ω : Ω n) :
      ⟪u n, (rowPredictableCovMatrix S ℱ k P n ω).toEuclideanLin (u n)⟫ =
        ∑ a : ι, ∑ b : ι, u n a * u n b * rowPredictableCovMatrix S ℱ k P n ω a b := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hV_eq_cov (n : ℕ) : rowPredictableQuadVar ξ ℱ k P n =ᵐ[P n]
      fun ω ↦ ⟪u n, (rowPredictableCovMatrix S ℱ k P n ω).toEuclideanLin (u n)⟫ := by
    have hquad (j : Fin (k n)) : ∀ᵐ ω ∂P n,
        ((P n)[fun ω' ↦ ξ n j.val ω' ^ 2 | ℱ n j.val]) ω =
          ∑ a : ι, ∑ b : ι, u n a * u n b *
            ((P n)[fun ω' ↦ S n j.val ω' a * S n j.val ω' b | ℱ n j.val]) ω := by
      filter_upwards [hS.condExp_inner_sq_ae_eq (u n) n j.isLt] with ω hω
      simpa only [ξ, real_inner_comm (u n)] using hω
    filter_upwards [eventually_all.mpr hquad] with ω hω
    rw [rowPredictableQuadVar_def, hlin_quad]
    calc ∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j]) ω
        = ∑ j ∈ Finset.range (k n), ∑ a : ι, ∑ b : ι,
            u n a * u n b * ((P n)[fun ω' ↦ S n j ω' a * S n j ω' b | ℱ n j]) ω :=
          Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
      _ = ∑ a : ι, ∑ b : ι, u n a * u n b * rowPredictableCovMatrix S ℱ k P n ω a b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ by
            rw [← Finset.mul_sum, rowPredictableCovMatrix_apply]
  have hV_tight : ∀ ζ > 0, ∃ M > 0, ∀ᶠ n in atTop,
      (P n).real {ω | M ≤ rowPredictableQuadVar ξ ℱ k P n ω} ≤ ζ := by
    intro ζ hζ
    rcases isEmpty_or_nonempty ι with hE | hNE
    · refine ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ ?_⟩
      have h0 : rowPredictableQuadVar ξ ℱ k P n = fun _ ↦ 0 := by
        ext ω; rw [rowPredictableQuadVar_def]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hξ0 : (fun ω' ↦ ξ n j ω' ^ 2) = 0 := by ext ω'; simp [ξ, PiLp.inner_apply]
        rw [hξ0, condExp_zero, Pi.zero_apply]
      have hemp : {ω | (1 : ℝ) ≤ rowPredictableQuadVar ξ ℱ k P n ω} = ∅ := by
        ext ω; simp [h0]
      rw [hemp, measureReal_empty]; exact hζ.le
    · let Kcard : ℕ := Fintype.card ι * Fintype.card ι
      have hKpos : 0 < Kcard := mul_pos Fintype.card_pos Fintype.card_pos
      have hpair : ∀ p : ι × ι, ∃ M_p > 0, ∀ᶠ n in atTop,
          (P n).real {ω | M_p ≤ |rowPredictableCovMatrix S ℱ k P n ω p.1 p.2|} ≤
            ζ / (Kcard : ℝ) := fun p ↦ hcov_tight p.1 p.2 (ζ / Kcard) (by positivity)
      choose M_p hM_p_pos hM_p_ev using hpair
      let M_mat : ℝ := ∑ p : ι × ι, M_p p
      have hM_mat_pos : 0 < M_mat :=
        Finset.sum_pos (fun p _ ↦ hM_p_pos p) Finset.univ_nonempty
      let M : ℝ := (B₀ ^ 2 + 1) * M_mat
      refine ⟨M, by positivity, ?_⟩
      filter_upwards [eventually_all.mpr hM_p_ev] with n hn
      have hsub_ae : ∀ᵐ ω ∂P n, ω ∈ {ω | M ≤ rowPredictableQuadVar ξ ℱ k P n ω} →
          ω ∈ ⋃ p ∈ (Finset.univ : Finset (ι × ι)),
            {ω | M_p p ≤ |rowPredictableCovMatrix S ℱ k P n ω p.1 p.2|} := by
        filter_upwards [hV_eq_cov n] with ω hω htarget
        by_contra hnot
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_ofPred_eq,
          not_exists, not_le] at hnot
        have hcoord_le (a : ι) : |u n a| ≤ B₀ := by
          have := PiLp.norm_apply_le (u n) a
          rw [Real.norm_eq_abs] at this
          exact this.trans (hu_le n)
        have hterm_le (p : ι × ι) :
            u n p.1 * u n p.2 * rowPredictableCovMatrix S ℱ k P n ω p.1 p.2 ≤
              B₀ ^ 2 * |rowPredictableCovMatrix S ℱ k P n ω p.1 p.2| := by
          calc u n p.1 * u n p.2 * rowPredictableCovMatrix S ℱ k P n ω p.1 p.2
              ≤ |u n p.1 * u n p.2 * rowPredictableCovMatrix S ℱ k P n ω p.1 p.2| := le_abs_self _
            _ = |u n p.1| * |u n p.2| * |rowPredictableCovMatrix S ℱ k P n ω p.1 p.2| := by
                rw [abs_mul, abs_mul]
            _ ≤ B₀ * B₀ * |rowPredictableCovMatrix S ℱ k P n ω p.1 p.2| := by
                gcongr
                · exact hcoord_le p.1
                · exact hcoord_le p.2
            _ = B₀ ^ 2 * |rowPredictableCovMatrix S ℱ k P n ω p.1 p.2| := by ring
        have hsum_prod : ∑ a : ι, ∑ b : ι,
            u n a * u n b * rowPredictableCovMatrix S ℱ k P n ω a b =
            ∑ p : ι × ι, u n p.1 * u n p.2 * rowPredictableCovMatrix S ℱ k P n ω p.1 p.2 :=
          (Fintype.sum_prod_type (fun p : ι × ι ↦
            u n p.1 * u n p.2 * rowPredictableCovMatrix S ℱ k P n ω p.1 p.2)).symm
        have hsum_lt : rowPredictableQuadVar ξ ℱ k P n ω < M := by
          rw [hω, hlin_quad, hsum_prod]
          calc ∑ p : ι × ι, u n p.1 * u n p.2 * rowPredictableCovMatrix S ℱ k P n ω p.1 p.2
              ≤ ∑ p : ι × ι, B₀ ^ 2 * |rowPredictableCovMatrix S ℱ k P n ω p.1 p.2| :=
                Finset.sum_le_sum fun p _ ↦ hterm_le p
            _ = B₀ ^ 2 * ∑ p : ι × ι, |rowPredictableCovMatrix S ℱ k P n ω p.1 p.2| := by
                rw [Finset.mul_sum]
            _ < (B₀ ^ 2 + 1) * M_mat := by
                have hlt_mat : ∑ p : ι × ι, |rowPredictableCovMatrix S ℱ k P n ω p.1 p.2| < M_mat :=
                  Finset.sum_lt_sum (fun p _ ↦ (hnot p).le)
                    ⟨(Classical.arbitrary ι, Classical.arbitrary ι), Finset.mem_univ _, hnot _⟩
                have hnn_sum : 0 ≤ ∑ p : ι × ι, |rowPredictableCovMatrix S ℱ k P n ω p.1 p.2| :=
                  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
                calc B₀ ^ 2 * ∑ p : ι × ι, |rowPredictableCovMatrix S ℱ k P n ω p.1 p.2|
                    ≤ (B₀ ^ 2 + 1) * ∑ p : ι × ι, |rowPredictableCovMatrix S ℱ k P n ω p.1 p.2| :=
                      mul_le_mul_of_nonneg_right (by linarith) hnn_sum
                  _ < (B₀ ^ 2 + 1) * M_mat := mul_lt_mul_of_pos_left hlt_mat (by positivity)
        exact not_le_of_gt hsum_lt htarget
      calc (P n).real {ω | M ≤ rowPredictableQuadVar ξ ℱ k P n ω}
          ≤ (P n).real (⋃ p ∈ (Finset.univ : Finset (ι × ι)),
              {ω | M_p p ≤ |rowPredictableCovMatrix S ℱ k P n ω p.1 p.2|}) :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
        _ ≤ ∑ p ∈ (Finset.univ : Finset (ι × ι)), (P n).real
              {ω | M_p p ≤ |rowPredictableCovMatrix S ℱ k P n ω p.1 p.2|} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _ ∈ (Finset.univ : Finset (ι × ι)), (ζ / (Kcard : ℝ)) :=
            Finset.sum_le_sum fun p _ ↦ hn p
        _ = ζ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
            change (Kcard : ℝ) * (ζ / (Kcard : ℝ)) = ζ
            exact mul_div_cancel₀ ζ (Nat.cast_ne_zero.mpr hKpos.ne')
  have hscalar := tendsto_measureReal_sum_log_sub_quad_of_martingaleDiff
    hL_nn hR_sm hR_mem hξ_mda hsqrt hV_tight hL_cond hR_cond hbias
  intro η hη
  refine (hscalar η hη).congr fun n ↦ measureReal_congr ?_
  filter_upwards [hV_eq_cov n] with ω hω
  have hinner_sum : ∑ j ∈ Finset.range (k n), ξ n j ω =
      ⟪u n, ∑ j ∈ Finset.range (k n), S n j ω⟫ := by
    simp [ξ, inner_sum]
  rw [hinner_sum, hω]

end Expansion

/-! ### 3. Non-Vacuity and Conditional-Unbiasedness Sharpness Witnesses -/

section Witnesses

private noncomputable def radProbMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure

private instance : IsProbabilityMeasure radProbMeasure := by
  dsimp [radProbMeasure]; infer_instance

private def radFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  let ℱnat : Filtration ℕ inferInstance :=
    Filtration.natural (fun j (ω : ℕ → ℝ) ↦ ω j) fun j ↦ (measurable_pi_apply j).stronglyMeasurable
  { seq := fun j ↦ match j with | 0 => ⊥ | j + 1 => ℱnat j
    mono' := fun i j hij ↦ by
      cases i with
      | zero => exact bot_le
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact ℱnat.mono (Nat.le_of_succ_le_succ hij)
    le' := fun j ↦ by cases j with | zero => exact bot_le | succ j => exact ℱnat.le j }

private noncomputable def radScale (n : ℕ) : ℝ := (Real.sqrt ((n : ℝ) + 4))⁻¹

private noncomputable def radArray (n j : ℕ) (ω : ℕ → ℝ) : ℝ := radScale n * ω j

private lemma radArray_props :
    (∀ n, 0 < radScale n ∧ radScale n ≤ 1 / 2) ∧
    (∀ j, ∀ᵐ ω ∂radProbMeasure, (ω j) ^ 2 = 1) ∧
    (∀ j, StronglyMeasurable[radFiltration (j + 1)] (fun ω : ℕ → ℝ ↦ ω j)) ∧
    IsMartingaleDiffArray radArray (fun _ ↦ radFiltration) (fun n ↦ n + 4)
      (fun _ ↦ radProbMeasure) ∧
    IsCondLindebergArray radArray (fun _ ↦ radFiltration) (fun n ↦ n + 4)
      (fun _ ↦ radProbMeasure) ∧
    (∀ n, rowPredictableQuadVar radArray (fun _ ↦ radFiltration) (fun n ↦ n + 4)
      (fun _ ↦ radProbMeasure) n =ᵐ[radProbMeasure] fun _ ↦ 1) := by
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hX_sm (j : ℕ) : StronglyMeasurable (X j) := (measurable_pi_apply j).stronglyMeasurable
  have hind : iIndepFun X radProbMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hmp (j : ℕ) :
      MeasurePreserving (X j) radProbMeasure TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) j
  have hc_pos (n : ℕ) : 0 < radScale n := by dsimp [radScale]; positivity
  have hc_le (n : ℕ) : radScale n ≤ 1 / 2 := by
    dsimp [radScale]
    have h4 : (2 : ℝ) ≤ Real.sqrt ((n : ℝ) + 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hX_sq (j : ℕ) : ∀ᵐ ω ∂radProbMeasure, (ω j) ^ 2 = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmp j).map_eq).mono
      fun _ hω ↦ by rcases hω with h | h <;> simp [X, h]
  have hX_int (j : ℕ) : Integrable (X j) radProbMeasure :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp
      ((hmp j).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure _)
  have hX_mean (j : ℕ) : ∫ ω, X j ω ∂radProbMeasure = 0 := by
    have hm := integral_map (μ := radProbMeasure) (φ := X j) (measurable_pi_apply j).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp j).map_eq] at hm
    exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hX_sm_filt (j : ℕ) : StronglyMeasurable[radFiltration (j + 1)] (X j) :=
    ((comap_measurable (X j)).mono (le_iSup₂ (f := fun i (_ : i ≤ j) ↦
      MeasurableSpace.comap (X i) inferInstance) j le_rfl) le_rfl).stronglyMeasurable
  have hX_mem (j : ℕ) : MemLp (X j) 2 radProbMeasure :=
    (memLp_two_iff_integrable_sq (hX_sm j).aestronglyMeasurable).mpr
      ((integrable_const (1 : ℝ)).congr ((hX_sq j).mono fun _ h ↦ h.symm))
  have hcondX (j : ℕ) : radProbMeasure[X j | radFiltration j] =ᵐ[radProbMeasure] 0 := by
    cases j with
    | zero =>
      change radProbMeasure[X 0 | ⊥] =ᵐ[radProbMeasure] 0
      rw [condExp_bot, hX_mean 0]; rfl
    | succ j =>
      change radProbMeasure[X (j + 1) | Filtration.natural X hX_sm j] =ᵐ[radProbMeasure] 0
      refine (hind.condExp_natural_ae_eq_of_lt hX_sm (Nat.lt_succ_self j)).trans ?_
      simp only [hX_mean (j + 1)]; rfl
  have hmda : IsMartingaleDiffArray radArray (fun _ ↦ radFiltration) (fun n ↦ n + 4)
      (fun _ ↦ radProbMeasure) :=
    isMartingaleDiffArray_iff.mpr fun n j _ ↦ by
      refine ⟨(hX_sm_filt j).const_mul _, (hX_mem j).const_mul _, (hX_int j).const_mul _, ?_⟩
      filter_upwards [condExp_smul (μ := radProbMeasure) (radScale n) (X j) (radFiltration j),
        hcondX j] with ω h1 h2
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
      change radProbMeasure[radScale n • X j | radFiltration j] ω = 0
      rw [h1, h2, mul_zero]
  have hL_cond : IsCondLindebergArray radArray (fun _ ↦ radFiltration) (fun n ↦ n + 4)
      (fun _ ↦ radProbMeasure) := by
    refine IsUncondLindebergArray.isCondLindebergArray
      (isUncondLindebergArray_iff.mpr fun ε hε ↦ ?_)
    have hc_lim : Tendsto radScale atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine tendsto_const_nhds.congr' ((hc_lim.eventually (gt_mem_nhds hε)).mono fun n hn ↦ ?_)
    symm
    refine Finset.sum_eq_zero fun j _ ↦ setIntegral_measure_zero _ ?_
    rw [show {ω | ε < |radArray n j ω|} = {ω | ¬ |radArray n j ω| ≤ ε} by ext; simp [not_le]]
    refine ae_iff.mp ?_
    filter_upwards [hX_sq j] with ω hsq
    have hX_abs : |ω j| = 1 := by rw [← sq_abs] at hsq; nlinarith [abs_nonneg (ω j)]
    simp only [radArray, abs_mul, abs_of_pos (hc_pos n), hX_abs, mul_one]
    exact hn.le
  have hV_ae (n : ℕ) : rowPredictableQuadVar radArray (fun _ ↦ radFiltration) (fun n ↦ n + 4)
      (fun _ ↦ radProbMeasure) n =ᵐ[radProbMeasure] fun _ ↦ 1 := by
    have hall : ∀ j : Fin (n + 4), ∀ᵐ ω ∂radProbMeasure,
        (radProbMeasure[fun ω' ↦ radArray n j.val ω' ^ 2 | radFiltration j.val]) ω =
          ((n : ℝ) + 4)⁻¹ := fun j ↦ by
      have hsq : (fun ω' ↦ radArray n j.val ω' ^ 2) =ᵐ[radProbMeasure] fun _ ↦ ((n : ℝ) + 4)⁻¹ :=
        (hX_sq j.val).mono fun ω hω ↦ by
          dsimp only [radArray, radScale]
          rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), hω, mul_one]
      filter_upwards [condExp_congr_ae (m := radFiltration j.val) hsq] with ω hω
      rwa [condExp_const (radFiltration.le j.val)] at hω
    filter_upwards [eventually_all.mpr hall] with ω hω
    rw [rowPredictableQuadVar_def]
    calc ∑ j ∈ Finset.range (n + 4),
          (radProbMeasure[fun ω' ↦ radArray n j ω' ^ 2 | radFiltration j]) ω
        = ∑ _ ∈ Finset.range (n + 4), ((n : ℝ) + 4)⁻¹ :=
          Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
      _ = 1 := by simp; field_simp
  exact ⟨fun n ↦ ⟨hc_pos n, hc_le n⟩, hX_sq, hX_sm_filt, hmda, hL_cond, hV_ae⟩

/-- **Non-vacuity witness for `tendsto_measureReal_sum_log_sub_quad_of_martingaleDiff`**:
on `(ℕ → ℝ)` with i.i.d. symmetric Rademacher coordinates, the centered likelihood-ratio factors
`L n j ω = 1 + (n + 4)⁻¹/² * ω j` satisfy `E[L n j | ℱ j] = 1`, `R n j = O(n⁻¹)`, and
`∑ log L = ∑ ξ - (1 / 2) * V + o_P(1)`. -/
theorem exists_martingaleLAN_rademacher_witness :
    Nontrivial (ℕ → ℝ) ∧
      ∃ (P : ℕ → Measure (ℕ → ℝ)) (ℱ : ℕ → Filtration ℕ inferInstance) (k : ℕ → ℕ)
        (L ξ R : ℕ → ℕ → (ℕ → ℝ) → ℝ),
        (∀ n, IsProbabilityMeasure (P n)) ∧
        (∀ n, ∀ j < k n, 0 ≤ᵐ[P n] L n j) ∧
        (∀ n, ∀ j < k n, StronglyMeasurable[ℱ n (j + 1)] (R n j)) ∧
        (∀ n, ∀ j < k n, MemLp (R n j) 2 (P n)) ∧
        IsMartingaleDiffArray ξ ℱ k P ∧
        (∀ n, ∀ j < k n, ∀ᵐ ω ∂P n, Real.sqrt (L n j ω) = 1 + (ξ n j ω + R n j ω) / 2) ∧
        (∀ ζ > 0, ∃ M > 0, ∀ᶠ n in atTop,
          (P n).real {ω | M ≤ rowPredictableQuadVar ξ ℱ k P n ω} ≤ ζ) ∧
        IsCondLindebergArray ξ ℱ k P ∧
        (∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ ∑ j ∈ Finset.range (k n),
          ((P n)[fun ω' ↦ R n j ω' ^ 2 | ℱ n j]) ω}) atTop (𝓝 0)) ∧
        (∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤
          |∑ j ∈ Finset.range (k n), (1 - ((P n)[L n j | ℱ n j]) ω)|}) atTop (𝓝 0)) ∧
        (∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤
          |∑ j ∈ Finset.range (k n), Real.log (L n j ω) -
            (∑ j ∈ Finset.range (k n), ξ n j ω -
              (1 / 2) * rowPredictableQuadVar ξ ℱ k P n ω)|}) atTop (𝓝 0)) := by
  obtain ⟨hc, hX_sq, hX_sm_filt, hmda, hL_cond, hV_ae⟩ := radArray_props
  let k : ℕ → ℕ := fun n ↦ n + 4
  let L : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n j ω ↦ 1 + radArray n j ω
  let R : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n j ω ↦ 2 * (Real.sqrt (L n j ω) - 1) - radArray n j ω
  have hL_nn (n : ℕ) {j : ℕ} (_ : j < k n) : 0 ≤ᵐ[radProbMeasure] L n j := by
    filter_upwards [hX_sq j] with ω hsq
    have hX_abs : |ω j| = 1 := by rw [← sq_abs] at hsq; nlinarith [abs_nonneg (ω j)]
    have habs : |radArray n j ω| ≤ 1 / 2 := by
      dsimp [radArray]; rw [abs_mul, abs_of_pos (hc n).1, hX_abs, mul_one]; exact (hc n).2
    dsimp [L]; linarith [(abs_le.mp habs).1]
  have hR_sm (n : ℕ) {j : ℕ} (_ : j < k n) : StronglyMeasurable[radFiltration (j + 1)] (R n j) := by
    have hL_sm : StronglyMeasurable[radFiltration (j + 1)] (L n j) :=
      stronglyMeasurable_const.add ((hX_sm_filt j).const_mul _)
    exact (((Real.continuous_sqrt.comp_stronglyMeasurable hL_sm).sub
      stronglyMeasurable_const).const_mul 2).sub ((hX_sm_filt j).const_mul _)
  have hR_bound (n j : ℕ) : ∀ᵐ ω ∂radProbMeasure, |R n j ω| ≤ radScale n ^ 2 := by
    filter_upwards [hX_sq j] with ω hsq
    have hX_abs : |ω j| = 1 := by rw [← sq_abs] at hsq; nlinarith [abs_nonneg (ω j)]
    let u : ℝ := radArray n j ω
    have hu_abs : |u| = radScale n := by
      dsimp [u, radArray]; rw [abs_mul, abs_of_pos (hc n).1, hX_abs, mul_one]
    have hu_le : |u| ≤ 1 / 2 := hu_abs ▸ (hc n).2
    have h1u : 0 ≤ 1 + u := by linarith [(abs_le.mp hu_le).1]
    have hs_ge : 1 / 2 ≤ Real.sqrt (1 + u) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith [(abs_le.mp hu_le).1])
    have hR_eq : R n j ω = 2 * (Real.sqrt (1 + u) - 1 - u / 2) := by dsimp [R, L, u]; ring
    have hrat : (Real.sqrt (1 + u) - 1 - u / 2) * (Real.sqrt (1 + u) + 1 + u / 2) =
        -u ^ 2 / 4 := by
      nlinarith [Real.sq_sqrt h1u]
    have hden : 1 ≤ Real.sqrt (1 + u) + 1 + u / 2 := by linarith [(abs_le.mp hu_le).1]
    have hmul : |Real.sqrt (1 + u) - 1 - u / 2| * |Real.sqrt (1 + u) + 1 + u / 2| = u ^ 2 / 4 := by
      rw [← abs_mul, hrat, abs_div, abs_neg, abs_of_nonneg (sq_nonneg u),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have hnum_abs : |Real.sqrt (1 + u) - 1 - u / 2| ≤ u ^ 2 / 4 := by
      calc |Real.sqrt (1 + u) - 1 - u / 2|
          = |Real.sqrt (1 + u) - 1 - u / 2| * 1 := (mul_one _).symm
        _ ≤ |Real.sqrt (1 + u) - 1 - u / 2| * |Real.sqrt (1 + u) + 1 + u / 2| :=
            mul_le_mul_of_nonneg_left (hden.trans (le_abs_self _)) (abs_nonneg _)
        _ = u ^ 2 / 4 := hmul
    rw [hR_eq, abs_mul, abs_two]
    calc 2 * |Real.sqrt (1 + u) - 1 - u / 2| ≤ 2 * (u ^ 2 / 4) := by linarith
      _ ≤ u ^ 2 := by nlinarith [sq_nonneg u]
      _ = radScale n ^ 2 := by rw [← sq_abs, hu_abs]
  have hR_mem (n : ℕ) {j : ℕ} (hj : j < k n) : MemLp (R n j) 2 radProbMeasure :=
    MemLp.of_bound ((hR_sm n hj).mono (radFiltration.le (j + 1))).aestronglyMeasurable
      (radScale n ^ 2) ((hR_bound n j).mono fun _ h ↦ by rwa [Real.norm_eq_abs])
  have hsqrt (n : ℕ) {j : ℕ} (_ : j < k n) :
      ∀ᵐ ω ∂radProbMeasure, Real.sqrt (L n j ω) = 1 + (radArray n j ω + R n j ω) / 2 :=
    .of_forall fun _ ↦ by dsimp [R]; ring
  have hV_tight : ∀ ζ > 0, ∃ M > 0, ∀ᶠ n in atTop,
      radProbMeasure.real {ω | M ≤ rowPredictableQuadVar radArray (fun _ ↦ radFiltration)
        k (fun _ ↦ radProbMeasure) n ω} ≤ ζ := fun ζ hζ ↦ by
    refine ⟨2, by norm_num, Eventually.of_forall fun n ↦ ?_⟩
    have heq : radProbMeasure.real {ω | (2 : ℝ) ≤ rowPredictableQuadVar radArray
        (fun _ ↦ radFiltration) (fun n ↦ n + 4) (fun _ ↦ radProbMeasure) n ω} =
        radProbMeasure.real (∅ : Set (ℕ → ℝ)) :=
      measureReal_congr <| (hV_ae n).mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        change _ = 1 at hω; linarith
    dsimp only [k]
    rw [heq, measureReal_empty]; exact hζ.le
  have hR_cond : ∀ δ > 0, Tendsto (fun n ↦ radProbMeasure.real {ω | δ ≤
      ∑ j ∈ Finset.range (k n),
        (radProbMeasure[fun ω' ↦ R n j ω' ^ 2 | radFiltration j]) ω}) atTop (𝓝 0) :=
    fun δ hδ ↦ by
      have hsum_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 4)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine tendsto_const_nhds.congr' ((hsum_lim.eventually (gt_mem_nhds hδ)).mono fun n hn ↦ ?_)
      symm
      dsimp only
      have hR2_le (j : Fin (k n)) : ∀ᵐ ω ∂radProbMeasure,
          (radProbMeasure[fun ω' ↦ R n j.val ω' ^ 2 | radFiltration j.val]) ω ≤
            (((n : ℝ) + 4)⁻¹) ^ 2 := by
        have hpt : (fun ω' ↦ R n j.val ω' ^ 2) ≤ᵐ[radProbMeasure] fun _ ↦ (((n : ℝ) + 4)⁻¹) ^ 2 :=
          (hR_bound n j.val).mono fun ω hω ↦ by
            dsimp only
            rw [← sq_abs (R n j.val ω)]
            have h1 : |R n j.val ω| ^ 2 ≤ (radScale n ^ 2) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hω 2
            have hc4 : (radScale n ^ 2) ^ 2 = (((n : ℝ) + 4)⁻¹) ^ 2 := by
              dsimp [radScale]; rw [inv_pow, Real.sq_sqrt (by positivity)]
            linarith
        filter_upwards [condExp_mono (hR_mem n j.isLt).integrable_sq (integrable_const _) hpt]
          with ω hω
        rwa [condExp_const (radFiltration.le j.val)] at hω
      have hae0 : {ω | δ ≤ ∑ j ∈ Finset.range (k n),
          (radProbMeasure[fun ω' ↦ R n j ω' ^ 2 | radFiltration j]) ω} =ᵐ[radProbMeasure]
          (∅ : Set (ℕ → ℝ)) := by
        filter_upwards [eventually_all.mpr hR2_le] with ω hω
        simp only [Set.mem_empty_iff_false, iff_false]; intro hle
        have hle_sum : ∑ j ∈ Finset.range (k n),
            (radProbMeasure[fun ω' ↦ R n j ω' ^ 2 | radFiltration j]) ω ≤ ((n : ℝ) + 4)⁻¹ := by
          calc ∑ j ∈ Finset.range (k n),
                (radProbMeasure[fun ω' ↦ R n j ω' ^ 2 | radFiltration j]) ω
              ≤ ∑ _ ∈ Finset.range (n + 4), (((n : ℝ) + 4)⁻¹) ^ 2 :=
                Finset.sum_le_sum fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
            _ = ((n : ℝ) + 4)⁻¹ := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                push_cast; field_simp
        linarith
      rw [measureReal_congr hae0, measureReal_empty]
  have hbias : ∀ δ > 0, Tendsto (fun n ↦ radProbMeasure.real {ω | δ ≤
      |∑ j ∈ Finset.range (k n), (1 - (radProbMeasure[L n j | radFiltration j]) ω)|})
      atTop (𝓝 0) := fun δ hδ ↦ by
    have hL_ce (n : ℕ) (j : Fin (k n)) :
        radProbMeasure[L n j.val | radFiltration j.val] =ᵐ[radProbMeasure] fun _ ↦ 1 := by
      have heq : L n j.val = (fun _ : ℕ → ℝ ↦ (1 : ℝ)) + radArray n j.val := rfl
      rw [heq]
      filter_upwards [condExp_add (integrable_const (1 : ℝ)) (hmda.integrable n j.isLt)
          (radFiltration j.val),
        hmda.condExp_ae_eq_zero n j.isLt] with ω ha h0
      simp only [Pi.add_apply, Pi.zero_apply] at ha h0
      rw [ha, condExp_const (radFiltration.le j.val), h0, add_zero]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    symm
    have hae0 : {ω | δ ≤ |∑ j ∈ Finset.range (k n),
        (1 - (radProbMeasure[L n j | radFiltration j]) ω)|} =ᵐ[radProbMeasure]
        (∅ : Set (ℕ → ℝ)) := by
      filter_upwards [eventually_all.mpr (hL_ce n)] with ω hω
      have h0 : ∑ j ∈ Finset.range (k n), (1 - (radProbMeasure[L n j | radFiltration j]) ω) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hω ⟨j, Finset.mem_range.mp hj⟩, sub_self]
      simp [h0, not_le_of_gt hδ]
    rw [measureReal_congr hae0, measureReal_empty]
  exact ⟨inferInstance, fun _ ↦ radProbMeasure, fun _ ↦ radFiltration, k, L, radArray, R,
    fun _ ↦ inferInstance, fun n _ hj ↦ hL_nn n hj, fun n _ hj ↦ hR_sm n hj,
    fun n _ hj ↦ hR_mem n hj, hmda, fun n _ hj ↦ hsqrt n hj, hV_tight, hL_cond, hR_cond, hbias,
    tendsto_measureReal_sum_log_sub_quad_of_martingaleDiff
      (fun n _ hj ↦ hL_nn n hj) (fun n _ hj ↦ hR_sm n hj) (fun n _ hj ↦ hR_mem n hj)
      hmda (fun n _ hj ↦ hsqrt n hj) hV_tight hL_cond hR_cond hbias⟩

/-- **Sharpness counterexample for conditional unbiasedness (`Display (5)`)**:
with centered symmetric Rademacher increments `ξ n j` satisfying `rowPredictableQuadVar = 1`
and `IsCondLindebergArray`, setting `L n j ω = (1 + ξ n j ω / 2) ^ 2` gives `R = 0`,
satisfying all hypotheses of `tendsto_measureReal_sum_log_sub_quad_of_martingaleDiff` EXCEPT
conditional unbiasedness (`∑ (1 - E[L n j | ℱ n j]) = -1 / 4`), and the log-likelihood expansion
`∑ log L - (∑ ξ - 1/2 V_n)` converges in probability to `+1 / 4 ≠ 0`. -/
theorem exists_not_martingaleLAN_uncentered_likelihood_counterexample :
    ∃ (P : ℕ → Measure (ℕ → ℝ)) (ℱ : ℕ → Filtration ℕ inferInstance) (k : ℕ → ℕ)
      (L ξ R : ℕ → ℕ → (ℕ → ℝ) → ℝ),
      (∀ n, IsProbabilityMeasure (P n)) ∧
      IsMartingaleDiffArray ξ ℱ k P ∧
      IsCondLindebergArray ξ ℱ k P ∧
      (∀ n, ∀ j < k n, ∀ᵐ ω ∂P n, Real.sqrt (L n j ω) = 1 + (ξ n j ω + R n j ω) / 2) ∧
      (∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤
        |∑ j ∈ Finset.range (k n), Real.log (L n j ω) -
          (∑ j ∈ Finset.range (k n), ξ n j ω -
            (1 / 2) * rowPredictableQuadVar ξ ℱ k P n ω) - (1 / 4)|}) atTop (𝓝 0)) ∧
      ¬ (∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤
        |∑ j ∈ Finset.range (k n), Real.log (L n j ω) -
          (∑ j ∈ Finset.range (k n), ξ n j ω -
            (1 / 2) * rowPredictableQuadVar ξ ℱ k P n ω)|}) atTop (𝓝 0)) := by
  obtain ⟨hc, hX_sq, _, hmda, hL_cond, hV_ae⟩ := radArray_props
  let k : ℕ → ℕ := fun n ↦ n + 4
  let L : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n j ω ↦ (1 + radArray n j ω / 2) ^ 2
  let R : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun _ _ _ ↦ 0
  have hsqrt (n : ℕ) {j : ℕ} (_ : j < k n) :
      ∀ᵐ ω ∂radProbMeasure, Real.sqrt (L n j ω) = 1 + (radArray n j ω + R n j ω) / 2 := by
    filter_upwards [hX_sq j] with ω hsq
    have hX_abs : |ω j| = 1 := by rw [← sq_abs] at hsq; nlinarith [abs_nonneg (ω j)]
    have habs : |radArray n j ω| ≤ 1 / 2 := by
      dsimp [radArray]; rw [abs_mul, abs_of_pos (hc n).1, hX_abs, mul_one]; exact (hc n).2
    dsimp [L, R]; rw [add_zero, Real.sqrt_sq (by linarith [(abs_le.mp habs).1])]
  have hshift_zero : ∀ η > 0, Tendsto (fun n ↦ radProbMeasure.real {ω | η ≤
      |∑ j ∈ Finset.range (k n), Real.log (L n j ω) -
        (∑ j ∈ Finset.range (k n), radArray n j ω -
          (1 / 2) * rowPredictableQuadVar radArray (fun _ ↦ radFiltration) k
            (fun _ ↦ radProbMeasure) n ω) - (1 / 4)|}) atTop (𝓝 0) := by
    intro η hη
    have hdet : Tendsto radScale atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine tendsto_const_nhds.congr'
      ((hdet.eventually (gt_mem_nhds (lt_min hη (by norm_num : (0 : ℝ) < 1 / 2)))).mono
        fun n hn ↦ ?_)
    symm
    dsimp only
    have hn_eta : radScale n < η := hn.trans_le (min_le_left _ _)
    have hae0 : {ω | η ≤ |∑ j ∈ Finset.range (k n), Real.log (L n j ω) -
        (∑ j ∈ Finset.range (k n), radArray n j ω -
          (1 / 2) * rowPredictableQuadVar radArray (fun _ ↦ radFiltration) k
            (fun _ ↦ radProbMeasure) n ω) - (1 / 4)|} =ᵐ[radProbMeasure]
        (∅ : Set (ℕ → ℝ)) := by
      have hallX : ∀ᵐ ω ∂radProbMeasure, ∀ j : Fin (k n), (ω j.val) ^ 2 = 1 :=
        eventually_all.mpr fun j ↦ hX_sq j.val
      filter_upwards [hallX, hV_ae n] with ω hX hV
      simp only [Set.mem_empty_iff_false, iff_false]; intro hle
      have hterm (j : ℕ) (hj : j ∈ Finset.range (k n)) :
          |Real.log (L n j ω) - (radArray n j ω - radArray n j ω ^ 2 / 4)| ≤
            radScale n ^ 3 := by
        have hX1 : (ω j) ^ 2 = 1 := hX ⟨j, Finset.mem_range.mp hj⟩
        have hX_abs : |ω j| = 1 := by rw [← sq_abs] at hX1; nlinarith [abs_nonneg (ω j)]
        have hξc : |radArray n j ω| = radScale n := by
          dsimp [radArray]; rw [abs_mul, abs_of_pos (hc n).1, hX_abs, mul_one]
        have hξ_sq : radArray n j ω ^ 2 = radScale n ^ 2 := by rw [← sq_abs, hξc]
        have hw : |radArray n j ω / 2| ≤ 1 / 2 := by
          rw [abs_div, abs_two, hξc]; linarith [(hc n).2]
        have hL_eq : Real.log (L n j ω) = 2 * Real.log (1 + radArray n j ω / 2) := by
          dsimp [L]; rw [Real.log_pow]; norm_num
        have hq : radArray n j ω - radArray n j ω ^ 2 / 4 =
            2 * (radArray n j ω / 2 - (radArray n j ω / 2) ^ 2 / 2) := by ring
        rw [hL_eq, hq, ← mul_sub, abs_mul, abs_two]
        have htb : |Real.log (1 + radArray n j ω / 2) -
            (radArray n j ω / 2 - (radArray n j ω / 2) ^ 2 / 2)| ≤ radScale n ^ 3 / 8 :=
          (abs_log_one_add_sub_quad_le_two_sided hw).trans_eq
            (by rw [abs_div, abs_two, div_pow, hξc, hξ_sq]; ring)
        have hc3_nn : 0 ≤ radScale n ^ 3 := pow_nonneg (hc n).1.le 3
        linarith
      have hsum_sq : ∑ j ∈ Finset.range (k n), radArray n j ω ^ 2 = 1 := by
        calc ∑ j ∈ Finset.range (k n), radArray n j ω ^ 2
            = ∑ _ ∈ Finset.range (k n), ((n : ℝ) + 4)⁻¹ := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              dsimp [radArray, radScale]
              rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), hX ⟨j, Finset.mem_range.mp hj⟩,
                mul_one]
          _ = 1 := by simp [k]; field_simp
      have hdiff_eq : ∑ j ∈ Finset.range (k n), Real.log (L n j ω) -
          (∑ j ∈ Finset.range (k n), radArray n j ω -
            (1 / 2) * rowPredictableQuadVar radArray (fun _ ↦ radFiltration) k
              (fun _ ↦ radProbMeasure) n ω) - (1 / 4) =
          ∑ j ∈ Finset.range (k n),
            (Real.log (L n j ω) - (radArray n j ω - radArray n j ω ^ 2 / 4)) := by
        dsimp only [k]
        rw [hV]
        have heq1 : (∑ j ∈ Finset.range (n + 4), radArray n j ω - (1 / 2) * 1) + (1 / 4 : ℝ) =
            ∑ j ∈ Finset.range (n + 4), (radArray n j ω - radArray n j ω ^ 2 / 4) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div]; dsimp only [k] at hsum_sq
          rw [hsum_sq]; ring
        rw [Finset.sum_sub_distrib]
        linarith
      have hbound : |∑ j ∈ Finset.range (k n), Real.log (L n j ω) -
          (∑ j ∈ Finset.range (k n), radArray n j ω -
            (1 / 2) * rowPredictableQuadVar radArray (fun _ ↦ radFiltration) k
              (fun _ ↦ radProbMeasure) n ω) - (1 / 4)| ≤
          ((n : ℝ) + 4) * radScale n ^ 3 := by
        rw [hdiff_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j ∈ Finset.range (k n),
              |Real.log (L n j ω) - (radArray n j ω - radArray n j ω ^ 2 / 4)|
            ≤ ∑ _ ∈ Finset.range (k n), radScale n ^ 3 := Finset.sum_le_sum fun j hj ↦ hterm j hj
          _ = ((n : ℝ) + 4) * radScale n ^ 3 := by simp [k]
      have hval : ((n : ℝ) + 4) * radScale n ^ 3 = radScale n := by
        dsimp [radScale]
        have hpos : 0 < Real.sqrt ((n : ℝ) + 4) := Real.sqrt_pos.mpr (by positivity)
        have hsq' : Real.sqrt ((n : ℝ) + 4) ^ 2 = (n : ℝ) + 4 := Real.sq_sqrt (by positivity)
        calc ((n : ℝ) + 4) * ((Real.sqrt ((n : ℝ) + 4))⁻¹ ^ 3)
            = Real.sqrt ((n : ℝ) + 4) ^ 2 * ((Real.sqrt ((n : ℝ) + 4))⁻¹ ^ 3) := by rw [hsq']
          _ = (Real.sqrt ((n : ℝ) + 4))⁻¹ := by field_simp [hpos.ne']
      rw [hval] at hbound
      linarith
    rw [measureReal_congr hae0, measureReal_empty]
  have hnot_zero : ¬ (∀ η > 0, Tendsto (fun n ↦ radProbMeasure.real {ω | η ≤
      |∑ j ∈ Finset.range (k n), Real.log (L n j ω) -
        (∑ j ∈ Finset.range (k n), radArray n j ω -
          (1 / 2) * rowPredictableQuadVar radArray (fun _ ↦ radFiltration) k
            (fun _ ↦ radProbMeasure) n ω)|}) atTop (𝓝 0)) := by
    intro h0
    have h1_ev := (hshift_zero (1 / 8) (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    have h2_ev := (h0 (1 / 8) (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    obtain ⟨n, h1, h2⟩ := (h1_ev.and h2_ev).exists
    let A := {ω | (1 / 8 : ℝ) ≤ |∑ j ∈ Finset.range (k n), Real.log (L n j ω) -
        (∑ j ∈ Finset.range (k n), radArray n j ω -
          (1 / 2) * rowPredictableQuadVar radArray (fun _ ↦ radFiltration) k
            (fun _ ↦ radProbMeasure) n ω) - (1 / 4)|}
    let B := {ω | (1 / 8 : ℝ) ≤ |∑ j ∈ Finset.range (k n), Real.log (L n j ω) -
        (∑ j ∈ Finset.range (k n), radArray n j ω -
          (1 / 2) * rowPredictableQuadVar radArray (fun _ ↦ radFiltration) k
            (fun _ ↦ radProbMeasure) n ω)|}
    have hsub_u : A ∪ B = Set.univ := by
      ext ω; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_contra! hnot
      let Sω := ∑ j ∈ Finset.range (k n), Real.log (L n j ω) -
        (∑ j ∈ Finset.range (k n), radArray n j ω -
          (1 / 2) * rowPredictableQuadVar radArray (fun _ ↦ radFiltration) k
            (fun _ ↦ radProbMeasure) n ω)
      have habs := abs_sub Sω (Sω - 1 / 4)
      have hquarter : Sω - (Sω - 1 / 4) = 1 / 4 := by ring
      rw [hquarter, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at habs
      linarith [hnot.1, hnot.2]
    have h1eq := congrArg radProbMeasure.real hsub_u
    rw [probReal_univ] at h1eq
    have hle := measureReal_union_le (μ := radProbMeasure) A B
    linarith
  exact ⟨fun _ ↦ radProbMeasure, fun _ ↦ radFiltration, k, L, radArray, R,
    fun _ ↦ inferInstance, hmda, hL_cond, fun n _ hj ↦ hsqrt n hj, hshift_zero, hnot_zero⟩

end Witnesses

end ProbabilityTheory
