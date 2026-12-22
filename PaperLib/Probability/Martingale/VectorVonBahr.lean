/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Probability.Martingale.HilbertVonBahr

/-!
# Vector-Valued Von Bahr–Esseen $L^p$ Inequality in Inner Product Spaces ($1 \le p \le 2$)

This module records the simplified constant-$2$ form of the Hilbert-space von Bahr–Esseen $L^p$
inequality for exponents $1 \le p \le 2$ by specializing the sharp $2^{2 - p}$ bounds proved in
`PaperLib.Probability.Martingale.HilbertVonBahr`, together with non-vacuity and sharpness witnesses
over `Bool` and arbitrary nontrivial real inner product spaces.

## Main declarations

* `InnerProductSpace.norm_add_rpow_le_two_mul`: elementary inner-product inequality for
  $1 \le p \le 2$:
  $\|a + b\|^p \le \|a\|^p + p \|a\|^{p-2} \langle a, b \rangle + 2\|b\|^p$.
* `MeasureTheory.IsMartingaleDifference.condExp_norm_martingaleSum_rpow_le_two_mul`:
  conditional von Bahr–Esseen inequality for `MeasureTheory.martingaleSum` given
  $m_0 \le \mathcal{F}_0$.
* `MeasureTheory.IsMartingaleDifference.integral_norm_martingaleSum_rpow_le_of_one_le`:
  unconditional von Bahr–Esseen $L^p$ moment bound for `MeasureTheory.martingaleSum` on a
  $\sigma$-finite filtration.
* `MeasureTheory.IsMartingaleDifference.integral_norm_weightedNoiseSum_rpow_le_two_mul`,
  `MeasureTheory.IsMartingaleDifference.integral_norm_weightedNoiseSum_deterministic_rpow_le`:
  weighted-sum specializations for `MeasureTheory.weightedNoiseSum` with strongly adapted or
  deterministic real weights.
* `InnerProductSpace.exists_norm_add_rpow_gt_two_mul_of_two_lt`,
  `InnerProductSpace.exists_norm_add_rpow_gt_mul_of_lt_two_at_one`,
  `MeasureTheory.exists_nontrivial_vectorVonBahrEsseen_bool`,
  `MeasureTheory.exists_not_isMartingaleDifference_vectorVonBahrEsseen_fails_bool`:
  non-vacuity and sharpness witnesses for $1 \le p \le 2$, constant $2$, and the
  martingale-difference hypothesis.

## References

* Bengt von Bahr and Carl-Gustav Esseen, "Inequalities for the $r$th absolute moment of a sum of
  random variables, $1 \le r \le 2$", *Annals of Mathematical Statistics* **36** (1965), no. 1,
  299–303, DOI: `10.1214/aoms/1177700291`.
* Iosif Pinelis, "Optimum bounds for the distributions of martingales in Banach spaces",
  *The Annals of Probability* **22** (1994), no. 4, 1679–1706, DOI: `10.1214/aop/1176988477`.
* Abdurakhmon Sadiev, Peter Richtárik, Ilyas Fatkhullin, *Second-order Optimization under
  Heavy-Tailed Noise: Hessian Clipping and Sample Complexity Limits*, arXiv:2510.10690 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory InnerProductSpace

private lemma rpow_two_sub_le_two {p : ℝ} (hp₁ : 1 ≤ p) : (2 : ℝ) ^ (2 - p) ≤ 2 := by
  calc
    (2 : ℝ) ^ (2 - p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = 2 := Real.rpow_one 2

/-! ### Elementary Hilbert-space $L^p$ inequality ($1 \le p \le 2$) -/

namespace InnerProductSpace

/-- Elementary Hilbert-space von Bahr–Esseen inequality for exponents `1 ≤ p ≤ 2`:
for all vectors `a b : E` in a real inner product space,
`‖a + b‖ ^ p ≤ ‖a‖ ^ p + p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ + 2 * ‖b‖ ^ p`. -/
theorem norm_add_rpow_le_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    ‖a + b‖ ^ p ≤ ‖a‖ ^ p + p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ + 2 * ‖b‖ ^ p := by
  have h := Real.norm_add_rpow_le_of_one_le_two a b hp₁ hp₂
  have h2p := rpow_two_sub_le_two hp₁
  nlinarith [Real.rpow_nonneg (norm_nonneg b) p]

end InnerProductSpace

/-! ### Martingale-difference and weighted-sum inequalities -/

namespace MeasureTheory

section VectorVonBahrTheorems

/-- Conditional Hilbert-space von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) for discrete-time
martingale-difference sequences: for every sub-$\sigma$-algebra $m_0 \le \mathcal{F}_0$ on a
finite measure space,
$\mathbb{E}_\mu[\|M_T\|^p \mid m_0] \le 2 \sum_{k=0}^{T-1} \mathbb{E}_\mu[\|d_k\|^p \mid m_0]$
almost surely. -/
theorem IsMartingaleDifference.condExp_norm_martingaleSum_rpow_le_two_mul
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} (hd : IsMartingaleDifference d ℱ μ)
    {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖d k ω‖ ^ p) μ)
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ ℱ 0) :
    μ[fun ω ↦ ‖martingaleSum d T ω‖ ^ p | m₀] ≤ᵐ[μ]
      fun ω ↦ 2 * ∑ k ∈ Finset.range T, μ[fun ω' ↦ ‖d k ω'‖ ^ p | m₀] ω := by
  have hle := hd.condExp_norm_martingaleSum_rpow_le hp₁ hp₂ hint hm₀
  have h2p := rpow_two_sub_le_two hp₁
  have hnn : ∀ k ∈ Finset.range T, (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω' ↦ ‖d k ω'‖ ^ p | m₀] :=
    fun k _ ↦ condExp_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  filter_upwards [hle, (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr hnn]
    with ω hω hω_nn
  exact hω.trans (mul_le_mul_of_nonneg_right h2p (Finset.sum_nonneg fun k hk ↦ hω_nn k hk))

/-- Unconditional Hilbert-space von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) for
discrete-time martingale-difference sequences on a $\sigma$-finite filtration:
`∫ ω, ‖martingaleSum d T ω‖ ^ p ∂μ ≤ 2 * ∑ k ∈ Finset.range T, ∫ ω, ‖d k ω‖ ^ p ∂μ`. -/
theorem IsMartingaleDifference.integral_norm_martingaleSum_rpow_le_of_one_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hd : IsMartingaleDifference d ℱ μ) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖d k ω‖ ^ p) μ) :
    ∫ ω, ‖martingaleSum d T ω‖ ^ p ∂μ ≤
      2 * ∑ k ∈ Finset.range T, ∫ ω, ‖d k ω‖ ^ p ∂μ :=
  hd.integral_norm_martingaleSum_rpow_le_two_mul hp₁ hp₂ hint

/-- Hilbert-space von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) for
`MeasureTheory.weightedNoiseSum` with a strongly adapted real weight process `w` on a
$\sigma$-finite filtration:
$\int_\Omega \|S_T^{w, d}\|^p \, d\mu \le
2 \sum_{k=0}^{T-1} \int_\Omega |w_k|^p \|d_k\|^p \, d\mu$. -/
theorem IsMartingaleDifference.integral_norm_weightedNoiseSum_rpow_le_two_mul
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hd : IsMartingaleDifference d ℱ μ) {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint_prod : ∀ k < T, Integrable (fun ω ↦ w k ω • d k ω) μ)
    (hint_p : ∀ k < T, Integrable (fun ω ↦ ‖w k ω • d k ω‖ ^ p) μ) :
    ∫ ω, ‖weightedNoiseSum w d T ω‖ ^ p ∂μ ≤
      2 * ∑ k ∈ Finset.range T, ∫ ω, |w k ω| ^ p * ‖d k ω‖ ^ p ∂μ := by
  have hint' : ∀ k < T, Integrable (fun ω ↦ |w k ω| ^ p * ‖d k ω‖ ^ p) μ := fun k hk ↦ by
    simpa only [norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] using hint_p k hk
  have hle := hd.integral_norm_weightedNoiseSum_adapted_rpow_le hw hp₁ hp₂ hint_prod hint'
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range T, ∫ ω, |w k ω| ^ p * ‖d k ω‖ ^ p ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  exact hle.trans (mul_le_mul_of_nonneg_right (rpow_two_sub_le_two hp₁) hsum_nn)

/-- Hilbert-space von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) for deterministic real
weights `w : ℕ → ℝ`, requiring only `∀ k < T, Integrable (fun ω ↦ ‖d k ω‖ ^ p) μ`. -/
theorem IsMartingaleDifference.integral_norm_weightedNoiseSum_deterministic_rpow_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hd : IsMartingaleDifference d ℱ μ) (w : ℕ → ℝ)
    {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖d k ω‖ ^ p) μ) :
    ∫ ω, ‖weightedNoiseSum (fun k _ ↦ w k) d T ω‖ ^ p ∂μ ≤
      2 * ∑ k ∈ Finset.range T, |w k| ^ p * ∫ ω, ‖d k ω‖ ^ p ∂μ := by
  have hle := hd.integral_norm_weightedNoiseSum_rpow_le w hp₁ hp₂ hint
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range T, |w k| ^ p * ∫ ω, ‖d k ω‖ ^ p ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  exact hle.trans (mul_le_mul_of_nonneg_right (rpow_two_sub_le_two hp₁) hsum_nn)

end VectorVonBahrTheorems

end MeasureTheory

/-! ### Non-vacuity and sharpness witnesses -/

namespace InnerProductSpace

private lemma exists_unit_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma monotoneOn_Ici_nonneg {f f' : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt f (f' s) s) (hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ f' s)
    (hf0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hf
    · rw [interior_Ici]; exact fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; exact fun s hs ↦ by rw [(hd s hs).deriv]; exact hnn s hs
  exact hf0 ▸ hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

private lemma one_add_mul_le_rpow_of_one_lt {r t : ℝ} (hr : 1 < r) (ht : 0 ≤ t) :
    1 + r * t ≤ (1 + t) ^ r := by
  have hf_nn := monotoneOn_Ici_nonneg
    (f := fun s ↦ (1 + s) ^ r - (1 + r * s)) (f' := fun s ↦ r * ((1 + s) ^ (r - 1) - 1))
    (((continuous_const.add continuous_id).continuousOn.rpow_const fun s hs ↦
      Or.inl (by rw [Pi.add_apply, id_eq]; linarith [Set.mem_Ici.mp hs])).sub
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn)
    (fun s hs ↦ by
      have hs0 : 1 + s ≠ 0 := by linarith [mem_Ioi.mp hs]
      have hd1 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ r) (r * (1 + s) ^ (r - 1)) s := by
        simpa only [Function.comp_def, mul_one] using
          (Real.hasDerivAt_rpow_const (Or.inl hs0)).comp s ((hasDerivAt_id' s).const_add (1 : ℝ))
      have hd2 : HasDerivAt (fun y : ℝ ↦ 1 + r * y) r s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul r).const_add (1 : ℝ)
      convert hd1.fun_sub hd2 using 1; ring)
    (fun s hs ↦ mul_nonneg (by linarith)
      (sub_nonneg.mpr (Real.one_le_rpow (by linarith [mem_Ioi.mp hs]) (by linarith))))
    (by simp) ht
  linarith

private lemma quadratic_lower_bound_rpow {p t : ℝ} (hp : 2 < p) (ht : 0 ≤ t) :
    1 + p * t + (p * (p - 1) / 2) * t ^ 2 ≤ (1 + t) ^ p := by
  have hg_nn := monotoneOn_Ici_nonneg
    (f := fun s ↦ (1 + s) ^ p - (1 + p * s + (p * (p - 1) / 2) * s ^ 2))
    (f' := fun s ↦ p * ((1 + s) ^ (p - 1) - (1 + (p - 1) * s)))
    (((continuous_const.add continuous_id).continuousOn.rpow_const fun s hs ↦
      Or.inl (by rw [Pi.add_apply, id_eq]; linarith [Set.mem_Ici.mp hs])).sub
      ((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_id.pow 2))).continuousOn)
    (fun s hs ↦ by
      have hs0 : 1 + s ≠ 0 := by linarith [mem_Ioi.mp hs]
      have hd1 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ p) (p * (1 + s) ^ (p - 1)) s := by
        simpa only [Function.comp_def, mul_one] using
          (Real.hasDerivAt_rpow_const (Or.inl hs0)).comp s ((hasDerivAt_id' s).const_add (1 : ℝ))
      have hd2 : HasDerivAt (fun y : ℝ ↦ 1 + p * y) p s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul p).const_add (1 : ℝ)
      have hd3 := ((hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)).const_mul (p * (p - 1) / 2)
      simp_rw [← sq] at hd3
      convert hd1.fun_sub (hd2.fun_add hd3) using 1; ring)
    (fun s hs ↦ mul_nonneg (by linarith)
      (sub_nonneg.mpr (one_add_mul_le_rpow_of_one_lt (by linarith : 1 < p - 1)
        (mem_Ioi.mp hs).le)))
    (by simp) ht
  linarith

/-- Sharpness witness for the exponent upper bound `p ≤ 2` in
`InnerProductSpace.norm_add_rpow_le_two_mul`: in every nontrivial real inner product space and for
every `p > 2`, there exist vectors `a, b : E` violating the inequality. -/
theorem exists_norm_add_rpow_gt_two_mul_of_two_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {p : ℝ} (hp : 2 < p) :
    ∃ a b : E, ‖a‖ ^ p + p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ + 2 * ‖b‖ ^ p < ‖a + b‖ ^ p := by
  obtain ⟨e, he⟩ := exists_unit_vector (E := E)
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  let c : ℝ := p * (p - 1) / 8
  have hc : 0 < c := by dsimp only [c]; nlinarith
  let t : ℝ := c ^ (1 / (p - 2))
  have ht : 0 < t := Real.rpow_pos_of_pos hc _
  refine ⟨e, t • e, ?_⟩
  rw [show e + t • e = (1 + t) • e by rw [add_smul, one_smul]]
  simp only [he, Real.one_rpow, mul_one, real_inner_smul_right, hee, norm_smul,
    Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + t)]
  have hc_pow : t ^ (p - 2) = c := by
    dsimp only [t]
    rw [← Real.rpow_mul hc.le, one_div_mul_cancel (by linarith : p - 2 ≠ 0), Real.rpow_one]
  have hpow : t ^ p = t ^ 2 * c := by
    rw [show t ^ p = t ^ (2 + (p - 2)) by ring_nf, Real.rpow_add ht, Real.rpow_two, hc_pow]
  have hstrict : 2 * t ^ p < (p * (p - 1) / 2) * t ^ 2 := by
    rw [show 2 * t ^ p = (p * (p - 1) / 4) * t ^ 2 by rw [hpow]; dsimp only [c]; ring]
    exact mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos ht)
  linarith [quadratic_lower_bound_rpow hp ht.le]

/-- Sharpness witness for the constant `2` at `p = 1` in
`InnerProductSpace.norm_add_rpow_le_two_mul`: in every nontrivial real inner product space, no
constant `c < 2` suffices uniformly with the linear gradient term present. -/
theorem exists_norm_add_rpow_gt_mul_of_lt_two_at_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {c : ℝ} (hc : c < 2) :
    ∃ a b : E, ‖a‖ + 1 * ‖a‖ ^ ((1 : ℝ) - 2) * ⟪a, b⟫_ℝ + c * ‖b‖ < ‖a + b‖ := by
  obtain ⟨e, he⟩ := exists_unit_vector (E := E)
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  let r : ℝ := max 2 (2 / (2 - c) + 1)
  have hr1 : 1 < r := by linarith [le_max_left 2 (2 / (2 - c) + 1)]
  have hr_bd : 2 / (2 - c) < r := by linarith [le_max_right 2 (2 / (2 - c) + 1)]
  refine ⟨e, (-r) • e, ?_⟩
  rw [show e + (-r) • e = (1 - r) • e by rw [sub_smul, one_smul, neg_smul, sub_eq_add_neg]]
  simp only [he, Real.one_rpow, one_mul, mul_one, real_inner_smul_right, hee, norm_smul,
    Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith : 0 < r),
    abs_of_neg (by linarith : 1 - r < 0)]
  have hmul : 2 < (2 - c) * r := (div_lt_iff₀' (by linarith : 0 < 2 - c)).mp hr_bd
  linarith

end InnerProductSpace

namespace MeasureTheory

private noncomputable def vecVbeFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def vecVbeFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma vecVbeFairCoin_prob : IsProbabilityMeasure vecVbeFairCoinMeasure where
  measure_univ := by
    simp only [vecVbeFairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]

private lemma integral_vecVbeFairCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂vecVbeFairCoinMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [vecVbeFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private noncomputable def vecVbeUnitVec : EuclideanSpace ℝ (Fin 2) :=
  (3 / 5 : ℝ) • EuclideanSpace.single 0 1 + (4 / 5 : ℝ) • EuclideanSpace.single 1 1

private lemma norm_vecVbeUnitVec : ‖vecVbeUnitVec‖ = 1 := by
  have hsq : ‖vecVbeUnitVec‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]; dsimp only [vecVbeUnitVec]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    simp only [EuclideanSpace.inner_single_left, PiLp.single_apply]; norm_num
  nlinarith [norm_nonneg vecVbeUnitVec]

private noncomputable def vecVbeRademacherDiff : ℕ → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, false => -vecVbeUnitVec | 0, true => vecVbeUnitVec | _ + 1, _ => 0

private lemma isMartingaleDifference_vecVbeRademacherDiff :
    IsMartingaleDifference vecVbeRademacherDiff vecVbeFairCoinFiltration
      vecVbeFairCoinMeasure := by
  let : IsProbabilityMeasure vecVbeFairCoinMeasure := vecVbeFairCoin_prob
  rw [isMartingaleDifference_iff]
  refine ⟨fun n ↦ ?_, fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
  · cases n with
    | zero =>
      rw [show vecVbeRademacherDiff 0 =
          fun b : Bool ↦ if b = true then vecVbeUnitVec else -vecVbeUnitVec by
        ext b; cases b <;> rfl]
      let _ : MeasurableSpace Bool := ⊤
      exact StronglyMeasurable.ite trivial stronglyMeasurable_const stronglyMeasurable_const
    | succ k =>
      exact (show vecVbeRademacherDiff (k + 1) = 0 by ext; rfl) ▸ stronglyMeasurable_zero
  · cases n with
    | zero =>
      change vecVbeFairCoinMeasure[vecVbeRademacherDiff 0 | ⊥] =ᵐ[vecVbeFairCoinMeasure] 0
      rw [condExp_bot]; exact ae_of_all _ fun _ ↦ by
        rw [integral_vecVbeFairCoinMeasure]
        simp only [vecVbeRademacherDiff, Pi.zero_apply, smul_neg, add_neg_cancel]
    | succ k => rw [show vecVbeRademacherDiff (k + 1) = 0 by ext; rfl, condExp_zero]

private lemma not_isMartingaleDifference_vecVbeConst :
    ¬ IsMartingaleDifference (fun _ _ ↦ vecVbeUnitVec) vecVbeFairCoinFiltration
      vecVbeFairCoinMeasure := by
  let : IsProbabilityMeasure vecVbeFairCoinMeasure := vecVbeFairCoin_prob
  intro hmd; have h0 := hmd.condExp_ae_eq_zero 0
  rw [condExp_const (vecVbeFairCoinFiltration.le 0) vecVbeUnitVec] at h0
  have hint1 : ∫ _b, vecVbeUnitVec ∂vecVbeFairCoinMeasure = 0 := by
    simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae h0
  rw [integral_vecVbeFairCoinMeasure, ← add_smul,
    show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, one_smul] at hint1
  have hn := norm_vecVbeUnitVec; rw [hint1, norm_zero] at hn; norm_num at hn

/-- Non-vacuity witness on the fair-coin probability space over `Bool` taking values in
`EuclideanSpace ℝ (Fin 2)`: the 2D Rademacher martingale-difference sequence
`d_0(true) = (3/5, 4/5)`, `d_0(false) = -(3/5, 4/5)`, `d_{n+1} = 0` is nontrivial, satisfies
`IsMartingaleDifference`, satisfies `integral_norm_martingaleSum_rpow_le_of_one_le`
strictly for every `T ≥ 1` and `1 ≤ p ≤ 2`, and satisfies the $p = 1$ triangle-inequality
equality. -/
theorem exists_nontrivial_vectorVonBahrEsseen_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (d : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ IsMartingaleDifference d ℱ μ ∧ d ≠ 0 ∧
      (∀ T ≥ 1, ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
        ∫ ω, ‖martingaleSum d T ω‖ ^ p ∂μ = 1 ∧
        ∫ ω, ‖martingaleSum d T ω‖ ^ p ∂μ <
          2 * ∑ k ∈ Finset.range T, ∫ ω, ‖d k ω‖ ^ p ∂μ) ∧
      ∀ T ≥ 1,
        ∫ ω, ‖martingaleSum d T ω‖ ^ (1 : ℝ) ∂μ =
          ∑ k ∈ Finset.range T, ∫ ω, ‖d k ω‖ ^ (1 : ℝ) ∂μ := by
  let : IsProbabilityMeasure vecVbeFairCoinMeasure := vecVbeFairCoin_prob
  have hne : vecVbeRademacherDiff ≠ 0 := fun h0 ↦ by
    have h1 : vecVbeRademacherDiff 0 true = 0 := by rw [h0]; rfl
    have hn := norm_vecVbeUnitVec
    simp only [vecVbeRademacherDiff] at h1; rw [h1, norm_zero] at hn; norm_num at hn
  have hsum_val : ∀ T ≥ 1, ∀ b : Bool, martingaleSum vecVbeRademacherDiff T b =
      if b then vecVbeUnitVec else -vecVbeUnitVec := fun T hT b ↦ by
    rw [martingaleSum_def, Finset.sum_eq_single 0 (fun k _ hk0 ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0; rfl)
      (fun h0 ↦ absurd (Finset.mem_range.mpr hT) h0)]
    cases b <;> rfl
  have hint_sum : ∀ T ≥ 1, ∀ p : ℝ,
      ∫ ω, ‖martingaleSum vecVbeRademacherDiff T ω‖ ^ p ∂vecVbeFairCoinMeasure = 1 :=
    fun T hT p ↦ by
      have hpt : ∀ b : Bool, ‖martingaleSum vecVbeRademacherDiff T b‖ ^ p = 1 := fun b ↦ by
        rw [hsum_val T hT b]; cases b <;> simp [norm_neg, norm_vecVbeUnitVec]
      simp_rw [hpt]; rw [integral_vecVbeFairCoinMeasure]; norm_num
  have hint_range : ∀ T ≥ 1, ∀ p : ℝ, 1 ≤ p →
      ∑ k ∈ Finset.range T, ∫ ω, ‖vecVbeRademacherDiff k ω‖ ^ p ∂vecVbeFairCoinMeasure = 1 :=
    fun T hT p hp₁ ↦ by
      rw [Finset.sum_eq_single 0 (fun k _ hk0 ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          simp [vecVbeRademacherDiff, Real.zero_rpow (by linarith : p ≠ 0)])
        (fun h0 ↦ absurd (Finset.mem_range.mpr hT) h0)]
      have h0 : ∀ b : Bool, ‖vecVbeRademacherDiff 0 b‖ ^ p = 1 := fun b ↦ by
        cases b <;> simp [vecVbeRademacherDiff, norm_neg, norm_vecVbeUnitVec]
      simp_rw [h0]; rw [integral_vecVbeFairCoinMeasure]; norm_num
  refine ⟨vecVbeFairCoinMeasure, vecVbeFairCoinFiltration, vecVbeRademacherDiff, inferInstance,
    vecVbeFairCoin_prob, isMartingaleDifference_vecVbeRademacherDiff, hne,
    fun T hT p hp₁ _ ↦ ?_, fun T hT ↦ ?_⟩
  · rw [hint_sum T hT p, hint_range T hT p hp₁]; norm_num
  · rw [hint_sum T hT 1, hint_range T hT 1 le_rfl]

/-- Sharpness witness on `Bool` with values in `EuclideanSpace ℝ (Fin 2)` for the
martingale-difference condition: the adapted integrable constant sequence `d _ _ = (3/5, 4/5)`
violates `IsMartingaleDifference`, and for every `1 < p ≤ 2` there exists a horizon `T : ℕ` where
`∫ ω, ‖martingaleSum d T ω‖ ^ p ∂μ` strictly exceeds
`2 * ∑ k ∈ Finset.range T, ∫ ω, ‖d k ω‖ ^ p ∂μ`. -/
theorem exists_not_isMartingaleDifference_vectorVonBahrEsseen_fails_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (d : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ StronglyAdapted ℱ d ∧
      (∀ (k : ℕ) (p : ℝ), Integrable (fun ω ↦ ‖d k ω‖ ^ p) μ) ∧
      ¬ IsMartingaleDifference d ℱ μ ∧
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        ∃ T : ℕ, 2 * ∑ k ∈ Finset.range T, ∫ ω, ‖d k ω‖ ^ p ∂μ <
          ∫ ω, ‖martingaleSum d T ω‖ ^ p ∂μ := by
  let : IsProbabilityMeasure vecVbeFairCoinMeasure := vecVbeFairCoin_prob
  let d : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ vecVbeUnitVec
  refine ⟨vecVbeFairCoinMeasure, vecVbeFairCoinFiltration, d, inferInstance,
    vecVbeFairCoin_prob, fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ Integrable.of_finite,
    not_isMartingaleDifference_vecVbeConst, fun p hp₁ _ ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < p - 1)).comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hT1, hT⟩ := (htend.eventually (eventually_gt_atTop (2 : ℝ))).and
    (Filter.eventually_ge_atTop (1 : ℕ)) |>.exists
  refine ⟨T, ?_⟩
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hlhs : ∑ k ∈ Finset.range T, ∫ ω, ‖d k ω‖ ^ p ∂vecVbeFairCoinMeasure = (T : ℝ) := by
    simp only [d, norm_vecVbeUnitVec, Real.one_rpow, integral_const, probReal_univ, smul_eq_mul,
      mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrhs : ∫ ω, ‖martingaleSum d T ω‖ ^ p ∂vecVbeFairCoinMeasure = (T : ℝ) ^ p := by
    have hsum : ∀ ω : Bool, ‖martingaleSum d T ω‖ ^ p = (T : ℝ) ^ p := fun ω ↦ by
      simp only [martingaleSum_def, d, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast, norm_vecVbeUnitVec, mul_one]
    simp_rw [hsum, integral_vecVbeFairCoinMeasure, smul_eq_mul]; ring
  rw [hlhs, hrhs]
  have hmul : 2 * (T : ℝ) < (T : ℝ) ^ (p - 1) * (T : ℝ) := mul_lt_mul_of_pos_right hT1 hTpos
  rwa [← Real.rpow_add_one hTpos.ne', sub_add_cancel] at hmul

end MeasureTheory
