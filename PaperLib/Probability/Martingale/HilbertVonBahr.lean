module

public import PaperLib.Probability.Martingale.VonBahrEsseen
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.ConditionalExpectation

/-!
# Hilbert-Space Von Bahr–Esseen $L^p$ Inequality ($1 \le p \le 2$)

This module extends the von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) with sharp constant
$2^{2 - p}$ to arbitrary real inner product spaces and complete real inner product spaces (without
any finite-dimensionality or separability assumptions).

## Main declarations

* `Real.norm_add_rpow_le_of_one_lt_le_two`: for all $u, v$ in a real inner product space $H$ and
  $1 < p \le 2$, $\|u + v\|^p \le \|u\|^p + p\,\|u\|^{p-2}\langle u, v\rangle + 2^{2-p}\|v\|^p$.
* `Real.norm_add_rpow_le_of_one_le_two`: unified pointwise inequality for $1 \le p \le 2$.
* `MeasureTheory.IsMartingaleDifference.condExp_norm_martingaleSum_rpow_le`: conditional
  von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) for `MeasureTheory.martingaleSum` given
  $m_0 \le \mathcal{F}_0$ on a finite measure space.
* `MeasureTheory.IsMartingaleDifference.integral_norm_martingaleSum_rpow_le`: unconditional
  Hilbert-space von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) on a $\sigma$-finite
  filtration.
* `MeasureTheory.IsMartingaleDifference.integral_norm_martingaleSum_rpow_le_two_mul`: simplified
  $2 \sum_{k < T} \mathbb{E}[\|X_k\|^p]$ upper bound for $1 \le p \le 2$.
* `MeasureTheory.IsMartingaleDifference.condExp_norm_weightedNoiseSum_adapted_rpow_le`,
  `MeasureTheory.IsMartingaleDifference.integral_norm_weightedNoiseSum_rpow_le`,
  `MeasureTheory.IsMartingaleDifference.integral_norm_weightedNoiseSum_adapted_rpow_le`:
  conditional and unconditional weighted Hilbert-space von Bahr–Esseen $L^p$ bounds for
  `MeasureTheory.weightedNoiseSum` with deterministic or strongly adapted weights.
* `ProbabilityTheory.iIndepFun.integral_norm_sum_rpow_le`: finite-sum specialization for
  mutually independent centered Hilbert-space random variables (without second-countability).
* `MeasureTheory.exists_not_isMartingaleDifference_hilbertVonBahrEsseen_fails`,
  `Real.exists_norm_add_rpow_fails_of_two_lt`: sharpness and counterexample statements on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Bengt von Bahr and Carl-Gustav Esseen, "Inequalities for the $r$th absolute moment of a sum of
  random variables, $1 \le r \le 2$", *Annals of Mathematical Statistics* **36** (1965), no. 1,
  299–303, DOI: `10.1214/aoms/1177700291`.
* Iosif Pinelis, "Optimum bounds for the distributions of martingales in Banach spaces",
  *The Annals of Probability* **22** (1994), no. 4, 1679–1706, DOI: `10.1214/aop/1176988477`.
* Yidong Wu, Luo Luo, *Optimal Asynchronous Stochastic Nonconvex Optimization under Heavy-Tailed
  Noise*, arXiv:2601.19379 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

/-! ### Pointwise real inner product space von Bahr–Esseen inequality -/

namespace Real

section HilbertPointwise

private lemma unit_rpow_half_le_of_le_two {p r a : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (ha_lo : -r ≤ a) :
    (1 + 2 * a + r ^ 2) ^ (p / 2) ≤ 1 + p * a + (2 : ℝ) ^ (2 - p) * r ^ p := by
  have hw : 0 ≤ 1 + 2 * a + r ^ 2 := by nlinarith [sq_nonneg (1 - r)]
  have ham := Real.geom_mean_le_arith_mean2_weighted (w₁ := p / 2) (w₂ := 1 - p / 2)
    (p₁ := 1 + 2 * a + r ^ 2) (p₂ := 1) (by linarith) (by linarith) hw zero_le_one (by ring)
  rw [Real.one_rpow, mul_one] at ham
  have hr_bound : (p / 2) * r ^ 2 ≤ (2 : ℝ) ^ (2 - p) * r ^ p := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · have hsplit : r ^ (2 : ℕ) = r ^ (2 - p) * r ^ p := by
        rw [← Real.rpow_add hr_pos, show (2 - p) + p = (2 : ℝ) by ring]
        exact (Real.rpow_two r).symm
      have hle2 : r ^ (2 - p) ≤ (2 : ℝ) ^ (2 - p) :=
        Real.rpow_le_rpow hr0 hr2 (by linarith)
      have hp_half : p / 2 ≤ 1 := by linarith
      calc
        (p / 2) * r ^ 2 = (p / 2) * (r ^ (2 - p) * r ^ p) := by rw [hsplit]
        _ ≤ 1 * ((2 : ℝ) ^ (2 - p) * r ^ p) := by gcongr
        _ = (2 : ℝ) ^ (2 - p) * r ^ p := one_mul _
  linarith

private lemma unit_rpow_half_le_of_two_lt {p r a : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hr2 : 2 < r) (ha_lo : -r ≤ a) (ha_hi : a ≤ r) :
    (1 + 2 * a + r ^ 2) ^ (p / 2) ≤ 1 + p * a + (2 : ℝ) ^ (2 - p) * r ^ p := by
  let φ : ℝ → ℝ := fun t ↦ (1 + 2 * t + r ^ 2) ^ (p / 2) - p * t
  have hcont : ContinuousOn φ (Icc (-r) r) := by
    have hbase : Continuous (fun t : ℝ ↦ 1 + 2 * t + r ^ 2) :=
      (continuous_const.add (continuous_const.mul continuous_id)).add continuous_const
    exact ((hbase.rpow_const fun _ ↦ Or.inr (by linarith)).sub
      (continuous_const.mul continuous_id)).continuousOn
  have hgt1 : ∀ t ∈ Icc (-r) r, 1 < 1 + 2 * t + r ^ 2 := fun t ht ↦ by
    have ht_lo : -r ≤ t := ht.1
    nlinarith [sq_nonneg (r - 2)]
  have hderiv : ∀ t ∈ Ioo (-r) r, HasDerivAt φ
      (p * ((1 + 2 * t + r ^ 2) ^ (p / 2 - 1) - 1)) t := fun t ht ↦ by
    have ht_ne : 1 + 2 * t + r ^ 2 ≠ 0 :=
      ne_of_gt (lt_trans zero_lt_one (hgt1 t ⟨ht.1.le, ht.2.le⟩))
    have hid : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s + r ^ 2) 2 t := by
      simpa only [mul_one] using
        (((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add (1 : ℝ)).add_const (r ^ 2)
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 + 2 * s + r ^ 2) ^ (p / 2))
        ((p / 2) * (1 + 2 * t + r ^ 2) ^ (p / 2 - 1) * 2) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := p / 2) (Or.inl ht_ne)).comp t hid
    have hd2 : HasDerivAt (fun s : ℝ ↦ p * s) p t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul p
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hanti : AntitoneOn φ (Icc (-r) r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (-r) r) hcont
    · rw [interior_Icc]
      exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hderiv t ht).deriv]
      have h1_le : 1 ≤ 1 + 2 * t + r ^ 2 := (hgt1 t ⟨ht.1.le, ht.2.le⟩).le
      have hrpow_le : (1 + 2 * t + r ^ 2) ^ (p / 2 - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1_le (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hrpow_le)
  have hr0 : 0 ≤ r := by linarith
  have h_end : φ a ≤ φ (-r) :=
    hanti ⟨by linarith, by linarith⟩ ⟨ha_lo, ha_hi⟩ ha_lo
  have h_left : (1 + 2 * (-r) + r ^ 2) ^ (p / 2) = |1 + (-r)| ^ p := by
    have hsq : 1 + 2 * (-r) + r ^ 2 = |1 + (-r)| ^ (2 : ℝ) := by
      rw [Real.rpow_two, sq_abs]; ring
    rw [hsq, ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (p / 2) = p by ring]
  have h_scalar := Real.abs_add_rpow_le_of_one_lt_le_two 1 (-r) hp₁ hp₂
  simp only [abs_one, Real.one_rpow, Real.sign_one, mul_one, abs_neg, abs_of_nonneg hr0] at h_scalar
  dsimp only [φ] at h_end
  rw [h_left] at h_end
  linarith

/-- Pointwise von Bahr–Esseen inequality in an arbitrary real inner product space for
exponents `1 < p ≤ 2`: for all `u v : H`,
`‖u + v‖ ^ p ≤ ‖u‖ ^ p + p * ‖u‖ ^ (p - 2) * ⟪u, v⟫_ℝ + 2 ^ (2 - p) * ‖v‖ ^ p`. -/
theorem norm_add_rpow_le_of_one_lt_le_two {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u v : H) {p : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    ‖u + v‖ ^ p ≤ ‖u‖ ^ p + p * ‖u‖ ^ (p - 2) * ⟪u, v⟫_ℝ + (2 : ℝ) ^ (2 - p) * ‖v‖ ^ p := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [zero_add, norm_zero, Real.zero_rpow (by linarith : p ≠ 0), inner_zero_left,
      mul_zero, add_zero, zero_add]
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (2 - p) := Real.one_le_rpow one_le_two (by linarith)
    exact le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg v) p) h2p
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let r : ℝ := ‖v‖ / ‖u‖
    let a : ℝ := ⟪u, v⟫_ℝ / ‖u‖ ^ 2
    have hr0 : 0 ≤ r := div_nonneg (norm_nonneg v) hu_pos.le
    have ha_abs : |a| ≤ r := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
      calc
        |⟪u, v⟫_ℝ| / ‖u‖ ^ 2 ≤ (‖u‖ * ‖v‖) / ‖u‖ ^ 2 := by
          gcongr; exact abs_real_inner_le_norm u v
        _ = r := by dsimp only [r]; field_simp [hu_pos.ne']
    have ha_lo : -r ≤ a := (abs_le.mp ha_abs).1
    have ha_hi : a ≤ r := (abs_le.mp ha_abs).2
    have hunit : (1 + 2 * a + r ^ 2) ^ (p / 2) ≤ 1 + p * a + (2 : ℝ) ^ (2 - p) * r ^ p := by
      rcases le_or_gt r 2 with hr2 | hr2
      · exact unit_rpow_half_le_of_le_two hp₁ hp₂ hr0 hr2 ha_lo
      · exact unit_rpow_half_le_of_two_lt hp₁ hp₂ hr2 ha_lo ha_hi
    have hup : 0 ≤ ‖u‖ ^ p := Real.rpow_nonneg hu_pos.le p
    have hmul := mul_le_mul_of_nonneg_left hunit hup
    have h_lhs : ‖u‖ ^ p * (1 + 2 * a + r ^ 2) ^ (p / 2) = ‖u + v‖ ^ p := by
      have hu_sq_pow : ‖u‖ ^ p = (‖u‖ ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul hu_pos.le,
          show (2 : ℕ) * (p / 2) = p by norm_num; ring]
      have huv_sq_pow : ‖u + v‖ ^ p = (‖u + v‖ ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_natCast ‖u + v‖ 2, ← Real.rpow_mul (norm_nonneg _),
          show (2 : ℕ) * (p / 2) = p by norm_num; ring]
      have hsq : ‖u‖ ^ 2 * (1 + 2 * a + r ^ 2) = ‖u + v‖ ^ 2 := by
        rw [norm_add_sq_real u v]
        dsimp only [a, r]
        field_simp [hu_pos.ne']
      rw [hu_sq_pow, ← Real.mul_rpow (sq_nonneg _) (by nlinarith [sq_nonneg (1 - r)]),
        hsq, ← huv_sq_pow]
    have h_inner : ‖u‖ ^ p * (p * a) = p * ‖u‖ ^ (p - 2) * ⟪u, v⟫_ℝ := by
      have hsub : ‖u‖ ^ p / ‖u‖ ^ 2 = ‖u‖ ^ (p - 2) := by
        rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_sub hu_pos]; norm_num
      calc
        ‖u‖ ^ p * (p * (⟪u, v⟫_ℝ / ‖u‖ ^ 2)) = p * (‖u‖ ^ p / ‖u‖ ^ 2) * ⟪u, v⟫_ℝ := by ring
        _ = p * ‖u‖ ^ (p - 2) * ⟪u, v⟫_ℝ := by rw [hsub]
    have h_tail : ‖u‖ ^ p * ((2 : ℝ) ^ (2 - p) * r ^ p) = (2 : ℝ) ^ (2 - p) * ‖v‖ ^ p := by
      rw [show r ^ p = ‖v‖ ^ p / ‖u‖ ^ p from Real.div_rpow (norm_nonneg v) hu_pos.le p]
      have hup_ne : ‖u‖ ^ p ≠ 0 := (Real.rpow_pos_of_pos hu_pos p).ne'
      field_simp [hup_ne]
    calc
      ‖u + v‖ ^ p = ‖u‖ ^ p * (1 + 2 * a + r ^ 2) ^ (p / 2) := h_lhs.symm
      _ ≤ ‖u‖ ^ p * (1 + p * a + (2 : ℝ) ^ (2 - p) * r ^ p) := hmul
      _ = ‖u‖ ^ p + ‖u‖ ^ p * (p * a) + ‖u‖ ^ p * ((2 : ℝ) ^ (2 - p) * r ^ p) := by ring
      _ = ‖u‖ ^ p + p * ‖u‖ ^ (p - 2) * ⟪u, v⟫_ℝ + (2 : ℝ) ^ (2 - p) * ‖v‖ ^ p := by
        rw [h_inner, h_tail]

/-- Unified pointwise von Bahr–Esseen inequality in an arbitrary real inner product space for
exponents `1 ≤ p ≤ 2`, extending `Real.norm_add_rpow_le_of_one_lt_le_two` to `p = 1`. -/
theorem norm_add_rpow_le_of_one_le_two {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u v : H) {p : ℝ}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    ‖u + v‖ ^ p ≤ ‖u‖ ^ p + p * ‖u‖ ^ (p - 2) * ⟪u, v⟫_ℝ + (2 : ℝ) ^ (2 - p) * ‖v‖ ^ p := by
  rcases eq_or_lt_of_le hp₁ with rfl | hp₁'
  · simp only [Real.rpow_one, one_mul]
    rw [show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one, show (2 : ℝ) - 1 = 1 by ring,
      Real.rpow_one]
    rcases eq_or_ne u 0 with rfl | hu
    · simp only [zero_add, norm_zero, inner_zero_left, mul_zero, add_zero]
      linarith [norm_nonneg v]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hcs : -‖v‖ ≤ ‖u‖⁻¹ * ⟪u, v⟫_ℝ := by
        have h := neg_le_of_abs_le (abs_real_inner_le_norm u v)
        have hm := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hu_pos.le)
        rwa [mul_neg, ← mul_assoc, inv_mul_cancel₀ hu_pos.ne', one_mul] at hm
      linarith [norm_add_le u v]
  · exact norm_add_rpow_le_of_one_lt_le_two u v hp₁' hp₂

end HilbertPointwise

end Real

/-! ### Hilbert-space martingale-difference von Bahr–Esseen inequalities -/

namespace MeasureTheory

section HilbertMartingaleHelpers

private lemma mul_rpow_sub_one_le_young {p u v : ℝ} (hp₁ : 1 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    p * u ^ (p - 1) * v ≤ (p - 1) * u ^ p + v ^ p := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp₁
  have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg hu (p - 1)) hv hpq.symm
  have hpow : (u ^ (p - 1)) ^ (p / (p - 1)) = u ^ p := by
    rw [← Real.rpow_mul hu, mul_div_cancel₀ _ (by linarith)]
  rw [hpow] at hy
  have hmul := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ p)
  have hcoeff1 : p * (u ^ p / (p / (p - 1))) = (p - 1) * u ^ p := by
    field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]
  have hcoeff2 : p * (v ^ p / p) = v ^ p := by
    field_simp [show p ≠ 0 by linarith]
  rw [mul_add, hcoeff1, hcoeff2] at hmul
  linarith

private lemma norm_add_rpow_le_two_rpow_mul {H : Type*} [SeminormedAddCommGroup H]
    {p : ℝ} (hp₁ : 1 ≤ p) (u v : H) :
    ‖u + v‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖u‖ ^ p + ‖v‖ ^ p) := by
  have hconv := (convexOn_rpow hp₁).2 (mem_Ici.mpr (norm_nonneg u)) (mem_Ici.mpr (norm_nonneg v))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  have hle : ‖u + v‖ ^ p ≤ (‖u‖ + ‖v‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_add_le u v) (by linarith)
  have hhalf : ((‖u‖ + ‖v‖) / 2) ^ p = (‖u‖ + ‖v‖) ^ p / (2 : ℝ) ^ p := by
    rw [Real.div_rpow (add_nonneg (norm_nonneg u) (norm_nonneg v)) zero_le_two]
  rw [show (1 / 2 : ℝ) * ‖u‖ + 1 / 2 * ‖v‖ = (‖u‖ + ‖v‖) / 2 by ring, hhalf] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne',
    show (2 : ℝ) ^ p * (1 / 2 * ‖u‖ ^ p + 1 / 2 * ‖v‖ ^ p) =
      (2 : ℝ) ^ (p - 1) * (‖u‖ ^ p + ‖v‖ ^ p) by
      rw [Real.rpow_sub two_pos, Real.rpow_one]; ring] at hmul
  exact hle.trans hmul

private lemma stronglyMeasurable_martingaleSum {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {X : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ} (hX : IsMartingaleDifference X ℱ μ) (T : ℕ) :
    StronglyMeasurable[ℱ T] (martingaleSum X T) := by
  rw [show martingaleSum X T = ∑ k ∈ Finset.range T, X k by
    ext ω; simp only [martingaleSum_def, Finset.sum_apply]]
  exact Finset.stronglyMeasurable_sum _ fun k hk ↦
    (hX.stronglyMeasurable_succ k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))

private lemma integrable_norm_martingaleSum_rpow {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {X : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ} (hX : IsMartingaleDifference X ℱ μ)
    {p : ℝ} (hp₁ : 1 ≤ p) {T : ℕ} (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ) :
    Integrable (fun ω ↦ ‖martingaleSum X T ω‖ ^ p) μ := by
  induction T with
  | zero =>
    refine (integrable_zero Ω ℝ μ).congr (.of_forall fun ω ↦ ?_)
    simp [martingaleSum_zero, Real.zero_rpow (by linarith : p ≠ 0)]
  | succ k ih =>
    have ih' := ih fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
    have hk := hint k (Nat.lt_succ_self k)
    have hsm : StronglyMeasurable[ℱ (k + 1)] (martingaleSum X (k + 1)) :=
      stronglyMeasurable_martingaleSum hX (k + 1)
    have haesm : AEStronglyMeasurable (fun ω ↦ ‖martingaleSum X (k + 1) ω‖ ^ p) μ :=
      ((continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)).comp_stronglyMeasurable
        (hsm.mono (ℱ.le (k + 1)))).aestronglyMeasurable
    refine ((ih'.add hk).const_mul ((2 : ℝ) ^ (p - 1))).mono' haesm (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), martingaleSum_succ]
    exact norm_add_rpow_le_two_rpow_mul hp₁ (martingaleSum X k ω) (X k ω)

private lemma norm_rpow_sub_two_smul_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {p : ℝ} (hp₁ : 1 < p) (u : H) :
    ‖(p * ‖u‖ ^ (p - 2)) • u‖ = p * ‖u‖ ^ (p - 1) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith)
      (Real.rpow_nonneg hu_pos.le _)), mul_assoc,
      ← Real.rpow_add_one hu_pos.ne', show (p - 2) + 1 = p - 1 by ring]

private lemma continuous_rpow_sub_two_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {p : ℝ} (hp₁ : 1 < p) :
    Continuous (fun u : H ↦ (p * ‖u‖ ^ (p - 2)) • u) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rcases eq_or_ne u₀ 0 with rfl | hu₀
  · rw [ContinuousAt, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_rpow_sub_two_smul_eq hp₁]
    have hc : Continuous (fun u : H ↦ p * ‖u‖ ^ (p - 1)) :=
      continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith))
    simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using hc.tendsto 0
  · have hcoeff : ContinuousAt (fun u : H ↦ p * ‖u‖ ^ (p - 2)) u₀ :=
      continuousAt_const.mul
        ((continuous_norm.continuousAt).rpow_const (Or.inl (norm_ne_zero_iff.mpr hu₀)))
    exact hcoeff.smul continuousAt_id

private lemma stronglyMeasurable_rpow_sub_two_smul_martingaleSum {Ω H : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {X : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ} (hX : IsMartingaleDifference X ℱ μ)
    {p : ℝ} (hp₁ : 1 < p) (T : ℕ) :
    StronglyMeasurable[ℱ T]
      (fun ω ↦ (p * ‖martingaleSum X T ω‖ ^ (p - 2)) • martingaleSum X T ω) :=
  (continuous_rpow_sub_two_smul hp₁).comp_stronglyMeasurable
    (stronglyMeasurable_martingaleSum hX T)

private lemma integrable_inner_rpow_sub_two_smul {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ} (hX : IsMartingaleDifference X ℱ μ)
    {p : ℝ} (hp₁ : 1 < p) {T : ℕ}
    (hint : ∀ k < T + 1, Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ) :
    Integrable (fun ω ↦
      ⟪(p * ‖martingaleSum X T ω‖ ^ (p - 2)) • martingaleSum X T ω, X T ω⟫_ℝ) μ := by
  have hS_int := integrable_norm_martingaleSum_rpow hX hp₁.le
    fun k hk ↦ hint k (Nat.lt_succ_of_lt hk)
  have hX_int := hint T (Nat.lt_succ_self T)
  have hφ_sm : StronglyMeasurable
      (fun ω ↦ (p * ‖martingaleSum X T ω‖ ^ (p - 2)) • martingaleSum X T ω) :=
    (stronglyMeasurable_rpow_sub_two_smul_martingaleSum hX hp₁ T).mono (ℱ.le T)
  have hXT_sm : StronglyMeasurable (X T) :=
    (hX.stronglyMeasurable_succ T).mono (ℱ.le (T + 1))
  refine ((hS_int.const_mul (p - 1)).add hX_int).mono'
    (hφ_sm.inner hXT_sm).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  calc
    |⟪(p * ‖martingaleSum X T ω‖ ^ (p - 2)) • martingaleSum X T ω, X T ω⟫_ℝ|
      ≤ ‖(p * ‖martingaleSum X T ω‖ ^ (p - 2)) • martingaleSum X T ω‖ * ‖X T ω‖ :=
        abs_real_inner_le_norm _ _
    _ = p * ‖martingaleSum X T ω‖ ^ (p - 1) * ‖X T ω‖ := by
        rw [norm_rpow_sub_two_smul_eq hp₁]
    _ ≤ (p - 1) * ‖martingaleSum X T ω‖ ^ p + ‖X T ω‖ ^ p :=
        mul_rpow_sub_one_le_young hp₁ (norm_nonneg _) (norm_nonneg _)

private lemma condExp_inner_rpow_sub_two_smul_ae_eq_zero {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ} (hX : IsMartingaleDifference X ℱ μ)
    {p : ℝ} (hp₁ : 1 < p) {T : ℕ}
    (hint : ∀ k < T + 1, Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ) :
    μ[fun ω ↦ ⟪(p * ‖martingaleSum X T ω‖ ^ (p - 2)) • martingaleSum X T ω, X T ω⟫_ℝ | ℱ T]
      =ᵐ[μ] 0 := by
  let φ : Ω → H := fun ω ↦ (p * ‖martingaleSum X T ω‖ ^ (p - 2)) • martingaleSum X T ω
  have hφ_sm : StronglyMeasurable[ℱ T] φ :=
    stronglyMeasurable_rpow_sub_two_smul_martingaleSum hX hp₁ T
  have hprod_int := integrable_inner_rpow_sub_two_smul hX hp₁ hint
  have hpull : μ[fun ω ↦ (innerSL ℝ) (φ ω) (X T ω) | ℱ T] =ᵐ[μ]
      fun ω ↦ (innerSL ℝ) (φ ω) (μ[X T | ℱ T] ω) :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hφ_sm hprod_int (hX.integrable T)
  filter_upwards [hpull, hX.condExp_ae_eq_zero T] with ω hp hz
  change μ[fun ω' ↦ ⟪φ ω', X T ω'⟫_ℝ | ℱ T] ω = 0
  have hp' : μ[fun ω' ↦ ⟪φ ω', X T ω'⟫_ℝ | ℱ T] ω = ⟪φ ω, μ[X T | ℱ T] ω⟫_ℝ := hp
  rw [hp', hz, Pi.zero_apply, inner_zero_right]

end HilbertMartingaleHelpers

section HilbertMartingale

/-- Conditional von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) for discrete-time
martingale-difference sequences in an arbitrary complete real inner product space `H`: for every
sub-$\sigma$-algebra `m₀ ≤ ℱ 0` on a finite measure space,
`μ[fun ω ↦ ‖martingaleSum X T ω‖ ^ p | m₀] ≤ᵐ[μ]
  fun ω ↦ 2 ^ (2 - p) * ∑ k ∈ Finset.range T, μ[‖X k‖ ^ p | m₀] ω`. -/
theorem IsMartingaleDifference.condExp_norm_martingaleSum_rpow_le
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ} (hX : IsMartingaleDifference X ℱ μ)
    {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ)
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ ℱ 0) :
    μ[fun ω ↦ ‖martingaleSum X T ω‖ ^ p | m₀] ≤ᵐ[μ]
      fun ω ↦ (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, μ[fun ω' ↦ ‖X k ω'‖ ^ p | m₀] ω := by
  induction T with
  | zero =>
    simp only [martingaleSum_zero, norm_zero, Real.zero_rpow (by linarith : p ≠ 0),
      Finset.range_zero, Finset.sum_empty, mul_zero]
    rw [show (fun _ : Ω ↦ (0 : ℝ)) = (0 : Ω → ℝ) from rfl, condExp_zero]
  | succ k ih =>
    have ih' := ih fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
    have hS_int := integrable_norm_martingaleSum_rpow hX hp₁
      fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
    have hSk_int := integrable_norm_martingaleSum_rpow hX hp₁ hint
    have hXk_int := hint k (Nat.lt_succ_self k)
    have hce_k : μ[fun ω ↦ ‖martingaleSum X (k + 1) ω‖ ^ p | ℱ k] ≤ᵐ[μ]
        μ[fun ω ↦ ‖martingaleSum X k ω‖ ^ p | ℱ k] +
          (2 : ℝ) ^ (2 - p) • μ[fun ω ↦ ‖X k ω‖ ^ p | ℱ k] := by
      rcases eq_or_lt_of_le hp₁ with rfl | hp₁'
      · have hpt : ∀ ω, ‖martingaleSum X (k + 1) ω‖ ^ (1 : ℝ) ≤
            ‖martingaleSum X k ω‖ ^ (1 : ℝ) + (2 : ℝ) ^ (2 - (1 : ℝ)) * ‖X k ω‖ ^ (1 : ℝ) :=
          fun ω ↦ by
            simp only [martingaleSum_succ, Real.rpow_one, show (2 : ℝ) - 1 = 1 by ring]
            linarith [norm_add_le (martingaleSum X k ω) (X k ω), norm_nonneg (X k ω)]
        have hm1 := condExp_mono (m := ℱ k) hSk_int
          (hS_int.add (hXk_int.smul ((2 : ℝ) ^ (2 - (1 : ℝ)))))
          (ae_of_all _ fun ω ↦ by
            simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpt ω)
        have ha1 := condExp_add hS_int (hXk_int.smul ((2 : ℝ) ^ (2 - (1 : ℝ)))) (ℱ k)
        have hsm := condExp_smul (μ := μ) ((2 : ℝ) ^ (2 - (1 : ℝ)))
          (fun ω ↦ ‖X k ω‖ ^ (1 : ℝ)) (ℱ k)
        filter_upwards [hm1, ha1, hsm] with ω h1 h2 h3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
        linarith
      · let cross : Ω → ℝ := fun ω ↦
          ⟪(p * ‖martingaleSum X k ω‖ ^ (p - 2)) • martingaleSum X k ω, X k ω⟫_ℝ
        have hcross_int := integrable_inner_rpow_sub_two_smul hX hp₁' hint
        have hpt : ∀ ω, ‖martingaleSum X (k + 1) ω‖ ^ p ≤
            ‖martingaleSum X k ω‖ ^ p + cross ω + (2 : ℝ) ^ (2 - p) * ‖X k ω‖ ^ p := fun ω ↦ by
          rw [martingaleSum_succ]
          have h := Real.norm_add_rpow_le_of_one_lt_le_two
            (martingaleSum X k ω) (X k ω) hp₁' hp₂
          simpa only [cross, real_inner_smul_left] using h
        have hm1 := condExp_mono (m := ℱ k) hSk_int
          ((hS_int.add hcross_int).add (hXk_int.smul ((2 : ℝ) ^ (2 - p)))) (ae_of_all _ hpt)
        have ha1 := condExp_add (hS_int.add hcross_int) (hXk_int.smul ((2 : ℝ) ^ (2 - p))) (ℱ k)
        have ha2 := condExp_add hS_int hcross_int (ℱ k)
        have hsm := condExp_smul (μ := μ) ((2 : ℝ) ^ (2 - p)) (fun ω ↦ ‖X k ω‖ ^ p) (ℱ k)
        have hzero := condExp_inner_rpow_sub_two_smul_ae_eq_zero hX hp₁' hint
        filter_upwards [hm1, ha1, ha2, hsm, hzero] with ω h1 h2 h3 h4 h5
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 h3 h4 h5 ⊢
        linarith
    have hm₀_k : m₀ ≤ ℱ k := hm₀.trans (ℱ.mono (Nat.zero_le k))
    have hce_m₀ : μ[fun ω ↦ ‖martingaleSum X (k + 1) ω‖ ^ p | m₀] ≤ᵐ[μ]
        μ[fun ω ↦ ‖martingaleSum X k ω‖ ^ p | m₀] +
          (2 : ℝ) ^ (2 - p) • μ[fun ω ↦ ‖X k ω‖ ^ p | m₀] := by
      have hm := condExp_mono integrable_condExp
        (integrable_condExp.add (integrable_condExp.smul _)) hce_k (m := m₀)
      have htower_lhs := condExp_condExp_of_le (μ := μ) hm₀_k (ℱ.le k)
        (f := fun ω ↦ ‖martingaleSum X (k + 1) ω‖ ^ p)
      have htower_S := condExp_condExp_of_le (μ := μ) hm₀_k (ℱ.le k)
        (f := fun ω ↦ ‖martingaleSum X k ω‖ ^ p)
      have htower_X := condExp_condExp_of_le (μ := μ) hm₀_k (ℱ.le k)
        (f := fun ω ↦ ‖X k ω‖ ^ p)
      have hadd := condExp_add
        (integrable_condExp (m := ℱ k) (μ := μ) (f := fun ω ↦ ‖martingaleSum X k ω‖ ^ p))
        ((integrable_condExp (m := ℱ k) (μ := μ) (f := fun ω ↦ ‖X k ω‖ ^ p)).smul
          ((2 : ℝ) ^ (2 - p))) m₀
      have hsm := condExp_smul (μ := μ) ((2 : ℝ) ^ (2 - p))
        (μ[fun ω ↦ ‖X k ω‖ ^ p | ℱ k]) m₀
      filter_upwards [hm, htower_lhs, htower_S, htower_X, hadd, hsm] with ω h1 h2 h3 h4 h5 h6
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5 h6 ⊢
      rw [h2] at h1; rw [h5, h3, h6, h4] at h1; exact h1
    filter_upwards [hce_m₀, ih'] with ω hstep hih
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hstep hih
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- Unconditional von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) for discrete-time
martingale-difference sequences in an arbitrary complete real inner product space `H` on a
$\sigma$-finite filtration:
`∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ ≤ 2 ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ`. -/
theorem IsMartingaleDifference.integral_norm_martingaleSum_rpow_le
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ) :
    ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ ≤
      (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ := by
  induction T with
  | zero => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | succ k ih =>
    have ih' := ih fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
    have hS_int := integrable_norm_martingaleSum_rpow hX hp₁
      fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
    have hSk_int := integrable_norm_martingaleSum_rpow hX hp₁ hint
    have hXk_int := hint k (Nat.lt_succ_self k)
    have hint_le : ∫ ω, ‖martingaleSum X (k + 1) ω‖ ^ p ∂μ ≤
        ∫ ω, ‖martingaleSum X k ω‖ ^ p ∂μ +
          (2 : ℝ) ^ (2 - p) * ∫ ω, ‖X k ω‖ ^ p ∂μ := by
      rcases eq_or_lt_of_le hp₁ with rfl | hp₁'
      · have hpt : ∀ ω, ‖martingaleSum X (k + 1) ω‖ ^ (1 : ℝ) ≤
            ‖martingaleSum X k ω‖ ^ (1 : ℝ) + (2 : ℝ) ^ (2 - (1 : ℝ)) * ‖X k ω‖ ^ (1 : ℝ) :=
          fun ω ↦ by
            simp only [martingaleSum_succ, Real.rpow_one, show (2 : ℝ) - 1 = 1 by ring]
            linarith [norm_add_le (martingaleSum X k ω) (X k ω), norm_nonneg (X k ω)]
        calc
          ∫ ω, ‖martingaleSum X (k + 1) ω‖ ^ (1 : ℝ) ∂μ
            ≤ ∫ ω, (‖martingaleSum X k ω‖ ^ (1 : ℝ) +
                (2 : ℝ) ^ (2 - (1 : ℝ)) * ‖X k ω‖ ^ (1 : ℝ)) ∂μ :=
              integral_mono hSk_int (hS_int.add (hXk_int.const_mul _)) hpt
          _ = ∫ ω, ‖martingaleSum X k ω‖ ^ (1 : ℝ) ∂μ +
                (2 : ℝ) ^ (2 - (1 : ℝ)) * ∫ ω, ‖X k ω‖ ^ (1 : ℝ) ∂μ := by
              rw [integral_add hS_int (hXk_int.const_mul _), integral_const_mul]
      · let cross : Ω → ℝ := fun ω ↦
          ⟪(p * ‖martingaleSum X k ω‖ ^ (p - 2)) • martingaleSum X k ω, X k ω⟫_ℝ
        have hcross_int := integrable_inner_rpow_sub_two_smul hX hp₁' hint
        have hpt : ∀ ω, ‖martingaleSum X (k + 1) ω‖ ^ p ≤
            ‖martingaleSum X k ω‖ ^ p + cross ω + (2 : ℝ) ^ (2 - p) * ‖X k ω‖ ^ p := fun ω ↦ by
          rw [martingaleSum_succ]
          have h := Real.norm_add_rpow_le_of_one_lt_le_two
            (martingaleSum X k ω) (X k ω) hp₁' hp₂
          simpa only [cross, real_inner_smul_left] using h
        have hcross_zero : ∫ ω, cross ω ∂μ = 0 := by
          rw [← integral_condExp (ℱ.le k),
            integral_congr_ae (condExp_inner_rpow_sub_two_smul_ae_eq_zero hX hp₁' hint)]
          simp only [Pi.zero_apply, integral_zero]
        calc
          ∫ ω, ‖martingaleSum X (k + 1) ω‖ ^ p ∂μ
            ≤ ∫ ω, ((‖martingaleSum X k ω‖ ^ p + cross ω) +
                (2 : ℝ) ^ (2 - p) * ‖X k ω‖ ^ p) ∂μ :=
              integral_mono hSk_int ((hS_int.add hcross_int).add (hXk_int.const_mul _)) hpt
          _ = (∫ ω, ‖martingaleSum X k ω‖ ^ p ∂μ + ∫ ω, cross ω ∂μ) +
                (2 : ℝ) ^ (2 - p) * ∫ ω, ‖X k ω‖ ^ p ∂μ := by
              rw [integral_add (f := fun ω ↦ ‖martingaleSum X k ω‖ ^ p + cross ω)
                  (hS_int.add hcross_int) (hXk_int.const_mul _),
                integral_add hS_int hcross_int, integral_const_mul]
          _ = ∫ ω, ‖martingaleSum X k ω‖ ^ p ∂μ +
                (2 : ℝ) ^ (2 - p) * ∫ ω, ‖X k ω‖ ^ p ∂μ := by
              rw [hcross_zero, add_zero]
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- Simplified factor-`2` form of `IsMartingaleDifference.integral_norm_martingaleSum_rpow_le`
for exponents `1 ≤ p ≤ 2`:
`∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ ≤ 2 * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ`. -/
theorem IsMartingaleDifference.integral_norm_martingaleSum_rpow_le_two_mul
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ) :
    ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ ≤
      2 * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ := by
  have hbound := hX.integral_norm_martingaleSum_rpow_le hp₁ hp₂ hint
  have h2p : (2 : ℝ) ^ (2 - p) ≤ 2 := by
    calc
      (2 : ℝ) ^ (2 - p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  exact hbound.trans (mul_le_mul_of_nonneg_right h2p hsum_nn)

/-- Weighted Hilbert-space von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) for strongly adapted
scalar weights `w : ℕ → Ω → ℝ`:
`∫ ω, ‖weightedNoiseSum w X T ω‖ ^ p ∂μ ≤
  2 ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, |w k ω| ^ p * ‖X k ω‖ ^ p ∂μ`. -/
theorem IsMartingaleDifference.integral_norm_weightedNoiseSum_adapted_rpow_le
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hX : IsMartingaleDifference X ℱ μ) {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {T : ℕ}
    (hw_int : ∀ k < T, Integrable (fun ω ↦ w k ω • X k ω) μ)
    (hint : ∀ k < T, Integrable (fun ω ↦ |w k ω| ^ p * ‖X k ω‖ ^ p) μ) :
    ∫ ω, ‖weightedNoiseSum w X T ω‖ ^ p ∂μ ≤
      (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, |w k ω| ^ p * ‖X k ω‖ ^ p ∂μ := by
  let w' : ℕ → Ω → ℝ := fun k ω ↦ if k < T then w k ω else 0
  have hw' : StronglyAdapted ℱ w' := fun k ↦ by
    by_cases hk : k < T
    · convert hw k using 1; ext ω; dsimp only [w']; split_ifs; rfl
    · convert (stronglyMeasurable_zero : StronglyMeasurable[ℱ k] (0 : Ω → ℝ)) using 1
      ext ω; dsimp only [w']; split_ifs; rfl
  have hw'_int : ∀ k, Integrable (fun ω ↦ w' k ω • X k ω) μ := fun k ↦ by
    by_cases hk : k < T
    · convert hw_int k hk using 2; dsimp only [w']; split_ifs; rfl
    · convert integrable_zero Ω H μ using 2; dsimp only [w']; split_ifs; exact zero_smul _ _
  have hmd' := hX.smul_adapted hw' hw'_int
  have hsum_eq : ∀ ω, weightedNoiseSum w X T ω =
      martingaleSum (fun k ω ↦ w' k ω • X k ω) T ω := fun ω ↦ by
    rw [weightedNoiseSum_def, martingaleSum_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    dsimp only [w']; split_ifs; rfl
  have hnorm_eq : ∀ k < T, ∀ ω, ‖w' k ω • X k ω‖ ^ p = |w k ω| ^ p * ‖X k ω‖ ^ p :=
    fun k hk ω ↦ by
      have hite : w' k ω = w k ω := by dsimp only [w']; split_ifs; rfl
      rw [hite, norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  have hint' : ∀ k < T, Integrable (fun ω ↦ ‖w' k ω • X k ω‖ ^ p) μ := fun k hk ↦ by
    simpa only [hnorm_eq k hk] using hint k hk
  have hle := hmd'.integral_norm_martingaleSum_rpow_le hp₁ hp₂ hint'
  simp_rw [← hsum_eq] at hle
  refine hle.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp_rw [hnorm_eq k (Finset.mem_range.mp hk)]

/-- Weighted Hilbert-space von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) for deterministic
weights `w : ℕ → ℝ`:
`∫ ω, ‖weightedNoiseSum (fun k _ ↦ w k) X T ω‖ ^ p ∂μ ≤
  2 ^ (2 - p) * ∑ k ∈ Finset.range T, |w k| ^ p * ∫ ω, ‖X k ω‖ ^ p ∂μ`. -/
theorem IsMartingaleDifference.integral_norm_weightedNoiseSum_rpow_le
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hX : IsMartingaleDifference X ℱ μ) (w : ℕ → ℝ) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    {T : ℕ} (hint : ∀ k < T, Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ) :
    ∫ ω, ‖weightedNoiseSum (fun k _ ↦ w k) X T ω‖ ^ p ∂μ ≤
      (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, |w k| ^ p * ∫ ω, ‖X k ω‖ ^ p ∂μ := by
  have hmd := hX.smul_deterministic w
  have hsum_eq : ∀ ω, weightedNoiseSum (fun k _ ↦ w k) X T ω =
      martingaleSum (fun k ω ↦ w k • X k ω) T ω := fun ω ↦ by
    rw [weightedNoiseSum_def, martingaleSum_def]
  have hnorm_eq : ∀ k ω, ‖w k • X k ω‖ ^ p = |w k| ^ p * ‖X k ω‖ ^ p := fun k ω ↦ by
    rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  have hint' : ∀ k < T, Integrable (fun ω ↦ ‖w k • X k ω‖ ^ p) μ := fun k hk ↦ by
    simp_rw [hnorm_eq]; exact (hint k hk).const_mul (|w k| ^ p)
  have hle := hmd.integral_norm_martingaleSum_rpow_le hp₁ hp₂ hint'
  simp_rw [← hsum_eq] at hle
  refine hle.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [hnorm_eq, integral_const_mul]

private lemma norm_le_one_add_rpow {H : Type*} [SeminormedAddCommGroup H] {p : ℝ} (hp₁ : 1 ≤ p)
    (x : H) : ‖x‖ ≤ 1 + ‖x‖ ^ p := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · linarith [Real.rpow_nonneg (norm_nonneg x) p]
  · calc
      ‖x‖ = ‖x‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ‖x‖ ^ p := Real.rpow_le_rpow_of_exponent_le hx.le hp₁
      _ ≤ 1 + ‖x‖ ^ p := le_add_of_nonneg_left zero_le_one

/-- Conditional weighted Hilbert-space von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) for
strongly adapted scalar weights `w : ℕ → Ω → ℝ` given `m₀ ≤ ℱ 0`:
`μ[fun ω ↦ ‖weightedNoiseSum w X T ω‖ ^ p | m₀] ≤ᵐ[μ]
  fun ω ↦ 2 ^ (2 - p) * ∑ k ∈ Finset.range T, μ[fun ω' ↦ ‖w k ω' • X k ω'‖ ^ p | m₀] ω`. -/
theorem IsMartingaleDifference.condExp_norm_weightedNoiseSum_adapted_rpow_le
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ} (hX : IsMartingaleDifference X ℱ μ)
    {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ ‖w k ω • X k ω‖ ^ p) μ)
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ ℱ 0) :
    μ[fun ω ↦ ‖weightedNoiseSum w X T ω‖ ^ p | m₀] ≤ᵐ[μ]
      fun ω ↦ (2 : ℝ) ^ (2 - p) *
        ∑ k ∈ Finset.range T, μ[fun ω' ↦ ‖w k ω' • X k ω'‖ ^ p | m₀] ω := by
  let w' : ℕ → Ω → ℝ := fun k ω ↦ if k < T then w k ω else 0
  have hw' : StronglyAdapted ℱ w' := fun k ↦ by
    by_cases hk : k < T
    · convert hw k using 1; ext ω; dsimp only [w']; split_ifs; rfl
    · convert (stronglyMeasurable_zero : StronglyMeasurable[ℱ k] (0 : Ω → ℝ)) using 1
      ext ω; dsimp only [w']; split_ifs; rfl
  have hw'_int : ∀ k, Integrable (fun ω ↦ w' k ω • X k ω) μ := fun k ↦ by
    by_cases hk : k < T
    · have hint1 : Integrable (fun ω ↦ w k ω • X k ω) μ :=
        ((integrable_const (1 : ℝ)).add (hint k hk)).mono'
          ((((hw k).mono (ℱ.le k)).smul
            ((hX.stronglyMeasurable_succ k).mono (ℱ.le (k + 1)))).aestronglyMeasurable)
          (.of_forall fun ω ↦ norm_le_one_add_rpow hp₁ (w k ω • X k ω))
      convert hint1 using 2; dsimp only [w']; split_ifs; rfl
    · convert integrable_zero Ω H μ using 2; dsimp only [w']; split_ifs; exact zero_smul _ _
  have hmd' := hX.smul_adapted hw' hw'_int
  have hsum_eq : ∀ ω, weightedNoiseSum w X T ω =
      martingaleSum (fun k ω ↦ w' k ω • X k ω) T ω := fun ω ↦ by
    rw [weightedNoiseSum_def, martingaleSum_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    dsimp only [w']; split_ifs; rfl
  have hint' : ∀ k < T, Integrable (fun ω ↦ ‖w' k ω • X k ω‖ ^ p) μ := fun k hk ↦ by
    refine (hint k hk).congr (.of_forall fun ω ↦ ?_)
    dsimp only [w']; split_ifs; rfl
  have hle := hmd'.condExp_norm_martingaleSum_rpow_le hp₁ hp₂ hint' hm₀
  have hce_lhs : μ[fun ω ↦ ‖weightedNoiseSum w X T ω‖ ^ p | m₀] =ᵐ[μ]
      μ[fun ω ↦ ‖martingaleSum (fun k ω ↦ w' k ω • X k ω) T ω‖ ^ p | m₀] :=
    condExp_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hsum_eq ω])
  have hce_rhs : ∀ k ∈ Finset.range T,
      μ[fun ω' ↦ ‖w' k ω' • X k ω'‖ ^ p | m₀] =ᵐ[μ]
        μ[fun ω' ↦ ‖w k ω' • X k ω'‖ ^ p | m₀] := fun k hk ↦
    condExp_congr_ae (.of_forall fun ω ↦ by
      have hk' := Finset.mem_range.mp hk
      dsimp only [w']; split_ifs; rfl)
  filter_upwards [hce_lhs, hle, (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr hce_rhs]
    with ω hlhs hbound hrhs
  refine hlhs.trans_le (hbound.trans_eq ?_)
  congr 1
  exact Finset.sum_congr rfl hrhs

end HilbertMartingale

end MeasureTheory

/-! ### Independent finite-sum specialization in Hilbert spaces -/

namespace ProbabilityTheory

section IndependentHilbertVonBahr

private lemma norm_le_one_add_rpow {H : Type*} [SeminormedAddCommGroup H] {p : ℝ} (hp₁ : 1 ≤ p)
    (x : H) : ‖x‖ ≤ 1 + ‖x‖ ^ p :=
  MeasureTheory.norm_le_one_add_rpow hp₁ x

/-- Von Bahr–Esseen $L^p$ inequality ($1 \le p \le 2$) for finite sums of mutually independent
centered Hilbert-space random variables (without second-countability assumptions on `H`):
`∫ ω, ‖∑ i ∈ s, X i ω‖ ^ p ∂μ ≤ 2 ^ (2 - p) * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ p ∂μ`. -/
theorem iIndepFun.integral_norm_sum_rpow_le {Ω ι H : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {X : ι → Ω → H} (h_indep : iIndepFun X μ) {s : Finset ι} {p : ℝ}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (h_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ ‖X i ω‖ ^ p) μ)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ p ∂μ ≤ (2 : ℝ) ^ (2 - p) * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ p ∂μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  let Z : Fin s.card → Ω → H := fun j ↦ (h_meas (e j).val (e j).property).mk (X (e j).val)
  have hZ_sm : ∀ j, StronglyMeasurable (Z j) := fun j ↦
    (h_meas (e j).val (e j).property).stronglyMeasurable_mk
  have hZ_ae : ∀ j, X (e j).val =ᵐ[μ] Z j := fun j ↦ (h_meas (e j).val (e j).property).ae_eq_mk
  have hZ_indep : iIndepFun Z μ :=
    (h_indep.precomp (Subtype.val_injective.comp e.injective)).congr hZ_ae
  have hZ_int_p : ∀ j, Integrable (fun ω ↦ ‖Z j ω‖ ^ p) μ := fun j ↦ by
    refine (h_int (e j).val (e j).property).congr ?_
    filter_upwards [hZ_ae j] with ω hω
    rw [hω]
  have hZ_int : ∀ j, Integrable (Z j) μ := fun j ↦
    ((integrable_const 1).add (hZ_int_p j)).mono' (hZ_sm j).aestronglyMeasurable
      (.of_forall fun ω ↦ norm_le_one_add_rpow hp₁ (Z j ω))
  have hZ_mean : ∀ j, ∫ ω, Z j ω ∂μ = 0 := fun j ↦ by
    rw [← integral_congr_ae (hZ_ae j), h_mean (e j).val (e j).property]
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun k ↦ ⨆ j ∈ {j : Fin s.card | (j : ℕ) < k},
        MeasurableSpace.comap (Z j) inferInstance
      mono' := fun k l hkl ↦ iSup_mono fun j ↦ iSup_le fun hj ↦
        le_iSup (fun _ : j ∈ {j : Fin s.card | (j : ℕ) < l} ↦
          MeasurableSpace.comap (Z j) inferInstance) (lt_of_lt_of_le hj hkl)
      le' := fun k ↦ iSup₂_le fun j _ ↦ (hZ_sm j).measurable.comap_le }
  let Y : ℕ → Ω → H := fun k ω ↦ if hk : k < s.card then Z ⟨k, hk⟩ ω else 0
  have hY_md : IsMartingaleDifference Y ℱ μ := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · by_cases hk : k < s.card
      · have hsm_comap : StronglyMeasurable[MeasurableSpace.comap (Z ⟨k, hk⟩) inferInstance]
            (Z ⟨k, hk⟩) :=
          stronglyMeasurable_iff_measurable_separable.mpr
            ⟨comap_measurable _, (hZ_sm ⟨k, hk⟩).isSeparable_range⟩
        have hle : MeasurableSpace.comap (Z ⟨k, hk⟩) inferInstance ≤ ℱ (k + 1) :=
          le_iSup₂ (f := fun j (_ : j ∈ {j : Fin s.card | (j : ℕ) < k + 1}) ↦
            MeasurableSpace.comap (Z j) inferInstance) ⟨k, hk⟩ (Nat.lt_succ_self k)
        rw [show Y k = Z ⟨k, hk⟩ from funext fun _ ↦ by dsimp only [Y]; split_ifs; rfl]
        exact hsm_comap.mono hle
      · rw [show Y k = (0 : Ω → H) from funext fun _ ↦ by dsimp only [Y]; split_ifs; rfl]
        exact stronglyMeasurable_zero
    · by_cases hk : k < s.card
      · rw [show Y k = Z ⟨k, hk⟩ from funext fun _ ↦ by dsimp only [Y]; split_ifs; rfl]
        exact hZ_int ⟨k, hk⟩
      · rw [show Y k = (0 : Ω → H) from funext fun _ ↦ by dsimp only [Y]; split_ifs; rfl]
        exact integrable_zero Ω H μ
    · by_cases hk : k < s.card
      · have hsm_comap : StronglyMeasurable[MeasurableSpace.comap (Z ⟨k, hk⟩) inferInstance]
            (Z ⟨k, hk⟩) :=
          stronglyMeasurable_iff_measurable_separable.mpr
            ⟨comap_measurable _, (hZ_sm ⟨k, hk⟩).isSeparable_range⟩
        have hind : Indep (MeasurableSpace.comap (Z ⟨k, hk⟩) inferInstance) (ℱ k) μ := by
          have hdisj : Disjoint ({⟨k, hk⟩} : Set (Fin s.card))
              {j : Fin s.card | (j : ℕ) < k} := by
            rw [Set.disjoint_singleton_left]
            simp
          have hsup := indep_iSup_of_disjoint (fun j ↦ (hZ_sm j).measurable.comap_le)
            hZ_indep hdisj
          rwa [_root_.iSup_singleton] at hsup
        have hce := condExp_indep_eq ((hZ_sm ⟨k, hk⟩).measurable.comap_le) (ℱ.le k) hsm_comap hind
        have hY_eq : Y k = Z ⟨k, hk⟩ := funext fun _ ↦ by dsimp only [Y]; split_ifs; rfl
        rw [hY_eq]
        filter_upwards [hce] with ω hω
        rw [hω, Pi.zero_apply, hZ_mean ⟨k, hk⟩]
      · have hY_eq : Y k = 0 := funext fun _ ↦ by dsimp only [Y]; split_ifs; rfl
        rw [hY_eq, condExp_zero]
  have hint_Y : ∀ k < s.card, Integrable (fun ω ↦ ‖Y k ω‖ ^ p) μ := fun k hk ↦ by
    rw [show Y k = Z ⟨k, hk⟩ from funext fun _ ↦ by dsimp only [Y]; split_ifs; rfl]
    exact hZ_int_p ⟨k, hk⟩
  have hle := hY_md.integral_norm_martingaleSum_rpow_le hp₁ hp₂ hint_Y
  have hsum_ae : (fun ω ↦ ‖martingaleSum Y s.card ω‖ ^ p) =ᵐ[μ]
      fun ω ↦ ‖∑ i ∈ s, X i ω‖ ^ p := by
    have hae_all : ∀ᵐ ω ∂μ, ∀ j : Fin s.card, X (e j).val ω = Z j ω :=
      ae_all_iff.mpr hZ_ae
    filter_upwards [hae_all] with ω hω
    congr 2
    rw [martingaleSum_def, ← Fin.sum_univ_eq_sum_range]
    have hYZ : ∑ j : Fin s.card, Y j ω = ∑ j : Fin s.card, Z j ω := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Y]; split_ifs with hj
      · rfl
      · exact False.elim (hj j.isLt)
    rw [hYZ, ← Finset.sum_coe_sort s (fun i ↦ X i ω),
      ← Fintype.sum_equiv e (fun j ↦ X (e j).val ω) (fun i : s ↦ X i.val ω) (fun _ ↦ rfl)]
    exact Finset.sum_congr rfl fun j _ ↦ (hω j).symm
  have hrhs_eq : ∑ k ∈ Finset.range s.card, ∫ ω, ‖Y k ω‖ ^ p ∂μ =
      ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ p ∂μ := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h1 : ∑ j : Fin s.card, ∫ ω, ‖Y j ω‖ ^ p ∂μ =
        ∑ j : Fin s.card, ∫ ω, ‖Z j ω‖ ^ p ∂μ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Y]; split_ifs with hj
      · rfl
      · exact False.elim (hj j.isLt)
    rw [h1, ← Finset.sum_coe_sort s (fun i ↦ ∫ ω, ‖X i ω‖ ^ p ∂μ),
      ← Fintype.sum_equiv e (fun j ↦ ∫ ω, ‖X (e j).val ω‖ ^ p ∂μ)
        (fun i : s ↦ ∫ ω, ‖X i.val ω‖ ^ p ∂μ) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
    filter_upwards [hZ_ae j] with ω hω
    rw [hω]
  rw [integral_congr_ae hsum_ae, hrhs_eq] at hle
  exact hle

end IndependentHilbertVonBahr

end ProbabilityTheory

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def hvbeFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_hvbeFairCoinMeasure :
    IsProbabilityMeasure hvbeFairCoinMeasure where
  measure_univ := by
    simp [hvbeFairCoinMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_hvbeFairCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂hvbeFairCoinMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [hvbeFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]

private noncomputable def hvbeProdCoinMeasure : Measure (Fin 2 → Bool) :=
  let : IsProbabilityMeasure hvbeFairCoinMeasure := isProbabilityMeasure_hvbeFairCoinMeasure
  Measure.pi (fun _ : Fin 2 ↦ hvbeFairCoinMeasure)

private lemma isProbabilityMeasure_hvbeProdCoinMeasure :
    IsProbabilityMeasure hvbeProdCoinMeasure := by
  let : IsProbabilityMeasure hvbeFairCoinMeasure := isProbabilityMeasure_hvbeFairCoinMeasure
  dsimp only [hvbeProdCoinMeasure]; infer_instance

private noncomputable def hvbeTwoCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)) where
  seq
  | 0 => ⊥
  | 1 => MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) inferInstance
  | _ + 2 => ⊤
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i' =>
      cases i' with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => exact le_rfl
          | succ _ => exact le_top (a := _)
      | succ _ =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => omega
          | succ _ => exact le_rfl
  le' _ _ _ := MeasurableSet.of_discrete

private def hvbeE0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

private def hvbeE1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]

private lemma norm_hvbeE0 : ‖hvbeE0‖ = 1 := by
  rw [← (sq_eq_sq₀ (norm_nonneg _) zero_le_one), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num [hvbeE0]

private lemma norm_hvbeE1 : ‖hvbeE1‖ = 1 := by
  rw [← (sq_eq_sq₀ (norm_nonneg _) zero_le_one), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num [hvbeE1]

private lemma inner_hvbeE0_hvbeE1 : ⟪hvbeE0, hvbeE1⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, hvbeE0, hvbeE1]

private def hvbeOrthoRad : ℕ → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, ω => (if ω 0 then (1 : ℝ) else -1) • hvbeE0
  | 1, ω => (if ω 1 then (1 : ℝ) else -1) • hvbeE1
  | _ + 2, _ => 0

private lemma isMartingaleDifference_hvbeOrthoRad :
    MeasureTheory.IsMartingaleDifference hvbeOrthoRad hvbeTwoCoinFiltration
      hvbeProdCoinMeasure := by
  let : IsProbabilityMeasure hvbeFairCoinMeasure := isProbabilityMeasure_hvbeFairCoinMeasure
  let : IsProbabilityMeasure hvbeProdCoinMeasure := isProbabilityMeasure_hvbeProdCoinMeasure
  rw [MeasureTheory.isMartingaleDifference_iff]
  refine ⟨fun n ↦ ?_, fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
  · cases n with
    | zero =>
      have hm : Measurable[hvbeTwoCoinFiltration 1] (hvbeOrthoRad 0) := by
        have hcomp : hvbeOrthoRad 0 =
            (fun b : Bool ↦ (if b then (1 : ℝ) else -1) • hvbeE0) ∘
              (fun ω : Fin 2 → Bool ↦ ω 0) := rfl
        rw [hcomp]
        exact Measurable.of_discrete.comp (comap_measurable _)
      exact hm.stronglyMeasurable
    | succ k =>
      exact (@Measurable.of_discrete (Fin 2 → Bool) (EuclideanSpace ℝ (Fin 2))
        ⊤ _ _ _).stronglyMeasurable
  · cases n with
    | zero =>
      change hvbeProdCoinMeasure[hvbeOrthoRad 0 | ⊥] =ᵐ[hvbeProdCoinMeasure] 0
      rw [condExp_bot]
      refine ae_of_all _ fun _ ↦ ?_
      have hmp : MeasurePreserving (fun ω : Fin 2 → Bool ↦ ω 0) hvbeProdCoinMeasure
          hvbeFairCoinMeasure :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ hvbeFairCoinMeasure) 0
      have hint0 : ∫ ω, hvbeOrthoRad 0 ω ∂hvbeProdCoinMeasure = 0 := by
        let f0 : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ (if b then (1 : ℝ) else -1) • hvbeE0
        have hmap_int : ∫ b, f0 b ∂hvbeFairCoinMeasure = ∫ ω, f0 (ω 0) ∂hvbeProdCoinMeasure := by
          rw [← hmp.map_eq,
            integral_map (measurable_pi_apply (0 : Fin 2)).aemeasurable
              (Measurable.of_discrete.aestronglyMeasurable)]
        change ∫ ω, f0 (ω 0) ∂hvbeProdCoinMeasure = 0
        rw [← hmap_int, integral_hvbeFairCoinMeasure]
        simp [f0]
      rw [hint0]; rfl
    | succ k =>
      cases k with
      | zero =>
        change hvbeProdCoinMeasure[hvbeOrthoRad 1 | hvbeTwoCoinFiltration 1]
          =ᵐ[hvbeProdCoinMeasure] 0
        have hind_coord : (fun ω : Fin 2 → Bool ↦ ω 1) ⟂ᵢ[hvbeProdCoinMeasure]
            (fun ω : Fin 2 → Bool ↦ ω 0) :=
          (ProbabilityTheory.iIndepFun_pi (fun _ : Fin 2 ↦ aemeasurable_id)).indepFun
            (show (1 : Fin 2) ≠ 0 by decide)
        have hsm1 : StronglyMeasurable[MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 1)
            inferInstance] (hvbeOrthoRad 1) := by
          have hm : Measurable[MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 1)
              inferInstance] (hvbeOrthoRad 1) := by
            have hcomp : hvbeOrthoRad 1 =
                (fun b : Bool ↦ (if b then (1 : ℝ) else -1) • hvbeE1) ∘
                  (fun ω : Fin 2 → Bool ↦ ω 1) := rfl
            rw [hcomp]
            exact Measurable.of_discrete.comp (comap_measurable _)
          exact hm.stronglyMeasurable
        have hce := condExp_indep_eq (measurable_pi_apply 1).comap_le
          (hvbeTwoCoinFiltration.le 1) hsm1 hind_coord
        have hmp1 : MeasurePreserving (fun ω : Fin 2 → Bool ↦ ω 1) hvbeProdCoinMeasure
            hvbeFairCoinMeasure :=
          MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ hvbeFairCoinMeasure) 1
        have hint1 : ∫ ω, hvbeOrthoRad 1 ω ∂hvbeProdCoinMeasure = 0 := by
          let f1 : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ (if b then (1 : ℝ) else -1) • hvbeE1
          have hmap_int : ∫ b, f1 b ∂hvbeFairCoinMeasure = ∫ ω, f1 (ω 1) ∂hvbeProdCoinMeasure := by
            rw [← hmp1.map_eq,
              integral_map (measurable_pi_apply (1 : Fin 2)).aemeasurable
                (Measurable.of_discrete.aestronglyMeasurable)]
          change ∫ ω, f1 (ω 1) ∂hvbeProdCoinMeasure = 0
          rw [← hmap_int, integral_hvbeFairCoinMeasure]
          simp [f1]
        filter_upwards [hce] with ω hω
        rw [hω, hint1]; rfl
      | succ m =>
        rw [show hvbeOrthoRad (m + 2) = 0 by ext ω i; rfl, condExp_zero]

private lemma norm_martingaleSum_hvbeOrthoRad {T : ℕ} (hT : 2 ≤ T) (ω : Fin 2 → Bool) :
    ‖MeasureTheory.martingaleSum hvbeOrthoRad T ω‖ = Real.sqrt 2 := by
  have hsum : MeasureTheory.martingaleSum hvbeOrthoRad T ω =
      hvbeOrthoRad 0 ω + hvbeOrthoRad 1 ω := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hT
    induction m with
    | zero =>
      simp [MeasureTheory.martingaleSum_succ, MeasureTheory.martingaleSum_zero]
    | succ k ih =>
      rw [Nat.add_assoc, MeasureTheory.martingaleSum_succ, ih (by omega),
        show hvbeOrthoRad (k + 2) ω = 0 from rfl, add_zero]
  rw [hsum, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num),
    norm_add_sq_real]
  have h0 : ‖hvbeOrthoRad 0 ω‖ ^ 2 = 1 := by
    rw [hvbeOrthoRad, norm_smul, Real.norm_eq_abs, norm_hvbeE0, mul_one]
    cases ω 0 <;> norm_num
  have h1 : ‖hvbeOrthoRad 1 ω‖ ^ 2 = 1 := by
    rw [hvbeOrthoRad, norm_smul, Real.norm_eq_abs, norm_hvbeE1, mul_one]
    cases ω 1 <;> norm_num
  have hi : ⟪hvbeOrthoRad 0 ω, hvbeOrthoRad 1 ω⟫_ℝ = 0 := by
    rw [hvbeOrthoRad, hvbeOrthoRad, real_inner_smul_left, real_inner_smul_right,
      inner_hvbeE0_hvbeE1, mul_zero, mul_zero]
  rw [h0, h1, hi]; norm_num

private lemma integral_norm_martingaleSum_hvbeOrthoRad {T : ℕ} (hT : 2 ≤ T) (p : ℝ) :
    ∫ ω, ‖MeasureTheory.martingaleSum hvbeOrthoRad T ω‖ ^ p ∂hvbeProdCoinMeasure =
      (2 : ℝ) ^ (p / 2) := by
  let : IsProbabilityMeasure hvbeProdCoinMeasure := isProbabilityMeasure_hvbeProdCoinMeasure
  have hpt : ∀ ω, ‖MeasureTheory.martingaleSum hvbeOrthoRad T ω‖ ^ p = (2 : ℝ) ^ (p / 2) :=
    fun ω ↦ by
      rw [norm_martingaleSum_hvbeOrthoRad hT ω, Real.sqrt_eq_rpow,
        ← Real.rpow_mul zero_le_two]
      congr 1; ring
  simp_rw [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma sum_integral_norm_hvbeOrthoRad {T : ℕ} (hT : 2 ≤ T) {p : ℝ} (hp : p ≠ 0) :
    ∑ k ∈ Finset.range T, ∫ ω, ‖hvbeOrthoRad k ω‖ ^ p ∂hvbeProdCoinMeasure = 2 := by
  let : IsProbabilityMeasure hvbeProdCoinMeasure := isProbabilityMeasure_hvbeProdCoinMeasure
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hT
  induction m with
  | zero =>
    have h0 : ∀ ω, ‖hvbeOrthoRad 0 ω‖ ^ p = 1 := fun ω ↦ by
      rw [hvbeOrthoRad, norm_smul, Real.norm_eq_abs, norm_hvbeE0, mul_one]
      cases ω 0 <;> norm_num
    have h1 : ∀ ω, ‖hvbeOrthoRad 1 ω‖ ^ p = 1 := fun ω ↦ by
      rw [hvbeOrthoRad, norm_smul, Real.norm_eq_abs, norm_hvbeE1, mul_one]
      cases ω 1 <;> norm_num
    rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    simp_rw [h0, h1, integral_const, probReal_univ, smul_eq_mul, one_mul]
    norm_num
  | succ k ih =>
    have hz : ∀ ω, ‖hvbeOrthoRad (k + 2) ω‖ ^ p = 0 := fun ω ↦ by
      simp [hvbeOrthoRad, Real.zero_rpow hp]
    rw [Nat.add_assoc, Finset.sum_range_succ, ih (by omega)]
    simp_rw [hz, integral_zero, add_zero]

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have hle : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  have hinv : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    rw [Real.exp_neg] at hle
    have hpos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
    rw [inv_eq_one_div, le_div_iff₀ hpos] at hle
    linarith
  have hpow : Real.exp (1 / 3 : ℝ) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hinv 3
  rw [← Real.exp_natCast_mul] at hpow
  norm_num at hpow
  linarith

namespace MeasureTheory

/- Non-vacuity and `p ≤ 2`-sharpness witness on the nontrivial Hilbert space
`EuclideanSpace ℝ (Fin 2)`: the orthogonal 2D Rademacher martingale-difference sequence
`X_0(ω) = (±1) e_0`, `X_1(ω) = (±1) e_1`, `X_{n+2} = 0` on `Fin 2 → Bool` satisfies
`IsMartingaleDifference X ℱ μ`, has non-collinear orthogonal unit steps, attains
`∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ = 2 ^ (p / 2)` for every `T ≥ 2` and `1 ≤ p ≤ 2`
(with exact equality at `p = 2`), and strictly violates the `2 ^ (2 - p)` bound for all `p > 2`. -/
private theorem exists_nontrivial_hilbertVonBahrEsseen_finTwo :
    ∃ (μ : Measure (Fin 2 → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)))
      (X : ℕ → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsProbabilityMeasure μ ∧
      IsMartingaleDifference X ℱ μ ∧
      (∀ ω, ⟪X 0 ω, X 1 ω⟫_ℝ = 0 ∧ ‖X 0 ω‖ = 1 ∧ ‖X 1 ω‖ = 1) ∧
      (∀ c : ℝ, ∃ ω, X 1 ω ≠ c • X 0 ω) ∧
      (∀ T ≥ 2, ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
        ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ = (2 : ℝ) ^ (p / 2) ∧
        ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ ≤
          (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ) ∧
      (∀ T ≥ 2,
        ∫ ω, ‖martingaleSum X T ω‖ ^ (2 : ℝ) ∂μ =
          (2 : ℝ) ^ ((2 : ℝ) - 2) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ (2 : ℝ) ∂μ) ∧
      ∀ T ≥ 2, ∀ p : ℝ, 2 < p →
        (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ <
          ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ := by
  let : IsProbabilityMeasure hvbeProdCoinMeasure := isProbabilityMeasure_hvbeProdCoinMeasure
  refine ⟨hvbeProdCoinMeasure, hvbeTwoCoinFiltration, hvbeOrthoRad, inferInstance,
    isProbabilityMeasure_hvbeProdCoinMeasure, isMartingaleDifference_hvbeOrthoRad,
    fun ω ↦ ⟨?_, ?_, ?_⟩, fun c ↦ ⟨fun _ ↦ true, ?_⟩,
    fun T hT p hp₁ hp₂ ↦ ⟨integral_norm_martingaleSum_hvbeOrthoRad hT p, ?_⟩,
    fun T hT ↦ ?_, fun T hT p hp ↦ ?_⟩
  · rw [hvbeOrthoRad, hvbeOrthoRad, real_inner_smul_left, real_inner_smul_right,
      inner_hvbeE0_hvbeE1, mul_zero, mul_zero]
  · rw [hvbeOrthoRad, norm_smul, Real.norm_eq_abs, norm_hvbeE0, mul_one]
    cases ω 0 <;> norm_num
  · rw [hvbeOrthoRad, norm_smul, Real.norm_eq_abs, norm_hvbeE1, mul_one]
    cases ω 1 <;> norm_num
  · intro heq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp [hvbeOrthoRad, hvbeE0, hvbeE1] at h1
  · exact isMartingaleDifference_hvbeOrthoRad.integral_norm_martingaleSum_rpow_le hp₁ hp₂
      fun _ _ ↦ Integrable.of_finite
  · rw [integral_norm_martingaleSum_hvbeOrthoRad hT 2,
      sum_integral_norm_hvbeOrthoRad hT (by norm_num)]
    norm_num
  · rw [integral_norm_martingaleSum_hvbeOrthoRad hT p,
      sum_integral_norm_hvbeOrthoRad hT (by linarith),
      show (2 : ℝ) ^ (2 - p) * 2 = (2 : ℝ) ^ (3 - p) by
        conv_rhs => rw [show (3 - p : ℝ) = (2 - p) + 1 by ring]
        rw [Real.rpow_add two_pos, Real.rpow_one]]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)

/-- Sharpness witness for the martingale-difference condition in `EuclideanSpace ℝ (Fin 2)`: the
adapted integrable constant process `X _ _ = !₂[1, 0]` violates `IsMartingaleDifference`, and for
every `1 < p ≤ 2` there exists a horizon `T : ℕ` where `∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ`
strictly exceeds `2 ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ`. -/
theorem exists_not_isMartingaleDifference_hilbertVonBahrEsseen_fails :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsProbabilityMeasure μ ∧ StronglyAdapted ℱ X ∧
      (∀ (k : ℕ) (p : ℝ), Integrable (fun ω ↦ ‖X k ω‖ ^ p) μ) ∧
      ¬ IsMartingaleDifference X ℱ μ ∧
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        ∃ T : ℕ, (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂μ <
          ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂μ := by
  let : IsProbabilityMeasure hvbeFairCoinMeasure := isProbabilityMeasure_hvbeFairCoinMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun _ ↦ ⊥
      mono' := fun _ _ _ ↦ le_rfl
      le' := fun _ ↦ bot_le }
  let X : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ hvbeE0
  have hnot : ¬ IsMartingaleDifference X ℱ hvbeFairCoinMeasure := by
    intro hmd
    have h0 := hmd.condExp_ae_eq_zero 0
    rw [condExp_const (ℱ.le 0) hvbeE0] at h0
    have hint1 : ∫ _b, hvbeE0 ∂hvbeFairCoinMeasure =
        ∫ _b, (0 : EuclideanSpace ℝ (Fin 2)) ∂hvbeFairCoinMeasure := integral_congr_ae h0
    rw [integral_const, probReal_univ, one_smul, integral_zero] at hint1
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hint1
    norm_num [hvbeE0] at hcoord
  refine ⟨hvbeFairCoinMeasure, ℱ, X, inferInstance, isProbabilityMeasure_hvbeFairCoinMeasure,
    fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ Integrable.of_finite, hnot, fun p hp₁ _ ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < p - 1)).comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hT1, hT⟩ := (htend.eventually (eventually_gt_atTop ((2 : ℝ) ^ (2 - p)))).and
    (Filter.eventually_ge_atTop (1 : ℕ)) |>.exists
  refine ⟨T, ?_⟩
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hlhs : ∑ k ∈ Finset.range T, ∫ ω, ‖X k ω‖ ^ p ∂hvbeFairCoinMeasure = (T : ℝ) := by
    simp only [X, norm_hvbeE0, Real.one_rpow, integral_const, probReal_univ, smul_eq_mul,
      mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrhs : ∫ ω, ‖martingaleSum X T ω‖ ^ p ∂hvbeFairCoinMeasure = (T : ℝ) ^ p := by
    have hsum : ∀ ω : Bool, ‖martingaleSum X T ω‖ ^ p = (T : ℝ) ^ p := fun ω ↦ by
      rw [martingaleSum_def]
      simp only [X, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
        norm_smul, Real.norm_of_nonneg hTpos.le, norm_hvbeE0, mul_one]
    simp_rw [hsum, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hlhs, hrhs]
  have hmul : (2 : ℝ) ^ (2 - p) * (T : ℝ) < (T : ℝ) ^ (p - 1) * (T : ℝ) :=
    mul_lt_mul_of_pos_right hT1 hTpos
  rwa [← Real.rpow_add_one hTpos.ne', sub_add_cancel] at hmul

end MeasureTheory

namespace Real

/-- Sharpness witness for `p ≤ 2` in `Real.norm_add_rpow_le_of_one_lt_le_two`: for every `p > 2`,
the pointwise Hilbert-space inequality fails on `EuclideanSpace ℝ (Fin 2)` at `u = v = !₂[1, 0]`. -/
theorem exists_norm_add_rpow_fails_of_two_lt {p : ℝ} (hp : 2 < p) :
    ∃ u v : EuclideanSpace ℝ (Fin 2),
      ‖u‖ ^ p + p * ‖u‖ ^ (p - 2) * ⟪u, v⟫_ℝ + (2 : ℝ) ^ (2 - p) * ‖v‖ ^ p < ‖u + v‖ ^ p := by
  refine ⟨hvbeE0, hvbeE0, ?_⟩
  rw [show hvbeE0 + hvbeE0 = (2 : ℝ) • hvbeE0 by rw [two_smul], norm_smul, Real.norm_of_nonneg
    zero_le_two, norm_hvbeE0, mul_one, real_inner_self_eq_norm_sq, norm_hvbeE0]
  simp only [Real.one_rpow, one_pow, mul_one]
  have h1 : (2 : ℝ) ^ (2 - p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    rw [div_lt_iff₀ zero_lt_two, mul_comm, ← Real.log_rpow zero_lt_two,
      Real.lt_log_iff_exp_lt (by norm_num)]
    norm_num [exp_one_lt_four]
  have h2p : 4 * (1 + (p - 2) * Real.log 2) ≤ (2 : ℝ) ^ p := by
    have hsplit : (2 : ℝ) ^ p = 4 * (2 : ℝ) ^ (p - 2) := by
      calc
        (2 : ℝ) ^ p = (2 : ℝ) ^ ((2 : ℝ) + (p - 2)) := by ring_nf
        _ = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (p - 2) := Real.rpow_add two_pos _ _
        _ = 4 * (2 : ℝ) ^ (p - 2) := by norm_num
    rw [hsplit, Real.rpow_def_of_pos two_pos]
    have hlog_mul : Real.log 2 * (p - 2) = (p - 2) * Real.log 2 := mul_comm _ _
    have hexp_le : 1 + (p - 2) * Real.log 2 ≤ Real.exp (Real.log 2 * (p - 2)) := by
      rw [← hlog_mul, add_comm]
      exact Real.add_one_le_exp _
    exact mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  have hbound : 1 + p + (2 : ℝ) ^ (2 - p) < 4 * (1 + (p - 2) * Real.log 2) := by nlinarith
  exact hbound.trans_le h2p

end Real

namespace ProbabilityTheory

/- Non-vacuity and `p ≤ 2`-sharpness witness for
`ProbabilityTheory.iIndepFun.integral_norm_sum_rpow_le` on `Fin 2 → Bool` taking values in
`EuclideanSpace ℝ (Fin 2)`: two independent centered orthogonal Rademacher vectors satisfy the
bound for all `1 ≤ p ≤ 2` (with equality at `p = 2`) and strictly violate the `2 ^ (2 - p)` bound
for all `p > 2`. -/
private theorem exists_iIndepFun_hilbertVonBahrEsseen_witness :
    ∃ (μ : Measure (Fin 2 → Bool)) (X : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsProbabilityMeasure μ ∧ iIndepFun X μ ∧
      (∀ i, Measurable (X i)) ∧ (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
      (∀ ω, ⟪X 0 ω, X 1 ω⟫_ℝ = 0) ∧
      (∀ p : ℝ, 1 ≤ p → p ≤ 2 →
        0 < ∫ ω, ‖∑ i : Fin 2, X i ω‖ ^ p ∂μ ∧
        ∫ ω, ‖∑ i : Fin 2, X i ω‖ ^ p ∂μ ≤
          (2 : ℝ) ^ (2 - p) * ∑ i : Fin 2, ∫ ω, ‖X i ω‖ ^ p ∂μ) ∧
      (∫ ω, ‖∑ i : Fin 2, X i ω‖ ^ (2 : ℝ) ∂μ =
        (2 : ℝ) ^ ((2 : ℝ) - 2) * ∑ i : Fin 2, ∫ ω, ‖X i ω‖ ^ (2 : ℝ) ∂μ) ∧
      ∀ p : ℝ, 2 < p →
        (2 : ℝ) ^ (2 - p) * ∑ i : Fin 2, ∫ ω, ‖X i ω‖ ^ p ∂μ <
          ∫ ω, ‖∑ i : Fin 2, X i ω‖ ^ p ∂μ := by
  let : IsProbabilityMeasure hvbeFairCoinMeasure := isProbabilityMeasure_hvbeFairCoinMeasure
  let : IsProbabilityMeasure hvbeProdCoinMeasure := isProbabilityMeasure_hvbeProdCoinMeasure
  let basis : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then hvbeE0 else hvbeE1
  let g : Fin 2 → Bool → EuclideanSpace ℝ (Fin 2) := fun i b ↦
    (if b then (1 : ℝ) else -1) • basis i
  let X : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ g i (ω i)
  have hg_meas : ∀ i, Measurable (g i) := fun _ ↦ Measurable.of_discrete
  have hind : iIndepFun X hvbeProdCoinMeasure :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp g hg_meas
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ (hg_meas i).comp (measurable_pi_apply i)
  have hX_mean : ∀ i, ∫ ω, X i ω ∂hvbeProdCoinMeasure = 0 := fun i ↦ by
    have hmp : MeasurePreserving (fun ω : Fin 2 → Bool ↦ ω i) hvbeProdCoinMeasure
        hvbeFairCoinMeasure :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ hvbeFairCoinMeasure) i
    have hmap_int : ∫ b, g i b ∂hvbeFairCoinMeasure = ∫ ω, g i (ω i) ∂hvbeProdCoinMeasure := by
      rw [← hmp.map_eq,
        integral_map (measurable_pi_apply i).aemeasurable (hg_meas i).aestronglyMeasurable]
    change ∫ ω, g i (ω i) ∂hvbeProdCoinMeasure = 0
    rw [← hmap_int, integral_hvbeFairCoinMeasure]
    simp [g]
  have hsum_eq : ∀ ω, ∑ i : Fin 2, X i ω = MeasureTheory.martingaleSum hvbeOrthoRad 2 ω :=
    fun ω ↦ by
      rw [Fin.sum_univ_two, MeasureTheory.martingaleSum_succ, MeasureTheory.martingaleSum_succ,
        MeasureTheory.martingaleSum_zero, zero_add]
      rfl
  have h_eval : ∀ p : ℝ, ∫ ω, ‖∑ i : Fin 2, X i ω‖ ^ p ∂hvbeProdCoinMeasure =
      (2 : ℝ) ^ (p / 2) := fun p ↦ by
    simp_rw [hsum_eq]
    exact integral_norm_martingaleSum_hvbeOrthoRad le_rfl p
  have h_terms : ∀ p : ℝ, ∑ i : Fin 2, ∫ ω, ‖X i ω‖ ^ p ∂hvbeProdCoinMeasure = 2 := fun p ↦ by
    have hterm : ∀ i : Fin 2, ∫ ω, ‖X i ω‖ ^ p ∂hvbeProdCoinMeasure = 1 := fun i ↦ by
      have h1 : ∀ ω, ‖X i ω‖ ^ p = 1 := fun ω ↦ by
        rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> [left; right] <;> rfl) with rfl | rfl
        · have h0 : basis 0 = hvbeE0 := rfl
          dsimp only [X, g]; rw [h0, norm_smul, Real.norm_eq_abs, norm_hvbeE0, mul_one]
          cases ω 0 <;> norm_num
        · have h1' : basis 1 = hvbeE1 := rfl
          dsimp only [X, g]; rw [h1', norm_smul, Real.norm_eq_abs, norm_hvbeE1, mul_one]
          cases ω 1 <;> norm_num
      simp_rw [h1, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp [hterm]
  refine ⟨hvbeProdCoinMeasure, X, inferInstance, isProbabilityMeasure_hvbeProdCoinMeasure, hind,
    hX_meas, hX_mean, fun ω ↦ ?_, fun p hp₁ hp₂ ↦ ⟨?_, ?_⟩, ?_, fun p hp ↦ ?_⟩
  · have h0 : basis 0 = hvbeE0 := rfl
    have h1' : basis 1 = hvbeE1 := rfl
    dsimp only [X, g]
    rw [h0, h1', real_inner_smul_left, real_inner_smul_right,
      inner_hvbeE0_hvbeE1, mul_zero, mul_zero]
  · rw [h_eval p]; exact Real.rpow_pos_of_pos two_pos _
  · exact hind.integral_norm_sum_rpow_le hp₁ hp₂ (fun i _ ↦ (hX_meas i).aestronglyMeasurable)
      (fun _ _ ↦ Integrable.of_finite) (fun i _ ↦ hX_mean i)
  · rw [h_eval 2, h_terms 2]; norm_num
  · rw [h_eval p, h_terms p, show (2 : ℝ) ^ (2 - p) * 2 = (2 : ℝ) ^ (3 - p) by
      conv_rhs => rw [show (3 - p : ℝ) = (2 - p) + 1 by ring]
      rw [Real.rpow_add two_pos, Real.rpow_one]]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)

end ProbabilityTheory

end Witnesses
