module

public import PaperLib.Analysis.Fourier.BeurlingSampling.LowerDensity
public import PaperLib.Analysis.Fourier.BeurlingSampling.PaleyWienerLp

import PaperLib.Analysis.Fourier.BeurlingSampling.EntirePaleyWiener
import PaperLib.Analysis.Fourier.BeurlingSampling.SincWitness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.PhragmenLindelof.Basic

/-!
# Beurling's Sampling Theorem in `L^p` Paley–Wiener Spaces

This module proves **Beurling's density characterization of sampling sets** for one-dimensional
Paley–Wiener spaces (`A. Beurling, Balayage of Fourier–Stieltjes transforms, 1966`): for every
uniformly discrete subset $X \subseteq \mathbb{R}$ (`Metric.IsUniformlyDiscrete X`) and every
bandwidth $B > 0$,
$$\mathrm{IsPaleyWienerSamplingSet}\; B\; X
  \iff 2 B < D^-(X),$$
where $D^-(X) = \lim_{r \to \infty} n^-(X, r) / r$ (`Real.lowerUniformDensity X`) is the lower
uniform Beurling density of $X$.

The proof combines both directions:
1. **Sufficiency ($2 B < D^-(X) \implies \text{sampling}$)**:
   Assuming the sampling inequality fails on $\mathrm{PW}_B^1$, normalizing and translating
   extremal functions produces entire functions $g_n(z)$ with $|g_n(0)| = 1$, $|g_n(x)| \le 1$ on
   $\mathbb{R}$, and $\sup_{y \in X - x_n} |g_n(y)| < (n + 1)^{-1}$. By the upper and lower
   half-plane Phragmén–Lindelöf principle, $|g_n(z)| \le e^{2\pi B |\mathrm{Im}\, z|}$ uniformly
   in $n$. Montel's normal-family theorem and sequential compactness of translates extract a
   nonzero entire limit $g$ of exponential type $2\pi B$ vanishing on a translate limit $Y$ with
   $D^-(Y) \ge D^-(X) > 2B$. Applying Jensen's formula on disks $\overline{B}(0, R)$ with
   circle average $\frac{1}{2\pi}\int_0^{2\pi} |\sin\theta|\,\mathrm{d}\theta = \frac{2}{\pi}$ and
   dyadic interval grouping forces $D^-(Y) \le 2B$, a contradiction.
2. **Necessity ($\text{sampling} \implies 2B < D^-(X)$)**:
   If $D^-(X) \le 2B$, Fekete's convergence theorem together with explicit localized
   $\mathrm{sinc}$-product witnesses and rational zero replacement constructs functions in
   $\mathrm{PW}_B^1$ peaking at $0$ while arbitrarily small on $X$, violating the sampling
   inequality.
3. **Bandwidth perturbation and Nyquist lattice corollaries**:
   Openness of sampling under small bandwidth perturbations $B \mapsto B + \varepsilon$, exact
   density $D^-(b\mathbb{Z}) = b^{-1}$, and uniqueness in $\mathrm{PW}_B^p$ ($1 \le p$) for
   lattices $b\mathbb{Z}$ with $0 < b < (2B)^{-1}$.

## Main declarations

* `Real.isPaleyWienerSamplingSet_of_two_mul_lt_lowerUniformDensity`: sufficiency direction
  $2B < D^-(X) \implies \mathrm{IsPaleyWienerSamplingSet}\; B\; X$.
* `Real.two_mul_lt_lowerUniformDensity_of_isPaleyWienerSamplingSet`: necessity direction
  $\mathrm{IsPaleyWienerSamplingSet}\; B\; X \implies 2B < D^-(X)$.
* `Real.isPaleyWienerSamplingSet_iff_two_mul_lt_lowerUniformDensity`: **Beurling's sampling
  theorem**, $\mathrm{IsPaleyWienerSamplingSet}\; B\; X \iff 2B < D^-(X)$.
* `Real.exists_isPaleyWienerSamplingSet_add`: openness of sampling under small bandwidth
  increments $B \mapsto B + \varepsilon$.
* `Real.isPaleyWienerUniquenessSet_int_mul`: uniqueness in $\mathrm{PW}_B^p$ ($1 \le p$) on
  supercritical lattices $b\mathbb{Z}$ ($0 < b < (2B)^{-1}$).
* `Real.isPaleyWienerSamplingSet_int_mul_of_lt`,
  `Real.not_isPaleyWienerSamplingSet_int_mul_of_ge`: supercritical positive witness and
  critical/subcritical sharpness counterexamples on $b\mathbb{Z}$.

## References

* Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, arXiv:2112.10136 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology Metric
open scoped ENNReal FourierTransform

namespace Real

/-! ### 1. Phragmén–Lindelöf Normalization and Global Real Maximum -/

section PhragmenLindelofAndMax

private lemma norm_le_exp_mul_abs_im_of_bdd_real {σ M C : ℝ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hM : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (σ * |z.im|))
    (hC : ∀ t : ℝ, ‖F (t : ℂ)‖ ≤ C) (z : ℂ) :
    ‖F z‖ ≤ C * Real.exp (σ * |z.im|) := by
  have hupper : ∀ (H : ℂ → ℂ), Differentiable ℂ H →
      (∀ w : ℂ, ‖H w‖ ≤ M * Real.exp (σ * |w.im|)) →
      (∀ t : ℝ, ‖H (t : ℂ)‖ ≤ C) →
      ∀ w : ℂ, 0 ≤ w.im → ‖H w‖ ≤ C * Real.exp (σ * w.im) := fun H hH hHM hHC w hw ↦ by
    let g : ℂ → ℂ := fun ζ ↦ Complex.exp (Complex.I * (σ : ℂ) * ζ) * H ζ
    have hg_norm : ∀ ζ : ℂ, ‖g ζ‖ = Real.exp (-σ * ζ.im) * ‖H ζ‖ := fun ζ ↦ by
      dsimp only [g]
      rw [norm_mul, Complex.norm_exp, show (Complex.I * (σ : ℂ) * ζ).re = -σ * ζ.im by simp]
    have hg_bdd : Bornology.IsBounded (g '' {ζ : ℂ | 0 < ζ.im}) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨M, ?_⟩
      rintro _ ⟨ζ, hζ, rfl⟩
      rw [hg_norm]
      have h1 := hHM ζ; rw [abs_of_pos hζ] at h1
      calc Real.exp (-σ * ζ.im) * ‖H ζ‖
          ≤ Real.exp (-σ * ζ.im) * (M * Real.exp (σ * ζ.im)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = M * (Real.exp (-σ * ζ.im) * Real.exp (σ * ζ.im)) := by ring
        _ = M := by
            rw [← Real.exp_add, show -σ * ζ.im + σ * ζ.im = 0 by ring, Real.exp_zero, mul_one]
    have hg_diff : DiffContOnCl ℂ g {ζ : ℂ | 0 < ζ.im} :=
      (((differentiable_id.const_mul (Complex.I * (σ : ℂ))).cexp).mul hH).diffContOnCl
    have hpl := TauCeti.PhragmenLindelof.upper_half_plane_of_isBounded
      hg_diff hg_bdd (fun t ↦ by rw [hg_norm]; simpa using hHC t) hw
    rw [hg_norm] at hpl
    calc ‖H w‖ = Real.exp (σ * w.im) * (Real.exp (-σ * w.im) * ‖H w‖) := by
          rw [← mul_assoc, ← Real.exp_add, show σ * w.im + -σ * w.im = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ C * Real.exp (σ * w.im) := by
          rw [mul_comm C]; exact mul_le_mul_of_nonneg_left hpl (Real.exp_pos _).le
  rcases le_total 0 z.im with hz | hz
  · rw [abs_of_nonneg hz]; exact hupper F hF hM hC z hz
  · rw [abs_of_nonpos hz]
    simpa using hupper (fun w ↦ F (-w)) (hF.comp differentiable_neg)
      (fun w ↦ by simpa using hM (-w))
      (fun t ↦ by simpa [← Complex.ofReal_neg] using hC (-t)) (-z) (by simpa using hz)

end PhragmenLindelofAndMax

/-! ### 2. Sharp Jensen Density Bound for Entire Functions of Exponential Type -/

section JensenDensityBound

private lemma circleAverage_abs_im (R : ℝ) (hR : 0 ≤ R) :
    circleAverage (fun w : ℂ ↦ |w.im|) 0 R = (2 / Real.pi) * R := by
  have hsin : ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.sin θ| = 4 := by
    rw [(intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sin.abs.intervalIntegrable 0 Real.pi)
      (Real.continuous_sin.abs.intervalIntegrable Real.pi (2 * Real.pi))).symm]
    have h1 : (∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ|) = 2 := by
      have hc : EqOn (fun θ ↦ |Real.sin θ|) Real.sin (Set.uIcc 0 Real.pi) := fun θ hθ ↦ by
        rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
        exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
      rw [intervalIntegral.integral_congr hc, integral_sin]
      simp [Real.cos_pi, Real.cos_zero]; norm_num
    have h2 : (∫ θ in Real.pi..(2 * Real.pi), |Real.sin θ|) = 2 := by
      have hc : EqOn (fun θ ↦ |Real.sin θ|) (fun θ ↦ -Real.sin θ)
          (Set.uIcc Real.pi (2 * Real.pi)) := fun θ hθ ↦ by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        have h := Real.sin_nonneg_of_mem_Icc
          (x := θ - Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        rw [Real.sin_sub_pi] at h; exact abs_of_nonpos (by linarith)
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_neg, integral_sin]
      simp [Real.cos_two_pi, Real.cos_pi]; norm_num
    linarith
  simp only [circleAverage, smul_eq_mul]
  have hcongr : ∀ θ : ℝ, |(circleMap 0 R θ).im| = R * |Real.sin θ| := fun θ ↦ by
    simp [circleMap, Complex.exp_mul_I, Complex.sin_ofReal_re, abs_mul, abs_of_nonneg hR]
  simp_rw [hcongr, intervalIntegral.integral_const_mul, hsin]
  field_simp [Real.pi_pos.ne']; ring

private lemma sum_log_nat_div_ge {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) - Real.log ((K : ℝ) + 1) ≤
      ∑ j ∈ Finset.Icc 1 K, Real.log (((K : ℝ) + 1) / (j : ℝ)) := by
  have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hsplit : ∑ j ∈ Finset.Icc 1 K, Real.log (((K : ℝ) + 1) / (j : ℝ)) =
      (K : ℝ) * Real.log ((K : ℝ) + 1) - ∑ j ∈ Finset.Icc 1 K, Real.log (j : ℝ) := by
    have hterm : ∀ j ∈ Finset.Icc 1 K,
        Real.log (((K : ℝ) + 1) / (j : ℝ)) = Real.log ((K : ℝ) + 1) - Real.log (j : ℝ) :=
      fun j hj ↦ by
        have hjpos : (0 : ℝ) < (j : ℝ) := by
          exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hj).1
        exact Real.log_div hK1pos.ne' hjpos.ne'
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
    simp [nsmul_eq_mul]
  have hsum_le : ∑ j ∈ Finset.Icc 1 K, Real.log (j : ℝ) ≤
      ((K : ℝ) + 1) * Real.log ((K : ℝ) + 1) - (K : ℝ) := by
    have hstep : ∀ j ∈ Finset.Icc 1 K,
        Real.log (j : ℝ) ≤ ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), Real.log x := fun j hj ↦ by
      have hjpos : (0 : ℝ) < (j : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hj).1
      have hle : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hint : IntervalIntegrable Real.log volume (j : ℝ) ((j + 1 : ℕ) : ℝ) :=
        (Real.continuousOn_log.mono fun x hx ↦ by
          rw [Set.uIcc_of_le hle] at hx
          exact ne_of_gt (lt_of_lt_of_le hjpos hx.1)).intervalIntegrable
      have hbound : ∫ _ in (j : ℝ)..((j + 1 : ℕ) : ℝ), Real.log (j : ℝ) ≤
          ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), Real.log x :=
        intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun x hx ↦
          Real.log_le_log hjpos hx.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
      have hdiff : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
      rwa [hdiff, one_mul] at hbound
    have hico : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := rfl
    rw [hico]
    have hsum1 := Finset.sum_le_sum hstep
    have hadj : ∑ j ∈ Finset.Ico 1 (K + 1), ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), Real.log x =
        ∫ x in ((1 : ℕ) : ℝ)..((K + 1 : ℕ) : ℝ), Real.log x := by
      refine intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega) (fun j hj ↦ ?_)
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hj.1
      have hle : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact (Real.continuousOn_log.mono fun x hx ↦ by
        rw [Set.uIcc_of_le hle] at hx
        exact ne_of_gt (lt_of_lt_of_le hjpos hx.1)).intervalIntegrable
    have hftc : ∫ x in ((1 : ℕ) : ℝ)..((K + 1 : ℕ) : ℝ), Real.log x =
        ((K : ℝ) + 1) * Real.log ((K : ℝ) + 1) - (K : ℝ) := by
      have hderiv : ∀ x ∈ Set.uIcc ((1 : ℕ) : ℝ) ((K + 1 : ℕ) : ℝ),
          HasDerivAt (fun t : ℝ ↦ t * Real.log t - t) (Real.log x) x := fun x hx ↦ by
        have hle : ((1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [Set.uIcc_of_le hle] at hx
        have hxpos : 0 < x := lt_of_lt_of_le (Nat.cast_pos.mpr zero_lt_one) hx.1
        have hd : HasDerivAt (fun t : ℝ ↦ t * Real.log t - t)
            (1 * Real.log x + x * x⁻¹ - 1) x :=
          ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_log hxpos.ne')).fun_sub (hasDerivAt_id x)
        have hval : 1 * Real.log x + x * x⁻¹ - 1 = Real.log x := by field_simp [hxpos.ne']; ring
        rwa [hval] at hd
      have hint : IntervalIntegrable Real.log volume ((1 : ℕ) : ℝ) ((K + 1 : ℕ) : ℝ) := by
        have hle : ((1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact (Real.continuousOn_log.mono fun x hx ↦ by
          rw [Set.uIcc_of_le hle] at hx
          exact ne_of_gt (lt_of_lt_of_le (Nat.cast_pos.mpr zero_lt_one) hx.1)).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      push_cast; simp [Real.log_one]; ring
    rw [hico] at hsum1
    rw [hadj, hftc] at hsum1
    exact hsum1
  linarith [hsplit, hsum_le]

private lemma lowerUniformDensity_le_two_mul_of_entire_vanishing {B : ℝ} (hB : 0 < B)
    {Y : Set ℝ} (hY : Metric.IsUniformlyDiscrete Y) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hg0 : g 0 ≠ 0)
    (hbd : ∀ z : ℂ, ‖g z‖ ≤ Real.exp (2 * Real.pi * B * |z.im|))
    (hzero : ∀ y ∈ Y, g (y : ℂ) = 0) :
    lowerUniformDensity Y ≤ 2 * B := by
  have hg_an : AnalyticOnNhd ℂ g Set.univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  have hK_bound : ∀ K : ℕ, 1 ≤ K →
      lowerUniformDensity Y * (((K : ℝ) - Real.log ((K : ℝ) + 1)) / ((K : ℝ) + 2)) ≤ 2 * B := by
    intro K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hK2pos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
    let cK : ℝ := ((K : ℝ) - Real.log ((K : ℝ) + 1)) / ((K : ℝ) + 2)
    have ht_lhs : Tendsto (fun R : ℝ ↦
        ((minIntervalCard Y (R / ((K : ℝ) + 2)) : ℝ) /
          (R / ((K : ℝ) + 2))) * cK)
        atTop (𝓝 (lowerUniformDensity Y * cK)) := by
      have hscale : Tendsto (fun R : ℝ ↦ R / ((K : ℝ) + 2)) atTop atTop :=
        tendsto_id.atTop_div_const (by positivity)
      exact ((tendsto_minIntervalCard_div hY).comp hscale).mul_const cK
    have ht_rhs : Tendsto (fun R : ℝ ↦ 2 * B - Real.log ‖g 0‖ / (2 * R)) atTop (𝓝 (2 * B)) := by
      have h0 : Tendsto (fun R : ℝ ↦ Real.log ‖g 0‖ / (2 * R)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := Real.log ‖g 0‖)).mul
            (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
      simpa using (tendsto_const_nhds (x := 2 * B)).sub h0
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    set h : ℝ := R / ((K : ℝ) + 1)
    set h' : ℝ := R / ((K : ℝ) + 2)
    have hh : 0 < h := div_pos hR (by positivity)
    have hh' : 0 < h' := div_pos hR (by positivity)
    have hh'_lt_h : h' < h := div_lt_div_of_pos_left hR hK1pos (by linarith)
    have hg_cb : AnalyticOnNhd ℂ g (closedBall 0 R) := hg_an.mono (Set.subset_univ _)
    have hg_cb' : AnalyticOnNhd ℂ g (closedBall 0 |R|) := hg_an.mono (Set.subset_univ _)
    have hjensen := hg_cb'.circleAverage_log_norm hg0
    rw [abs_of_pos hR] at hjensen
    have havg_le : circleAverage (fun w : ℂ ↦ Real.log ‖g w‖) 0 R ≤ 4 * B * R := by
      have hmono : circleAverage (fun w : ℂ ↦ Real.log ‖g w‖) 0 R ≤
          circleAverage (fun w : ℂ ↦ (2 * Real.pi * B) * |w.im|) 0 R := by
        refine circleAverage_mono
          (hg_cb'.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun w _ ↦ ?_
        rcases eq_or_ne (g w) 0 with h0 | h0
        · rw [h0, norm_zero, Real.log_zero]; exact mul_nonneg (by positivity) (abs_nonneg _)
        · calc Real.log ‖g w‖ ≤ Real.log (Real.exp (2 * Real.pi * B * |w.im|)) :=
                Real.log_le_log (norm_pos_iff.mpr h0) (hbd w)
            _ = (2 * Real.pi * B) * |w.im| := Real.log_exp _
      have havg_rhs : circleAverage (fun w : ℂ ↦ (2 * Real.pi * B) * |w.im|) 0 R =
          4 * B * R := by
        change circleAverage (fun w : ℂ ↦ (2 * Real.pi * B) • |w.im|) 0 R = _
        rw [circleAverage_fun_smul (a := 2 * Real.pi * B) (f := fun w : ℂ ↦ |w.im|),
          smul_eq_mul, circleAverage_abs_im R hR.le]
        field_simp [Real.pi_pos.ne']; ring
      linarith
    let term : ℂ → ℝ := fun w ↦
      (MeromorphicOn.divisor g (closedBall 0 R) w : ℝ) * Real.log (R * ‖0 - w‖⁻¹)
    have hterm_nn : ∀ w : ℂ, 0 ≤ term w := fun w ↦ by
      dsimp only [term]
      by_cases hw : w ∈ closedBall (0 : ℂ) R
      · by_cases hw0 : w = 0
        · subst hw0
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_cb hw,
            (hg_cb 0 hw).analyticOrderAt_eq_zero.mpr hg0]; simp
        · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg_cb w)
            (Real.log_nonneg ?_)
          rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hw0)]
          simpa [mem_closedBall, dist_zero_right] using hw
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw, Int.cast_zero, zero_mul]
    have hsupp : term.support.Finite :=
      ((MeromorphicOn.divisor g (closedBall 0 R)).finiteSupport (isCompact_closedBall 0 R)).subset
        fun w hw h0 ↦ hw (by dsimp only [term]; rw [h0, Int.cast_zero, zero_mul])
    let Ipos : ℕ → Set ℝ := fun j ↦
      Icc (((j - 1 : ℕ) : ℝ) * h) (((j - 1 : ℕ) : ℝ) * h + h')
    let Ineg : ℕ → Set ℝ := fun j ↦
      Icc (-(((j - 1 : ℕ) : ℝ) * h + h')) (-(((j - 1 : ℕ) : ℝ) * h))
    have hIpos_fin : ∀ j ∈ Finset.Icc 1 K, (Y ∩ Ipos j).Finite := fun j _ ↦ hY.finite_inter_Icc _ _
    have hIneg_fin : ∀ j ∈ Finset.Icc 1 K, (Y ∩ Ineg j).Finite := fun j _ ↦ hY.finite_inter_Icc _ _
    have hIpos_card : ∀ (j : ℕ) (hj : j ∈ Finset.Icc 1 K),
        minIntervalCard Y h' ≤ (hIpos_fin j hj).toFinset.card := fun j hj ↦ by
      rw [← Set.ncard_eq_toFinset_card _ (hIpos_fin j hj)]
      exact minIntervalCard_le_ncard Y h' (((j - 1 : ℕ) : ℝ) * h)
    have hIneg_card : ∀ (j : ℕ) (hj : j ∈ Finset.Icc 1 K),
        minIntervalCard Y h' ≤ (hIneg_fin j hj).toFinset.card := fun j hj ↦ by
        have hlen : (-(((j - 1 : ℕ) : ℝ) * h)) = (-(((j - 1 : ℕ) : ℝ) * h + h')) + h' := by ring
        rw [← Set.ncard_eq_toFinset_card _ (hIneg_fin j hj)]
        dsimp only [Ineg]; rw [hlen]
        exact minIntervalCard_le_ncard Y h' (-(((j - 1 : ℕ) : ℝ) * h + h'))
    let Spos : Finset ℝ := (Finset.Icc 1 K).biUnion fun j ↦
      if hj : j ∈ Finset.Icc 1 K then (hIpos_fin j hj).toFinset else ∅
    let Sneg : Finset ℝ := (Finset.Icc 1 K).biUnion fun j ↦
      if hj : j ∈ Finset.Icc 1 K then (hIneg_fin j hj).toFinset else ∅
    have hSpos_disj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ) fun j ↦
        if hj : j ∈ Finset.Icc 1 K then (hIpos_fin j hj).toFinset else ∅ := by
      intro j₁ hj₁ j₂ hj₂ hne
      have hj1_pos : 1 ≤ j₁ := (Finset.mem_Icc.mp hj₁).1
      have hj2_pos : 1 ≤ j₂ := (Finset.mem_Icc.mp hj₂).1
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro y hy₁ hy₂
      rw [dite_eq_left (Finset.mem_coe.mp hj₁),
        (hIpos_fin j₁ (Finset.mem_coe.mp hj₁)).mem_toFinset] at hy₁
      rw [dite_eq_left (Finset.mem_coe.mp hj₂),
        (hIpos_fin j₂ (Finset.mem_coe.mp hj₂)).mem_toFinset] at hy₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((j₁ : ℕ) : ℝ) ≤ ((j₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j₁ ≤ j₂ - 1)
        have hstep : (((j₁ - 1 : ℕ) : ℝ) * h + h') < (j₁ : ℝ) * h := by
          have : ((j₁ - 1 : ℕ) : ℝ) + 1 = (j₁ : ℝ) := by
            have : (j₁ - 1) + 1 = j₁ := by omega
            exact_mod_cast this
          nlinarith
        have hmul := mul_le_mul_of_nonneg_right hle hh.le
        linarith [hy₁.2.2, hy₂.2.1]
      · have hle : ((j₂ : ℕ) : ℝ) ≤ ((j₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j₂ ≤ j₁ - 1)
        have hstep : (((j₂ - 1 : ℕ) : ℝ) * h + h') < (j₂ : ℝ) * h := by
          have : ((j₂ - 1 : ℕ) : ℝ) + 1 = (j₂ : ℝ) := by
            have : (j₂ - 1) + 1 = j₂ := by omega
            exact_mod_cast this
          nlinarith
        have hmul := mul_le_mul_of_nonneg_right hle hh.le
        linarith [hy₂.2.2, hy₁.2.1]
    have hSneg_disj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ) fun j ↦
        if hj : j ∈ Finset.Icc 1 K then (hIneg_fin j hj).toFinset else ∅ := by
      intro j₁ hj₁ j₂ hj₂ hne
      have hj1_pos : 1 ≤ j₁ := (Finset.mem_Icc.mp hj₁).1
      have hj2_pos : 1 ≤ j₂ := (Finset.mem_Icc.mp hj₂).1
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro y hy₁ hy₂
      rw [dite_eq_left (Finset.mem_coe.mp hj₁),
        (hIneg_fin j₁ (Finset.mem_coe.mp hj₁)).mem_toFinset] at hy₁
      rw [dite_eq_left (Finset.mem_coe.mp hj₂),
        (hIneg_fin j₂ (Finset.mem_coe.mp hj₂)).mem_toFinset] at hy₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((j₁ : ℕ) : ℝ) ≤ ((j₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j₁ ≤ j₂ - 1)
        have hstep : (((j₁ - 1 : ℕ) : ℝ) * h + h') < (j₁ : ℝ) * h := by
          have : ((j₁ - 1 : ℕ) : ℝ) + 1 = (j₁ : ℝ) := by
            have : (j₁ - 1) + 1 = j₁ := by omega
            exact_mod_cast this
          nlinarith
        have hmul := mul_le_mul_of_nonneg_right hle hh.le
        linarith [hy₁.2.1, hy₂.2.2]
      · have hle : ((j₂ : ℕ) : ℝ) ≤ ((j₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j₂ ≤ j₁ - 1)
        have hstep : (((j₂ - 1 : ℕ) : ℝ) * h + h') < (j₂ : ℝ) * h := by
          have : ((j₂ - 1 : ℕ) : ℝ) + 1 = (j₂ : ℝ) := by
            have : (j₂ - 1) + 1 = j₂ := by omega
            exact_mod_cast this
          nlinarith
        have hmul := mul_le_mul_of_nonneg_right hle hh.le
        linarith [hy₂.2.1, hy₁.2.2]
    have hS_disj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]; intro y hy₁ hy₂
      obtain ⟨j₁, hj₁, hy₁'⟩ := Finset.mem_biUnion.mp hy₁
      obtain ⟨j₂, hj₂, hy₂'⟩ := Finset.mem_biUnion.mp hy₂
      rw [dite_eq_left hj₁, (hIpos_fin j₁ hj₁).mem_toFinset] at hy₁'
      rw [dite_eq_left hj₂, (hIneg_fin j₂ hj₂).mem_toFinset] at hy₂'
      have hy0 : y = 0 := by
        have h1 : 0 ≤ y := le_trans (by positivity) hy₁'.2.1
        have h2 : y ≤ 0 := le_trans hy₂'.2.2 (neg_nonpos.mpr (by positivity))
        linarith
      subst hy0; exact hg0 (by simpa using hzero 0 hy₁'.1)
    let Sall : Finset ℝ := Spos ∪ Sneg
    have hSall_prop : ∀ y ∈ Sall, y ∈ Y ∧ 0 < |y| ∧ |y| ≤ R := fun y hy ↦ by
      rcases Finset.mem_union.mp hy with hy₁ | hy₂
      · obtain ⟨j, hj, hy₁'⟩ := Finset.mem_biUnion.mp hy₁
        rw [dite_eq_left hj, (hIpos_fin j hj).mem_toFinset] at hy₁'
        have hy_ne : y ≠ 0 := fun h ↦ hg0 (by subst h; simpa using hzero 0 hy₁'.1)
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
        have hleR : (((j - 1 : ℕ) : ℝ) * h + h') ≤ R := by
          have hj_eq : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
            have : (j - 1) + 1 = j := by omega
            exact_mod_cast this
          have hjK' : (j : ℝ) ≤ (K : ℝ) + 1 := by
            have : j ≤ K + 1 := by omega
            exact_mod_cast this
          calc (((j - 1 : ℕ) : ℝ) * h + h') ≤ (((j - 1 : ℕ) : ℝ) + 1) * h := by linarith
            _ = (j : ℝ) * h := by rw [hj_eq]
            _ ≤ ((K : ℝ) + 1) * h := mul_le_mul_of_nonneg_right hjK' hh.le
            _ = R := by dsimp only [h]; field_simp [hK1pos.ne']
        have hj1_nn : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * h := by positivity
        refine ⟨hy₁'.1, abs_pos.mpr hy_ne, abs_le.mpr ⟨by linarith [hy₁'.2.1, hj1_nn],
          hy₁'.2.2.trans hleR⟩⟩
      · obtain ⟨j, hj, hy₂'⟩ := Finset.mem_biUnion.mp hy₂
        rw [dite_eq_left hj, (hIneg_fin j hj).mem_toFinset] at hy₂'
        have hy_ne : y ≠ 0 := fun h ↦ hg0 (by subst h; simpa using hzero 0 hy₂'.1)
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
        have hleR : (((j - 1 : ℕ) : ℝ) * h + h') ≤ R := by
          have hj_eq : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
            have : (j - 1) + 1 = j := by omega
            exact_mod_cast this
          have hjK' : (j : ℝ) ≤ (K : ℝ) + 1 := by
            have : j ≤ K + 1 := by omega
            exact_mod_cast this
          calc (((j - 1 : ℕ) : ℝ) * h + h') ≤ (((j - 1 : ℕ) : ℝ) + 1) * h := by linarith
            _ = (j : ℝ) * h := by rw [hj_eq]
            _ ≤ ((K : ℝ) + 1) * h := mul_le_mul_of_nonneg_right hjK' hh.le
            _ = R := by dsimp only [h]; field_simp [hK1pos.ne']
        have hj1_nn : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * h := by positivity
        refine ⟨hy₂'.1, abs_pos.mpr hy_ne, abs_le.mpr ⟨by linarith [hy₂'.2.1, hleR],
          by linarith [hy₂'.2.2, hj1_nn]⟩⟩
    have hsum_le_finsum : ∑ y ∈ Sall, Real.log (R / |y|) ≤ ∑ᶠ w, term w := by
      let U : Finset ℂ := hsupp.toFinset ∪ Sall.image (fun y : ℝ ↦ (y : ℂ))
      rw [finsum_eq_sum_of_support_subset _ (fun w hw ↦
        Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp.mem_toFinset.mpr hw)))]
      calc ∑ y ∈ Sall, Real.log (R / |y|)
          ≤ ∑ w ∈ Sall.image (fun y : ℝ ↦ (y : ℂ)), term w := by
            rw [Finset.sum_image (fun _ _ _ _ hab ↦ Complex.ofReal_injective hab)]
            refine Finset.sum_le_sum fun y hy ↦ ?_
            obtain ⟨hyY, hy_pos, hy_le⟩ := hSall_prop y hy
            have hy_cb : (y : ℂ) ∈ closedBall (0 : ℂ) R := by
              simpa [mem_closedBall, dist_zero_right] using hy_le
            have hdiv_ge : (1 : ℝ) ≤ MeromorphicOn.divisor g (closedBall 0 R) (y : ℂ) := by
              rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_cb hy_cb]
              have hntop : analyticOrderAt g (y : ℂ) ≠ ⊤ := fun htop ↦
                hg0 (hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
                  isPreconnected_univ (Set.mem_univ _) (analyticOrderAt_eq_top.mp htop)
                  (Set.mem_univ 0))
              obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hntop
              have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ by
                have hne0 : analyticOrderAt g (y : ℂ) ≠ 0 := by
                  rw [ne_eq, (hg_cb _ hy_cb).analyticOrderAt_eq_zero]
                  exact not_not.mpr (hzero y hyY)
                exact hne0 (by rw [← hm, hm0]; rfl)
              rw [← hm, ENat.map_natCast, WithTop.untop₀_coe, Int.cast_natCast]
              exact_mod_cast hm1
            have hlog_nn : 0 ≤ Real.log (R / |y|) := Real.log_nonneg ((one_le_div hy_pos).mpr hy_le)
            dsimp only [term]
            rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv]
            simpa using mul_le_mul_of_nonneg_right hdiv_ge hlog_nn
        _ ≤ ∑ w ∈ U, term w := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
            fun w _ _ ↦ hterm_nn w
    have hsum_low :
        2 * (minIntervalCard Y h' : ℝ) *
          ∑ j ∈ Finset.Icc 1 K, Real.log (((K : ℝ) + 1) / (j : ℝ)) ≤
          ∑ y ∈ Sall, Real.log (R / |y|) := by
      dsimp only [Sall]; rw [Finset.sum_union hS_disj]
      have hpos_sum : (minIntervalCard Y h' : ℝ) *
          ∑ j ∈ Finset.Icc 1 K, Real.log (((K : ℝ) + 1) / (j : ℝ)) ≤
            ∑ y ∈ Spos, Real.log (R / |y|) := by
        dsimp only [Spos]
        rw [Finset.sum_biUnion hSpos_disj, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [dite_eq_left hj]
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hj1
        have hterm_le : ∀ y ∈ (hIpos_fin j hj).toFinset,
            Real.log (((K : ℝ) + 1) / (j : ℝ)) ≤ Real.log (R / |y|) := fun y hy ↦ by
          rw [(hIpos_fin j hj).mem_toFinset] at hy
          have hy_mem : y ∈ Sall := Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨j, hj, by rw [dite_eq_left hj, (hIpos_fin j hj).mem_toFinset]; exact hy⟩)
          have hy_pos : 0 < |y| := (hSall_prop y hy_mem).2.1
          have hy_le : |y| ≤ (j : ℝ) * h := by
            have hj_eq : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
              have : (j - 1) + 1 = j := by omega
              exact_mod_cast this
            have h1 : (((j - 1 : ℕ) : ℝ) * h + h') ≤ (j : ℝ) * h := by
              calc (((j - 1 : ℕ) : ℝ) * h + h') ≤ (((j - 1 : ℕ) : ℝ) + 1) * h := by linarith
                _ = (j : ℝ) * h := by rw [hj_eq]
            have hj1_nn : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * h := by positivity
            exact abs_le.mpr ⟨by linarith [hy.2.1, hj1_nn], hy.2.2.trans h1⟩
          have hdiv_eq : R / ((j : ℝ) * h) = ((K : ℝ) + 1) / (j : ℝ) := by
            dsimp only [h]; field_simp [hK1pos.ne', hjpos.ne', hR.ne']
          rw [← hdiv_eq]
          exact Real.log_le_log (div_pos hR (by positivity))
            (div_le_div_of_nonneg_left hR.le hy_pos hy_le)
        calc (minIntervalCard Y h' : ℝ) * Real.log (((K : ℝ) + 1) / (j : ℝ))
            ≤ ((hIpos_fin j hj).toFinset.card : ℝ) * Real.log (((K : ℝ) + 1) / (j : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hIpos_card j hj)
                (Real.log_nonneg ((one_le_div hjpos).mpr (by
                  have : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
                  linarith)))
          _ = ∑ _ ∈ (hIpos_fin j hj).toFinset, Real.log (((K : ℝ) + 1) / (j : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ (hIpos_fin j hj).toFinset, Real.log (R / |y|) := Finset.sum_le_sum hterm_le
      have hneg_sum : (minIntervalCard Y h' : ℝ) *
          ∑ j ∈ Finset.Icc 1 K, Real.log (((K : ℝ) + 1) / (j : ℝ)) ≤
            ∑ y ∈ Sneg, Real.log (R / |y|) := by
        dsimp only [Sneg]
        rw [Finset.sum_biUnion hSneg_disj, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [dite_eq_left hj]
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hj1
        have hterm_le : ∀ y ∈ (hIneg_fin j hj).toFinset,
            Real.log (((K : ℝ) + 1) / (j : ℝ)) ≤ Real.log (R / |y|) := fun y hy ↦ by
          rw [(hIneg_fin j hj).mem_toFinset] at hy
          have hy_mem : y ∈ Sall := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨j, hj, by rw [dite_eq_left hj, (hIneg_fin j hj).mem_toFinset]; exact hy⟩)
          have hy_pos : 0 < |y| := (hSall_prop y hy_mem).2.1
          have hy_le : |y| ≤ (j : ℝ) * h := by
            have hj_eq : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
              have : (j - 1) + 1 = j := by omega
              exact_mod_cast this
            have h1 : (((j - 1 : ℕ) : ℝ) * h + h') ≤ (j : ℝ) * h := by
              calc (((j - 1 : ℕ) : ℝ) * h + h') ≤ (((j - 1 : ℕ) : ℝ) + 1) * h := by linarith
                _ = (j : ℝ) * h := by rw [hj_eq]
            have hj_nn : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * h := by positivity
            exact abs_le.mpr ⟨by linarith [hy.2.1], by linarith [hy.2.2, hj_nn]⟩
          have hdiv_eq : R / ((j : ℝ) * h) = ((K : ℝ) + 1) / (j : ℝ) := by
            dsimp only [h]; field_simp [hK1pos.ne', hjpos.ne', hR.ne']
          rw [← hdiv_eq]
          exact Real.log_le_log (div_pos hR (by positivity))
            (div_le_div_of_nonneg_left hR.le hy_pos hy_le)
        calc (minIntervalCard Y h' : ℝ) * Real.log (((K : ℝ) + 1) / (j : ℝ))
            ≤ ((hIneg_fin j hj).toFinset.card : ℝ) * Real.log (((K : ℝ) + 1) / (j : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hIneg_card j hj)
                (Real.log_nonneg ((one_le_div hjpos).mpr (by
                  have : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
                  linarith)))
          _ = ∑ _ ∈ (hIneg_fin j hj).toFinset, Real.log (((K : ℝ) + 1) / (j : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ (hIneg_fin j hj).toFinset, Real.log (R / |y|) := Finset.sum_le_sum hterm_le
      linarith
    have hsum_nat := sum_log_nat_div_ge hK
    have hmul_nat : 2 * (minIntervalCard Y h' : ℝ) * ((K : ℝ) - Real.log ((K : ℝ) + 1)) ≤
        2 * (minIntervalCard Y h' : ℝ) *
          ∑ j ∈ Finset.Icc 1 K, Real.log (((K : ℝ) + 1) / (j : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_nat (by positivity)
    have hcomb : 2 * (minIntervalCard Y h' : ℝ) * ((K : ℝ) - Real.log ((K : ℝ) + 1)) ≤
        4 * B * R - Real.log ‖g 0‖ := by
      linarith [hjensen, havg_le, hsum_le_finsum, hsum_low, hmul_nat]
    have h2R : 0 < 2 * R := by positivity
    have hdiv_comb := div_le_div_of_nonneg_right hcomb h2R.le
    have h_lhs_eq :
        (2 * (minIntervalCard Y h' : ℝ) * ((K : ℝ) - Real.log ((K : ℝ) + 1))) / (2 * R) =
          ((minIntervalCard Y h' : ℝ) / h') * cK := by
      dsimp only [h', cK]; field_simp [hR.ne', hK2pos.ne']
    have h_rhs_eq : (4 * B * R - Real.log ‖g 0‖) / (2 * R) =
        2 * B - Real.log ‖g 0‖ / (2 * R) := by
      field_simp [hR.ne']; ring
    linarith [hdiv_comb, h_lhs_eq, h_rhs_eq]
  by_contra hgt
  push Not at hgt
  let ε : ℝ := lowerUniformDensity Y - 2 * B
  have hε : 0 < ε := sub_pos.mpr hgt
  have hD_pos : 0 < lowerUniformDensity Y := by linarith
  let N : ℕ := Nat.ceil (5 * lowerUniformDensity Y / ε) + 2
  let K : ℕ := N ^ 2
  have hK : 1 ≤ K := Nat.one_le_pow 2 N (by omega)
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hK2_pos : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hsqrt : Real.sqrt ((K : ℝ) + 1) ≤ (N : ℝ) + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    dsimp only [K]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hlog_le : Real.log ((K : ℝ) + 1) ≤ 2 * (N : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hK1_pos)
    have h2 : Real.log ((K : ℝ) + 1) = 2 * Real.log (Real.sqrt ((K : ℝ) + 1)) := by
      have htwo : (2 : ℝ) * Real.log (Real.sqrt ((K : ℝ) + 1)) =
          ((2 : ℕ) : ℝ) * Real.log (Real.sqrt ((K : ℝ) + 1)) := by norm_num
      rw [htwo, ← Real.log_pow, Real.sq_sqrt hK1_pos.le]
    linarith
  have h1_sub : 1 - (2 + 2 * (N : ℝ)) / ((K : ℝ) + 2) ≤
      ((K : ℝ) - Real.log ((K : ℝ) + 1)) / ((K : ℝ) + 2) := by
    have hnum : ((K : ℝ) + 2) - (2 + 2 * (N : ℝ)) ≤ (K : ℝ) - Real.log ((K : ℝ) + 1) := by linarith
    calc 1 - (2 + 2 * (N : ℝ)) / ((K : ℝ) + 2)
        = (((K : ℝ) + 2) - (2 + 2 * (N : ℝ))) / ((K : ℝ) + 2) := by field_simp [hK2_pos.ne']
      _ ≤ ((K : ℝ) - Real.log ((K : ℝ) + 1)) / ((K : ℝ) + 2) :=
          div_le_div_of_nonneg_right hnum hK2_pos.le
  have hN_ge : 5 * lowerUniformDensity Y / ε + 2 ≤ (N : ℝ) := by
    dsimp only [N]
    push_cast
    linarith [Nat.le_ceil (5 * lowerUniformDensity Y / ε)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsmall : lowerUniformDensity Y * ((2 + 2 * (N : ℝ)) / ((K : ℝ) + 2)) < ε := by
    have h0_nn : 0 ≤ 5 * lowerUniformDensity Y / ε := by positivity
    have h1 : 2 + 2 * (N : ℝ) ≤ 4 * (N : ℝ) := by linarith
    have h2 : (N : ℝ) ^ 2 ≤ (K : ℝ) + 2 := by dsimp only [K]; push_cast; linarith
    have h3 : (2 + 2 * (N : ℝ)) / ((K : ℝ) + 2) ≤ 4 / (N : ℝ) := by
      rw [div_le_div_iff₀ hK2_pos hN_pos]
      nlinarith
    have h4 : lowerUniformDensity Y * (4 / (N : ℝ)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hN_pos, mul_comm ε, ← div_lt_iff₀ hε]
      have hcomm : lowerUniformDensity Y * 4 / ε = 4 * (lowerUniformDensity Y / ε) := by ring
      have h5 : 5 * lowerUniformDensity Y / ε = 5 * (lowerUniformDensity Y / ε) :=
        mul_div_assoc 5 _ _
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h3 hD_pos.le) h4
  have hbound := hK_bound K hK
  have hmul_le := mul_le_mul_of_nonneg_left h1_sub hD_pos.le
  rw [mul_sub, mul_one] at hmul_le
  linarith [hbound, hmul_le, hsmall]

end JensenDensityBound

/-! ### 3. Beurling Sampling Sufficiency (`2 * B < lowerUniformDensity X`) -/

section BeurlingSufficiency

private lemma exists_entire_vanishing_translate_limit {B_ub δ : ℝ} (hB_ub : 0 < B_ub)
    {X : Set ℝ} (hδ : Metric.IsUniformlyDiscreteWith δ X)
    (Gn : ℕ → ℂ → ℂ) (xn : ℕ → ℝ)
    (hGn_diff : ∀ n : ℕ, Differentiable ℂ (Gn n))
    (hGn_bd : ∀ (n : ℕ) (z : ℂ), ‖Gn n z‖ ≤ Real.exp (2 * Real.pi * B_ub * |z.im|))
    (hGn_zero : ∀ n : ℕ, ‖Gn n 0‖ = 1)
    (hGn_small : ∀ (n : ℕ), ∀ y ∈ (fun u : ℝ ↦ u - xn n) '' X, ‖Gn n (y : ℂ)‖ ≤ ((n : ℝ) + 1)⁻¹) :
    ∃ (g : ℂ → ℂ) (Y : Set ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Differentiable ℂ g ∧
      (∀ z : ℂ, Tendsto (fun n ↦ Gn (φ n) z) atTop (𝓝 (g z))) ∧
      g 0 ≠ 0 ∧
      ‖g 0‖ = 1 ∧
      Metric.IsUniformlyDiscreteWith δ Y ∧
      (∀ y ∈ Y, g (y : ℂ) = 0) ∧
      lowerUniformDensity X ≤ lowerUniformDensity Y ∧
      (∀ (m : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
        ∀ x ∈ ((fun u : ℝ ↦ u - xn (φ n)) '' X) ∩ Icc (-(m : ℝ)) (m : ℝ),
          ∃ y ∈ Y, |x - y| < ε) := by
  have hGn_lb : TauCeti.IsLocallyBoundedOn Gn Set.univ :=
    TauCeti.isLocallyBoundedOn_def.mpr fun K _ hK ↦ by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      refine ⟨Real.exp (2 * Real.pi * B_ub * max 0 R), fun n z hz ↦ (hGn_bd n z).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))⟩
      have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hz
      exact (Complex.abs_im_le_norm z).trans (hzR.trans (le_max_right _ _))
  obtain ⟨φ₁, g, hφ₁, hg_diffOn, hg_unif⟩ :=
    TauCeti.montel isOpen_univ (fun n ↦ (hGn_diff n).differentiableOn) hGn_lb
  let Xn : ℕ → Set ℝ := fun n ↦ (fun u : ℝ ↦ u - xn n) '' X
  have hXn_ud : ∀ n : ℕ, Metric.IsUniformlyDiscreteWith δ (Xn n) := fun n ↦ by
    refine ⟨hδ.1, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    have huv : u ≠ v := fun h ↦ hne (congrArg (fun w ↦ w - xn n) h)
    simpa [Real.dist_eq, sub_sub_sub_cancel_right] using hδ.2 hu hv huv
  let M : ℕ → ℕ := fun m ↦ Nat.floor (2 * (m : ℝ) / δ) + 1
  have hcard_le_M :
      ∀ (n m : ℕ), ((hXn_ud n).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).toFinset.card ≤ M m :=
    fun n m ↦ by
      have h1 := (hXn_ud n).ncard_inter_Icc_le (a := -(m : ℝ)) (b := (m : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) m])
      rw [Set.ncard_eq_toFinset_card _ ((hXn_ud n).finite_inter_Icc _ _)] at h1
      have h2 : (m : ℝ) - -(m : ℝ) = 2 * (m : ℝ) := by ring
      rw [h2] at h1
      exact Nat.le_of_lt_succ (by
        have hlt : (((hXn_ud n).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).toFinset.card : ℝ) <
            ((M m : ℕ) : ℝ) + 1 := by
          dsimp only [M]; push_cast; linarith [Nat.lt_floor_add_one (2 * (m : ℝ) / δ)]
        exact_mod_cast hlt)
  let zeroBox : ∀ m : ℕ, Icc (-(m : ℝ)) (m : ℝ) := fun m ↦
    ⟨0, by constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]⟩
  let encode : ℕ → ∀ m : ℕ, Fin (M m + 1) × (Fin (M m + 1) → Icc (-(m : ℝ)) (m : ℝ)) :=
    fun n m ↦
      let S := ((hXn_ud (φ₁ n)).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).toFinset
      let hk : S.card < M m + 1 := Nat.lt_succ_of_le (hcard_le_M (φ₁ n) m)
      let emb := S.orderEmbOfFin rfl
      ⟨⟨S.card, hk⟩, fun j ↦
        if hj : j.val < S.card then
          ⟨emb ⟨j.val, hj⟩, ((((hXn_ud (φ₁ n)).finite_inter_Icc _ _).mem_toFinset.mp
            (Finset.orderEmbOfFin_mem S rfl ⟨j.val, hj⟩))).2⟩
        else zeroBox m⟩
  let Kprod : Set (∀ m : ℕ, Fin (M m + 1) × (Fin (M m + 1) → Icc (-(m : ℝ)) (m : ℝ))) :=
    Set.univ.pi fun m ↦ Set.univ ×ˢ (Set.univ.pi fun _ ↦ Set.univ)
  have hKprod_cpt : IsCompact Kprod :=
    isCompact_univ_pi fun _ ↦ isCompact_univ.prod (isCompact_univ_pi fun _ ↦ isCompact_univ)
  obtain ⟨lim, -, φ₂, hφ₂, hlim_tendsto⟩ :=
    hKprod_cpt.tendsto_subseq (x := encode) (fun _ _ _ ↦ ⟨trivial, fun _ _ ↦ trivial⟩)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁.comp hφ₂
  have hg_diff : Differentiable ℂ g := differentiableOn_univ.mp hg_diffOn
  have hg_unif_sub : TendstoLocallyUniformlyOn (fun n ↦ Gn (φ n)) g atTop Set.univ :=
    fun u hu x hx ↦ let ⟨t, ht, h⟩ := hg_unif u hu x hx; ⟨t, ht, hφ₂.tendsto_atTop.eventually h⟩
  have hg_pt : ∀ z : ℂ, Tendsto (fun n ↦ Gn (φ n) z) atTop (𝓝 (g z)) := fun z ↦
    hg_unif_sub.tendsto_at (Set.mem_univ z)
  have hcard_ev : ∀ m : ℕ, ∀ᶠ n in atTop,
      ((hXn_ud (φ n)).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).toFinset.card = (lim m).1.val :=
          fun m ↦ by
    have ht1 : Tendsto (fun n ↦ (encode (φ₂ n) m).1) atTop (𝓝 (lim m).1) :=
      continuous_fst.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hlim_tendsto) m)
    filter_upwards [ht1.eventually ((isOpen_discrete {(lim m).1}).mem_nhds rfl)] with n hn
    exact congrArg Fin.val (Set.mem_singleton_iff.mp hn)
  have hval_tendsto : ∀ (m : ℕ) (j : Fin (M m + 1)),
      Tendsto (fun n ↦ ((encode (φ₂ n) m).2 j : ℝ)) atTop (𝓝 ((lim m).2 j : ℝ)) := fun m j ↦ by
    have ht1 : Tendsto (fun n ↦ (encode (φ₂ n) m).2 j) atTop (𝓝 ((lim m).2 j)) :=
      (continuous_apply j).continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hlim_tendsto) m))
    exact continuous_subtypeVal.continuousAt.tendsto.comp ht1
  let Y : Set ℝ :=
    {y : ℝ | ∃ (m : ℕ) (j : Fin (M m + 1)), j.val < (lim m).1.val ∧ ((lim m).2 j : ℝ) = y}
  have hY_approx : ∀ y ∈ Y, ∃ (m : ℕ) (j : Fin (M m + 1)),
      j.val < (lim m).1.val ∧ ((lim m).2 j : ℝ) = y ∧
      ∀ᶠ n in atTop, ((encode (φ₂ n) m).2 j : ℝ) ∈ Xn (φ n) := by
    rintro y ⟨m, j, hj, rfl⟩
    refine ⟨m, j, hj, rfl, ?_⟩
    filter_upwards [hcard_ev m] with n hn
    dsimp only [encode, φ]
    rw [dite_eq_left (hn.symm ▸ hj)]
    exact (((hXn_ud (φ₁ (φ₂ n))).finite_inter_Icc _ _).mem_toFinset.mp
      (Finset.orderEmbOfFin_mem _ rfl _)).1
  have hY_ud : Metric.IsUniformlyDiscreteWith δ Y := by
    refine ⟨hδ.1, fun y₁ hy₁ y₂ hy₂ hne ↦ ?_⟩
    obtain ⟨m₁, j₁, hj₁, rfl, hex₁⟩ := hY_approx y₁ hy₁
    obtain ⟨m₂, j₂, hj₂, rfl, hex₂⟩ := hY_approx y₂ hy₂
    have ht1 := hval_tendsto m₁ j₁
    have ht2 := hval_tendsto m₂ j₂
    have hneq_ev : ∀ᶠ n in atTop,
        ((encode (φ₂ n) m₁).2 j₁ : ℝ) ≠ ((encode (φ₂ n) m₂).2 j₂ : ℝ) := by
      have hpos : 0 < dist ((lim m₁).2 j₁ : ℝ) ((lim m₂).2 j₂ : ℝ) := dist_pos.mpr hne
      filter_upwards [Metric.tendsto_nhds.mp ht1 _ (half_pos hpos),
        Metric.tendsto_nhds.mp ht2 _ (half_pos hpos)] with n h1 h2 heq
      have htri :=
        dist_triangle ((lim m₁).2 j₁ : ℝ) ((encode (φ₂ n) m₁).2 j₁ : ℝ) ((lim m₂).2 j₂ : ℝ)
      rw [heq] at h1 htri
      rw [dist_comm] at h1
      linarith
    have hsep_ev : ∀ᶠ n in atTop,
        δ ≤ dist ((encode (φ₂ n) m₁).2 j₁ : ℝ) ((encode (φ₂ n) m₂).2 j₂ : ℝ) := by
      filter_upwards [hex₁, hex₂, hneq_ev] with n h1 h2 hne'
      exact (hXn_ud (φ n)).2 h1 h2 hne'
    exact ge_of_tendsto (ht1.dist ht2) hsep_ev
  have hg_vanish : ∀ y ∈ Y, g (y : ℂ) = 0 := fun y hy ↦ by
    obtain ⟨m, j, _, rfl, hex⟩ := hY_approx y hy
    have hw_c : Tendsto (fun n ↦ (((encode (φ₂ n) m).2 j : ℝ) : ℂ)) atTop
        (𝓝 (((lim m).2 j : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hval_tendsto m j)
    have hunif_cb : TendstoUniformlyOn (fun n ↦ Gn (φ n)) g atTop
        (closedBall (((lim m).2 j : ℝ) : ℂ) 1) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hg_unif_sub _
        (Set.subset_univ _) (isCompact_closedBall _ 1)
    have hcomp : Tendsto (fun n ↦ Gn (φ n) (((encode (φ₂ n) m).2 j : ℝ) : ℂ)) atTop
        (𝓝 (g (((lim m).2 j : ℝ) : ℂ))) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have h1 : ∀ᶠ n in atTop, ∀ z ∈ closedBall (((lim m).2 j : ℝ) : ℂ) 1,
          ‖Gn (φ n) z - g z‖ < ε / 2 := by
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_cb (ε / 2) (half_pos hε)] with
          n hn z hz
        simpa [dist_eq_norm, norm_sub_rev] using hn z hz
      have h2 := Metric.tendsto_nhds.mp (hg_diff.continuous.continuousAt.tendsto.comp hw_c)
        (ε / 2) (half_pos hε)
      filter_upwards [hw_c.eventually (closedBall_mem_nhds _ zero_lt_one), h1, h2] with
        n hnb h1n h2n
      rw [dist_eq_norm] at h2n ⊢
      calc ‖Gn (φ n) (((encode (φ₂ n) m).2 j : ℝ) : ℂ) - g (((lim m).2 j : ℝ) : ℂ)‖
          = ‖(Gn (φ n) (((encode (φ₂ n) m).2 j : ℝ) : ℂ) - g (((encode (φ₂ n) m).2 j : ℝ) : ℂ)) +
              (g (((encode (φ₂ n) m).2 j : ℝ) : ℂ) - g (((lim m).2 j : ℝ) : ℂ))‖ := by ring_nf
        _ ≤ ‖Gn (φ n) (((encode (φ₂ n) m).2 j : ℝ) : ℂ) - g (((encode (φ₂ n) m).2 j : ℝ) : ℂ)‖ +
            ‖g (((encode (φ₂ n) m).2 j : ℝ) : ℂ) - g (((lim m).2 j : ℝ) : ℂ)‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add (h1n _ hnb) h2n
        _ = ε := add_halves ε
    have hto0 : Tendsto (fun n ↦ ‖Gn (φ n) (((encode (φ₂ n) m).2 j : ℝ) : ℂ)‖) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        (.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hex] with n hn
      exact (hGn_small (φ n) _ hn).trans (by
        have : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ_mono.id_le n
        dsimp only [Function.comp_apply]
        gcongr)
    exact norm_eq_zero.mp (tendsto_nhds_unique hcomp.norm hto0)
  have hg0_norm : ‖g 0‖ = 1 := by
    have hlim0 := (hg_pt 0).norm
    have hconst : (fun n ↦ ‖Gn (φ n) 0‖) = fun _ ↦ (1 : ℝ) := funext fun n ↦ hGn_zero (φ n)
    rw [hconst] at hlim0
    exact (tendsto_const_nhds_iff.mp hlim0).symm
  have hg0 : g 0 ≠ 0 := fun h0 ↦ by simp [h0] at hg0_norm
  have hY_count : ∀ (t r : ℝ), 0 < r → minIntervalCard X r ≤ (Y ∩ Icc t (t + r)).ncard := by
    intro t r hr
    let m : ℕ := Nat.ceil (|t| + r) + 1
    have hm_gt : |t| + r < (m : ℝ) := by
      dsimp only [m]; push_cast; linarith [Nat.le_ceil (|t| + r)]
    have hbox_sub : Icc t (t + r) ⊆ Icc (-(m : ℝ)) (m : ℝ) := fun x ⟨hlo, hhi⟩ ↦ by
      have ht_lo : -(m : ℝ) ≤ t := by
        have := neg_abs_le t; linarith [abs_nonneg r]
      have ht_hi : t + r ≤ (m : ℝ) := by
        have := le_abs_self t; linarith
      exact ⟨by linarith, by linarith⟩
    let J : Finset (Fin (M m + 1)) := Finset.univ.filter fun j ↦
      j.val < (lim m).1.val ∧ ((lim m).2 j : ℝ) ∈ Icc t (t + r)
    have hinj : Set.InjOn (fun j : Fin (M m + 1) ↦ ((lim m).2 j : ℝ)) J := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      have hne_val : ((lim m).2 j₁ : ℝ) ≠ ((lim m).2 j₂ : ℝ) := fun h ↦ by
        have hsep_ev : ∀ᶠ n in atTop,
            δ ≤ |((encode (φ₂ n) m).2 j₁ : ℝ) - ((encode (φ₂ n) m).2 j₂ : ℝ)| := by
          filter_upwards [hcard_ev m] with n hn
          have hj₁' : j₁.val < ((hXn_ud (φ n)).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).toFinset.card :=
            hn.symm ▸ (Finset.mem_filter.mp hj₁).2.1
          have hj₂' : j₂.val < ((hXn_ud (φ n)).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).toFinset.card :=
            hn.symm ▸ (Finset.mem_filter.mp hj₂).2.1
          dsimp only [encode, φ]
          rw [dite_eq_left hj₁', dite_eq_left hj₂']
          have hmem₁ := (((hXn_ud (φ₁ (φ₂ n))).finite_inter_Icc _ _).mem_toFinset.mp
            (Finset.orderEmbOfFin_mem _ rfl ⟨j₁.val, hj₁'⟩)).1
          have hmem₂ := (((hXn_ud (φ₁ (φ₂ n))).finite_inter_Icc _ _).mem_toFinset.mp
            (Finset.orderEmbOfFin_mem _ rfl ⟨j₂.val, hj₂'⟩)).1
          have hne_emb :
              (((hXn_ud (φ₁ (φ₂ n))).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).toFinset.orderEmbOfFin rfl
                ⟨j₁.val, hj₁'⟩ : ℝ) ≠
              (((hXn_ud (φ₁ (φ₂ n))).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).toFinset.orderEmbOfFin rfl
                ⟨j₂.val, hj₂'⟩ : ℝ) := fun h_emb ↦ by
            let emb₀ :=
              ((hXn_ud (φ₁ (φ₂ n))).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).toFinset.orderEmbOfFin rfl
            injection emb₀.injective h_emb with hval; exact hne (Fin.ext hval)
          simpa [Real.dist_eq] using (hXn_ud (φ₁ (φ₂ n))).2 hmem₁ hmem₂ hne_emb
        have hlim_sep : δ ≤ |((lim m).2 j₁ : ℝ) - ((lim m).2 j₂ : ℝ)| :=
          ge_of_tendsto ((hval_tendsto m j₁).sub (hval_tendsto m j₂)).abs hsep_ev
        rw [h, sub_self, abs_zero] at hlim_sep
        linarith [hδ.1]
      exact hne_val heq
    have hmaps : Set.MapsTo (fun j : Fin (M m + 1) ↦ ((lim m).2 j : ℝ)) J (Y ∩ Icc t (t + r)) :=
      fun j hj ↦ ⟨⟨m, j, (Finset.mem_filter.mp hj).2.1, rfl⟩, (Finset.mem_filter.mp hj).2.2⟩
    have hJ_le : J.card ≤ (Y ∩ Icc t (t + r)).ncard := by
      rw [← Set.ncard_coe_finset, ← hinj.ncard_image]
      exact Set.ncard_le_ncard hmaps.image_subset (hY_ud.finite_inter_Icc t (t + r))
    have hmin_le_J : minIntervalCard X r ≤ J.card := by
      have hev_notMem : ∀ j : Fin (M m + 1),
          ∀ᶠ n in atTop, j ∉ J → j.val < (lim m).1.val →
            ((encode (φ₂ n) m).2 j : ℝ) ∉ Icc t (t + r) := fun j ↦ by
        by_cases hjJ : j ∈ J
        · exact Eventually.of_forall fun _ h _ ↦ absurd hjJ h
        · by_cases hj_lt : j.val < (lim m).1.val
          · have hnot : ((lim m).2 j : ℝ) ∉ Icc t (t + r) := fun hmem ↦
              hjJ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt, hmem⟩)
            exact ((hval_tendsto m j).eventually (isClosed_Icc.isOpen_compl.mem_nhds hnot)).mono
              fun _ hn _ _ ↦ hn
          · exact Eventually.of_forall fun _ _ hlt ↦ absurd hlt hj_lt
      have hev_all : ∀ᶠ n in atTop,
          ((hXn_ud (φ n)).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).toFinset.card = (lim m).1.val ∧
          ∀ j : Fin (M m + 1), j ∉ J → j.val < (lim m).1.val →
            ((encode (φ₂ n) m).2 j : ℝ) ∉ Icc t (t + r) :=
        (hcard_ev m).and (Filter.eventually_all.mpr fun j : Fin (M m + 1) ↦ hev_notMem j)
      obtain ⟨n, hn_card, hn_notMem⟩ := hev_all.exists
      let Sn := ((hXn_ud (φ n)).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).toFinset
      let iso := Sn.orderIsoOfFin hn_card
      let idxOf : ℝ → Fin (M m + 1) := fun x ↦
        if hx : x ∈ Sn then
          ⟨(iso.symm ⟨x, hx⟩).val, (iso.symm ⟨x, hx⟩).isLt.trans (lim m).1.isLt⟩
        else ⟨0, Nat.zero_lt_succ _⟩
      have hmaps_idx : Set.MapsTo idxOf (Xn (φ n) ∩ Icc t (t + r)) (J : Set (Fin (M m + 1))) := by
        intro x ⟨hxX, hxt⟩
        have hxSn : x ∈ Sn :=
          ((hXn_ud (φ n)).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).mem_toFinset.mpr
            ⟨hxX, hbox_sub hxt⟩
        have hj_lt : (idxOf x).val < (lim m).1.val := by
          dsimp only [idxOf]; rw [dite_eq_left hxSn]; exact (iso.symm ⟨x, hxSn⟩).isLt
        have hval_eq : ((encode (φ₂ n) m).2 (idxOf x) : ℝ) = x := by
          have hj_card : (idxOf x).val <
              ((hXn_ud (φ₁ (φ₂ n))).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).toFinset.card :=
            hn_card.symm ▸ hj_lt
          dsimp only [encode, φ]
          rw [dite_eq_left hj_card]
          have hfin_eq : (⟨(idxOf x).val, hj_lt⟩ : Fin (lim m).1.val) = iso.symm ⟨x, hxSn⟩ := by
            ext; dsimp only [idxOf]; rw [dite_eq_left hxSn]
          have h1 := congrArg (fun k : Fin (lim m).1.val ↦ (iso k : ℝ)) hfin_eq
          exact h1.trans (congrArg Subtype.val (iso.apply_symm_apply ⟨x, hxSn⟩))
        by_contra hjJ
        exact hn_notMem (idxOf x) hjJ hj_lt (hval_eq.symm ▸ hxt)
      have hinj_idx : Set.InjOn idxOf (Xn (φ n) ∩ Icc t (t + r)) := by
        intro x₁ hx₁ x₂ hx₂ heq
        have hxSn₁ : x₁ ∈ Sn :=
          ((hXn_ud (φ n)).finite_inter_Icc _ _).mem_toFinset.mpr ⟨hx₁.1, hbox_sub hx₁.2⟩
        have hxSn₂ : x₂ ∈ Sn :=
          ((hXn_ud (φ n)).finite_inter_Icc _ _).mem_toFinset.mpr ⟨hx₂.1, hbox_sub hx₂.2⟩
        have h1 : (iso.symm ⟨x₁, hxSn₁⟩).val = (iso.symm ⟨x₂, hxSn₂⟩).val := by
          have hval := congrArg Fin.val heq
          dsimp only [idxOf] at hval
          rw [dite_eq_left hxSn₁, dite_eq_left hxSn₂] at hval
          exact hval
        exact congrArg Subtype.val (iso.symm.injective (Fin.ext h1))
      have hcard_le : (Xn (φ n) ∩ Icc t (t + r)).ncard ≤ J.card := by
        rw [← Set.ncard_coe_finset, ← hinj_idx.ncard_image]
        exact Set.ncard_le_ncard hmaps_idx.image_subset (Finset.finite_toSet J)
      have hmin_eq : minIntervalCard (Xn (φ n)) r = minIntervalCard X r := by
        have hXn_eq : Xn (φ n) = (fun u : ℝ ↦ u + (-xn (φ n))) '' X := by
          ext u; simp [Xn, sub_eq_add_neg]
        rw [hXn_eq, minIntervalCard_image_add_right]
      exact hmin_eq ▸ (minIntervalCard_le_ncard (Xn (φ n)) r t).trans hcard_le
    exact hmin_le_J.trans hJ_le
  have hD_le_Y : lowerUniformDensity X ≤ lowerUniformDensity Y := by
    refine le_of_tendsto_of_tendsto (tendsto_minIntervalCard_div ⟨δ, hδ⟩)
      (tendsto_minIntervalCard_div hY_ud.isUniformlyDiscrete) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hcount_le : minIntervalCard X r ≤ minIntervalCard Y r :=
      le_csInf (Set.univ_nonempty.image _) (by rintro _ ⟨t, -, rfl⟩; exact hY_count t r hr)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount_le) hr.le
  refine ⟨g, Y, φ, hφ_mono, hg_diff, hg_pt, hg0, hg0_norm, hY_ud, hg_vanish, hD_le_Y, ?_⟩
  intro m ε hε
  filter_upwards [hcard_ev m, Filter.eventually_all.mpr fun j : Fin (M m + 1) ↦
    Metric.tendsto_nhds.mp (hval_tendsto m j) ε hε] with n hn_card hj_close
  intro x ⟨hxX, hxt⟩
  let Sn := ((hXn_ud (φ n)).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).toFinset
  have hxSn : x ∈ Sn :=
    ((hXn_ud (φ n)).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).mem_toFinset.mpr ⟨hxX, hxt⟩
  let iso := Sn.orderIsoOfFin hn_card
  let k : Fin (lim m).1.val := iso.symm ⟨x, hxSn⟩
  let j : Fin (M m + 1) := ⟨k.val, k.isLt.trans (lim m).1.isLt⟩
  refine ⟨((lim m).2 j : ℝ), ⟨m, j, k.isLt, rfl⟩, ?_⟩
  have hj_card : j.val < ((hXn_ud (φ₁ (φ₂ n))).finite_inter_Icc (-(m : ℝ)) (m : ℝ)).toFinset.card :=
    hn_card.symm ▸ k.isLt
  have hval_eq : ((encode (φ₂ n) m).2 j : ℝ) = x := by
    dsimp only [encode, φ]; rw [dite_eq_left hj_card]
    have hfin_eq : (⟨j.val, k.isLt⟩ : Fin (lim m).1.val) = k := by ext; rfl
    have h1 := congrArg (fun idx : Fin (lim m).1.val ↦ (iso idx : ℝ)) hfin_eq
    exact h1.trans (congrArg Subtype.val (iso.apply_symm_apply ⟨x, hxSn⟩))
  rw [← hval_eq, ← Real.dist_eq]; exact hj_close j

private lemma exists_forall_norm_le_of_tendsto_zero {F : ℝ → ℂ} (hF_cont : Continuous F)
    (htend : Tendsto F (cocompact ℝ) (𝓝 0)) :
    ∃ x₀ : ℝ, ∀ t : ℝ, ‖F t‖ ≤ ‖F x₀‖ := by
  have htend_norm : Tendsto (fun t : ℝ ↦ ‖F t‖) (cocompact ℝ) (𝓝 (0 : ℝ)) := by
    simpa using htend.norm
  by_cases h0 : F 0 = 0
  · by_cases hall : ∀ t : ℝ, F t = 0
    · exact ⟨0, fun t ↦ by simp [hall t]⟩
    · push Not at hall
      obtain ⟨t₁, ht₁⟩ := hall
      have hpos : 0 < ‖F t₁‖ := norm_pos_iff.mpr ht₁
      have hev := htend_norm.eventually (Iio_mem_nhds (half_pos hpos))
      rw [Filter.eventually_iff, Filter.mem_cocompact] at hev
      obtain ⟨K, hK_cpt, hK_out⟩ := hev
      obtain ⟨R, hR⟩ := (hK_cpt.insert t₁).isBounded.subset_closedBall (0 : ℝ)
      let R' : ℝ := max R 0
      obtain ⟨x₀, -, hx₀_max⟩ := (isCompact_Icc (a := -R') (b := R')).exists_isMaxOn
        ⟨0, by simp [R']⟩ hF_cont.norm.continuousOn
      refine ⟨x₀, fun t ↦ ?_⟩
      by_cases ht_mem : t ∈ Icc (-R') R'
      · exact hx₀_max ht_mem
      · have ht_notK : t ∉ K := fun htK ↦ by
          have h1 : |t| ≤ R := by
            simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR (Or.inr htK)
          exact ht_mem (abs_le.mp (h1.trans (le_max_left R 0)))
        have ht₁_mem : t₁ ∈ Icc (-R') R' := by
          have h1 : |t₁| ≤ R := by
            simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR (Or.inl rfl)
          exact abs_le.mp (h1.trans (le_max_left R 0))
        have hlt1 : ‖F t‖ < ‖F t₁‖ / 2 := hK_out ht_notK
        have hnn : 0 ≤ ‖F t₁‖ := norm_nonneg _
        have hlt : ‖F t‖ ≤ ‖F t₁‖ := by linarith
        exact hlt.trans (hx₀_max ht₁_mem)
  · have hpos : 0 < ‖F 0‖ := norm_pos_iff.mpr h0
    have hev := htend_norm.eventually (Iio_mem_nhds (half_pos hpos))
    rw [Filter.eventually_iff, Filter.mem_cocompact] at hev
    obtain ⟨K, hK_cpt, hK_out⟩ := hev
    obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℝ)
    let R' : ℝ := max R 0
    obtain ⟨x₀, -, hx₀_max⟩ := (isCompact_Icc (a := -R') (b := R')).exists_isMaxOn
      ⟨0, by simp [R']⟩ hF_cont.norm.continuousOn
    refine ⟨x₀, fun t ↦ ?_⟩
    by_cases ht_mem : t ∈ Icc (-R') R'
    · exact hx₀_max ht_mem
    · have ht_notK : t ∉ K := fun htK ↦ by
        have h1 : |t| ≤ R := by
          simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR htK
        exact ht_mem (abs_le.mp (h1.trans (le_max_left R 0)))
      have h0_mem : (0 : ℝ) ∈ Icc (-R') R' := by simp [R']
      have hlt1 : ‖F t‖ < ‖F 0‖ / 2 := hK_out ht_notK
      have hnn : 0 ≤ ‖F 0‖ := norm_nonneg _
      have hlt : ‖F t‖ ≤ ‖F 0‖ := by linarith
      exact hlt.trans (hx₀_max h0_mem)

private lemma exists_normalized_translate_of_witness {B C_inv : ℝ} (hC_inv : 0 < C_inv)
    {X : Set ℝ} {f : TemperedDistribution ℝ ℂ} {t₀ : ℝ}
    (ht₀ : C_inv * sSup ((fun x : ℝ ↦ ‖paleyWienerRep B 1 f (x : ℂ)‖) '' X) <
      ‖paleyWienerRep B 1 f (t₀ : ℂ)‖) :
    ∃ (G : ℂ → ℂ) (x₀ : ℝ),
      Differentiable ℂ G ∧
      (∀ z : ℂ, ‖G z‖ ≤ Real.exp (2 * Real.pi * B * |z.im|)) ∧
      ‖G 0‖ = 1 ∧
      ∀ y ∈ (fun u : ℝ ↦ u - x₀) '' X, ‖G (y : ℂ)‖ ≤ C_inv⁻¹ := by
  let F_real : ℝ → ℂ := fun t ↦ paleyWienerRep B 1 f (t : ℂ)
  have hF_cont : Continuous F_real :=
    (differentiable_paleyWienerRep B 1 f).continuous.comp Complex.continuous_ofReal
  obtain ⟨x₀, hM_max⟩ := exists_forall_norm_le_of_tendsto_zero hF_cont
    (tendsto_paleyWienerRep_cocompact B 1 f)
  obtain ⟨C, _, hC⟩ := norm_paleyWienerRep_le B 1 f
  have hsup_nn : 0 ≤ sSup ((fun x : ℝ ↦ ‖F_real x‖) '' X) := by
    rcases X.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
    · simp
    · exact (norm_nonneg (F_real x₁)).trans
        (le_csSup ⟨C, by rintro _ ⟨u, _, rfl⟩; simpa using hC (u : ℂ)⟩ ⟨x₁, hx₁, rfl⟩)
  have hM_pos : 0 < ‖F_real x₀‖ :=
    lt_of_le_of_lt (mul_nonneg hC_inv.le hsup_nn) (lt_of_lt_of_le ht₀ (hM_max t₀))
  set M : ℝ := ‖F_real x₀‖
  have hM_gt : C_inv * sSup ((fun x : ℝ ↦ ‖F_real x‖) '' X) < M := lt_of_lt_of_le ht₀ (hM_max t₀)
  let g : ℂ → ℂ := fun z ↦ (M : ℂ)⁻¹ * paleyWienerRep B 1 f (z + (x₀ : ℂ))
  have hg_diff : Differentiable ℂ g :=
    ((differentiable_paleyWienerRep B 1 f).comp (differentiable_id.add_const _)).const_mul _
  have hg_M : ∀ w : ℂ, ‖g w‖ ≤ (M⁻¹ * C) * Real.exp ((2 * Real.pi * B) * |w.im|) := fun w ↦ by
    dsimp only [g]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hM_pos.le)
    simpa using hC (w + (x₀ : ℂ))
  have hg_re : ∀ t : ℝ, ‖g (t : ℂ)‖ ≤ 1 := fun t ↦ by
    dsimp only [g]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le,
      ← Complex.ofReal_add]
    calc M⁻¹ * ‖F_real (t + x₀)‖ ≤ M⁻¹ * M :=
          mul_le_mul_of_nonneg_left (hM_max (t + x₀)) (inv_nonneg.mpr hM_pos.le)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  refine ⟨g, x₀, hg_diff,
    fun z ↦ by simpa using norm_le_exp_mul_abs_im_of_bdd_real hg_diff hg_M hg_re z, ?_, ?_⟩
  · dsimp only [g]
    rw [zero_add, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    exact inv_mul_cancel₀ hM_pos.ne'
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only [g]
    rw [Complex.ofReal_sub, sub_add_cancel, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hM_pos.le]
    have hbdd : BddAbove ((fun u : ℝ ↦ ‖F_real u‖) '' X) :=
      ⟨C, by rintro _ ⟨u, _, rfl⟩; simpa using hC (u : ℂ)⟩
    have hFx_le : ‖F_real x‖ ≤ sSup ((fun u : ℝ ↦ ‖F_real u‖) '' X) := le_csSup hbdd ⟨x, hx, rfl⟩
    have hsup_lt : sSup ((fun u : ℝ ↦ ‖F_real u‖) '' X) < M / C_inv :=
      (lt_div_iff₀ hC_inv).mpr (by linarith)
    calc M⁻¹ * ‖F_real x‖ ≤ M⁻¹ * sSup ((fun u : ℝ ↦ ‖F_real u‖) '' X) :=
          mul_le_mul_of_nonneg_left hFx_le (inv_nonneg.mpr hM_pos.le)
      _ ≤ M⁻¹ * (M / C_inv) :=
          mul_le_mul_of_nonneg_left hsup_lt.le (inv_nonneg.mpr hM_pos.le)
      _ = C_inv⁻¹ := by field_simp [hM_pos.ne', hC_inv.ne']

private lemma isPaleyWienerSamplingSet_of_density_gt {B : ℝ} (hB : 0 < B)
    {X : Set ℝ} (hX : Metric.IsUniformlyDiscrete X) (hD : 2 * B < lowerUniformDensity X) :
    IsPaleyWienerSamplingSet B X := by
  by_contra hnot
  obtain ⟨δ, hδ⟩ := hX
  have hex : ∀ n : ℕ, ∃ (Gn : ℂ → ℂ) (xn : ℝ),
      Differentiable ℂ Gn ∧
      (∀ z : ℂ, ‖Gn z‖ ≤ Real.exp (2 * Real.pi * B * |z.im|)) ∧
      ‖Gn 0‖ = 1 ∧
      ∀ y ∈ (fun u : ℝ ↦ u - xn) '' X, ‖Gn (y : ℂ)‖ ≤ ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [isPaleyWienerSamplingSet_iff] at hnot
    push Not at hnot
    obtain ⟨f, _, t₀, ht₀⟩ := hnot ((n : ℝ) + 1) hn1
    exact exists_normalized_translate_of_witness hn1 ht₀
  choose Gn xn hGn_diff hGn_bd hGn_zero hGn_small using hex
  obtain ⟨g, Y, φ, _, hg_diff, hg_pt, hg0, _, hY_ud, hg_vanish, hD_le_Y, _⟩ :=
    exists_entire_vanishing_translate_limit hB hδ Gn xn hGn_diff hGn_bd hGn_zero hGn_small
  have hY_le_2B := lowerUniformDensity_le_two_mul_of_entire_vanishing hB
    hY_ud.isUniformlyDiscrete hg_diff hg0
    (fun z ↦ by simpa using le_of_tendsto (hg_pt z).norm (.of_forall fun n ↦ hGn_bd (φ n) z))
    hg_vanish
  linarith

/-- **Beurling sampling theorem (sufficiency)**: if `X ⊆ ℝ` is uniformly discrete and
`2 * B < lowerUniformDensity X` (`0 < B`), then `X` is a sampling set for `PW_B^1`. -/
theorem isPaleyWienerSamplingSet_of_two_mul_lt_lowerUniformDensity {B : ℝ} (hB : 0 < B)
    {X : Set ℝ} (hX : Metric.IsUniformlyDiscrete X) (hD : 2 * B < lowerUniformDensity X) :
    IsPaleyWienerSamplingSet B X :=
  isPaleyWienerSamplingSet_of_density_gt hB hX hD

end BeurlingSufficiency

/-! ### 4. Beurling Sampling Necessity and Nyquist Lattice Corollaries -/

section BeurlingNecessity

/-- **Beurling sampling theorem (necessity)**: if `X ⊆ ℝ` is uniformly discrete and is a
sampling set for `PW_B^1` (`0 < B`), then `2 * B < lowerUniformDensity X`. -/
theorem two_mul_lt_lowerUniformDensity_of_isPaleyWienerSamplingSet {B : ℝ} (hB : 0 < B)
    {X : Set ℝ} (hX : Metric.IsUniformlyDiscrete X) (hS : IsPaleyWienerSamplingSet B X) :
    2 * B < lowerUniformDensity X := by
  obtain ⟨K₀, hK₀, hsamp⟩ := hS
  have hle : 2 * B ≤ lowerUniformDensity X := by
    by_contra hlt; push Not at hlt
    obtain ⟨f, hf, t₀, ht₀⟩ := exists_pw_witness_of_lowerUniformDensity_lt_two_mul hB hX hlt hK₀
    linarith [hsamp f hf t₀]
  by_contra hnot_lt; push Not at hnot_lt
  have hD_eq : lowerUniformDensity X = 2 * B := le_antisymm hnot_lt hle
  obtain ⟨δ, hδ⟩ := hX
  let B_ub : ℝ := B + 1
  have hB_ub : 0 < B_ub := by positivity
  have hex : ∀ n : ℕ, ∃ (Gn : ℂ → ℂ) (xn : ℝ),
      Differentiable ℂ Gn ∧
      (∀ z : ℂ, ‖Gn z‖ ≤ Real.exp (2 * Real.pi * (B + 1 / ((n : ℝ) + 1)) * |z.im|)) ∧
      ‖Gn 0‖ = 1 ∧
      ∀ y ∈ (fun u : ℝ ↦ u - xn) '' X, ‖Gn (y : ℂ)‖ ≤ ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let Bn : ℝ := B + 1 / ((n : ℝ) + 1)
    have hBn : 0 < Bn := by positivity
    have hDn : lowerUniformDensity X < 2 * Bn := by
      rw [hD_eq]; dsimp only [Bn]; linarith [div_pos zero_lt_one hn1]
    obtain ⟨f, _, t₀, ht₀⟩ :=
      exists_pw_witness_of_lowerUniformDensity_lt_two_mul hBn ⟨δ, hδ⟩ hDn hn1
    exact exists_normalized_translate_of_witness hn1 ht₀
  choose Gn xn hGn_diff hGn_bd_n hGn_zero hGn_small using hex
  have hGn_bd : ∀ (n : ℕ) (z : ℂ), ‖Gn n z‖ ≤ Real.exp (2 * Real.pi * B_ub * |z.im|) := fun n z ↦
    (hGn_bd_n n z).trans (Real.exp_le_exp.mpr (by
      have h1 : B + 1 / ((n : ℝ) + 1) ≤ B_ub := by
        dsimp only [B_ub]
        have : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      gcongr))
  obtain ⟨g, Y, φ, hφ_mono, hg_diff, hg_pt, _, hg0_norm, hY_ud, hg_vanish, hD_le_Y, hY_close⟩ :=
    exists_entire_vanishing_translate_limit hB_ub hδ Gn xn hGn_diff hGn_bd hGn_zero hGn_small
  have hg_bd_B : ∀ z : ℂ, ‖g z‖ ≤ Real.exp (2 * Real.pi * B * |z.im|) := fun z ↦ by
    have hlim_exp : Tendsto (fun n : ℕ ↦
        Real.exp (2 * Real.pi * (B + 1 / ((φ n : ℝ) + 1)) * |z.im|)) atTop
        (𝓝 (Real.exp (2 * Real.pi * B * |z.im|))) := by
      refine Real.continuous_exp.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun n : ℕ ↦ ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      simpa [one_div, mul_add] using ((h1.const_add B).const_mul (2 * Real.pi)).mul_const |z.im|
    exact le_of_tendsto_of_tendsto (hg_pt z).norm hlim_exp
      (.of_forall fun n ↦ hGn_bd_n (φ n) z)
  have hY_dens : 2 * B ≤ lowerUniformDensity Y := hD_eq ▸ hD_le_Y
  have hev_R : ∀ᶠ r : ℝ in atTop, B < (minIntervalCard Y r : ℝ) / r :=
    (tendsto_minIntervalCard_div hY_ud.isUniformlyDiscrete).eventually
      (Ioi_mem_nhds (by linarith))
  obtain ⟨R, hR_dens, hR_ge1⟩ := (hev_R.and (eventually_ge_atTop (1 : ℝ))).exists
  have hR_pos : 0 < R := by linarith
  have hY_nonempty_int : ∀ t : ℝ, (Y ∩ Icc t (t + R)).Nonempty := fun t ↦ by
    have h1 : B * R < (minIntervalCard Y R : ℝ) := (lt_div_iff₀ hR_pos).mp hR_dens
    have h2 : 1 ≤ minIntervalCard Y R := by
      by_contra h0; push Not at h0
      have : minIntervalCard Y R = 0 := by omega
      simp [this] at h1; linarith [mul_pos hB hR_pos]
    have h3 : 1 ≤ (Y ∩ Icc t (t + R)).ncard := h2.trans (minIntervalCard_le_ncard Y R t)
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  have hex_k : ∀ k : ℕ, 1 ≤ k → ∃ fk : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B 1 fk ∧
      paleyWienerRep B 1 fk 0 = g 0 ∧
      (∀ y ∈ Y, paleyWienerRep B 1 fk (y : ℂ) ≠ 0 →
        y ∈ Icc ((k : ℝ) * R) (((k + 1 : ℕ) : ℝ) * R) ∨
        y ∈ Icc (-(((k + 1 : ℕ) : ℝ) * R)) (-((k : ℝ) * R))) ∧
      ∀ y ∈ Y, ‖paleyWienerRep B 1 fk (y : ℂ)‖ ≤
        2 * ((k + 1 : ℕ) : ℝ) * R * Real.exp (2 * Real.pi * B) := by
    intro k hk1
    obtain ⟨yk, hykY, hyk_lo, hyk_hi⟩ := hY_nonempty_int ((k : ℝ) * R)
    obtain ⟨zk, hzkY, hzk_lo, hzk_hi⟩ := hY_nonempty_int (-(((k + 1 : ℕ) : ℝ) * R))
    have hzk_hi' : zk ≤ -((k : ℝ) * R) := by push_cast at hzk_hi ⊢; linarith
    have hyk_ge : R ≤ yk := by have : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1; nlinarith
    have hzk_le : zk ≤ -R := by have : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1; nlinarith
    obtain ⟨fk, hfk_pw, hfk0, hfk_van, hfk_yp, hfk_yn⟩ :=
      exists_double_zero_quotient_isPaleyWienerLp hB hR_ge1 hg_diff hg_bd_B hg_vanish
        hykY hzkY hyk_ge hzk_le
    refine ⟨fk, hfk_pw, hfk0, fun y hy hne0 ↦ ?_, fun y hy ↦ ?_⟩
    · by_cases hy1 : y = yk
      · exact Or.inl (hy1 ▸ ⟨hyk_lo, by push_cast; linarith⟩)
      · by_cases hy2 : y = zk
        · exact Or.inr (hy2 ▸ ⟨hzk_lo, hzk_hi'⟩)
        · exact absurd (hfk_van y hy hy1 hy2) hne0
    · by_cases hy1 : y = yk
      · rw [hy1]
        have hyk_ub : yk ≤ ((k + 1 : ℕ) : ℝ) * R := by push_cast; linarith
        calc ‖paleyWienerRep B 1 fk (yk : ℂ)‖
            ≤ 2 * yk * Real.exp (2 * Real.pi * B) := hfk_yp
          _ ≤ 2 * (((k + 1 : ℕ) : ℝ) * R) * Real.exp (2 * Real.pi * B) := by gcongr
          _ = 2 * ((k + 1 : ℕ) : ℝ) * R * Real.exp (2 * Real.pi * B) := by ring
      · by_cases hy2 : y = zk
        · rw [hy2]
          have hzk_ub : -zk ≤ ((k + 1 : ℕ) : ℝ) * R := by linarith
          calc ‖paleyWienerRep B 1 fk (zk : ℂ)‖
              ≤ 2 * -zk * Real.exp (2 * Real.pi * B) := hfk_yn
            _ ≤ 2 * (((k + 1 : ℕ) : ℝ) * R) * Real.exp (2 * Real.pi * B) := by gcongr
            _ = 2 * ((k + 1 : ℕ) : ℝ) * R * Real.exp (2 * Real.pi * B) := by ring
        · rw [hfk_van y hy hy1 hy2, norm_zero]; positivity
  choose fk hfk_pw hfk0 hfk_supp hfk_bd using hex_k
  let fk0 : ℕ → TemperedDistribution ℝ ℂ := fun k ↦ if hk : 1 ≤ k then fk k hk else 0
  have hfk0_pw : ∀ k : ℕ, IsPaleyWienerLp B 1 (fk0 k) := fun k ↦ by
    dsimp only [fk0]; split_ifs with hk
    · exact hfk_pw k hk
    · exact isPaleyWienerLp_zero B 1
  have hsum_pw : ∀ (S : Finset ℕ) (c : ℕ → ℂ),
      IsPaleyWienerLp B 1 (∑ k ∈ S, c k • fk0 k) ∧
      ∀ z : ℂ, paleyWienerRep B 1 (∑ k ∈ S, c k • fk0 k) z =
        ∑ k ∈ S, c k * paleyWienerRep B 1 (fk0 k) z := by
    intro S c
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨isPaleyWienerLp_zero B 1, fun z ↦ paleyWienerRep_zero le_rfl z⟩
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨((hfk0_pw a).smul (c a)).add le_rfl ih.1, fun z ↦ by
        rw [paleyWienerRep_add le_rfl ((hfk0_pw a).smul (c a)) ih.1 z,
          paleyWienerRep_smul le_rfl (c a) (hfk0_pw a) z, ih.2 z]⟩
  let harm : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹
  have hharm_tendsto : Tendsto harm atTop atTop := by
    have heq : harm = fun N ↦ ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ)⁻¹ := by
      ext N; dsimp only [harm]
      have hIco : Finset.Icc 1 N = (Finset.range N).image (· + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega
      rw [hIco, Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
    rw [heq]; simpa [one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  let C_harm : ℝ := 16 * R * Real.exp (2 * Real.pi * B)
  have hC_harm_pos : 0 < C_harm := by positivity
  obtain ⟨N, hN_ge1, hN_small⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and
      (hharm_tendsto.eventually (eventually_gt_atTop (4 * K₀ * C_harm)))).exists
  have hharm_pos : 0 < harm N := by
    have h1 : (1 : ℝ) ≤ harm N := by
      have hmem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN_ge1⟩
      simpa using Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ)⁻¹)
        (fun _ _ ↦ by positivity) hmem
    linarith
  let Φ_N : TemperedDistribution ℝ ℂ :=
    ((harm N : ℂ)⁻¹) • ∑ k ∈ Finset.Icc 1 N, (((k : ℝ)⁻¹ : ℝ) : ℂ) • fk0 k
  have hΦ_pw : IsPaleyWienerLp B 1 Φ_N :=
    (hsum_pw (Finset.Icc 1 N) fun k ↦ (((k : ℝ)⁻¹ : ℝ) : ℂ)).1.smul _
  have hΦ_rep : ∀ z : ℂ, paleyWienerRep B 1 Φ_N z =
      ((harm N : ℂ)⁻¹) *
        ∑ k ∈ Finset.Icc 1 N, (((k : ℝ)⁻¹ : ℝ) : ℂ) * paleyWienerRep B 1 (fk0 k) z :=
    fun z ↦ by
      dsimp only [Φ_N]; rw [paleyWienerRep_smul le_rfl _ (hsum_pw _ _).1 z, (hsum_pw _ _).2 z]
  have hΦ_0 : ‖paleyWienerRep B 1 Φ_N 0‖ = 1 := by
    rw [hΦ_rep 0]
    have hsum0 : ∑ k ∈ Finset.Icc 1 N, (((k : ℝ)⁻¹ : ℝ) : ℂ) * paleyWienerRep B 1 (fk0 k) 0 =
        (harm N : ℂ) * g 0 := by
      have hterm : ∀ k ∈ Finset.Icc 1 N,
          (((k : ℝ)⁻¹ : ℝ) : ℂ) * paleyWienerRep B 1 (fk0 k) 0 = (((k : ℝ)⁻¹ : ℝ) : ℂ) * g 0 :=
        fun k hk ↦ by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          dsimp only [fk0]; rw [dite_eq_left hk1, hfk0 k hk1]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]; dsimp only [harm]; push_cast; rfl
    rw [hsum0, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hharm_pos.ne'), one_mul,
      hg0_norm]
  have hΦ_Y : ∀ y ∈ Y, ‖paleyWienerRep B 1 Φ_N (y : ℂ)‖ ≤ 1 / (4 * K₀) := by
    intro y hy
    rw [hΦ_rep (y : ℂ), norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hharm_pos.le]
    let active : Finset ℕ := (Finset.Icc 1 N).filter fun k ↦ paleyWienerRep B 1 (fk0 k) (y : ℂ) ≠ 0
    have hactive_sub : active ⊆
        {Nat.floor (y / R), Nat.floor (y / R) - 1, Nat.floor (-y / R), Nat.floor (-y / R) - 1} := by
      intro k hk
      obtain ⟨hk_mem, hk_ne0⟩ := Finset.mem_filter.mp hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
      have hk_ne' : paleyWienerRep B 1 (fk k hk1) (y : ℂ) ≠ 0 := by
        simpa [fk0, dite_eq_left hk1] using hk_ne0
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hfk_supp k hk1 y hy hk_ne' with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · have h1 : (k : ℝ) ≤ y / R := (le_div_iff₀ hR_pos).mpr hlo
        have h2 : y / R ≤ (k : ℝ) + 1 := by push_cast at hhi; exact (div_le_iff₀ hR_pos).mpr hhi
        have hy_nn : 0 ≤ y / R := le_trans (Nat.cast_nonneg k) h1
        have hk_le_fl : k ≤ Nat.floor (y / R) := Nat.le_floor h1
        have hfl_le_k1 : Nat.floor (y / R) ≤ k + 1 :=
          Nat.le_of_lt_succ ((Nat.floor_lt hy_nn).mpr (by push_cast; linarith))
        omega
      · push_cast at hlo hhi
        have h1 : (k : ℝ) ≤ -y / R := (le_div_iff₀ hR_pos).mpr (by linarith)
        have h2 : -y / R ≤ (k : ℝ) + 1 := (div_le_iff₀ hR_pos).mpr (by linarith)
        have hy_nn : 0 ≤ -y / R := le_trans (Nat.cast_nonneg k) h1
        have hk_le_fl : k ≤ Nat.floor (-y / R) := Nat.le_floor h1
        have hfl_le_k1 : Nat.floor (-y / R) ≤ k + 1 :=
          Nat.le_of_lt_succ ((Nat.floor_lt hy_nn).mpr (by push_cast; linarith))
        omega
    have hactive_card : active.card ≤ 4 :=
      (Finset.card_le_card hactive_sub).trans (by
        calc ({Nat.floor (y / R), Nat.floor (y / R) - 1,
              Nat.floor (-y / R), Nat.floor (-y / R) - 1} : Finset ℕ).card
            ≤ ({Nat.floor (y / R) - 1, Nat.floor (-y / R),
                Nat.floor (-y / R) - 1} : Finset ℕ).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ ({Nat.floor (-y / R), Nat.floor (-y / R) - 1} : Finset ℕ).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ ({Nat.floor (-y / R) - 1} : Finset ℕ).card + 1 + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 2
          _ = 4 := by simp)
    have hsum_eq :
        ∑ k ∈ Finset.Icc 1 N, (((k : ℝ)⁻¹ : ℝ) : ℂ) * paleyWienerRep B 1 (fk0 k) (y : ℂ) =
          ∑ k ∈ active, (((k : ℝ)⁻¹ : ℝ) : ℂ) * paleyWienerRep B 1 (fk0 k) (y : ℂ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot ↦ ?_
      have h0 : paleyWienerRep B 1 (fk0 k) (y : ℂ) = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
      simp [h0]
    have hsum_le : ‖∑ k ∈ Finset.Icc 1 N,
        (((k : ℝ)⁻¹ : ℝ) : ℂ) * paleyWienerRep B 1 (fk0 k) (y : ℂ)‖ ≤ C_harm := by
      rw [hsum_eq]
      calc ‖∑ k ∈ active, (((k : ℝ)⁻¹ : ℝ) : ℂ) * paleyWienerRep B 1 (fk0 k) (y : ℂ)‖
          ≤ ∑ k ∈ active, ‖(((k : ℝ)⁻¹ : ℝ) : ℂ) * paleyWienerRep B 1 (fk0 k) (y : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ active, (4 * R * Real.exp (2 * Real.pi * B)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
            have hbd1 : ‖paleyWienerRep B 1 (fk0 k) (y : ℂ)‖ ≤
                2 * ((k + 1 : ℕ) : ℝ) * R * Real.exp (2 * Real.pi * B) := by
              dsimp only [fk0]; rw [dite_eq_left hk1]; exact hfk_bd k hk1 y hy
            have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
              push_cast; have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1; linarith
            calc (k : ℝ)⁻¹ * ‖paleyWienerRep B 1 (fk0 k) (y : ℂ)‖
                ≤ (k : ℝ)⁻¹ * (2 * ((k + 1 : ℕ) : ℝ) * R * Real.exp (2 * Real.pi * B)) :=
                  mul_le_mul_of_nonneg_left hbd1 (inv_nonneg.mpr hk_pos.le)
              _ ≤ (k : ℝ)⁻¹ * (2 * (2 * (k : ℝ)) * R * Real.exp (2 * Real.pi * B)) := by gcongr
              _ = 4 * R * Real.exp (2 * Real.pi * B) := by field_simp [hk_pos.ne']; ring
        _ = (active.card : ℝ) * (4 * R * Real.exp (2 * Real.pi * B)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (4 * R * Real.exp (2 * Real.pi * B)) := by
            have : (active.card : ℝ) ≤ 4 := Nat.cast_le.mpr hactive_card
            gcongr
        _ = C_harm := by dsimp only [C_harm]; ring
    calc (harm N)⁻¹ * ‖∑ k ∈ Finset.Icc 1 N,
            (((k : ℝ)⁻¹ : ℝ) : ℂ) * paleyWienerRep B 1 (fk0 k) (y : ℂ)‖
        ≤ (harm N)⁻¹ * C_harm := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hharm_pos.le)
      _ ≤ 1 / (4 * K₀) := by
          rw [inv_mul_eq_div, div_le_div_iff₀ hharm_pos (by positivity)]
          linarith
  have h4K₀_pos : 0 < 1 / (4 * K₀) := div_pos zero_lt_one (mul_pos (by norm_num) hK₀)
  have htend0_norm : Tendsto (fun x : ℝ ↦ ‖paleyWienerRep B 1 Φ_N (x : ℂ)‖)
      (cocompact ℝ) (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_paleyWienerRep_cocompact B 1 Φ_N).norm
  have htend0 : ∀ᶠ x : ℝ in cocompact ℝ, ‖paleyWienerRep B 1 Φ_N (x : ℂ)‖ < 1 / (4 * K₀) :=
    htend0_norm.eventually (Iio_mem_nhds h4K₀_pos)
  rw [Filter.eventually_iff, Filter.mem_cocompact] at htend0
  obtain ⟨K_cpt, hK_cpt, hK_out⟩ := htend0
  obtain ⟨R_cpt, hR_cpt⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℝ)
  let M_N : ℕ := Nat.ceil (max 1 R_cpt) + 1
  have hM_N_gt : R_cpt < (M_N : ℝ) := by
    dsimp only [M_N]; push_cast
    linarith [le_max_right (1 : ℝ) R_cpt, Nat.le_ceil (max 1 R_cpt)]
  have hM_N_pos : (0 : ℝ) < (M_N : ℝ) := by
    dsimp only [M_N]; push_cast; positivity
  let Φ_real : ℝ → ℂ := fun t ↦ paleyWienerRep B 1 Φ_N (t : ℂ)
  have hΦ_hasDeriv : ∀ t : ℝ, HasDerivAt Φ_real
      (deriv (paleyWienerRep B 1 Φ_N) (t : ℂ)) t := fun t ↦ by
    simpa [Φ_real] using ((differentiable_paleyWienerRep B 1 Φ_N (t : ℂ)).hasDerivAt).comp_ofReal
  obtain ⟨L_raw, hL_raw⟩ :=
    (isCompact_Icc (a := -((M_N : ℝ) + 1)) (b := (M_N : ℝ) + 1)).exists_bound_of_continuousOn
      ((differentiable_paleyWienerRep B 1 Φ_N).contDiff.continuous_deriv le_rfl |>.comp
        Complex.continuous_ofReal).continuousOn
  let L_N : ℝ := max (max 1 L_raw) (1 / (4 * K₀))
  have hL_N_pos : 0 < L_N :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 L_raw).trans (le_max_left _ _))
  have hΦ_lip : ∀ x ∈ Icc (-((M_N : ℝ) + 1)) ((M_N : ℝ) + 1),
      ∀ y ∈ Icc (-((M_N : ℝ) + 1)) ((M_N : ℝ) + 1),
      ‖Φ_real x - Φ_real y‖ ≤ L_N * |x - y| := by
    intro x hx y hy
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hΦ_hasDeriv t).differentiableAt)
      (fun t ht ↦ by
        rw [(hΦ_hasDeriv t).deriv]
        exact (hL_raw t ht).trans
          ((le_max_right (1 : ℝ) L_raw).trans (le_max_left (max 1 L_raw) (1 / (4 * K₀)))))
      (convex_Icc _ _) hy hx
    simpa [Real.norm_eq_abs, L_N] using h1
  let ε_N : ℝ := 1 / (4 * K₀ * L_N)
  have hε_N_pos : 0 < ε_N := by positivity
  have hε_N_le1 : ε_N ≤ 1 := by
    dsimp only [ε_N]
    rw [div_le_one (by positivity)]
    have hL_ge : 1 / (4 * K₀) ≤ L_N := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hL_ge (by positivity : 0 ≤ 4 * K₀)
    rwa [mul_one_div_cancel (by positivity : 4 * K₀ ≠ 0)] at hmul
  obtain ⟨n, hn_close⟩ := (hY_close M_N ε_N hε_N_pos).exists
  obtain ⟨f_shift, hf_shift_pw, hf_shift_rep⟩ :=
    exists_isPaleyWienerLp_translate le_rfl hΦ_pw (-xn (φ n))
  have hX_sup_le : sSup ((fun u : ℝ ↦ ‖paleyWienerRep B 1 f_shift (u : ℂ)‖) '' X) ≤
      1 / (2 * K₀) := by
    rcases X.eq_empty_or_nonempty with rfl | hXne
    · simp only [Set.image_empty, Real.sSup_empty]; positivity
    · refine csSup_le (hXne.image _) ?_
      rintro _ ⟨u, huX, rfl⟩
      dsimp only
      have hrep_u : paleyWienerRep B 1 f_shift (u : ℂ) = Φ_real (u - xn (φ n)) := by
        simpa [Φ_real, sub_eq_add_neg] using hf_shift_rep (u : ℂ)
      rw [hrep_u]
      by_cases hmem : u - xn (φ n) ∈ Icc (-(M_N : ℝ)) (M_N : ℝ)
      · obtain ⟨y, hyY, hxy_lt⟩ := hn_close (u - xn (φ n)) ⟨⟨u, huX, rfl⟩, hmem⟩
        obtain ⟨hmem1, hmem2⟩ := hmem
        have habs := abs_lt.mp hxy_lt
        have hx_mem : u - xn (φ n) ∈ Icc (-((M_N : ℝ) + 1)) ((M_N : ℝ) + 1) :=
          ⟨by linarith, by linarith⟩
        have hy_mem : y ∈ Icc (-((M_N : ℝ) + 1)) ((M_N : ℝ) + 1) :=
          ⟨by linarith [hmem1, habs.2, hε_N_le1], by linarith [hmem2, habs.1, hε_N_le1]⟩
        have hdiff := hΦ_lip (u - xn (φ n)) hx_mem y hy_mem
        calc ‖Φ_real (u - xn (φ n))‖
            ≤ ‖Φ_real y‖ + ‖Φ_real (u - xn (φ n)) - Φ_real y‖ := norm_le_insert' _ _
          _ ≤ 1 / (4 * K₀) + L_N * |u - xn (φ n) - y| := add_le_add (hΦ_Y y hyY) hdiff
          _ ≤ 1 / (4 * K₀) + L_N * ε_N :=
              add_le_add_right (mul_le_mul_of_nonneg_left hxy_lt.le hL_N_pos.le) (1 / (4 * K₀))
          _ = 1 / (2 * K₀) := by dsimp only [ε_N]; field_simp [hK₀.ne', hL_N_pos.ne']; ring
      · have hout : u - xn (φ n) ∉ K_cpt := fun hK ↦ by
          have h1 : |u - xn (φ n)| ≤ R_cpt := by
            simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR_cpt hK
          exact hmem (abs_le.mp (h1.trans hM_N_gt.le))
        exact (hK_out hout).le.trans (by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hshift_peak : ‖paleyWienerRep B 1 f_shift ((xn (φ n) : ℝ) : ℂ)‖ = 1 := by
    have h1 := hf_shift_rep ((xn (φ n) : ℝ) : ℂ)
    have h2 : ((xn (φ n) : ℝ) : ℂ) + ((-xn (φ n) : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h2] at h1
    simpa [h1] using hΦ_0
  have hcontra := hsamp f_shift hf_shift_pw (xn (φ n))
  rw [hshift_peak] at hcontra
  have h2 : K₀ * sSup ((fun u : ℝ ↦ ‖paleyWienerRep B 1 f_shift (u : ℂ)‖) '' X) ≤ 1 / 2 := by
    calc K₀ * sSup ((fun u : ℝ ↦ ‖paleyWienerRep B 1 f_shift (u : ℂ)‖) '' X)
        ≤ K₀ * (1 / (2 * K₀)) := mul_le_mul_of_nonneg_left hX_sup_le hK₀.le
      _ = 1 / 2 := by field_simp [hK₀.ne']
  linarith

/-- **Beurling's sampling theorem**: for every uniformly discrete set `X ⊆ ℝ` and every
bandwidth `B > 0`, `X` is a sampling set for `PW_B^1` if and only if
`2 * B < lowerUniformDensity X`. -/
theorem isPaleyWienerSamplingSet_iff_two_mul_lt_lowerUniformDensity {B : ℝ} (hB : 0 < B)
    {X : Set ℝ} (hX : Metric.IsUniformlyDiscrete X) :
    IsPaleyWienerSamplingSet B X ↔ 2 * B < lowerUniformDensity X :=
  ⟨two_mul_lt_lowerUniformDensity_of_isPaleyWienerSamplingSet hB hX,
    isPaleyWienerSamplingSet_of_two_mul_lt_lowerUniformDensity hB hX⟩

/-- **Bandwidth perturbation stability**: if `X ⊆ ℝ` is uniformly discrete and is a sampling
set for `PW_B^1` (`0 < B`), then there exists `ε > 0` such that `X` remains a sampling set for
`PW_{B + ε}^1`. -/
theorem exists_isPaleyWienerSamplingSet_add {B : ℝ} (hB : 0 < B)
    {X : Set ℝ} (hX : Metric.IsUniformlyDiscrete X) (hS : IsPaleyWienerSamplingSet B X) :
    ∃ ε : ℝ, 0 < ε ∧ IsPaleyWienerSamplingSet (B + ε) X := by
  have hD := two_mul_lt_lowerUniformDensity_of_isPaleyWienerSamplingSet hB hX hS
  refine ⟨(lowerUniformDensity X - 2 * B) / 4, by linarith, ?_⟩
  exact isPaleyWienerSamplingSet_of_two_mul_lt_lowerUniformDensity (by linarith) hX (by linarith)

private lemma isUniformlyDiscrete_int_mul {b : ℝ} (hb0 : 0 < b) :
    Metric.IsUniformlyDiscrete (Set.range fun n : ℤ ↦ (n : ℝ) * b) := by
  refine ⟨b / 2, half_pos hb0, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
  have hmn : m ≠ n := fun h ↦ hne (congrArg (fun k : ℤ ↦ (k : ℝ) * b) h)
  have habs1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
    have : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hmn)
    exact_mod_cast this
  rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos hb0]
  nlinarith

/-- **Supercritical Nyquist lattice sampling**: for `0 < B` and `0 < b < (2 * B)⁻¹`, the
lattice `b • ℤ` is a sampling set for `PW_B^1`. -/
theorem isPaleyWienerSamplingSet_int_mul_of_lt {B b : ℝ} (hB : 0 < B)
    (hb0 : 0 < b) (hb : b < (2 * B)⁻¹) :
    IsPaleyWienerSamplingSet B (Set.range fun n : ℤ ↦ (n : ℝ) * b) := by
  refine isPaleyWienerSamplingSet_of_two_mul_lt_lowerUniformDensity hB
    (isUniformlyDiscrete_int_mul hb0) ?_
  have hset : (Set.range fun n : ℤ ↦ (n : ℝ) * b) = (Set.range fun k : ℤ ↦ b * (k : ℝ)) := by
    ext; simp [mul_comm]
  rw [hset, lowerUniformDensity_int_mul hb0, lt_inv_comm₀ (by positivity) hb0]
  exact hb

/-- **Critical/subcritical Nyquist lattice non-sampling**: for `0 < B` and `(2 * B)⁻¹ ≤ b`,
the lattice `b • ℤ` is not a sampling set for `PW_B^1`. -/
theorem not_isPaleyWienerSamplingSet_int_mul_of_ge {B b : ℝ} (hB : 0 < B)
    (hb : (2 * B)⁻¹ ≤ b) :
    ¬ IsPaleyWienerSamplingSet B (Set.range fun n : ℤ ↦ (n : ℝ) * b) := by
  have hb0 : 0 < b := lt_of_lt_of_le (inv_pos.mpr (by positivity)) hb
  have hset : (Set.range fun n : ℤ ↦ (n : ℝ) * b) = (Set.range fun k : ℤ ↦ b * (k : ℝ)) := by
    ext; simp [mul_comm]
  rw [isPaleyWienerSamplingSet_iff_two_mul_lt_lowerUniformDensity hB
    (isUniformlyDiscrete_int_mul hb0), hset, lowerUniformDensity_int_mul hb0, not_lt]
  exact (inv_le_comm₀ (by positivity) hb0).mp hb

/-- **Supercritical lattice uniqueness**: if `0 < B`, `1 ≤ p`, and `0 < b < (2 * B)⁻¹`, then
`b • ℤ` (`Set.range (fun n : ℤ ↦ (n : ℝ) * b)`) is a uniqueness set for `PW_B^p`. -/
theorem isPaleyWienerUniquenessSet_int_mul {B b : ℝ} {p : ℝ≥0∞} (hB : 0 < B) (hp : 1 ≤ p)
    (hb0 : 0 < b) (hb : b < (2 * B)⁻¹) :
    IsPaleyWienerUniquenessSet B p (Set.range fun n : ℤ ↦ (n : ℝ) * b) :=
  (isPaleyWienerSamplingSet_int_mul_of_lt hB hb0 hb).isPaleyWienerUniquenessSet hB hp

end BeurlingNecessity

end Real

