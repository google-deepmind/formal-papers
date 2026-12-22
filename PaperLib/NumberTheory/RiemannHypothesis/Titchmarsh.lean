module

public import PaperLib.NumberTheory.RiemannHypothesis.Littlewood

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.RiemannHypothesis.Quasi
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Titchmarsh's Horizontal Reciprocal Bound Avoiding Zeta Zeros

This module formalizes in Lean with standard axioms Titchmarsh's conditional horizontal
contour-shifting bound for `ζ(σ ± i T_m)⁻¹` (Titchmarsh, *The Theory of the Riemann
Zeta-Function*, 2nd ed., Theorem 14.16) on top of the conditional half-plane and strip bounds
established in `PaperLib.NumberTheory.RiemannHypothesis.Littlewood`:

1. **Multiscale logarithmic integral averaging**: bounding the Lebesgue integral of
   `log (1 + 4 δ_k^2 / (y - γ)^2)` across `(T, T + 1)` by `O(δ_k^{1/2})` uniformly in `γ`, and
   summing across dyadic scales `δ_k = 4^{-(k + 1)}` with weights `(3 / 2)^k` against the local
   zero-counting bound `O(log T)` to produce an ordinate `T' ∈ (T, T + 1)` avoiding all zeta zero
   ordinates `{|ρ.im|}` with `G_k(T') ≤ K₀ (2 / 3)^k log T`.
2. **Horizontal crossing and functional-equation extension**: combining the local partial-fraction
   expansion of `logDeriv riemannZeta` on `closedBall (2 + y * I) 3` with exact integration of
   `Re (1 / (u + iy - (1/2 + iγ)))` along `[σ, 1/2 + 2 δ_k]` for `|σ - 1/2| ≤ 2 δ_k`, Littlewood's
   half-plane reciprocal bound on `Re(s) ≥ 1/2 + 2 δ_k`, and Stirling lower bounds on the
   functional-equation factor `2 (2π)^{-w} Γ(w) cos(π w / 2)` for `σ < 1/2 - 2 δ_k`.
3. **Continuous and universal sequence forms**: establishing both the per-`(a, ε)` continuous-height
   theorem (`RiemannHypothesis.exists_good_height_and_inv_zeta_bound`) and the single universal
   sequence theorem (`RiemannHypothesis.exists_good_height_seq_inv_zeta_bound`) producing
   `T : ℕ → ℝ` (`T m ∈ [m, m + 1]`) independent of `a, b, ε` such that
   `‖ζ(σ ± i T_m)⁻¹‖ ≤ C_{a,b,ε} T_m^ε` uniformly for all `m ≥ 2` and `σ ∈ [a, b]`.

## Main declarations

- `RiemannHypothesis.exists_good_height_and_inv_zeta_bound`,
  `RiemannHypothesis.exists_good_height_seq_inv_zeta_bound`.

## References

* Brian Conrey, *Character Sums and the Riemann Hypothesis*, arXiv:2404.19647 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

private lemma log_one_add_div_sq_le {sc y γ : ℝ} (hsc : 0 < sc) :
    Real.log (1 + 4 * sc ^ 2 / (y - γ) ^ 2) ≤
      4 * Real.sqrt (2 * sc) * |y - γ| ^ (-(1 / 2 : ℝ)) := by
  by_cases hy : y = γ
  · subst hy; simp
  · set v : ℝ := |y - γ|
    have hv_pos : 0 < v := abs_pos.mpr (sub_ne_zero.mpr hy)
    set u : ℝ := Real.sqrt (2 * sc) * v ^ (-(1 / 2 : ℝ))
    have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
    have hu2 : u ^ 2 = 2 * sc / v := by
      dsimp only [u]
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (v ^ _),
        ← Real.rpow_mul hv_pos.le]
      norm_num [Real.rpow_neg_one, div_eq_mul_inv]
    have hu4 : u ^ 4 = 4 * sc ^ 2 / (y - γ) ^ 2 := by
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = (2 * sc / v) ^ 2 := by rw [hu2]
        _ = 4 * sc ^ 2 / (y - γ) ^ 2 := by rw [div_pow, sq_abs]; ring
    have hexp : 1 + 4 * sc ^ 2 / (y - γ) ^ 2 ≤ Real.exp (4 * u) := by
      rw [← hu4]
      have h1 : 1 + u ^ 4 ≤ (u + 1) ^ 4 := by nlinarith [sq_nonneg u]
      have h2 : (u + 1) ^ 4 ≤ (Real.exp u) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp u) 4
      have h3 : (Real.exp u) ^ 4 = Real.exp (4 * u) := by rw [← Real.exp_natCast_mul]; norm_num
      linarith
    have hlog := Real.log_le_log (by positivity) hexp
    rwa [Real.log_exp, ← mul_assoc] at hlog

private lemma lintegral_Ioo_zero_one_rpow_neg_half :
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) = ENNReal.ofReal 2 := by
  have hint_iv : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_Ioc : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_iv
  have hnn : ∀ᵐ u ∂volume.restrict (Set.Ioc (0 : ℝ) 1), 0 ≤ u ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact Real.rpow_nonneg hu.1.le _
  rw [setLIntegral_congr Ioo_ae_eq_Ioc,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
  norm_num

private lemma lintegral_log_one_add_div_sq_le {sc : ℝ} (hsc : 0 < sc) (T γ : ℝ) :
    ∫⁻ y in Set.Ioo T (T + 1), ENNReal.ofReal (Real.log (1 + 4 * sc ^ 2 / (y - γ) ^ 2)) ≤
      ENNReal.ofReal (20 * Real.sqrt (2 * sc)) := by
  set g : ℝ → ℝ≥0∞ :=
    (Set.Ioo (0 : ℝ) 1).indicator fun u ↦ ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)))
  have hg_meas : Measurable g :=
    (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ioo
  have hg_int : ∫⁻ u, g u = ENNReal.ofReal 2 := by
    rw [lintegral_indicator measurableSet_Ioo, lintegral_Ioo_zero_one_rpow_neg_half]
  have hp_ind : ∀ y : ℝ,
      (Set.Ioo T (T + 1)).indicator (fun y ↦ ENNReal.ofReal (|y - γ| ^ (-(1 / 2 : ℝ)))) y ≤
        (Set.Ioo T (T + 1)).indicator 1 y + g (γ - y) + g (y - γ) := by
    intro y
    by_cases hyT : y ∈ Set.Ioo T (T + 1)
    · rw [Set.indicator_of_mem hyT, Set.indicator_of_mem hyT, Pi.one_apply]
      by_cases hge1 : 1 ≤ |y - γ|
      · have hle1 : |y - γ| ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num)
        calc ENNReal.ofReal (|y - γ| ^ (-(1 / 2 : ℝ)))
            ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hle1
          _ = 1 := ENNReal.ofReal_one
          _ ≤ 1 + g (γ - y) + g (y - γ) := by rw [add_assoc]; exact self_le_add_right 1 _
      · push Not at hge1
        rcases lt_trichotomy y γ with hlt | rfl | hgt
        · have hmem : γ - y ∈ Set.Ioo (0 : ℝ) 1 := by
            rw [abs_of_neg (by linarith)] at hge1; exact ⟨by linarith, by linarith⟩
          have heq : ENNReal.ofReal (|y - γ| ^ (-(1 / 2 : ℝ))) = g (γ - y) := by
            dsimp only [g]; rw [Set.indicator_of_mem hmem, abs_of_neg (by linarith), neg_sub]
          rw [heq]; exact le_add_of_le_left (le_add_of_nonneg_left zero_le_one)
        · simp
        · have hmem : y - γ ∈ Set.Ioo (0 : ℝ) 1 := by
            rw [abs_of_pos (by linarith)] at hge1; exact ⟨by linarith, hge1⟩
          have heq : ENNReal.ofReal (|y - γ| ^ (-(1 / 2 : ℝ))) = g (y - γ) := by
            dsimp only [g]; rw [Set.indicator_of_mem hmem, abs_of_pos (by linarith)]
          rw [heq]; exact le_add_of_nonneg_left bot_le
    · rw [Set.indicator_of_notMem hyT]; exact bot_le
  have hint_abs : ∫⁻ y in Set.Ioo T (T + 1), ENNReal.ofReal (|y - γ| ^ (-(1 / 2 : ℝ))) ≤
      ENNReal.ofReal 5 := by
    rw [← lintegral_indicator measurableSet_Ioo]
    have h1 : (∫⁻ y : ℝ, (Set.Ioo T (T + 1)).indicator
          (fun y ↦ ENNReal.ofReal (|y - γ| ^ (-(1 / 2 : ℝ)))) y ∂volume) ≤
        ∫⁻ y : ℝ, ((Set.Ioo T (T + 1)).indicator 1 y + g (γ - y) + g (y - γ)) ∂volume :=
      lintegral_mono hp_ind
    have hm1 : Measurable ((Set.Ioo T (T + 1)).indicator (1 : ℝ → ℝ≥0∞)) :=
      measurable_const.indicator measurableSet_Ioo
    have hm2 : Measurable (fun y : ℝ ↦ g (γ - y)) :=
      hg_meas.comp (measurable_const.sub measurable_id)
    have hrhs : (∫⁻ y : ℝ, ((Set.Ioo T (T + 1)).indicator (1 : ℝ → ℝ≥0∞) y + g (γ - y)) +
          g (y - γ) ∂volume) = ENNReal.ofReal 5 := by
      have hadd1 : (∫⁻ y : ℝ, ((Set.Ioo T (T + 1)).indicator (1 : ℝ → ℝ≥0∞) y + g (γ - y)) +
            g (y - γ) ∂volume) =
          (∫⁻ y : ℝ, (Set.Ioo T (T + 1)).indicator (1 : ℝ → ℝ≥0∞) y + g (γ - y) ∂volume) +
            ∫⁻ y : ℝ, g (y - γ) ∂volume :=
        lintegral_add_left (hm1.add hm2) _
      have hadd2 : (∫⁻ y : ℝ, (Set.Ioo T (T + 1)).indicator (1 : ℝ → ℝ≥0∞) y + g (γ - y) ∂volume) =
          (∫⁻ y : ℝ, (Set.Ioo T (T + 1)).indicator (1 : ℝ → ℝ≥0∞) y ∂volume) +
            ∫⁻ y : ℝ, g (γ - y) ∂volume :=
        lintegral_add_left hm1 _
      rw [hadd1, hadd2, lintegral_indicator measurableSet_Ioo,
        show (∫⁻ a in Set.Ioo T (T + 1), (1 : ℝ → ℝ≥0∞) a ∂volume) = volume (Set.Ioo T (T + 1)) from
          by simp,
        Real.volume_Ioo, show T + 1 - T = 1 by ring, lintegral_sub_left_eq_self g γ,
        lintegral_sub_right_eq_self g γ, hg_int, ← ENNReal.ofReal_add zero_le_one zero_le_two,
        ← ENNReal.ofReal_add (by positivity) zero_le_two]
      norm_num
    exact h1.trans_eq hrhs
  have hpoint : ∀ y : ℝ,
      ENNReal.ofReal (Real.log (1 + 4 * sc ^ 2 / (y - γ) ^ 2)) ≤
        ENNReal.ofReal (4 * Real.sqrt (2 * sc)) * ENNReal.ofReal (|y - γ| ^ (-(1 / 2 : ℝ))) := by
    intro y; rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (log_one_add_div_sq_le hsc)
  calc ∫⁻ y in Set.Ioo T (T + 1), ENNReal.ofReal (Real.log (1 + 4 * sc ^ 2 / (y - γ) ^ 2))
      ≤ ∫⁻ y in Set.Ioo T (T + 1),
          ENNReal.ofReal (4 * Real.sqrt (2 * sc)) * ENNReal.ofReal (|y - γ| ^ (-(1 / 2 : ℝ))) :=
        lintegral_mono hpoint
    _ = ENNReal.ofReal (4 * Real.sqrt (2 * sc)) *
          ∫⁻ y in Set.Ioo T (T + 1), ENNReal.ofReal (|y - γ| ^ (-(1 / 2 : ℝ))) :=
        lintegral_const_mul _ ((measurable_id.sub_const γ).norm.pow_const _).ennreal_ofReal
    _ ≤ ENNReal.ofReal (4 * Real.sqrt (2 * sc)) * ENNReal.ofReal 5 := by gcongr
    _ = ENNReal.ofReal (20 * Real.sqrt (2 * sc)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf

private noncomputable def titchmarshScale (k : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ (k + 1)

private noncomputable def titchmarshPosBalls (T : ℝ) : Finset ℂ :=
  (Finset.range 4).biUnion fun j ↦
    RiemannZeta.zetaZerosInClosedBall
      ((2 : ℂ) + ((T - 3 + 2 * (j : ℝ) : ℝ) : ℂ) * Complex.I) 4

private noncomputable def titchmarshNegBalls (T : ℝ) : Finset ℂ :=
  (Finset.range 4).biUnion fun j ↦
    RiemannZeta.zetaZerosInClosedBall
      ((2 : ℂ) + ((-(T - 3 + 2 * (j : ℝ)) : ℝ) : ℂ) * Complex.I) 4

private noncomputable def titchmarshWeightedSum (T : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  (∑ ρ ∈ titchmarshPosBalls T,
      (RiemannZeta.zetaZeroOrder ρ : ℝ) *
        Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (y - ρ.im) ^ 2)) +
  (∑ ρ ∈ titchmarshNegBalls T,
      (RiemannZeta.zetaZeroOrder ρ : ℝ) *
        Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (-y - ρ.im) ^ 2))

private lemma titchmarshScale_pos (k : ℕ) : 0 < titchmarshScale k := by
  dsimp only [titchmarshScale]; positivity

private lemma titchmarshScale_le_quarter (k : ℕ) : titchmarshScale k ≤ 1 / 4 := by
  dsimp only [titchmarshScale]; rw [pow_succ']
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma re_mem_Ioo_of_mem_closedBall_two_add {y : ℝ} (hy : 2 ≤ |y|) {ρ : ℂ}
    (hρ : ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (y : ℂ) * Complex.I) 4) :
    0 < ρ.re ∧ ρ.re < 1 := by
  obtain ⟨hball, hζ₁⟩ := RiemannZeta.mem_zetaZerosInClosedBall.mp hρ
  rcases RiemannZeta.re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hζ₁ with hle | hstrip
  · exfalso
    have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, riemannZeta₁_one] at hζ₁; exact one_ne_zero hζ₁
    have hζ : riemannZeta ρ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mp hζ₁
    have him0 : ρ.im = 0 := by
      by_contra him_ne
      exact RiemannZeta.riemannZeta_ne_zero_of_re_le_zero_of_im_ne_zero (by linarith) him_ne hζ
    set d : ℂ := ρ - ((2 : ℂ) + (y : ℂ) * Complex.I)
    have hdist : ‖d‖ ≤ 4 := by simpa only [d, mem_closedBall, dist_eq_norm] using hball
    have hsq : ‖d‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg d]
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    have hd_re : d.re = ρ.re - 2 := by simp [d]
    have hd_im : d.im = -y := by simp [d, him0]
    rw [hd_re, hd_im] at hsq
    have hy2 : 4 ≤ y ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith
  · exact hstrip

private lemma subset_titchmarshPosBalls {T y : ℝ} (hylo : T < y) (hyhi : y < T + 1) (hT : 2 ≤ T) :
    RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (y : ℂ) * Complex.I) 4 ⊆
      titchmarshPosBalls T := by
  intro ρ hρ
  have hstrip := re_mem_Ioo_of_mem_closedBall_two_add
    (by rw [abs_of_pos (by linarith)]; linarith) hρ
  obtain ⟨hball, hζ₁⟩ := RiemannZeta.mem_zetaZerosInClosedBall.mp hρ
  have him_diff : |ρ.im - y| ≤ 4 := by
    have h := (Complex.abs_im_le_norm (ρ - ((2 : ℂ) + (y : ℂ) * Complex.I))).trans
      (by simpa only [mem_closedBall, dist_eq_norm] using hball)
    simpa using h
  have him_lo : T - 4 < ρ.im := by linarith [(abs_le.mp him_diff).1]
  have him_hi : ρ.im < T + 5 := by linarith [(abs_le.mp him_diff).2]
  have hmem_j : ∃ j ∈ Finset.range 4, |ρ.im - (T - 3 + 2 * (j : ℝ))| ≤ 2 := by
    by_cases h1 : ρ.im ≤ T - 1
    · exact ⟨0, by simp, by norm_num; rw [abs_le]; constructor <;> linarith⟩
    push Not at h1
    by_cases h2 : ρ.im ≤ T + 1
    · exact ⟨1, by simp, by norm_num; rw [abs_le]; constructor <;> linarith⟩
    push Not at h2
    by_cases h3 : ρ.im ≤ T + 3
    · exact ⟨2, by simp, by norm_num; rw [abs_le]; constructor <;> linarith⟩
    · exact ⟨3, by simp, by norm_num; rw [abs_le]; constructor <;> linarith⟩
  obtain ⟨j, hj, hj_im⟩ := hmem_j
  refine Finset.mem_biUnion.mpr ⟨j, hj, RiemannZeta.mem_zetaZerosInClosedBall.mpr ⟨?_, hζ₁⟩⟩
  rw [mem_closedBall, dist_eq_norm]
  have hre : |(ρ - ((2 : ℂ) + ((T - 3 + 2 * (j : ℝ) : ℝ) : ℂ) * Complex.I)).re| ≤ 2 := by
    simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero]
    rw [abs_le]; constructor <;> linarith [hstrip.1, hstrip.2]
  have him : |(ρ - ((2 : ℂ) + ((T - 3 + 2 * (j : ℝ) : ℝ) : ℂ) * Complex.I)).im| ≤ 2 := by
    simpa using hj_im
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

private lemma subset_titchmarshNegBalls {T y : ℝ} (hylo : T < y) (hyhi : y < T + 1) (hT : 2 ≤ T) :
    RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) 4 ⊆
      titchmarshNegBalls T := by
  intro ρ hρ
  have hstrip := re_mem_Ioo_of_mem_closedBall_two_add
    (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) hρ
  obtain ⟨hball, hζ₁⟩ := RiemannZeta.mem_zetaZerosInClosedBall.mp hρ
  have him_diff : |ρ.im - (-y)| ≤ 4 := by
    have h := (Complex.abs_im_le_norm (ρ - ((2 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I))).trans
      (by simpa only [mem_closedBall, dist_eq_norm] using hball)
    simpa using h
  have him_lo : -(T + 5) < ρ.im := by linarith [(abs_le.mp him_diff).1]
  have him_hi : ρ.im < -(T - 4) := by linarith [(abs_le.mp him_diff).2]
  have hmem_j : ∃ j ∈ Finset.range 4, |ρ.im - (-(T - 3 + 2 * (j : ℝ)))| ≤ 2 := by
    by_cases h1 : -(T - 1) ≤ ρ.im
    · exact ⟨0, by simp, by norm_num; rw [abs_le]; constructor <;> linarith⟩
    push Not at h1
    by_cases h2 : -(T + 1) ≤ ρ.im
    · exact ⟨1, by simp, by norm_num; rw [abs_le]; constructor <;> linarith⟩
    push Not at h2
    by_cases h3 : -(T + 3) ≤ ρ.im
    · exact ⟨2, by simp, by norm_num; rw [abs_le]; constructor <;> linarith⟩
    · exact ⟨3, by simp, by norm_num; rw [abs_le]; constructor <;> linarith⟩
  obtain ⟨j, hj, hj_im⟩ := hmem_j
  refine Finset.mem_biUnion.mpr ⟨j, hj, RiemannZeta.mem_zetaZerosInClosedBall.mpr ⟨?_, hζ₁⟩⟩
  rw [mem_closedBall, dist_eq_norm]
  have hre : |(ρ - ((2 : ℂ) + ((-(T - 3 + 2 * (j : ℝ)) : ℝ) : ℂ) * Complex.I)).re| ≤ 2 := by
    simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero]
    rw [abs_le]; constructor <;> linarith [hstrip.1, hstrip.2]
  have him : |(ρ - ((2 : ℂ) + ((-(T - 3 + 2 * (j : ℝ)) : ℝ) : ℂ) * Complex.I)).im| ≤ 2 := by
    simpa using hj_im
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℕ) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    omega

private lemma exists_good_height_multiscale :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ T : ℝ, 2 ≤ T →
      ∃ T' : ℝ, T < T' ∧ T' < T + 1 ∧
        (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T') ∧
        ∀ k : ℕ, titchmarshWeightedSum T k T' ≤ K₀ * (2 / 3 : ℝ) ^ k * Real.log T := by
  obtain ⟨C₂, hC₂, hcnt⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  set K₀ : ℝ := 3840 * C₂ + 2
  refine ⟨K₀, by positivity, fun T hT ↦ ?_⟩
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog_shift : ∀ j ∈ Finset.range 4,
      Real.log (|T - 3 + 2 * (j : ℝ)| + 2) ≤ 3 * Real.log T := by
    intro j hj
    have hj_le : (j : ℝ) ≤ 3 := by exact_mod_cast (by have := Finset.mem_range.mp hj; omega)
    have hj_nn : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have habs_val : |T - 3 + 2 * (j : ℝ)| ≤ T + 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs : |T - 3 + 2 * (j : ℝ)| + 2 ≤ T + 5 := by linarith
    have hT3 : T + 5 ≤ T ^ 3 := by
      have : T ^ 3 = T * T ^ 2 := by ring
      have : 4 ≤ T ^ 2 := by nlinarith
      nlinarith
    calc Real.log (|T - 3 + 2 * (j : ℝ)| + 2)
        ≤ Real.log (T ^ 3) := Real.log_le_log (by positivity) (habs.trans hT3)
      _ = 3 * Real.log T := by rw [Real.log_pow]; ring
  have hsum_pos : ((∑ ρ ∈ titchmarshPosBalls T, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤
      12 * C₂ * Real.log T := by
    have hbi : ∑ ρ ∈ titchmarshPosBalls T, RiemannZeta.zetaZeroOrder ρ ≤
        ∑ j ∈ Finset.range 4,
          ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall
            ((2 : ℂ) + ((T - 3 + 2 * (j : ℝ) : ℝ) : ℂ) * Complex.I) 4,
            RiemannZeta.zetaZeroOrder ρ :=
      sum_biUnion_le_nat (Finset.range 4) _ _
    calc ((∑ ρ ∈ titchmarshPosBalls T, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ)
        ≤ ∑ j ∈ Finset.range 4,
            ((∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall
              ((2 : ℂ) + ((T - 3 + 2 * (j : ℝ) : ℝ) : ℂ) * Complex.I) 4,
              RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by exact_mod_cast hbi
      _ ≤ ∑ _ ∈ Finset.range 4, (3 * C₂ * Real.log T) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            calc _ ≤ C₂ * Real.log (|T - 3 + 2 * (j : ℝ)| + 2) := hcnt _
              _ ≤ C₂ * (3 * Real.log T) := mul_le_mul_of_nonneg_left (hlog_shift j hj) hC₂.le
              _ = 3 * C₂ * Real.log T := by ring
      _ = 12 * C₂ * Real.log T := by simp; ring
  have hsum_neg : ((∑ ρ ∈ titchmarshNegBalls T, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤
      12 * C₂ * Real.log T := by
    have hbi : ∑ ρ ∈ titchmarshNegBalls T, RiemannZeta.zetaZeroOrder ρ ≤
        ∑ j ∈ Finset.range 4,
          ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall
            ((2 : ℂ) + ((-(T - 3 + 2 * (j : ℝ)) : ℝ) : ℂ) * Complex.I) 4,
            RiemannZeta.zetaZeroOrder ρ :=
      sum_biUnion_le_nat (Finset.range 4) _ _
    calc ((∑ ρ ∈ titchmarshNegBalls T, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ)
        ≤ ∑ j ∈ Finset.range 4,
            ((∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall
              ((2 : ℂ) + ((-(T - 3 + 2 * (j : ℝ)) : ℝ) : ℂ) * Complex.I) 4,
              RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by exact_mod_cast hbi
      _ ≤ ∑ _ ∈ Finset.range 4, (3 * C₂ * Real.log T) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have h1 := hcnt (-(T - 3 + 2 * (j : ℝ)))
            rw [abs_neg] at h1
            calc _ ≤ C₂ * Real.log (|T - 3 + 2 * (j : ℝ)| + 2) := h1
              _ ≤ C₂ * (3 * Real.log T) := mul_le_mul_of_nonneg_left (hlog_shift j hj) hC₂.le
              _ = 3 * C₂ * Real.log T := by ring
      _ = 12 * C₂ * Real.log T := by simp; ring
  have hsqrt_scale : ∀ k : ℕ, Real.sqrt (2 * titchmarshScale k) ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    have hsq : 2 * titchmarshScale k ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := by
      dsimp only [titchmarshScale]
      rw [pow_succ', ← mul_assoc, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
        show ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hG_meas : ∀ k : ℕ, Measurable (fun y : ℝ ↦
      ENNReal.ofReal ((3 / 2 : ℝ) ^ k * titchmarshWeightedSum T k y)) := by
    intro k
    refine Measurable.ennreal_ofReal (measurable_const.mul (Measurable.add ?_ ?_))
    · refine Finset.measurable_sum _ fun ρ _ ↦ measurable_const.mul ?_
      exact Real.measurable_log.comp (measurable_const.add
        (measurable_const.div ((measurable_id.sub_const ρ.im).pow_const 2)))
    · refine Finset.measurable_sum _ fun ρ _ ↦ measurable_const.mul ?_
      exact Real.measurable_log.comp (measurable_const.add
        (measurable_const.div ((measurable_id.neg.sub_const ρ.im).pow_const 2)))
  have hG_int_le : ∀ k : ℕ,
      ∫⁻ y in Set.Ioo T (T + 1),
          ENNReal.ofReal ((3 / 2 : ℝ) ^ k * titchmarshWeightedSum T k y) ≤
        ENNReal.ofReal (480 * C₂ * Real.log T * (3 / 4 : ℝ) ^ k) := by
    intro k
    have hlog_nn1 : ∀ ρ : ℂ, ∀ y : ℝ,
        0 ≤ Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (y - ρ.im) ^ 2) := fun ρ y ↦
      Real.log_nonneg (by have : 0 ≤ 4 * (titchmarshScale k) ^ 2 / (y - ρ.im) ^ 2 := by positivity
                          linarith)
    have hlog_nn2 : ∀ ρ : ℂ, ∀ y : ℝ,
        0 ≤ Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (-y - ρ.im) ^ 2) := fun ρ y ↦
      Real.log_nonneg (by have : 0 ≤ 4 * (titchmarshScale k) ^ 2 / (-y - ρ.im) ^ 2 := by positivity
                          linarith)
    have hterm_nn1 : ∀ ρ : ℂ, ∀ y : ℝ,
        0 ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) *
          Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (y - ρ.im) ^ 2) := fun ρ y ↦
      mul_nonneg (Nat.cast_nonneg _) (hlog_nn1 ρ y)
    have hterm_nn2 : ∀ ρ : ℂ, ∀ y : ℝ,
        0 ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) *
          Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (-y - ρ.im) ^ 2) := fun ρ y ↦
      mul_nonneg (Nat.cast_nonneg _) (hlog_nn2 ρ y)
    let fPos : ℝ → ℝ≥0∞ := fun y ↦ ∑ ρ ∈ titchmarshPosBalls T,
      ENNReal.ofReal (RiemannZeta.zetaZeroOrder ρ : ℝ) *
        ENNReal.ofReal (Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (y - ρ.im) ^ 2))
    let fNeg : ℝ → ℝ≥0∞ := fun y ↦ ∑ ρ ∈ titchmarshNegBalls T,
      ENNReal.ofReal (RiemannZeta.zetaZeroOrder ρ : ℝ) *
        ENNReal.ofReal (Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (-y - ρ.im) ^ 2))
    have hsplit_ofReal : (fun y : ℝ ↦
        ENNReal.ofReal ((3 / 2 : ℝ) ^ k * titchmarshWeightedSum T k y)) =
          fun y : ℝ ↦ ENNReal.ofReal ((3 / 2 : ℝ) ^ k) * (fPos y + fNeg y) := by
      ext y
      dsimp only [titchmarshWeightedSum, fPos, fNeg]
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (Finset.sum_nonneg fun ρ _ ↦ hterm_nn1 ρ y)
          (Finset.sum_nonneg fun ρ _ ↦ hterm_nn2 ρ y),
        ENNReal.ofReal_sum_of_nonneg (fun ρ _ ↦ hterm_nn1 ρ y),
        ENNReal.ofReal_sum_of_nonneg (fun ρ _ ↦ hterm_nn2 ρ y)]
      congr 2 <;> refine Finset.sum_congr rfl fun ρ _ ↦ ENNReal.ofReal_mul (Nat.cast_nonneg _)
    have hm_pos : ∀ ρ ∈ titchmarshPosBalls T, Measurable fun y : ℝ ↦
        ENNReal.ofReal (RiemannZeta.zetaZeroOrder ρ : ℝ) *
          ENNReal.ofReal (Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (y - ρ.im) ^ 2)) :=
      fun ρ _ ↦ measurable_const.mul (Real.measurable_log.comp
        (measurable_const.add (measurable_const.div
          ((measurable_id.sub_const ρ.im).pow_const 2)))).ennreal_ofReal
    have hm_neg : ∀ ρ ∈ titchmarshNegBalls T, Measurable fun y : ℝ ↦
        ENNReal.ofReal (RiemannZeta.zetaZeroOrder ρ : ℝ) *
          ENNReal.ofReal (Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (-y - ρ.im) ^ 2)) :=
      fun ρ _ ↦ measurable_const.mul (Real.measurable_log.comp
        (measurable_const.add (measurable_const.div
          ((measurable_id.neg.sub_const ρ.im).pow_const 2)))).ennreal_ofReal
    have hfPos_meas : Measurable fPos := Finset.measurable_sum _ hm_pos
    have hfNeg_meas : Measurable fNeg := Finset.measurable_sum _ hm_neg
    have hpos_each : ∀ ρ ∈ titchmarshPosBalls T,
        ∫⁻ y in Set.Ioo T (T + 1),
          ENNReal.ofReal (RiemannZeta.zetaZeroOrder ρ : ℝ) *
            ENNReal.ofReal (Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (y - ρ.im) ^ 2)) ≤
          ENNReal.ofReal ((RiemannZeta.zetaZeroOrder ρ : ℝ) * (20 * (1 / 2 : ℝ) ^ k)) := by
      intro ρ _
      have hm_log : Measurable fun y : ℝ ↦
          ENNReal.ofReal (Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (y - ρ.im) ^ 2)) :=
        (Real.measurable_log.comp (measurable_const.add (measurable_const.div
          ((measurable_id.sub_const ρ.im).pow_const 2)))).ennreal_ofReal
      rw [lintegral_const_mul _ hm_log]
      calc ENNReal.ofReal (RiemannZeta.zetaZeroOrder ρ : ℝ) *
            ∫⁻ y in Set.Ioo T (T + 1),
              ENNReal.ofReal (Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (y - ρ.im) ^ 2))
          ≤ ENNReal.ofReal (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              ENNReal.ofReal (20 * Real.sqrt (2 * titchmarshScale k)) :=
            mul_le_mul_right (lintegral_log_one_add_div_sq_le (titchmarshScale_pos k) T ρ.im) _
        _ ≤ ENNReal.ofReal (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              ENNReal.ofReal (20 * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (hsqrt_scale k) (by norm_num))) _
        _ = ENNReal.ofReal ((RiemannZeta.zetaZeroOrder ρ : ℝ) * (20 * (1 / 2 : ℝ) ^ k)) :=
            (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
    have hneg_each : ∀ ρ ∈ titchmarshNegBalls T,
        ∫⁻ y in Set.Ioo T (T + 1),
          ENNReal.ofReal (RiemannZeta.zetaZeroOrder ρ : ℝ) *
            ENNReal.ofReal (Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (-y - ρ.im) ^ 2)) ≤
          ENNReal.ofReal ((RiemannZeta.zetaZeroOrder ρ : ℝ) * (20 * (1 / 2 : ℝ) ^ k)) := by
      intro ρ _
      have hsq_eq : ∀ y : ℝ, (-y - ρ.im) ^ 2 = (y - (-ρ.im)) ^ 2 := fun y ↦ by ring
      simp_rw [hsq_eq]
      have hm_log : Measurable fun y : ℝ ↦
          ENNReal.ofReal (Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (y - (-ρ.im)) ^ 2)) :=
        (Real.measurable_log.comp (measurable_const.add (measurable_const.div
          ((measurable_id.sub_const (-ρ.im)).pow_const 2)))).ennreal_ofReal
      rw [lintegral_const_mul _ hm_log]
      calc ENNReal.ofReal (RiemannZeta.zetaZeroOrder ρ : ℝ) *
            ∫⁻ y in Set.Ioo T (T + 1),
              ENNReal.ofReal (Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (y - (-ρ.im)) ^ 2))
          ≤ ENNReal.ofReal (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              ENNReal.ofReal (20 * Real.sqrt (2 * titchmarshScale k)) :=
            mul_le_mul_right (lintegral_log_one_add_div_sq_le (titchmarshScale_pos k) T (-ρ.im)) _
        _ ≤ ENNReal.ofReal (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              ENNReal.ofReal (20 * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (hsqrt_scale k) (by norm_num))) _
        _ = ENNReal.ofReal ((RiemannZeta.zetaZeroOrder ρ : ℝ) * (20 * (1 / 2 : ℝ) ^ k)) :=
            (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
    have hadd_lint :
        ∫⁻ y in Set.Ioo T (T + 1), ENNReal.ofReal ((3 / 2 : ℝ) ^ k) * (fPos y + fNeg y) =
          ENNReal.ofReal ((3 / 2 : ℝ) ^ k) *
            ((∑ ρ ∈ titchmarshPosBalls T, ∫⁻ y in Set.Ioo T (T + 1),
                ENNReal.ofReal (RiemannZeta.zetaZeroOrder ρ : ℝ) *
                  ENNReal.ofReal (Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (y - ρ.im) ^ 2))) +
             (∑ ρ ∈ titchmarshNegBalls T, ∫⁻ y in Set.Ioo T (T + 1),
                ENNReal.ofReal (RiemannZeta.zetaZeroOrder ρ : ℝ) *
                  ENNReal.ofReal (Real.log (1 + 4 * (titchmarshScale k) ^ 2 /
                    (-y - ρ.im) ^ 2)))) := by
      have hmul :
          ∫⁻ y in Set.Ioo T (T + 1), ENNReal.ofReal ((3 / 2 : ℝ) ^ k) * (fPos y + fNeg y) =
            ENNReal.ofReal ((3 / 2 : ℝ) ^ k) *
              ∫⁻ y in Set.Ioo T (T + 1), fPos y + fNeg y :=
        lintegral_const_mul _ (hfPos_meas.add hfNeg_meas)
      rw [hmul, lintegral_add_left hfPos_meas]
      congr 1
      rw [← lintegral_finsetSum _ hm_pos, ← lintegral_finsetSum _ hm_neg]
    rw [hsplit_ofReal, hadd_lint]
    calc ENNReal.ofReal ((3 / 2 : ℝ) ^ k) *
          ((∑ ρ ∈ titchmarshPosBalls T, _) + (∑ ρ ∈ titchmarshNegBalls T, _))
        ≤ ENNReal.ofReal ((3 / 2 : ℝ) ^ k) *
          ((∑ ρ ∈ titchmarshPosBalls T,
              ENNReal.ofReal ((RiemannZeta.zetaZeroOrder ρ : ℝ) * (20 * (1 / 2 : ℝ) ^ k))) +
           (∑ ρ ∈ titchmarshNegBalls T,
              ENNReal.ofReal ((RiemannZeta.zetaZeroOrder ρ : ℝ) * (20 * (1 / 2 : ℝ) ^ k)))) := by
          have hs1 := Finset.sum_le_sum hpos_each
          have hs2 := Finset.sum_le_sum hneg_each
          gcongr
      _ = ENNReal.ofReal ((3 / 2 : ℝ) ^ k *
            ((((∑ ρ ∈ titchmarshPosBalls T, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) +
              ((∑ ρ ∈ titchmarshNegBalls T, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ)) *
              (20 * (1 / 2 : ℝ) ^ k))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
            ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
            ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (Finset.sum_nonneg fun _ _ ↦ by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
          push_cast; rfl
      _ ≤ ENNReal.ofReal (480 * C₂ * Real.log T * (3 / 4 : ℝ) ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have htot : (((∑ ρ ∈ titchmarshPosBalls T, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) +
              ((∑ ρ ∈ titchmarshNegBalls T, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ)) ≤
              24 * C₂ * Real.log T := by linarith
          have hpow_prod : (3 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = (3 / 4 : ℝ) ^ k := by
            rw [← mul_pow]; norm_num
          calc (3 / 2 : ℝ) ^ k *
                ((((∑ ρ ∈ titchmarshPosBalls T, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) +
                  ((∑ ρ ∈ titchmarshNegBalls T, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ)) *
                  (20 * (1 / 2 : ℝ) ^ k))
              ≤ (3 / 2 : ℝ) ^ k * ((24 * C₂ * Real.log T) * (20 * (1 / 2 : ℝ) ^ k)) := by gcongr
            _ = 480 * C₂ * Real.log T * ((3 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by ring
            _ = 480 * C₂ * Real.log T * (3 / 4 : ℝ) ^ k := by rw [hpow_prod]
  set B_T : ℝ := (K₀ / 2) * Real.log T
  have hB_T_pos : 0 < B_T := mul_pos (by dsimp only [K₀]; positivity) hlogT_pos
  have htsum_int :
      ∫⁻ y in Set.Ioo T (T + 1),
          (∑' k : ℕ, ENNReal.ofReal ((3 / 2 : ℝ) ^ k * titchmarshWeightedSum T k y)) ≤
        ENNReal.ofReal B_T := by
    rw [MeasureTheory.lintegral_tsum (fun k ↦ (hG_meas k).aemeasurable)]
    have hgeom : HasSum (fun k : ℕ ↦ 480 * C₂ * Real.log T * (3 / 4 : ℝ) ^ k)
        (1920 * C₂ * Real.log T) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left
        (480 * C₂ * Real.log T)
      convert hg using 1; ring
    calc ∑' k : ℕ, ∫⁻ y in Set.Ioo T (T + 1),
            ENNReal.ofReal ((3 / 2 : ℝ) ^ k * titchmarshWeightedSum T k y)
        ≤ ∑' k : ℕ, ENNReal.ofReal (480 * C₂ * Real.log T * (3 / 4 : ℝ) ^ k) :=
          tsum_le_tsum hG_int_le
      _ = ENNReal.ofReal (1920 * C₂ * Real.log T) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom.summable, hgeom.tsum_eq]
      _ ≤ ENNReal.ofReal B_T := by
          refine ENNReal.ofReal_le_ofReal ?_; dsimp only [B_T, K₀]; linarith
  set F : Finset ℝ := (titchmarshPosBalls T ∪ titchmarshNegBalls T).image fun ρ ↦ |ρ.im|
  set E : Set ℝ := Set.Ioo T (T + 1) \ (F : Set ℝ)
  have hE_vol : volume E = 1 := by
    have hF0 : volume (F : Set ℝ) = 0 := F.countable_toSet.measure_zero volume
    rw [measure_sdiff_null hF0, Real.volume_Ioo, show T + 1 - T = 1 by ring, ENNReal.ofReal_one]
  have hexists_good : ∃ T' ∈ E,
      (∑' k : ℕ, ENNReal.ofReal ((3 / 2 : ℝ) ^ k * titchmarshWeightedSum T k T')) ≤
        ENNReal.ofReal (2 * B_T) := by
    by_contra hnone
    push Not at hnone
    have hge : ∀ y ∈ E, ENNReal.ofReal (2 * B_T) ≤
        ∑' k : ℕ, ENNReal.ofReal ((3 / 2 : ℝ) ^ k * titchmarshWeightedSum T k y) :=
      fun y hy ↦ (hnone y hy).le
    have hlow : ENNReal.ofReal (2 * B_T) ≤
        ∫⁻ y in Set.Ioo T (T + 1),
          (∑' k : ℕ, ENNReal.ofReal ((3 / 2 : ℝ) ^ k * titchmarshWeightedSum T k y)) := by
      calc ENNReal.ofReal (2 * B_T)
          = ENNReal.ofReal (2 * B_T) * volume E := by rw [hE_vol, mul_one]
        _ = ∫⁻ _ in E, ENNReal.ofReal (2 * B_T) := (setLIntegral_const E _).symm
        _ ≤ ∫⁻ y in E,
              (∑' k : ℕ, ENNReal.ofReal ((3 / 2 : ℝ) ^ k * titchmarshWeightedSum T k y)) :=
            setLIntegral_mono' (measurableSet_Ioo.diff F.finite_toSet.measurableSet) hge
        _ ≤ ∫⁻ y in Set.Ioo T (T + 1),
              (∑' k : ℕ, ENNReal.ofReal ((3 / 2 : ℝ) ^ k * titchmarshWeightedSum T k y)) :=
            lintegral_mono_set Set.sdiff_subset
    have hreal := (ENNReal.ofReal_le_ofReal_iff hB_T_pos.le).mp (hlow.trans htsum_int)
    linarith
  obtain ⟨T', ⟨⟨hT'_lo, hT'_hi⟩, hT'_notF⟩, hT'_sum⟩ := hexists_good
  refine ⟨T', hT'_lo, hT'_hi, ?_, fun k ↦ ?_⟩
  · intro ρ hζ hEq
    have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at hEq; linarith
    have hζ₁ : riemannZeta₁ ρ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζ
    have him_ne0 : ρ.im ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hEq; linarith
    have hstrip : 0 < ρ.re ∧ ρ.re < 1 := by
      rcases RiemannZeta.re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hζ₁ with hle | hs
      · exact absurd hζ
          (RiemannZeta.riemannZeta_ne_zero_of_re_le_zero_of_im_ne_zero (by linarith) him_ne0)
      · exact hs
    apply hT'_notF
    simp only [Finset.mem_coe, F, Finset.mem_image, Finset.mem_union]
    refine ⟨ρ, ?_, hEq⟩
    rcases le_or_gt 0 ρ.im with hnn | hneg
    · left; apply subset_titchmarshPosBalls hT'_lo hT'_hi hT
      rw [RiemannZeta.mem_zetaZerosInClosedBall]; refine ⟨?_, hζ₁⟩
      rw [mem_closedBall, dist_eq_norm]
      have him_eq : ρ.im = T' := by rwa [abs_of_nonneg hnn] at hEq
      have hre : |(ρ - ((2 : ℂ) + (T' : ℂ) * Complex.I)).re| ≤ 2 := by
        simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        rw [abs_le]; constructor <;> linarith
      have him : |(ρ - ((2 : ℂ) + (T' : ℂ) * Complex.I)).im| = 0 := by simp [him_eq]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    · right; apply subset_titchmarshNegBalls hT'_lo hT'_hi hT
      rw [RiemannZeta.mem_zetaZerosInClosedBall]; refine ⟨?_, hζ₁⟩
      rw [mem_closedBall, dist_eq_norm]
      have him_eq : ρ.im = -T' := by rw [abs_of_neg hneg] at hEq; linarith
      have hre : |(ρ - ((2 : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)).re| ≤ 2 := by
        simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        rw [abs_le]; constructor <;> linarith
      have him : |(ρ - ((2 : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)).im| = 0 := by simp [him_eq]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  · have hk_le : ENNReal.ofReal ((3 / 2 : ℝ) ^ k * titchmarshWeightedSum T k T') ≤
        ENNReal.ofReal (2 * B_T) := (le_tsum _ k).trans hT'_sum
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * B_T)).mp hk_le
    have h2B_eq : 2 * B_T = K₀ * Real.log T := by dsimp only [B_T]; ring
    rw [h2B_eq] at hreal
    have hmul := mul_le_mul_of_nonneg_left hreal (by positivity : 0 ≤ (2 / 3 : ℝ) ^ k)
    have hcancel : (2 / 3 : ℝ) ^ k * ((3 / 2 : ℝ) ^ k * titchmarshWeightedSum T k T') =
        titchmarshWeightedSum T k T' := by
      rw [← mul_assoc, ← mul_pow, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_pow, one_mul]
    rw [hcancel] at hmul
    linarith [show (2 / 3 : ℝ) ^ k * (K₀ * Real.log T) = K₀ * (2 / 3 : ℝ) ^ k * Real.log T by ring]

private lemma hasDerivAt_log_norm_riemannZeta_horizontal {u y : ℝ} (hy : y ≠ 0)
    (hζ : riemannZeta ((u : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log ‖riemannZeta ((x : ℂ) + (y : ℂ) * Complex.I)‖)
      (logDeriv riemannZeta ((u : ℂ) + (y : ℂ) * Complex.I)).re u := by
  set z₀ : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
  have hz₀_ne1 : z₀ ≠ 1 := fun h ↦ hy (by simpa [z₀] using congrArg Complex.im h)
  have hev_nz : ∀ᶠ z in 𝓝 z₀, z ≠ 1 ∧ riemannZeta z ≠ 0 :=
    (eventually_ne_nhds hz₀_ne1).and
      ((differentiableAt_riemannZeta hz₀_ne1).continuousAt.eventually_ne hζ)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev_nz
  have hsc : IsSimplyConnected (ball z₀ r) := by
    have : ContractibleSpace (ball z₀ r) := Metric.contractibleSpace_ball hr
    exact SimplyConnectedSpace.ofContractible _
  have hζ_diff : DifferentiableOn ℂ riemannZeta (ball z₀ r) := fun z hz ↦
    (differentiableAt_riemannZeta (hball (mem_ball.mp hz)).1).differentiableWithinAt
  obtain ⟨bL, hbLd, hbLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hζ_diff
    (by rintro ⟨z, hz, hz0⟩; exact (hball (mem_ball.mp hz)).2 hz0)
  have hz₀_mem : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hbL_deriv : HasDerivAt bL (logDeriv riemannZeta z₀) z₀ := by
    have hd := (hbLd z₀ hz₀_mem).differentiableAt (isOpen_ball.mem_nhds hz₀_mem)
    rw [← TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hbLd hbLeq hz₀_mem]
    exact hd.hasDerivAt
  have hline : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) 1 u := by
    simpa using ((hasDerivAt_id u).ofReal_comp).add_const ((y : ℂ) * Complex.I)
  have hcomp : HasDerivAt (fun x : ℝ ↦ bL ((x : ℂ) + (y : ℂ) * Complex.I))
      (logDeriv riemannZeta z₀) u := by
    change HasDerivAt (bL ∘ fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) (logDeriv riemannZeta z₀) u
    simpa using hbL_deriv.scomp u hline
  have hre : HasDerivAt (fun x : ℝ ↦ (bL ((x : ℂ) + (y : ℂ) * Complex.I)).re)
      (logDeriv riemannZeta z₀).re u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hcomp
  refine hre.congr_of_eventuallyEq ?_
  filter_upwards [hline.continuousAt.eventually (isOpen_ball.mem_nhds hz₀_mem)] with x hx
  have hx' : Complex.exp (bL ((x : ℂ) + (y : ℂ) * Complex.I)) =
      riemannZeta ((x : ℂ) + (y : ℂ) * Complex.I) := hbLeq hx
  rw [← hx', Complex.norm_exp, Real.log_exp]

private lemma continuousOn_re_logDeriv_riemannZeta_horizontal {a b y : ℝ} (hy : y ≠ 0)
    (hζ : ∀ x ∈ Set.uIcc a b, riemannZeta ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    ContinuousOn (fun x : ℝ ↦ (logDeriv riemannZeta ((x : ℂ) + (y : ℂ) * Complex.I)).re)
      (Set.uIcc a b) := by
  have hcont_d1 : Continuous (deriv riemannZeta₁) :=
    (differentiable_riemannZeta₁.contDiff (n := ⊤)).continuous_deriv le_top
  refine Complex.continuous_re.comp_continuousOn fun x hx ↦ ?_
  have hline : Continuous fun u : ℝ ↦ (u : ℂ) + (y : ℂ) * Complex.I :=
    Complex.continuous_ofReal.add continuous_const
  set s : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hs1 : s ≠ 1 := fun h ↦ hy (by simpa [s] using congrArg Complex.im h)
  have hζ₁_ne : riemannZeta₁ s ≠ 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hs1).not.mpr (hζ x hx)
  have hev_ζ₁ : ∀ᶠ u : ℝ in 𝓝 x, riemannZeta₁ ((u : ℂ) + (y : ℂ) * Complex.I) ≠ 0 :=
    (differentiable_riemannZeta₁.continuous.comp hline).continuousAt.eventually_ne hζ₁_ne
  have heq : (fun u : ℝ ↦ logDeriv riemannZeta ((u : ℂ) + (y : ℂ) * Complex.I)) =ᶠ[𝓝 x]
      fun u : ℝ ↦
        deriv riemannZeta₁ ((u : ℂ) + (y : ℂ) * Complex.I) /
          riemannZeta₁ ((u : ℂ) + (y : ℂ) * Complex.I) -
        (((u : ℂ) + (y : ℂ) * Complex.I) - 1)⁻¹ := by
    filter_upwards [hev_ζ₁] with u hζ₁u
    set su : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
    have hsu1 : su ≠ 1 := fun h ↦ hy (by simpa [su] using congrArg Complex.im h)
    have hsub1 : su - 1 ≠ 0 := sub_ne_zero.mpr hsu1
    rw [logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hsu1,
      riemannZeta_eq_inv_sub_mul hsu1]
    field_simp [hsub1, hζ₁u]; ring
  have hcont_rhs : ContinuousAt
      (fun u : ℝ ↦
        deriv riemannZeta₁ ((u : ℂ) + (y : ℂ) * Complex.I) /
          riemannZeta₁ ((u : ℂ) + (y : ℂ) * Complex.I) -
        (((u : ℂ) + (y : ℂ) * Complex.I) - 1)⁻¹) x := by
    refine ContinuousAt.sub ?_ ?_
    · exact ((hcont_d1.comp hline).continuousAt).div
        (differentiable_riemannZeta₁.continuous.comp hline).continuousAt hζ₁_ne
    · exact ((hline.sub continuous_const).continuousAt).inv₀ (sub_ne_zero.mpr hs1)
  exact (hcont_rhs.congr_of_eventuallyEq heq).continuousWithinAt

private lemma exists_norm_chi_factor_ge {B : ℝ} (hB : 1 / 2 ≤ B) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ B → 2 ≤ |w.im| →
      c₀ ≤ ‖(2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
        Complex.cos ((Real.pi : ℂ) * w / 2)‖ := by
  obtain ⟨c₁, _, hc₁, _, hst⟩ := RiemannZeta.exists_stirling_bounds_on_strip (B := B) (by linarith)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set c₀ : ℝ := (1 / 2) * (2 * Real.pi) ^ (-B) * c₁
  refine ⟨c₀, by positivity, fun w hw_lo hw_hi him ↦ ?_⟩
  have hGamma_lo : c₁ * Real.exp (-Real.pi * |w.im| / 2) ≤ ‖Complex.Gamma w‖ := by
    have h1 := (hst w (by linarith) hw_hi).1
    have hrpow1 : 1 ≤ (1 + |w.im|) ^ (w.re - 1 / 2) :=
      Real.one_le_rpow (by linarith [abs_nonneg w.im]) (by linarith)
    calc c₁ * Real.exp (-Real.pi * |w.im| / 2)
        = c₁ * 1 * Real.exp (-Real.pi * |w.im| / 2) := by ring
      _ ≤ c₁ * (1 + |w.im|) ^ (w.re - 1 / 2) * Real.exp (-Real.pi * |w.im| / 2) := by gcongr
      _ ≤ ‖Complex.Gamma w‖ := h1
  have h2pi_lo : (2 * Real.pi) ^ (-B) ≤ ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
  have hcos_lo : (1 / 4 : ℝ) * Real.exp (Real.pi * |w.im| / 2) ≤
      ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ := by
    set z : ℂ := (Real.pi : ℂ) * w / 2
    have hzim_abs : |z.im| = Real.pi * |w.im| / 2 := by
      have hzim : z.im = Real.pi * w.im / 2 := by simp [z, Complex.div_ofNat_im]
      rw [hzim, abs_div, abs_mul, abs_of_pos Real.pi_pos, show |(2 : ℝ)| = 2 by norm_num]
    have hzim_ge1 : 1 ≤ |z.im| := by rw [hzim_abs]; nlinarith [Real.pi_gt_three]
    have hexp_half : Real.exp (-|z.im|) ≤ (1 / 2 : ℝ) * Real.exp |z.im| := by
      have h2e : 2 ≤ Real.exp (2 * |z.im|) := by linarith [Real.add_one_le_exp (2 * |z.im|)]
      have hmul := mul_le_mul_of_nonneg_right h2e (Real.exp_pos (-|z.im|)).le
      rw [← Real.exp_add, show 2 * |z.im| + -|z.im| = |z.im| by ring] at hmul; linarith
    have hrev : Real.exp |z.im| - Real.exp (-|z.im|) ≤
        ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ := by
      have h1 : |‖Complex.exp (z * Complex.I)‖ - ‖Complex.exp (-z * Complex.I)‖| ≤
          ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ := by
        simpa [sub_neg_eq_add] using
          abs_norm_sub_norm_le (Complex.exp (z * Complex.I)) (-Complex.exp (-z * Complex.I))
      have hre1 : (z * Complex.I).re = -z.im := by simp
      have hre2 : (-z * Complex.I).re = z.im := by simp
      rw [Complex.norm_exp, Complex.norm_exp, hre1, hre2] at h1
      have habs_exp : |Real.exp (-z.im) - Real.exp z.im| =
          Real.exp |z.im| - Real.exp (-|z.im|) := by
        rcases le_total 0 z.im with hz0 | hz0
        · rw [abs_of_nonneg hz0, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
        · rw [abs_of_nonpos hz0, neg_neg,
            abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
      rwa [habs_exp] at h1
    rw [Complex.cos, norm_div, Complex.norm_ofNat, ← hzim_abs]; linarith
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc c₀
      = 2 * (2 * Real.pi) ^ (-B) * (c₁ * Real.exp (-Real.pi * |w.im| / 2)) *
          ((1 / 4 : ℝ) * Real.exp (Real.pi * |w.im| / 2)) := by
          have hexp_cancel :
              Real.exp (-Real.pi * |w.im| / 2) * Real.exp (Real.pi * |w.im| / 2) = 1 := by
            rw [← Real.exp_add, show -Real.pi * |w.im| / 2 + Real.pi * |w.im| / 2 = 0 by ring,
              Real.exp_zero]
          calc c₀ = (1 / 2) * (2 * Real.pi) ^ (-B) * c₁ * 1 := by dsimp only [c₀]; ring
            _ = (1 / 2) * (2 * Real.pi) ^ (-B) * c₁ *
                  (Real.exp (-Real.pi * |w.im| / 2) * Real.exp (Real.pi * |w.im| / 2)) := by
                rw [hexp_cancel]
            _ = _ := by ring
    _ ≤ 2 * ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ * ‖Complex.Gamma w‖ *
          ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ := by gcongr

private lemma integral_re_div_critical_zero_le {σ sc y γ : ℝ} (hsc : 0 < sc)
    (_hσ : σ ≤ 1 / 2 + 2 * sc) (hy : y ≠ γ) :
    ∫ u in σ..(1 / 2 + 2 * sc),
        (((1 : ℂ) / (((u : ℂ) + (y : ℂ) * Complex.I) -
          ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))).re) ≤
      (1 / 2 : ℝ) * Real.log (1 + 4 * sc ^ 2 / (y - γ) ^ 2) := by
  have hv2_pos : 0 < (y - γ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
  have hden_pos : ∀ u : ℝ, 0 < (u - 1 / 2) ^ 2 + (y - γ) ^ 2 := fun u ↦
    add_pos_of_nonneg_of_pos (sq_nonneg _) hv2_pos
  have hre_eq : ∀ u : ℝ,
      (((1 : ℂ) / (((u : ℂ) + (y : ℂ) * Complex.I) -
        ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))).re) =
        (u - 1 / 2) / ((u - 1 / 2) ^ 2 + (y - γ) ^ 2) := by
    intro u
    have hdiff : ((u : ℂ) + (y : ℂ) * Complex.I) - ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) =
        ((u - 1 / 2 : ℝ) : ℂ) + ((y - γ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hdiff, one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    ring
  simp_rw [hre_eq]
  let F : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * Real.log ((u - 1 / 2) ^ 2 + (y - γ) ^ 2)
  have hderiv : ∀ u ∈ Set.uIcc σ (1 / 2 + 2 * sc),
      HasDerivAt F ((u - 1 / 2) / ((u - 1 / 2) ^ 2 + (y - γ) ^ 2)) u := by
    intro u _
    have h_inner : HasDerivAt (fun x : ℝ ↦ (x - 1 / 2 : ℝ) ^ 2 + (y - γ) ^ 2)
        (2 * (u - 1 / 2)) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 u := (hasDerivAt_id u).sub_const _
      have h2 : HasDerivAt (fun x : ℝ ↦ (x - 1 / 2) ^ 2) (2 * (u - 1 / 2)) u := by
        convert h1.fun_pow' 2 using 1
        norm_num [Finset.sum_range_succ]; ring
      exact h2.add_const ((y - γ) ^ 2)
    have hd_log := (h_inner.log (hden_pos u).ne').const_mul (1 / 2 : ℝ)
    convert hd_log using 1; field_simp [(hden_pos u).ne']
  have hint : IntervalIntegrable (fun u : ℝ ↦ (u - 1 / 2) / ((u - 1 / 2) ^ 2 + (y - γ) ^ 2))
      volume σ (1 / 2 + 2 * sc) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuousOn_id.sub continuousOn_const).div
      (((continuousOn_id.sub continuousOn_const).pow 2).add continuousOn_const)
      fun u _ h0 ↦ (hden_pos u).ne' h0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hsub_log : (1 / 2 : ℝ) * Real.log ((1 / 2 + 2 * sc - 1 / 2) ^ 2 + (y - γ) ^ 2) -
      (1 / 2 : ℝ) * Real.log ((σ - 1 / 2) ^ 2 + (y - γ) ^ 2) =
      (1 / 2 : ℝ) * Real.log ((4 * sc ^ 2 + (y - γ) ^ 2) / ((σ - 1 / 2) ^ 2 + (y - γ) ^ 2)) := by
    rw [← mul_sub, ← Real.log_div (by positivity) (hden_pos σ).ne']; congr 3; ring
  rw [hsub_log]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (by positivity) (hden_pos σ)) ?_)
    (by norm_num)
  calc (4 * sc ^ 2 + (y - γ) ^ 2) / ((σ - 1 / 2) ^ 2 + (y - γ) ^ 2)
      ≤ (4 * sc ^ 2 + (y - γ) ^ 2) / (y - γ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hv2_pos
          (le_add_of_nonneg_left (sq_nonneg (σ - 1 / 2)))
    _ = 1 + 4 * sc ^ 2 / (y - γ) ^ 2 := by field_simp [hv2_pos.ne']; ring

private lemma exists_inv_zeta_bound_of_multiscale (hRH : RiemannHypothesis) {K₀ : ℝ}
    (hK₀ : 0 < K₀) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T T' : ℝ}, 2 ≤ T → T < T' → T' < T + 1 →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T') →
      (∀ k : ℕ, titchmarshWeightedSum T k T' ≤ K₀ * (2 / 3 : ℝ) ^ k * Real.log T) →
      ∀ σ : ℝ, a ≤ σ →
        ‖(riemannZeta ((σ : ℂ) + (T' : ℂ) * Complex.I))⁻¹‖ ≤ C * T' ^ ε ∧
        ‖(riemannZeta ((σ : ℂ) - (T' : ℂ) * Complex.I))⁻¹‖ ≤ C * T' ^ ε := by
  obtain ⟨C_pf, hC_pf, hpf⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htend0 : Tendsto
      (fun k : ℕ ↦ 4 * titchmarshScale k * (3 * C_pf + 1 / Real.log 2) +
        (K₀ / 2) * (2 / 3 : ℝ) ^ k) atTop (𝓝 0) := by
    have h1 : Tendsto titchmarshScale atTop (𝓝 0) := by
      have : titchmarshScale = fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
        ext k; dsimp only [titchmarshScale]; ring
      rw [this]
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).const_mul (1 / 4 : ℝ))
    have h2 : Tendsto (fun k : ℕ ↦ (2 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using ((h1.const_mul 4).mul_const (3 * C_pf + 1 / Real.log 2)).add
      (h2.const_mul (K₀ / 2))
  obtain ⟨k, hk⟩ := (htend0.eventually (Iio_mem_nhds (half_pos hε))).exists
  have hk_le : 4 * titchmarshScale k * (3 * C_pf + 1 / Real.log 2) +
      (K₀ / 2) * (2 / 3 : ℝ) ^ k ≤ ε / 2 := le_of_lt hk
  set sc : ℝ := titchmarshScale k
  have hsc_pos : 0 < sc := titchmarshScale_pos k
  have hsc_le_q : sc ≤ 1 / 4 := titchmarshScale_le_quarter k
  set σ₁ : ℝ := 1 / 2 + 2 * sc
  have hσ₁_gt : 1 / 2 < σ₁ := by dsimp only [σ₁]; linarith
  have hσ₁_le1 : σ₁ ≤ 1 := by dsimp only [σ₁]; linarith
  obtain ⟨C₁, hC₁, hinv₁⟩ := hRH.inv_zeta_bound_of_half_lt hσ₁_gt hε
  obtain ⟨C₂, hC₂, hinv₂⟩ := hRH.inv_zeta_bound_of_half_lt hσ₁_gt (half_pos hε)
  set B : ℝ := max 1 (1 - a)
  obtain ⟨c₀, hc₀, hchi_lo⟩ := exists_norm_chi_factor_ge (B := B)
    (by dsimp only [B]; linarith [le_max_left 1 (1 - a)])
  set C_out : ℝ := max C₁ (max C₂ (c₀⁻¹ * C₁))
  refine ⟨C_out, by positivity, fun {T T'} hT hT'_lo hT'_hi hno_zero hmult σ hσa ↦ ?_⟩
  have hT'_pos : 0 < T' := by linarith
  have hT'_ge2 : 2 ≤ T' := by linarith
  have hsign : ∀ y : ℝ, (y = T' ∨ y = -T') →
      ‖(riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I))⁻¹‖ ≤ C_out * T' ^ ε := by
    intro y hy_cases
    have hy_abs : |y| = T' := by
      rcases hy_cases with rfl | rfl
      · exact abs_of_pos hT'_pos
      · rw [abs_neg, abs_of_pos hT'_pos]
    have hy_ne0 : y ≠ 0 := by intro h0; rw [h0, abs_zero] at hy_abs; linarith
    by_cases hσ_hi : σ₁ ≤ σ
    · calc ‖(riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I))⁻¹‖
          ≤ C₁ * |y| ^ ε := hinv₁ hσ_hi (by rw [hy_abs]; exact hT'_ge2)
        _ = C₁ * T' ^ ε := by rw [hy_abs]
        _ ≤ C_out * T' ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    push Not at hσ_hi
    by_cases hσ_mid : 1 / 2 - 2 * sc ≤ σ
    · have hσ_nn : 0 ≤ σ := by linarith
      have hseg_nz : ∀ u ∈ Set.uIcc σ σ₁,
          riemannZeta ((u : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := fun u _ h0 ↦
        hno_zero _ h0 (by simp [hy_abs])
      have hftc : Real.log ‖riemannZeta ((σ₁ : ℂ) + (y : ℂ) * Complex.I)‖ -
          Real.log ‖riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)‖ =
          ∫ u in σ..σ₁, (logDeriv riemannZeta ((u : ℂ) + (y : ℂ) * Complex.I)).re :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u hu ↦ hasDerivAt_log_norm_riemannZeta_horizontal hy_ne0 (hseg_nz u hu))
          (continuousOn_re_logDeriv_riemannZeta_horizontal hy_ne0 hseg_nz).intervalIntegrable).symm
      set S_y : Finset ℂ := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (y : ℂ) * Complex.I) 4
      have hS_y_prop : ∀ ρ ∈ S_y, ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I ∧ y ≠ ρ.im := by
        intro ρ hρ
        have hstrip := re_mem_Ioo_of_mem_closedBall_two_add (by rw [hy_abs]; exact hT'_ge2) hρ
        have hζ₁ := (RiemannZeta.mem_zetaZerosInClosedBall.mp hρ).2
        have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, riemannZeta₁_one] at hζ₁; exact one_ne_zero hζ₁
        have hζρ : riemannZeta ρ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mp hζ₁
        have hre_half : ρ.re = 1 / 2 := riemannHypothesis_iff_strip.mp hRH ρ hstrip.1 hstrip.2 hζρ
        refine ⟨by apply Complex.ext <;> simp [hre_half], fun heq_im ↦ ?_⟩
        exact hno_zero ρ hζρ (by rw [← heq_im, hy_abs])
      let g_upper : ℝ → ℝ := fun u ↦
        (C_pf * Real.log (|y| + 2) + 1) +
        ∑ ρ ∈ S_y, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
          (((1 : ℂ) / (((u : ℂ) + (y : ℂ) * Complex.I) -
            ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I))).re)
      have hpoint_re : ∀ u ∈ Set.Icc σ σ₁,
          (logDeriv riemannZeta ((u : ℂ) + (y : ℂ) * Complex.I)).re ≤ g_upper u := by
        intro u hu
        set su : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
        have hsu_ball : su ∈ closedBall ((2 : ℂ) + (y : ℂ) * Complex.I) 3 := by
          rw [mem_closedBall, dist_eq_norm]
          have hsub : su - ((2 : ℂ) + (y : ℂ) * Complex.I) = ((u - 2 : ℝ) : ℂ) := by
            simp only [su]; push_cast; ring
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hu.1, hu.2]
        have hsu1 : su ≠ 1 := fun h ↦ hy_ne0 (by simpa [su] using congrArg Complex.im h)
        have hζsu : riemannZeta su ≠ 0 := hseg_nz u (by rwa [Set.uIcc_of_le hσ_hi.le])
        have hpf_u := hpf y su hsu_ball hsu1 hζsu
        set rem : ℂ := logDeriv riemannZeta su + (su - 1)⁻¹ -
          ∑ ρ ∈ S_y, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (su - ρ)
        have hrem_re : rem.re ≤ C_pf * Real.log (|y| + 2) :=
          ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hpf_u
        have hinv_re : -((su - 1)⁻¹).re ≤ 1 := by
          have h1 : ‖(su - 1)⁻¹‖ ≤ 1 := by
            rw [norm_inv]; refine inv_le_one_of_one_le₀ ?_
            have him_ge : |y| ≤ ‖su - 1‖ := by simpa [su] using Complex.abs_im_le_norm (su - 1)
            linarith
          exact ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans h1
        have hdecomp : (logDeriv riemannZeta su).re =
            rem.re - ((su - 1)⁻¹).re +
              ∑ ρ ∈ S_y, ((RiemannZeta.zetaZeroOrder ρ : ℂ) / (su - ρ)).re := by
          have halg : logDeriv riemannZeta su =
              rem - (su - 1)⁻¹ + ∑ ρ ∈ S_y, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (su - ρ) := by
            dsimp only [rem]; ring
          rw [halg, add_re, sub_re, Complex.re_sum]
        have hsum_eq :
            (∑ ρ ∈ S_y, ((RiemannZeta.zetaZeroOrder ρ : ℂ) / (su - ρ)).re) =
            ∑ ρ ∈ S_y, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              (((1 : ℂ) / (su - ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I))).re) := by
          refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
          obtain ⟨hρ_eq, _⟩ := hS_y_prop ρ hρ
          have hdiv : (RiemannZeta.zetaZeroOrder ρ : ℂ) / (su - ρ) =
              ((RiemannZeta.zetaZeroOrder ρ : ℝ) : ℂ) *
                ((1 : ℂ) / (su - ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I))) := by
            rw [div_eq_mul_one_div, Complex.ofReal_natCast, ← hρ_eq]
          rw [hdiv, Complex.re_ofReal_mul]
        rw [hdecomp, hsum_eq]; dsimp only [g_upper]; linarith
      have hterm_int : ∀ ρ ∈ S_y, IntervalIntegrable
          (fun u : ℝ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ) *
            (((1 : ℂ) / (((u : ℂ) + (y : ℂ) * Complex.I) -
              ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I))).re)) volume σ σ₁ := by
        intro ρ hρ
        refine IntervalIntegrable.const_mul ?_ _
        refine ContinuousOn.intervalIntegrable (Complex.continuous_re.comp_continuousOn ?_)
        refine continuousOn_const.div
          (((Complex.continuous_ofReal.add continuous_const).sub
            continuous_const).continuousOn) fun u _ h0 ↦ ?_
        have him := congrArg Complex.im h0
        simp only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
          zero_add, add_zero, div_ofNat_im, one_im, zero_div, Complex.zero_im] at him
        exact (hS_y_prop ρ hρ).2 (sub_eq_zero.mp him)
      have hg_int : IntervalIntegrable g_upper volume σ σ₁ := by
        have hsum_int : IntervalIntegrable
            (fun u : ℝ ↦ ∑ ρ ∈ S_y, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              (((1 : ℂ) / (((u : ℂ) + (y : ℂ) * Complex.I) -
                ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I))).re)) volume σ σ₁ := by
          convert IntervalIntegrable.sum S_y hterm_int using 1
          ext u; simp only [Finset.sum_apply]
        exact intervalIntegrable_const.add hsum_int
      have hint_le : ∫ u in σ..σ₁, (logDeriv riemannZeta ((u : ℂ) + (y : ℂ) * Complex.I)).re ≤
          ∫ u in σ..σ₁, g_upper u :=
        intervalIntegral.integral_mono_on hσ_hi.le
          (continuousOn_re_logDeriv_riemannZeta_horizontal hy_ne0 hseg_nz).intervalIntegrable
          hg_int hpoint_re
      have hg_eval : ∫ u in σ..σ₁, g_upper u ≤
          4 * sc * (C_pf * Real.log (|y| + 2) + 1) +
            (1 / 2 : ℝ) * titchmarshWeightedSum T k T' := by
        have hsum_int : IntervalIntegrable
            (fun u : ℝ ↦ ∑ ρ ∈ S_y, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              (((1 : ℂ) / (((u : ℂ) + (y : ℂ) * Complex.I) -
                ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I))).re)) volume σ σ₁ := by
          convert IntervalIntegrable.sum S_y hterm_int using 1
          ext u; simp only [Finset.sum_apply]
        have hg_split : ∫ u in σ..σ₁, g_upper u =
            (∫ _ in σ..σ₁, C_pf * Real.log (|y| + 2) + 1) +
            ∑ ρ ∈ S_y, ∫ u in σ..σ₁, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              (((1 : ℂ) / (((u : ℂ) + (y : ℂ) * Complex.I) -
                ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I))).re) := by
          change ∫ u in σ..σ₁, ((C_pf * Real.log (|y| + 2) + 1) +
            ∑ ρ ∈ S_y, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              (((1 : ℂ) / (((u : ℂ) + (y : ℂ) * Complex.I) -
                ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I))).re)) = _
          rw [intervalIntegral.integral_add intervalIntegrable_const hsum_int,
            intervalIntegral.integral_finsetSum hterm_int]
        rw [hg_split, intervalIntegral.integral_const, smul_eq_mul]
        have hlen : σ₁ - σ ≤ 4 * sc := by dsimp only [σ₁]; linarith
        have hlog_nn : 0 ≤ Real.log (|y| + 2) := Real.log_nonneg (by linarith [abs_nonneg y])
        have hconst_nn : 0 ≤ C_pf * Real.log (|y| + 2) + 1 :=
          by linarith [mul_nonneg hC_pf.le hlog_nn]
        have hconst_part : (σ₁ - σ) * (C_pf * Real.log (|y| + 2) + 1) ≤
            4 * sc * (C_pf * Real.log (|y| + 2) + 1) :=
          mul_le_mul_of_nonneg_right hlen hconst_nn
        have hsum_each :
            (∑ ρ ∈ S_y, ∫ u in σ..σ₁,
              (RiemannZeta.zetaZeroOrder ρ : ℝ) *
                (((1 : ℂ) / (((u : ℂ) + (y : ℂ) * Complex.I) -
                  ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I))).re)) ≤
            ∑ ρ ∈ S_y, (1 / 2 : ℝ) *
              ((RiemannZeta.zetaZeroOrder ρ : ℝ) *
                Real.log (1 + 4 * sc ^ 2 / (y - ρ.im) ^ 2)) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          rw [intervalIntegral.integral_const_mul]
          have h1 := integral_re_div_critical_zero_le hsc_pos hσ_hi.le (hS_y_prop ρ hρ).2
          have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (RiemannZeta.zetaZeroOrder ρ))
          linarith
        have hsum_sub :
            (∑ ρ ∈ S_y, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              Real.log (1 + 4 * sc ^ 2 / (y - ρ.im) ^ 2)) ≤
            titchmarshWeightedSum T k T' := by
          have hlog_nn' : ∀ r s : ℝ, 0 ≤ Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (r - s) ^ 2) :=
            fun r s ↦ Real.log_nonneg (by
              have : 0 ≤ 4 * (titchmarshScale k) ^ 2 / (r - s) ^ 2 := by positivity
              linarith)
          dsimp only [titchmarshWeightedSum, sc]
          rcases hy_cases with hy_eq | hy_eq
          · have hsub : S_y ⊆ titchmarshPosBalls T := by
              dsimp only [S_y]; rw [hy_eq]; exact subset_titchmarshPosBalls hT'_lo hT'_hi hT
            let fPosTerm : ℂ → ℝ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (T' - ρ.im) ^ 2)
            have h1 : (∑ ρ ∈ S_y, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
                Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (y - ρ.im) ^ 2)) ≤
                ∑ ρ ∈ titchmarshPosBalls T, fPosTerm ρ := by
              rw [hy_eq]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun ρ _ _ ↦
                mul_nonneg (Nat.cast_nonneg _) (hlog_nn' T' ρ.im)
            have h2 : 0 ≤ ∑ ρ ∈ titchmarshNegBalls T, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
                Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (-T' - ρ.im) ^ 2) :=
              Finset.sum_nonneg fun ρ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hlog_nn' (-T') ρ.im)
            dsimp only [fPosTerm] at h1; linarith
          · have hsub : S_y ⊆ titchmarshNegBalls T := by
              dsimp only [S_y]; rw [hy_eq]; exact subset_titchmarshNegBalls hT'_lo hT'_hi hT
            let fNegTerm : ℂ → ℝ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ) *
              Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (-T' - ρ.im) ^ 2)
            have h1 : (∑ ρ ∈ S_y, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
                Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (y - ρ.im) ^ 2)) ≤
                ∑ ρ ∈ titchmarshNegBalls T, fNegTerm ρ := by
              rw [hy_eq]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun ρ _ _ ↦
                mul_nonneg (Nat.cast_nonneg _) (hlog_nn' (-T') ρ.im)
            have h2 : 0 ≤ ∑ ρ ∈ titchmarshPosBalls T, (RiemannZeta.zetaZeroOrder ρ : ℝ) *
                Real.log (1 + 4 * (titchmarshScale k) ^ 2 / (T' - ρ.im) ^ 2) :=
              Finset.sum_nonneg fun ρ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hlog_nn' T' ρ.im)
            dsimp only [fNegTerm] at h1; linarith
        rw [← Finset.mul_sum] at hsum_each; linarith
      have hlog_y2 : Real.log (|y| + 2) ≤ 3 * Real.log T' := by
        rw [hy_abs]
        have hT'3 : T' + 2 ≤ T' ^ 3 := by
          have : T' ^ 3 = T' * T' ^ 2 := by ring
          have : 4 ≤ T' ^ 2 := by nlinarith
          nlinarith
        calc Real.log (T' + 2) ≤ Real.log (T' ^ 3) := Real.log_le_log (by positivity) hT'3
          _ = 3 * Real.log T' := by rw [Real.log_pow]; ring
      have h1_le_log : 1 ≤ (1 / Real.log 2) * Real.log T' := by
        rw [one_div_mul_eq_div, one_le_div hlog2]; exact Real.log_le_log zero_lt_two hT'_ge2
      have hlogT_le : Real.log T ≤ Real.log T' := Real.log_le_log (by linarith) hT'_lo.le
      have hcross_eps : ∫ u in σ..σ₁, (logDeriv riemannZeta ((u : ℂ) + (y : ℂ) * Complex.I)).re ≤
          (ε / 2) * Real.log T' := by
        have hmk := hmult k
        have hlogT'_nn : 0 ≤ Real.log T' := Real.log_nonneg (by linarith)
        have hstep1 : 4 * sc * (C_pf * Real.log (|y| + 2) + 1) ≤
            4 * titchmarshScale k * (3 * C_pf + 1 / Real.log 2) * Real.log T' := by
          dsimp only [sc]
          have : C_pf * Real.log (|y| + 2) + 1 ≤ (3 * C_pf + 1 / Real.log 2) * Real.log T' := by
            nlinarith
          calc 4 * titchmarshScale k * (C_pf * Real.log (|y| + 2) + 1)
              ≤ 4 * titchmarshScale k * ((3 * C_pf + 1 / Real.log 2) * Real.log T') :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = 4 * titchmarshScale k * (3 * C_pf + 1 / Real.log 2) * Real.log T' := by ring
        have hstep2 : (1 / 2 : ℝ) * titchmarshWeightedSum T k T' ≤
            (K₀ / 2) * (2 / 3 : ℝ) ^ k * Real.log T' := by
          calc (1 / 2 : ℝ) * titchmarshWeightedSum T k T'
              ≤ (1 / 2 : ℝ) * (K₀ * (2 / 3 : ℝ) ^ k * Real.log T) :=
                mul_le_mul_of_nonneg_left hmk (by norm_num)
            _ ≤ (1 / 2 : ℝ) * (K₀ * (2 / 3 : ℝ) ^ k * Real.log T') := by gcongr
            _ = (K₀ / 2) * (2 / 3 : ℝ) ^ k * Real.log T' := by ring
        calc ∫ u in σ..σ₁, (logDeriv riemannZeta ((u : ℂ) + (y : ℂ) * Complex.I)).re
            ≤ 4 * sc * (C_pf * Real.log (|y| + 2) + 1) +
                (1 / 2 : ℝ) * titchmarshWeightedSum T k T' := hint_le.trans hg_eval
          _ ≤ (4 * titchmarshScale k * (3 * C_pf + 1 / Real.log 2) +
                (K₀ / 2) * (2 / 3 : ℝ) ^ k) * Real.log T' := by linarith
          _ ≤ (ε / 2) * Real.log T' := mul_le_mul_of_nonneg_right hk_le hlogT'_nn
      have hlog_inv : Real.log ‖(riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I))⁻¹‖ ≤
          Real.log (‖(riemannZeta ((σ₁ : ℂ) + (y : ℂ) * Complex.I))⁻¹‖ * T' ^ (ε / 2)) := by
        rw [norm_inv, Real.log_inv, Real.log_mul (norm_pos_iff.mpr (inv_ne_zero
          (hseg_nz σ₁ Set.right_mem_uIcc))).ne' (Real.rpow_pos_of_pos hT'_pos _).ne',
          norm_inv, Real.log_inv, Real.log_rpow hT'_pos]
        linarith [hftc, hcross_eps]
      have hinv_le := (Real.log_le_log_iff (norm_pos_iff.mpr (inv_ne_zero
        (hseg_nz σ Set.left_mem_uIcc)))
        (mul_pos (norm_pos_iff.mpr (inv_ne_zero (hseg_nz σ₁ Set.right_mem_uIcc)))
          (Real.rpow_pos_of_pos hT'_pos _))).mp hlog_inv
      have hright_σ₁ : ‖(riemannZeta ((σ₁ : ℂ) + (y : ℂ) * Complex.I))⁻¹‖ ≤
          C₂ * T' ^ (ε / 2) := by
        simpa only [hy_abs] using hinv₂ (σ := σ₁) (t := y) le_rfl (by rw [hy_abs]; exact hT'_ge2)
      calc ‖(riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I))⁻¹‖
          ≤ ‖(riemannZeta ((σ₁ : ℂ) + (y : ℂ) * Complex.I))⁻¹‖ * T' ^ (ε / 2) := hinv_le
        _ ≤ (C₂ * T' ^ (ε / 2)) * T' ^ (ε / 2) :=
            mul_le_mul_of_nonneg_right hright_σ₁ (by positivity)
        _ = C₂ * T' ^ ε := by rw [mul_assoc, ← Real.rpow_add hT'_pos, add_halves]
        _ ≤ C_out * T' ^ ε :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
    · push Not at hσ_mid
      set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      set w : ℂ := 1 - s
      have hw_eq : w = ((1 - σ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by
        simp only [w, s]; push_cast; ring
      have hw_re : w.re = 1 - σ := by simp [w, s]
      have hw_im : |w.im| = T' := by simp [w, s, hy_abs]
      have hw_ge_σ₁ : σ₁ ≤ 1 - σ := by dsimp only [σ₁]; linarith
      have hw_le_B : w.re ≤ B := by
        rw [hw_re]; exact (by linarith : 1 - σ ≤ 1 - a).trans (le_max_right _ _)
      have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h ↦ by
        have := congrArg Complex.re h; simp only [neg_re, natCast_re, hw_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hw_ne1 : w ≠ 1 := fun h ↦ by
        have him := congrArg Complex.im h
        simp only [w, s, sub_im, one_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
          mul_one, zero_add, add_zero, zero_sub, neg_eq_zero] at him
        exact hy_ne0 him
      have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
      rw [show 1 - w = s by simp [w]] at hfe
      have hchi := hchi_lo w (by rw [hw_re]; linarith) hw_le_B (by rw [hw_im]; exact hT'_ge2)
      have hQRH : QuasiRiemannHypothesis (1 / 2) := hRH.quasiRiemannHypothesis le_rfl
      have hζw_ne : riemannZeta w ≠ 0 :=
        hQRH.riemannZeta_ne_zero_of_lt_re (by rw [hw_re]; linarith) (by rw [hw_re]; linarith) hw_ne1
      have hnorm_s_ge : c₀ * ‖riemannZeta w‖ ≤ ‖riemannZeta s‖ := by
        rw [hfe, norm_mul]; exact mul_le_mul_of_nonneg_right hchi (norm_nonneg _)
      have hinv_s_le : ‖(riemannZeta s)⁻¹‖ ≤ c₀⁻¹ * ‖(riemannZeta w)⁻¹‖ := by
        rw [norm_inv, norm_inv, ← mul_inv]
        exact inv_anti₀ (mul_pos hc₀ (norm_pos_iff.mpr hζw_ne)) hnorm_s_ge
      have hinv_w : ‖(riemannZeta w)⁻¹‖ ≤ C₁ * T' ^ ε := by
        rw [hw_eq]
        simpa only [abs_neg, hy_abs] using hinv₁ (σ := 1 - σ) (t := -y) hw_ge_σ₁
          (by rw [abs_neg, hy_abs]; exact hT'_ge2)
      calc ‖(riemannZeta s)⁻¹‖
          ≤ c₀⁻¹ * ‖(riemannZeta w)⁻¹‖ := hinv_s_le
        _ ≤ c₀⁻¹ * (C₁ * T' ^ ε) := mul_le_mul_of_nonneg_left hinv_w (by positivity)
        _ = (c₀⁻¹ * C₁) * T' ^ ε := by ring
        _ ≤ C_out * T' ^ ε :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  refine ⟨hsign T' (Or.inl rfl), ?_⟩
  have hsub_eq : (σ : ℂ) - (T' : ℂ) * Complex.I = (σ : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsub_eq]; exact hsign (-T') (Or.inr rfl)

/-- **Titchmarsh's horizontal reciprocal bound** (continuous height form): under
`RiemannHypothesis`, for every `a : ℝ` and `ε > 0` there exists `C > 0` such that every unit
interval `[T, T + 1]` (`T ≥ 2`) contains an ordinate `T'` avoiding all zero ordinates `{|ρ.im|}`
along which `‖(riemannZeta (σ ± T' * I))⁻¹‖ ≤ C * T' ^ ε` uniformly for all `σ ≥ a`. -/
theorem RiemannHypothesis.exists_good_height_and_inv_zeta_bound (hRH : RiemannHypothesis)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
        (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T') ∧
        ∀ σ : ℝ, a ≤ σ →
          ‖(riemannZeta ((σ : ℂ) + (T' : ℂ) * Complex.I))⁻¹‖ ≤ C * T' ^ ε ∧
          ‖(riemannZeta ((σ : ℂ) - (T' : ℂ) * Complex.I))⁻¹‖ ≤ C * T' ^ ε := by
  obtain ⟨K₀, hK₀, hsel⟩ := exists_good_height_multiscale
  obtain ⟨C, hC, hbd⟩ := exists_inv_zeta_bound_of_multiscale hRH hK₀ a hε
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  obtain ⟨T', hlo, hhi, hnz, hmult⟩ := hsel T hT
  exact ⟨T', hlo.le, hhi.le, hnz, hbd hT hlo hhi hnz hmult⟩

/-- **Titchmarsh's horizontal reciprocal bound** (universal sequence form): under
`RiemannHypothesis`, there exists a single sequence `T : ℕ → ℝ` (independent of `a, b, ε`) with
`T m ∈ [m, m + 1]` avoiding all zero ordinates `{|ρ.im|}` for `m ≥ 2`, such that for every
`a ≤ b` and `ε > 0`, `‖(riemannZeta (σ ± T m * I))⁻¹‖ ≤ C * (T m) ^ ε` uniformly for all `m ≥ 2`
and `σ ∈ [a, b]`. -/
theorem RiemannHypothesis.exists_good_height_seq_inv_zeta_bound (hRH : RiemannHypothesis) :
    ∃ T : ℕ → ℝ,
      (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ T m ∧ T m ≤ (m : ℝ) + 1) ∧
      (∀ m : ℕ, 2 ≤ m → ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T m) ∧
      ∀ {a b ε : ℝ}, a ≤ b → 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m → ∀ σ ∈ Set.Icc a b,
          ‖(riemannZeta ((σ : ℂ) + (T m : ℂ) * Complex.I))⁻¹‖ ≤ C * (T m) ^ ε ∧
          ‖(riemannZeta ((σ : ℂ) - (T m : ℂ) * Complex.I))⁻¹‖ ≤ C * (T m) ^ ε := by
  classical
  obtain ⟨K₀, hK₀, hsel⟩ := exists_good_height_multiscale
  let Tseq : ℕ → ℝ := fun m ↦
    if hm : 2 ≤ m then (hsel (m : ℝ) (by exact_mod_cast hm)).choose else 0
  have hTseq_spec : ∀ {m : ℕ} (hm : 2 ≤ m),
      (m : ℝ) < Tseq m ∧ Tseq m < (m : ℝ) + 1 ∧
        (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ Tseq m) ∧
        ∀ k : ℕ, titchmarshWeightedSum (m : ℝ) k (Tseq m) ≤
          K₀ * (2 / 3 : ℝ) ^ k * Real.log (m : ℝ) := by
    intro m hm
    dsimp only [Tseq]
    rw [dite_eq_left_of_eq_true (eq_true hm)]
    exact (hsel (m : ℝ) (by exact_mod_cast hm)).choose_spec
  refine ⟨Tseq,
    fun m hm ↦ ⟨(hTseq_spec hm).1.le, (hTseq_spec hm).2.1.le⟩,
    fun m hm ↦ (hTseq_spec hm).2.2.1,
    fun {a b ε} _ hε ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := exists_inv_zeta_bound_of_multiscale hRH hK₀ a hε
  refine ⟨C, hC, fun m hm σ hσ ↦ ?_⟩
  obtain ⟨hlo, hhi, hnz, hmult⟩ := hTseq_spec hm
  exact hbd (by exact_mod_cast hm) hlo hhi hnz hmult σ hσ.1

end
