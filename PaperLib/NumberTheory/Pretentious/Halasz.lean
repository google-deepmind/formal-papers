module

public import PaperLib.NumberTheory.Pretentious.Basic
public import Mathlib.NumberTheory.LSeries.Basic

import PaperLib.NumberTheory.Analytic.WeightedHilbert.Inequality
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Pretentious.Convergence
import PaperLib.NumberTheory.Pretentious.ZetaBound
import PaperLib.NumberTheory.Sieve.LinearFormSieve
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Quantitative Archimedean Repulsion and $L$-Series Bounds

Foundational quantitative machinery for pretentious mean-value theory:

1. **Continuity, attainment, and quantitative Archimedean repulsion**:
   continuity and compact-interval attainment of $t \mapsto \mathbb{D}^2(f, n^{it}; x)$,
   the asymptotic $\mathbb{D}^2(1, n^{it}; x) = \log(1 + |t|\log x) + O_T(1)$ for $|t| \le T$,
   the implied repulsion bound $|t| \le C e^R / \log x$, and the large-$t$ lower bound
   $\mathbb{D}^2(1, n^{it}; x) \ge \frac{1}{4}\log\log x$ for
   $100 \le |t| \le \exp((\log x)^{3/4})$.
2. **Euler products, Mellin–Plancherel, and Montgomery–Vaughan tails**:
   Euler-product upper bounds for $L$-series of $1$-bounded multiplicative functions,
   Mellin–Plancherel $L^2$ identities, and dyadic weighted Montgomery–Vaughan tail bounds.

## Main declarations

* `Pretentious.continuous_distanceSq_archTwist`
* `Pretentious.exists_isMinOn_distanceSq_archTwist`
* `Pretentious.sInf_distanceSq_archTwist_eq_of_isMinOn`
* `Pretentious.exists_abs_distanceSq_one_archTwist_sub_log_le`
* `Pretentious.exists_abs_le_exp_div_log_of_distanceSq_one_archTwist_le`
* `Pretentious.exists_quarter_log_log_le_distanceSq_one_archTwist`
* `Pretentious.exists_quarter_log_log_le_distanceSq_one_archTwist_of_le_log_rpow`
* `Pretentious.sum_primes_Ioc_log_div_le`
* `Pretentious.sum_primes_gt_one_div_rpow_le`
* `Pretentious.exists_norm_LSeries_le_log_mul_exp_neg_distanceSq`
* `Pretentious.integral_norm_fourier_div_two_pi_sq`
* `Pretentious.integral_norm_LSeries_div_sq_eq`
* `Pretentious.exists_integral_norm_LSeries_div_sq_tail_le`
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped BigOperators Topology FourierTransform ENNReal

namespace Pretentious

/-! ### Section 1: Continuity, attainment, and quantitative Archimedean repulsion -/

section ContinuityAndRepulsion

/-- For any `f : ℕ → ℂ` and cutoff `x : ℝ`, the map `t ↦ distanceSq f (archTwist t) x` is
continuous on `ℝ`. -/
theorem continuous_distanceSq_archTwist (f : ℕ → ℂ) (x : ℝ) :
    Continuous (fun t : ℝ ↦ distanceSq f (archTwist t) x) := by
  simp_rw [distanceSq_def, distanceSqOn_def]
  have hterm : ∀ p ∈ primesInRange 0 x,
      Continuous (fun t : ℝ ↦ (1 - (f p * starRingEnd ℂ (archTwist t p)).re) / (p : ℝ)) := by
    intro p hp; have hp0 : p ≠ 0 := (mem_primesInRange.mp hp).1.ne_zero
    have harch : Continuous (fun t : ℝ ↦ starRingEnd ℂ (archTwist t p)) := by
      simp_rw [star_archTwist, archTwist_apply_of_ne_zero _ hp0]
      exact Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hp0))
    exact (continuous_const.sub
      (Complex.continuous_re.comp (continuous_const.mul harch))).div_const _
  generalize primesInRange 0 x = S at hterm ⊢
  induction S using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hterm a (Finset.mem_cons_self a s)).add
      (ih fun p hp ↦ hterm p (Finset.mem_cons_of_mem hp))

/-- On every nonempty compact interval `[-T, T]` (`0 ≤ T`), `t ↦ distanceSq f (archTwist t) x`
attains its global minimum. -/
theorem exists_isMinOn_distanceSq_archTwist (f : ℕ → ℂ) (x : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ t₀ ∈ Set.Icc (-T) T,
      IsMinOn (fun t : ℝ ↦ distanceSq f (archTwist t) x) (Set.Icc (-T) T) t₀ :=
  isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by linarith))
    (continuous_distanceSq_archTwist f x).continuousOn

/-- The `sInf` of `t ↦ distanceSq f (archTwist t) x` on `[-T, T]` equals its value at any
minimizer `t₀ ∈ [-T, T]`. -/
theorem sInf_distanceSq_archTwist_eq_of_isMinOn {f : ℕ → ℂ} {x T t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (-T) T)
    (hmin : IsMinOn (fun t : ℝ ↦ distanceSq f (archTwist t) x) (Set.Icc (-T) T) t₀) :
    sInf ((fun t : ℝ ↦ distanceSq f (archTwist t) x) '' Set.Icc (-T) T) =
      distanceSq f (archTwist t₀) x :=
  IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ ht₀, by rintro _ ⟨t, ht, rfl⟩; exact hmin ht⟩

/-- Characterization of `primesInRange 0 x` as the prime filter of `Icc 1 ⌊x⌋₊`. -/
lemma primesInRange_zero_eq_filter_Icc {x : ℝ} (hx : 0 ≤ x) :
    primesInRange 0 x = (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
  ext p; simp only [mem_primesInRange, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨hp, _, hpx⟩ ↦ ⟨⟨hp.one_lt.le, (Nat.le_floor_iff hx).mpr hpx⟩, hp⟩,
    fun ⟨⟨_, hpx⟩, hp⟩ ↦ ⟨hp, Nat.cast_pos.mpr hp.pos, (Nat.le_floor_iff hx).mp hpx⟩⟩

private lemma exists_abs_distanceSq_one_archTwist_sub_log_log_add_log_zeta_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) {x : ℝ}, 3 ≤ x →
      |distanceSq (fun _ ↦ 1) (archTwist t) x -
        (Real.log (Real.log x) -
          Real.log ‖riemannZeta (1 + 1 / Real.log x + Complex.I * t)‖)| ≤ C := by
  obtain ⟨C₀, hC₀, hzeta⟩ := exists_abs_sum_primes_re_sub_log_norm_riemannZeta_le
  refine ⟨C₀ + |EulerProduct.meisselMertensConstant| + 15 / Real.log 3, by positivity,
    fun t {x} hx ↦ ?_⟩
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogx : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hdist : distanceSq (fun _ ↦ 1) (archTwist t) x = EulerProduct.mertensSecondSum x -
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ((p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ) := by
    rw [distanceSq_def, distanceSqOn_def, primesInRange_zero_eq_filter_Icc (by linarith),
      EulerProduct.mertensSecondSum_def]
    dsimp only; rw [Nat.primesLE_eq_filter_Icc_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [one_mul, star_archTwist, archTwist_apply_of_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero,
      Complex.ofReal_neg, mul_neg]; ring
  have hm := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
    (by linarith : (2 : ℝ) ≤ x)
  have hz := hzeta t hx; have h15 : 15 / Real.log x ≤ 15 / Real.log 3 := by gcongr
  rw [hdist]
  set A := EulerProduct.mertensSecondSum x - Real.log (Real.log x) -
    EulerProduct.meisselMertensConstant
  set B := (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
    ((p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ)) -
    Real.log ‖riemannZeta (1 + 1 / Real.log x + Complex.I * t)‖
  rw [show EulerProduct.mertensSecondSum x - (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
    ((p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ)) - (Real.log (Real.log x) -
    Real.log ‖riemannZeta (1 + 1 / Real.log x + Complex.I * t)‖) =
    A + EulerProduct.meisselMertensConstant - B by dsimp only [A, B]; ring]
  calc |A + EulerProduct.meisselMertensConstant - B|
      ≤ |A + EulerProduct.meisselMertensConstant| + |B| := abs_sub _ _
    _ ≤ (|A| + |EulerProduct.meisselMertensConstant|) + C₀ := by gcongr; exact abs_add_le _ _
    _ ≤ C₀ + |EulerProduct.meisselMertensConstant| + 15 / Real.log 3 := by linarith

private lemma exists_compact_zeta_pole_bounds {T : ℝ} (hT : 0 ≤ T) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → s ≠ 1 →
      m ≤ ‖(s - 1) * riemannZeta s‖ ∧ ‖(s - 1) * riemannZeta s‖ ≤ M := by
  let g : ℂ → ℂ := Function.update (fun s : ℂ ↦ (s - 1) * riemannZeta s) 1 1
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro s
    by_cases hs : s = 1
    · subst hs; have hg1 : g 1 = 1 := Function.update_self 1 1 _
      rw [ContinuousAt, hg1, Metric.tendsto_nhds_nhds]; intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp riemannZeta_residue_one ε hε
      refine ⟨δ, hδ, fun z hz ↦ ?_⟩
      by_cases hz1 : z = 1
      · subst hz1; simp [g, hε]
      · simpa only [g, Function.update_of_ne hz1] using hball hz1 hz
    · have hev : g =ᶠ[𝓝 s] fun z : ℂ ↦ (z - 1) * riemannZeta z := by
        filter_upwards [isOpen_ne.mem_nhds hs] with z hz; exact Function.update_of_ne hz _ _
      exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (differentiableAt_riemannZeta hs)).continuousAt.congr hev.symm
  let K : Set ℂ := {s : ℂ | s.re ∈ Set.Icc (1 : ℝ) 2 ∧ s.im ∈ Set.Icc (-T) T}
  have hK_compact : IsCompact K := by
    have hK_eq : K = Complex.equivRealProdCLM.toHomeomorph ⁻¹'
        (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-T) T) := by ext s; simp [K]; tauto
    rw [hK_eq]
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨s₁, hs₁, hmin⟩ := hK_compact.exists_isMinOn ⟨1, by simp [K, hT]⟩
    (continuous_norm.comp hg_cont).continuousOn
  obtain ⟨s₂, _, hmax⟩ := hK_compact.exists_isMaxOn ⟨1, by simp [K, hT]⟩
    (continuous_norm.comp hg_cont).continuousOn
  have hs₁_pos : 0 < ‖g s₁‖ := by
    rw [norm_pos_iff]; by_cases h1 : s₁ = 1
    · subst h1; simp [g]
    · simp only [g, Function.update_of_ne h1]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs₁.1.1)
  refine ⟨‖g s₁‖, max 1 ‖g s₂‖, hs₁_pos, by positivity, fun s hs1 hs2 him hsne ↦ ?_⟩
  have hgs : g s = (s - 1) * riemannZeta s := Function.update_of_ne hsne _ _
  have hlo : ‖g s₁‖ ≤ ‖g s‖ := hmin ⟨⟨hs1, hs2⟩, abs_le.mp him⟩
  have hhi : ‖g s‖ ≤ ‖g s₂‖ := hmax ⟨⟨hs1, hs2⟩, abs_le.mp him⟩
  rw [hgs] at hlo hhi; exact ⟨hlo, hhi.trans (le_max_right _ _)⟩

/-- **Quantitative small-$|t|$ Archimedean repulsion**: for any `T ≥ 0`, there exists `C ≥ 0` such
that for all `|t| ≤ T` and `x ≥ 3`,
`|\mathbb{D}^2(1, n^{it}; x) - \log(1 + |t| \log x)| \le C`. -/
theorem exists_abs_distanceSq_one_archTwist_sub_log_le {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t x : ℝ}, |t| ≤ T → 3 ≤ x →
      |distanceSq (fun _ ↦ 1) (archTwist t) x - Real.log (1 + |t| * Real.log x)| ≤ C := by
  obtain ⟨C₁, hC₁, hbridge⟩ := exists_abs_distanceSq_one_archTwist_sub_log_log_add_log_zeta_le
  obtain ⟨m, M, hm, hM, hpole⟩ := exists_compact_zeta_pole_bounds hT
  refine ⟨C₁ + max |Real.log m| |Real.log M| + Real.log 2, by positivity, fun {t x} ht hx ↦ ?_⟩
  have hlogx_gt1 : 1 < Real.log x := (Real.log_exp 1).symm.trans_lt
    (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans hlogx_gt1
  set s : ℂ := 1 + 1 / Real.log x + Complex.I * t
  have hs_re : s.re = 1 + 1 / Real.log x := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_re_gt : 1 < s.re := by rw [hs_re]; linarith [show (0 : ℝ) < 1 / Real.log x by positivity]
  have hs_ne : s ≠ 1 := fun h ↦ by linarith [congrArg Complex.re h, Complex.one_re]
  have hs_le2 : s.re ≤ 2 := by rw [hs_re]; linarith [(div_le_one hlogx_pos).mpr hlogx_gt1.le]
  have ⟨hlow, hhigh⟩ := hpole s hs_re_gt.le hs_le2 (by rwa [hs_im]) hs_ne
  have hnorm_sm1_pos : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs_ne)
  have hzeta_pos : 0 < ‖riemannZeta s‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re hs_re_gt.le)
  have hnorm_sm1_le : ‖s - 1‖ ≤ (1 + |t| * Real.log x) / Real.log x := by
    rw [show s - 1 = ((1 / Real.log x : ℝ) : ℂ) + Complex.I * (t : ℂ) by
      dsimp only [s]; push_cast; ring]
    calc ‖((1 / Real.log x : ℝ) : ℂ) + Complex.I * (t : ℂ)‖
        ≤ 1 / Real.log x + |t| := (norm_add_le _ _).trans_eq (by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_I,
            one_mul, Complex.norm_real, Real.norm_eq_abs])
      _ = (1 + |t| * Real.log x) / Real.log x := by field_simp
  have hnorm_sm1_ge : (1 + |t| * Real.log x) / (2 * Real.log x) ≤ ‖s - 1‖ := by
    have h1 : 1 / Real.log x ≤ ‖s - 1‖ := by simpa [hs_re] using Complex.re_le_norm (s - 1)
    have h2 : |t| ≤ ‖s - 1‖ := by simpa [hs_im] using Complex.abs_im_le_norm (s - 1)
    have : (1 + |t| * Real.log x) / (2 * Real.log x) = (1 / Real.log x + |t|) / 2 := by field_simp
    linarith
  have h1t_pos : 0 < 1 + |t| * Real.log x := by positivity
  have hlog_sm1 : |Real.log ‖s - 1‖ -
      (Real.log (1 + |t| * Real.log x) - Real.log (Real.log x))| ≤ Real.log 2 := by
    rw [abs_le]; refine ⟨?_, ?_⟩
    · have h := Real.log_le_log (by positivity) hnorm_sm1_ge
      rw [Real.log_div h1t_pos.ne' (by positivity), Real.log_mul two_ne_zero hlogx_pos.ne'] at h
      linarith
    · have h := Real.log_le_log hnorm_sm1_pos hnorm_sm1_le
      rw [Real.log_div h1t_pos.ne' hlogx_pos.ne'] at h; linarith [Real.log_pos one_lt_two]
  have hlog_prod :
      |Real.log ‖s - 1‖ + Real.log ‖riemannZeta s‖| ≤ max |Real.log m| |Real.log M| := by
    rw [← Real.log_mul hnorm_sm1_pos.ne' hzeta_pos.ne', ← norm_mul, abs_le]
    have h1 := Real.log_le_log hm hlow
    have h2 := Real.log_le_log (by rw [norm_mul]; exact mul_pos hnorm_sm1_pos hzeta_pos) hhigh
    exact ⟨by linarith [neg_abs_le (Real.log m), le_max_left |Real.log m| |Real.log M|],
      by linarith [le_abs_self (Real.log M), le_max_right |Real.log m| |Real.log M|]⟩
  have hb := hbridge t hx
  set P := distanceSq (fun _ ↦ 1) (archTwist t) x -
    (Real.log (Real.log x) - Real.log ‖riemannZeta s‖)
  set Q := Real.log ‖s - 1‖ + Real.log ‖riemannZeta s‖
  set R := Real.log ‖s - 1‖ - (Real.log (1 + |t| * Real.log x) - Real.log (Real.log x))
  rw [show distanceSq (fun _ ↦ 1) (archTwist t) x - Real.log (1 + |t| * Real.log x) =
    P - Q + R by dsimp only [P, Q, R]; ring]
  calc |P - Q + R| ≤ |P - Q| + |R| := abs_add_le _ _
    _ ≤ (|P| + |Q|) + Real.log 2 := by gcongr; exact abs_sub _ _
    _ ≤ C₁ + max |Real.log m| |Real.log M| + Real.log 2 := by linarith

/-- **Quantitative repulsion from bounded pretentious distance**: for any `T ≥ 0`, there exists
`C' > 0` such that whenever `|t| ≤ T`, `x ≥ 3`, and `distanceSq (fun _ ↦ 1) (archTwist t) x ≤ R`,
one has `|t| ≤ C' * Real.exp R / Real.log x`. -/
theorem exists_abs_le_exp_div_log_of_distanceSq_one_archTwist_le {T : ℝ} (hT : 0 ≤ T) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {t x R : ℝ}, |t| ≤ T → 3 ≤ x →
      distanceSq (fun _ ↦ 1) (archTwist t) x ≤ R → |t| ≤ C' * Real.exp R / Real.log x := by
  obtain ⟨C, _, hbound⟩ := exists_abs_distanceSq_one_archTwist_sub_log_le hT
  refine ⟨Real.exp C, Real.exp_pos C, fun {t x R} ht hx hR ↦ ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have h2 : 1 + |t| * Real.log x ≤ Real.exp (R + C) := by
    rw [← Real.exp_log (by positivity : 0 < 1 + |t| * Real.log x)]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbound ht hx)).1])
  rw [Real.exp_add, mul_comm (Real.exp R)] at h2; rw [le_div_iff₀ hlogx]; linarith

/-- **Quantitative large-$|t|$ Archimedean repulsion**: there exists an absolute constant `X₀ ≥ 3`
such that for all `x ≥ X₀` and all `t : ℝ` with
`100 ≤ |t| ≤ Real.exp ((Real.log x) ^ (3 / 4 : ℝ))`,
`distanceSq (fun _ ↦ 1) (archTwist t) x ≥ (1 / 4) * Real.log (Real.log x)`. -/
theorem exists_quarter_log_log_le_distanceSq_one_archTwist :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ {x t : ℝ}, X₀ ≤ x →
      100 ≤ |t| → |t| ≤ Real.exp ((Real.log x) ^ (3 / 4 : ℝ)) →
      (1 / 4 : ℝ) * Real.log (Real.log x) ≤ distanceSq (fun _ ↦ 1) (archTwist t) x := by
  obtain ⟨C₁, hC₁, hbridge⟩ := log_log_sub_log_norm_riemannZeta_le_distanceSq
  obtain ⟨T₀, hT₀, Cv, hCv, hvino⟩ := exists_norm_riemannZeta_le_log_rpow_four_fifths
  obtain ⟨K, hK, hpole⟩ := exists_norm_riemannZeta_le_div_abs_im (T₀ := max 100 T₀) (by positivity)
  set B : ℝ := max (Real.log (max 1 (K / 100))) (Real.log (max 1 Cv)) + C₁
  refine ⟨max 3 (Real.exp (Real.exp (20 * B / 3 + 1))), le_max_left _ _,
    fun {x t} hx ht100 htup ↦ ?_⟩
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hlogx_gt1 : 1 < Real.log x := (Real.log_exp 1).symm.trans_lt
    (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans hlogx_gt1
  have hloglogx : 20 * B / 3 + 1 ≤ Real.log (Real.log x) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      ((Real.log_exp _).symm.trans_le
        (Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx))))
  set s : ℂ := 1 + 1 / Real.log x + Complex.I * t
  have hs_re : s.re = 1 + 1 / Real.log x := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_re1 : 1 < s.re := by rw [hs_re]; linarith [show (0 : ℝ) < 1 / Real.log x by positivity]
  have hs_re2 : s.re ≤ 2 := by rw [hs_re]; linarith [(div_le_one hlogx_pos).mpr hlogx_gt1.le]
  have hzeta_pos : 0 < ‖riemannZeta s‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re hs_re1.le)
  have hlog_zeta : Real.log ‖riemannZeta s‖ ≤ (3 / 5 : ℝ) * Real.log (Real.log x) + (B - C₁) := by
    by_cases hbig : T₀ ≤ |t|
    · have hlogt_nn : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith)
      have hlogt_le : Real.log |t| ≤ (Real.log x) ^ (3 / 4 : ℝ) :=
        (Real.log_le_log (by linarith) htup).trans_eq (Real.log_exp _)
      have h1 : ‖riemannZeta s‖ ≤ max 1 Cv * (Real.log x) ^ (3 / 5 : ℝ) := by
        rw [show (Real.log x) ^ (3 / 5 : ℝ) = ((Real.log x) ^ (3 / 4 : ℝ)) ^ (4 / 5 : ℝ) by
          rw [← Real.rpow_mul hlogx_pos.le]; norm_num]
        calc ‖riemannZeta s‖ ≤ Cv * (Real.log |t|) ^ (4 / 5 : ℝ) := by
              simpa [hs_im] using hvino s (by rwa [hs_im]) hs_re1.le hs_re2
          _ ≤ max 1 Cv * ((Real.log x) ^ (3 / 4 : ℝ)) ^ (4 / 5 : ℝ) :=
              mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hlogt_nn hlogt_le (by norm_num))
                (Real.rpow_nonneg hlogt_nn _) (by positivity)
      have h2 := Real.log_le_log hzeta_pos h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hlogx_pos] at h2
      linarith [le_max_right (Real.log (max 1 (K / 100))) (Real.log (max 1 Cv))]
    · push Not at hbig
      have h1 : ‖riemannZeta s‖ ≤ max 1 (K / 100) := by
        calc ‖riemannZeta s‖ ≤ K / |t| := by
              simpa [hs_im] using hpole s hs_re1 hs_re2 (by rw [hs_im]; linarith)
                (by rw [hs_im]; exact hbig.le.trans (le_max_right _ _))
          _ ≤ max 1 (K / 100) := (div_le_div_of_nonneg_left hK.le (by norm_num) ht100).trans
              (le_max_right _ _)
      linarith [Real.log_le_log hzeta_pos h1,
        le_max_left (Real.log (max 1 (K / 100))) (Real.log (max 1 Cv)),
        Real.log_nonneg hlogx_gt1.le]
  linarith [hbridge t hx3]

/-- **Polynomial-range large-$|t|$ Archimedean repulsion**: for any exponent `A : ℝ`, there exists
`X₀ ≥ 3` such that for all `x ≥ X₀` and `100 ≤ |t| ≤ (Real.log x) ^ A`,
`distanceSq (fun _ ↦ 1) (archTwist t) x ≥ (1 / 4) * Real.log (Real.log x)`. -/
theorem exists_quarter_log_log_le_distanceSq_one_archTwist_of_le_log_rpow (A : ℝ) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ {x t : ℝ}, X₀ ≤ x → 100 ≤ |t| → |t| ≤ (Real.log x) ^ A →
      (1 / 4 : ℝ) * Real.log (Real.log x) ≤ distanceSq (fun _ ↦ 1) (archTwist t) x := by
  obtain ⟨X₁, hX₁, hrep⟩ := exists_quarter_log_log_le_distanceSq_one_archTwist
  have hlim : Tendsto (fun u : ℝ ↦ max 0 A * Real.log u / u ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).tendsto_div_nhds_zero.const_mul
        (max 0 A))
  obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max X₁ (Real.exp (max 2 U₀)), hX₁.trans (le_max_left _ _), fun {x t} hx ht100 htpow ↦ ?_⟩
  have hlogx_ge : max 2 U₀ ≤ Real.log x :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx))
  have hlogx_gt1 : 1 < Real.log x := one_lt_two.trans_le ((le_max_left _ _).trans hlogx_ge)
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans hlogx_gt1
  have h1 : max 0 A * Real.log (Real.log x) < (Real.log x) ^ (3 / 4 : ℝ) :=
    (div_lt_one (Real.rpow_pos_of_pos hlogx_pos _)).mp
      (hU₀ (Real.log x) ((le_max_right _ _).trans hlogx_ge))
  have h2 : A * Real.log (Real.log x) ≤ max 0 A * Real.log (Real.log x) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.log_nonneg hlogx_gt1.le)
  exact hrep ((le_max_left _ _).trans hx) ht100 (htpow.trans (by
    rw [Real.rpow_def_of_pos hlogx_pos A]; exact Real.exp_le_exp.mpr (by linarith)))

end ContinuityAndRepulsion

/-! ### Section 2: Euler products, Mellin–Plancherel, and Weighted Montgomery–Vaughan -/

section AnalyticInfrastructure

/-- Interval Mertens prime-logarithm bound: for `A ≤ B` with `1 ≤ B`,
$\sum_{A < p \le B} \frac{\log p}{p} \le \log(B / \max(1, A)) + 14$. -/
lemma sum_primes_Ioc_log_div_le {A B : ℝ} (hAB : A ≤ B) (hB : 1 ≤ B) :
    ∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (B / max 1 A) + 14 := by
  by_cases hB2 : B < 2
  · have hemp : (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime = ∅ := Finset.filter_eq_empty_iff.mpr
      fun p hp hpr ↦ by
        have := hpr.two_le; have := (Finset.mem_Ioc.mp hp).2
        have := (Nat.floor_lt (by linarith : 0 ≤ B)).mpr (by exact_mod_cast hB2 : B < ((2 : ℕ) : ℝ))
        omega
    rw [hemp, Finset.sum_empty]
    have : 0 ≤ Real.log (B / max 1 A) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (max_le hB hAB))
    linarith
  push Not at hB2
  have hmB := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hB2)).2
  by_cases hA2 : A < 2
  · have hsub : (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime ⊆ Nat.primesLE ⌊B⌋₊ := fun p hp ↦ by
      rw [Nat.primesLE_eq_filter_Icc_one]; simp only [Finset.mem_filter, Finset.mem_Ioc,
        Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.2.one_lt.le, hp.1.2⟩, hp.2⟩
    have hsum : ∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        Real.log B + 7 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ by
        rw [Nat.primesLE_eq_filter_Icc_one] at hp
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))
          (Nat.cast_nonneg p)).trans (by linarith)
    have hlog_m : Real.log (max 1 A) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (max_le one_le_two hA2.le)
    rw [Real.log_div (by linarith) (by positivity)]; linarith [Real.log_two_lt_d9]
  · push Not at hA2
    have hmA := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hA2)).1
    have hsplit : Nat.primesLE ⌊B⌋₊ =
        Nat.primesLE ⌊A⌋₊ ∪ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime := by
      have := Nat.floor_mono hAB
      ext p; simp only [Nat.primesLE_eq_filter_Icc_one, Finset.mem_union, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_Ioc]; constructor
      · rintro ⟨⟨_, hpb⟩, hp⟩; by_cases hpa : p ≤ ⌊A⌋₊
        · exact Or.inl ⟨⟨hp.one_lt.le, hpa⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hpb⟩, hp⟩
      · rintro (⟨⟨_, hpa⟩, hp⟩ | ⟨⟨_, hpb⟩, hp⟩) <;> exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
    have hdisj : Disjoint (Nat.primesLE ⌊A⌋₊) ((Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime) :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        rw [Nat.primesLE_eq_filter_Icc_one] at h1
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
    have hsum_eq : ∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
        (∑ p ∈ Nat.primesLE ⌊B⌋₊, Real.log (p : ℝ) / (p : ℝ)) -
          ∑ p ∈ Nat.primesLE ⌊A⌋₊, Real.log (p : ℝ) / (p : ℝ) := by
      rw [hsplit, Finset.sum_union hdisj]; ring
    rw [hsum_eq, max_eq_right (by linarith : (1 : ℝ) ≤ A), Real.log_div (by linarith) (by linarith)]
    linarith

/-- Power-shell upper bound for primes above `v ≥ 2`: for any finite set `S` of primes with
`v < p`, $\sum_{p \in S} p^{-(1 + 1/\log v)} \le 30$. -/
lemma sum_primes_gt_one_div_rpow_le {v : ℝ} (hv : 2 ≤ v) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ v < (p : ℝ)) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (1 + 1 / Real.log v) ≤ 30 := by
  have hlogv_pos : 0 < Real.log v := Real.log_pos (by linarith)
  have hlogv_ge : (1 / 2 : ℝ) < Real.log v :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log two_pos hv)
  set σ : ℝ := 1 + 1 / Real.log v
  set J : ℕ := ⌊Real.log (max (2 : ℝ) ((S.sup id : ℕ) : ℝ)) / Real.log v⌋₊ + 1
  let shell : ℕ → Finset ℕ := fun j ↦ (Finset.Ioc ⌊v ^ (j + 1)⌋₊ ⌊v ^ (j + 2)⌋₊).filter Nat.Prime
  have hcov : S ⊆ (Finset.range J).biUnion shell := fun p hp ↦ by
    obtain ⟨hpr, hvp⟩ := hS p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    set k : ℕ := ⌊Real.log (p : ℝ) / Real.log v⌋₊
    have hk1 : 1 ≤ k := (Nat.le_floor_iff (by positivity)).mpr <| by
      simpa using (one_le_div hlogv_pos).mpr (Real.log_le_log (by linarith) hvp.le)
    have hk_le : k ≤ J - 1 := Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log hp_pos ((Nat.cast_le.mpr (Finset.le_sup (f := id) hp)).trans
        (le_max_right _ _))) hlogv_pos.le)
    have hk_fl : (k : ℝ) ≤ Real.log (p : ℝ) / Real.log v := Nat.floor_le (by positivity)
    have hk_lt : Real.log (p : ℝ) / Real.log v < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hv_lo : v ^ k ≤ (p : ℝ) := by
      have h := Real.exp_le_exp.mpr ((le_div_iff₀ hlogv_pos).mp hk_fl)
      rwa [show (k : ℝ) * Real.log v = Real.log (v ^ k) by rw [Real.log_pow],
        Real.exp_log (by positivity), Real.exp_log hp_pos] at h
    have hv_hi : (p : ℝ) ≤ v ^ (k + 1) := by
      have h := Real.exp_le_exp.mpr (((div_lt_iff₀ hlogv_pos).mp hk_lt).le)
      rwa [show ((k : ℝ) + 1) * Real.log v = Real.log (v ^ (k + 1)) by
          rw [Real.log_pow, Nat.cast_add, Nat.cast_one],
        Real.exp_log hp_pos, Real.exp_log (by positivity)] at h
    rcases eq_or_lt_of_le hv_lo with heq | hlt
    · have hk2 : 2 ≤ k := by
        by_contra h1; have : k = 1 := by omega
        rw [this, pow_one] at heq; linarith
      refine Finset.mem_biUnion.mpr ⟨k - 2, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr (by
          rw [show k - 2 + 1 = k - 1 by omega, ← heq]
          exact pow_lt_pow_right₀ (by linarith) (by omega)), (Nat.le_floor_iff (by positivity)).mpr
          (by rw [show k - 2 + 2 = k by omega]; exact heq.symm.le)⟩, hpr⟩⟩
    · refine Finset.mem_biUnion.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr
          (by rw [Nat.sub_add_cancel hk1]; exact hlt), (Nat.le_floor_iff (by positivity)).mpr
          (by rw [show k - 1 + 2 = k + 1 by omega]; exact hv_hi)⟩, hpr⟩⟩
  have hshell : ∀ j : ℕ,
      ∑ p ∈ shell j, (1 : ℝ) / (p : ℝ) ^ σ ≤ 29 * Real.exp (-((j + 1 : ℕ) : ℝ)) := fun j ↦ by
    have hvp : 1 ≤ v ^ (j + 1) := one_le_pow₀ (by linarith)
    have hv12 : v ^ (j + 1) ≤ v ^ (j + 2) := pow_le_pow_right₀ (by linarith) (by omega)
    have hterm : ∀ p ∈ shell j, (1 : ℝ) / (p : ℝ) ^ σ ≤
        (Real.exp (-((j + 1 : ℕ) : ℝ)) / Real.log v) * (Real.log (p : ℝ) / (p : ℝ)) := by
      intro p hp
      have hpgt : v ^ (j + 1) < (p : ℝ) :=
        (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
      have hlogp : ((j + 1 : ℕ) : ℝ) * Real.log v ≤ Real.log (p : ℝ) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hpgt.le
      have hpow_ge : Real.exp ((j + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (1 / Real.log v) := by
        rw [Real.rpow_def_of_pos hp_pos, mul_one_div]
        exact Real.exp_le_exp.mpr ((le_div_iff₀ hlogv_pos).mpr hlogp)
      have h1_le : 1 ≤ Real.log (p : ℝ) / Real.log v :=
        (one_le_div hlogv_pos).mpr (by
          have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
          nlinarith)
      calc (1 : ℝ) / (p : ℝ) ^ σ = (1 / (p : ℝ) ^ (1 / Real.log v)) * (1 / (p : ℝ)) := by
            dsimp only [σ]; rw [Real.rpow_add hp_pos, Real.rpow_one]; ring
        _ ≤ Real.exp (-((j + 1 : ℕ) : ℝ)) * (1 / (p : ℝ)) := by
            rw [Real.exp_neg, ← one_div]; gcongr
        _ ≤ Real.exp (-((j + 1 : ℕ) : ℝ)) * ((Real.log (p : ℝ) / Real.log v) * (1 / (p : ℝ))) := by
            gcongr; nlinarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
        _ = (Real.exp (-((j + 1 : ℕ) : ℝ)) / Real.log v) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
    have hch := sum_primes_Ioc_log_div_le hv12 (hvp.trans hv12)
    rw [max_eq_right hvp, show v ^ (j + 2) / v ^ (j + 1) = v by rw [pow_succ]; field_simp] at hch
    calc ∑ p ∈ shell j, (1 : ℝ) / (p : ℝ) ^ σ
        ≤ ∑ p ∈ shell j,
            (Real.exp (-((j + 1 : ℕ) : ℝ)) / Real.log v) * (Real.log (p : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (Real.exp (-((j + 1 : ℕ) : ℝ)) / Real.log v) *
            ∑ p ∈ shell j, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.exp (-((j + 1 : ℕ) : ℝ)) / Real.log v) * (Real.log v + 14) := by gcongr
      _ = Real.exp (-((j + 1 : ℕ) : ℝ)) * ((Real.log v + 14) / Real.log v) := by ring
      _ ≤ 29 * Real.exp (-((j + 1 : ℕ) : ℝ)) := by
          have : (Real.log v + 14) / Real.log v ≤ 29 := by rw [div_le_iff₀ hlogv_pos]; linarith
          nlinarith [Real.exp_pos (-((j + 1 : ℕ) : ℝ))]
  have hgeom : ∑ j ∈ Finset.range J, Real.exp (-((j + 1 : ℕ) : ℝ)) ≤ 1 := by
    have he1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        inv_le_inv₀ (Real.exp_pos 1) two_pos]; linarith [Real.exp_one_gt_d9]
    calc ∑ j ∈ Finset.range J, Real.exp (-((j + 1 : ℕ) : ℝ))
        ≤ ∑ j ∈ Finset.range J, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := Finset.sum_le_sum fun j _ ↦ by
          rw [show -((j + 1 : ℕ) : ℝ) = -1 + (j : ℝ) * (-1) by push_cast; ring, Real.exp_add,
            Real.exp_natCast_mul]
          exact mul_le_mul he1 (pow_le_pow_left₀ (Real.exp_pos _).le he1 j) (by positivity)
            (by positivity)
      _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j :=
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).sum_le_tsum _
            fun _ _ ↦ by positivity
      _ = 1 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hdisj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) shell := by
    intro i _ j _ hij
    change Disjoint (shell i) (shell j)
    rw [Finset.disjoint_left]; intro p hpi hpj
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hpi).1 with ⟨hi1, hi2⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1 with ⟨hj1, hj2⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : ⌊v ^ (i + 2)⌋₊ ≤ ⌊v ^ (j + 1)⌋₊ :=
        Nat.floor_mono (pow_le_pow_right₀ (by linarith) (by omega))
      omega
    · have : ⌊v ^ (j + 2)⌋₊ ≤ ⌊v ^ (i + 1)⌋₊ :=
        Nat.floor_mono (pow_le_pow_right₀ (by linarith) (by omega))
      omega
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ σ
      ≤ ∑ p ∈ (Finset.range J).biUnion shell, (1 : ℝ) / (p : ℝ) ^ σ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
    _ = ∑ j ∈ Finset.range J, ∑ p ∈ shell j, (1 : ℝ) / (p : ℝ) ^ σ :=
        Finset.sum_biUnion hdisj
    _ ≤ 29 * ∑ j ∈ Finset.range J, Real.exp (-((j + 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hshell j
    _ ≤ 30 := by linarith

/-- **Euler-product upper bound for $L$-series**: there exists an absolute constant $C > 0$ such
that for every $1$-bounded multiplicative $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$, $v \ge 2$,
and $t \in \mathbb{R}$,
$$\|L(f, 1 + \tfrac{1}{\log v} + it)\| \le C (\log v) \exp(-\mathbb{D}^2(f, n^{it}; v)).$$ -/
theorem exists_norm_LSeries_le_log_mul_exp_neg_distanceSq :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {v : ℝ}, 2 ≤ v → ∀ t : ℝ,
        ‖LSeries (fun n ↦ f n) (1 + 1 / Real.log v + Complex.I * t)‖ ≤
          C * Real.log v * Real.exp (-distanceSq f (archTwist t) v) := by
  let S2 : ℝ := ∑' p : ℕ, if p.Prime then (1 : ℝ) / (p : ℝ) ^ 2 else 0
  set M_c : ℝ := |EulerProduct.meisselMertensConstant| + 15 / Real.log 2
  refine ⟨Real.exp (M_c + 45 + 5 * S2), Real.exp_pos _, fun {f} hmul hf {v} hv t ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogv_pos : 0 < Real.log v := hlog2.trans_le (Real.log_le_log two_pos hv)
  set σ : ℝ := 1 + 1 / Real.log v
  set s : ℂ := (σ : ℂ) + Complex.I * t
  rw [show (1 : ℂ) + 1 / Real.log v + Complex.I * t = s by dsimp only [s, σ]; push_cast; ring]
  have hs_re : s.re = σ := by simp [s]
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [show (0 : ℝ) < 1 / Real.log v by positivity]
  let a : ℕ → ℂ := fun n ↦ LSeries.term (fun k ↦ f k) s n
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a 1 = 1 := by simp [a, LSeries.term_of_ne_zero, hmul.1]
  have hamul : ∀ {m n : ℕ}, m.Coprime n → a (m * n) = a m * a n := fun {m n} hcop ↦ by
    by_cases hm : m = 0; · subst hm; simp [a]
    by_cases hn : n = 0; · subst hn; simp [a]
    simp only [a, LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
      LSeries.term_of_ne_zero hn, hmul.2 hcop, Nat.cast_mul]
    rw [Complex.natCast_mul_cpow]; ring
  have hsum : Summable (fun n ↦ ‖a n‖) :=
    (LSeriesSummable_of_bounded_of_one_lt_re (f := fun n ↦ f n) (m := 1)
      (fun n _ ↦ hf n) (by rwa [hs_re])).norm
  have hprod := EulerProduct.eulerProduct_hasProd ha1 hamul hsum ha0
  have hfactor : ∀ p : Nat.Primes, ‖∑' e : ℕ, a ((p : ℕ) ^ e)‖ ≤
      Real.exp ((f p * starRingEnd ℂ (archTwist t p)).re / ((p : ℕ) : ℝ) ^ σ +
        5 / ((p : ℕ) : ℝ) ^ 2) := fun p ↦ by
    set q : ℕ := (p : ℕ)
    have hpr : q.Prime := p.property; have hp2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpr.two_le
    have hp_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have ha_norm : ∀ e : ℕ, ‖a (q ^ e)‖ ≤ (1 / (q : ℝ)) ^ e := fun e ↦ by
      dsimp only [a]
      rw [LSeries.term_of_ne_zero (pow_ne_zero e hpr.ne_zero), norm_div,
        Complex.norm_natCast_cpow_of_pos (pow_pos hpr.pos e), hs_re, Nat.cast_pow]
      have h1 : (q : ℝ) ^ e ≤ ((q : ℝ) ^ e) ^ σ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by nlinarith [Nat.cast_nonneg (α := ℝ) e])
      calc ‖f (q ^ e)‖ / ((q : ℝ) ^ e) ^ σ ≤ 1 / ((q : ℝ) ^ e) ^ σ :=
            div_le_div_of_nonneg_right (hf _) (by positivity)
        _ ≤ 1 / (q : ℝ) ^ e := div_le_div_of_nonneg_left zero_le_one (by positivity) h1
        _ = (1 / (q : ℝ)) ^ e := by rw [one_div_pow]
    have hsum_e : Summable (fun e : ℕ ↦ a (q ^ e)) :=
      Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity)
        (by rw [div_lt_one hp_pos]; linarith)) ha_norm
    have hsplit : ∑' e : ℕ, a (q ^ e) = 1 + a q + ∑' k : ℕ, a (q ^ (k + 2)) := by
      have h1 := hsum_e.tsum_eq_zero_add
      have h2 := (hsum_e.comp_injective Nat.succ_injective).tsum_eq_zero_add
      simp only [Function.comp_def, Nat.succ_eq_add_one] at h2
      rw [h1, h2]; simp only [pow_zero, ha1, zero_add, pow_one, add_assoc]
    have htail : ‖∑' k : ℕ, a (q ^ (k + 2))‖ ≤ 2 / (q : ℝ) ^ 2 := by
      have hgb : Summable (fun k : ℕ ↦ (1 / (q : ℝ)) ^ (k + 2)) :=
        (summable_geometric_of_lt_one (by positivity)
          (by rw [div_lt_one hp_pos]; linarith)).comp_injective (add_left_injective 2)
      have h1m : 1 / 2 ≤ 1 - 1 / (q : ℝ) := by
        linarith [div_le_div_of_nonneg_left zero_le_one two_pos hp2]
      calc _ ≤ ∑' k : ℕ, ‖a (q ^ (k + 2))‖ :=
            norm_tsum_le_tsum_norm (hsum_e.norm.comp_injective (add_left_injective 2))
        _ ≤ ∑' k : ℕ, (1 / (q : ℝ)) ^ (k + 2) :=
            (hsum_e.norm.comp_injective (add_left_injective 2)).tsum_le_tsum
              (fun k ↦ ha_norm (k + 2)) hgb
        _ = (1 / (q : ℝ)) ^ 2 * (1 - 1 / (q : ℝ))⁻¹ := by
            simp_rw [pow_add, mul_comm _ ((1 / (q : ℝ)) ^ 2), tsum_mul_left,
              tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
                (by rw [div_lt_one hp_pos]; linarith)]
        _ ≤ (1 / (q : ℝ)) ^ 2 * 2 := by
            gcongr; rw [inv_le_comm₀ (by linarith) two_pos]; norm_num; rw [← one_div]; linarith
        _ = 2 / (q : ℝ) ^ 2 := by ring
    set z : ℂ := a q
    have hz_norm : ‖z‖ ≤ 1 / (q : ℝ) := by simpa [z] using ha_norm 1
    have hz_re : z.re = (f q * starRingEnd ℂ (archTwist t q)).re / (q : ℝ) ^ σ := by
      have hcpow : (q : ℂ) ^ s = (((q : ℝ) ^ σ : ℝ) : ℂ) * archTwist t q := by
        dsimp only [s]; rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hpr.ne_zero),
          archTwist_apply_of_ne_zero t hpr.ne_zero]
        congr 1; exact (Complex.ofReal_cpow hp_pos.le σ).symm
      have hinv : (archTwist t q)⁻¹ = starRingEnd ℂ (archTwist t q) := by
        rw [star_archTwist, archTwist_apply_of_ne_zero _ hpr.ne_zero,
          archTwist_apply_of_ne_zero _ hpr.ne_zero, Complex.ofReal_neg, mul_neg, Complex.cpow_neg]
      have hzeq : z = (f q * starRingEnd ℂ (archTwist t q)) / (((q : ℝ) ^ σ : ℝ) : ℂ) := by
        simp only [z, a, LSeries.term_of_ne_zero hpr.ne_zero, hcpow, ← hinv]; ring
      rw [hzeq, Complex.div_ofReal_re]
    have h1z : ‖1 + z‖ ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) := by
      have hsq : ‖1 + z‖ ^ 2 ≤ (Real.exp (z.re + ‖z‖ ^ 2 / 2)) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one,
          Complex.normSq_eq_norm_sq, one_mul, Complex.conj_re, ← Real.exp_natCast_mul]
        have : 1 + ‖z‖ ^ 2 + 2 * z.re = (2 * (z.re + ‖z‖ ^ 2 / 2)) + 1 := by ring
        rw [this]; simpa [Nat.cast_ofNat] using Real.add_one_le_exp (2 * (z.re + ‖z‖ ^ 2 / 2))
      nlinarith [norm_nonneg (1 + z), Real.exp_pos (z.re + ‖z‖ ^ 2 / 2)]
    have hexp_ge : 1 / 2 ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) := by
      have hz_re_ge : -(1 / 2 : ℝ) ≤ z.re := by
        have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz_norm)).1
        linarith [div_le_div_of_nonneg_left zero_le_one two_pos hp2]
      calc (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
            rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
            have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
              rw [← Real.exp_natCast_mul]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]
        _ ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖z‖])
    have hz_sq : ‖z‖ ^ 2 / 2 ≤ 1 / (q : ℝ) ^ 2 := by
      calc ‖z‖ ^ 2 / 2 ≤ (1 / (q : ℝ)) ^ 2 / 2 := by gcongr
        _ ≤ 1 / (q : ℝ) ^ 2 := by
            rw [one_div_pow]; linarith [show (0 : ℝ) ≤ 1 / (q : ℝ) ^ 2 by positivity]
    have h4q : (2 / (q : ℝ) ^ 2) / Real.exp (z.re + ‖z‖ ^ 2 / 2) ≤ 4 / (q : ℝ) ^ 2 :=
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hexp_ge).trans_eq (by ring)
    rw [hsplit]
    calc ‖1 + z + ∑' k : ℕ, a (q ^ (k + 2))‖
        ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) + 2 / (q : ℝ) ^ 2 :=
          (norm_add_le _ _).trans (add_le_add h1z htail)
      _ = Real.exp (z.re + ‖z‖ ^ 2 / 2) *
            (1 + (2 / (q : ℝ) ^ 2) / Real.exp (z.re + ‖z‖ ^ 2 / 2)) := by
          field_simp [ne_of_gt (Real.exp_pos _)]
      _ ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) * (1 + 4 / (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) * Real.exp (4 / (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (4 / (q : ℝ) ^ 2)])
            (Real.exp_pos _).le
      _ ≤ Real.exp ((f q * starRingEnd ℂ (archTwist t q)).re / (q : ℝ) ^ σ + 5 / (q : ℝ) ^ 2) := by
          rw [← Real.exp_add, hz_re]
          exact Real.exp_le_exp.mpr (by
            linarith [hz_sq, show 1 / (q : ℝ) ^ 2 + 4 / (q : ℝ) ^ 2 = 5 / (q : ℝ) ^ 2 by ring])
  let emb : {q // q ∈ primesInRange 0 v} ↪ Nat.Primes :=
    ⟨fun q ↦ ⟨q.val, (mem_primesInRange.mp q.property).1⟩,
     fun _ _ h ↦ Subtype.ext (congrArg (fun x : Nat.Primes ↦ (x : ℕ)) h)⟩
  let P₀ : Finset Nat.Primes := (primesInRange 0 v).attach.map emb
  have hfin : ∀ P : Finset Nat.Primes, P₀ ⊆ P → ‖∏ p ∈ P, ∑' e : ℕ, a ((p : ℕ) ^ e)‖ ≤
      Real.exp (M_c + 45 + 5 * S2) * Real.log v * Real.exp (-distanceSq f (archTwist t) v) := by
    intro P hP₀
    let Q : Finset ℕ := P.image (fun p : Nat.Primes ↦ (p : ℕ))
    have hQ_pr : ∀ p ∈ Q, p.Prime := fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩; exact q.property
    have hQle_eq : Q.filter (fun p : ℕ ↦ (p : ℝ) ≤ v) = primesInRange 0 v := by
      ext p; simp only [Finset.mem_filter, Q, Finset.mem_image, mem_primesInRange]; constructor
      · rintro ⟨⟨q, _, rfl⟩, hqv⟩; exact ⟨q.property, Nat.cast_pos.mpr q.property.pos, hqv⟩
      · rintro ⟨hpr, _, hpv⟩
        have hmem : (⟨p, hpr⟩ : Nat.Primes) ∈ P₀ := Finset.mem_map.mpr
          ⟨⟨p, mem_primesInRange.mpr ⟨hpr, Nat.cast_pos.mpr hpr.pos, hpv⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        exact ⟨⟨⟨p, hpr⟩, hP₀ hmem, rfl⟩, hpv⟩
    have hS2_Q : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2 ≤ S2 := by
      have heq : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2 =
          ∑ p ∈ Q, if p.Prime then (1 : ℝ) / (p : ℝ) ^ 2 else 0 :=
        Finset.sum_congr rfl fun p hp ↦ by simp [hQ_pr p hp]
      rw [heq]
      exact EulerProduct.summable_prime_one_div_sq.sum_le_tsum Q
        (fun _ _ ↦ by split_ifs <;> positivity)
    set Qgt : Finset ℕ := Q.filter (fun p : ℕ ↦ ¬ ((p : ℝ) ≤ v))
    have hQgt_bound : ∑ p ∈ Qgt, (f p * starRingEnd ℂ (archTwist t p)).re / (p : ℝ) ^ σ ≤ 30 := by
      calc _ ≤ ∑ p ∈ Qgt, (1 : ℝ) / (p : ℝ) ^ σ := Finset.sum_le_sum fun p _ ↦ by
            have h1 : (f p * starRingEnd ℂ (archTwist t p)).re ≤ 1 := (Complex.re_le_norm _).trans
              (by rw [norm_mul, Complex.norm_conj]
                  exact (mul_le_mul (hf p) (norm_archTwist_le_one t p) (norm_nonneg _)
                    zero_le_one).trans_eq (one_mul 1))
            exact div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ 30 := sum_primes_gt_one_div_rpow_le hv Qgt fun p hp ↦
            ⟨hQ_pr p (Finset.mem_filter.mp hp).1, lt_of_not_ge (Finset.mem_filter.mp hp).2⟩
    have hQle_bound :
        ∑ p ∈ primesInRange 0 v, (f p * starRingEnd ℂ (archTwist t p)).re / (p : ℝ) ^ σ ≤
          Real.log (Real.log v) + M_c + 15 - distanceSq f (archTwist t) v := by
      have hdiff_p : ∀ p ∈ primesInRange 0 v,
          (f p * starRingEnd ℂ (archTwist t p)).re / (p : ℝ) ^ σ ≤
            (f p * starRingEnd ℂ (archTwist t p)).re / (p : ℝ) +
              (Real.log (p : ℝ) / (p : ℝ)) / Real.log v := fun p hp ↦ by
        have hpr := (mem_primesInRange.mp hp).1
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
        have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_lt.le
        have h1_sub : 0 ≤ 1 / (p : ℝ) - 1 / (p : ℝ) ^ σ := sub_nonneg.mpr <|
          div_le_div_of_nonneg_left zero_le_one hp_pos
            (by conv_lhs => rw [← Real.rpow_one (p : ℝ)]
                exact Real.rpow_le_rpow_of_exponent_le hp_ge1 hσ_gt1.le)
        have h1_sub_le :
            1 / (p : ℝ) - 1 / (p : ℝ) ^ σ ≤ (Real.log (p : ℝ) / (p : ℝ)) / Real.log v := by
          have hps : (p : ℝ) ^ σ = (p : ℝ) * (p : ℝ) ^ (1 / Real.log v) := by
            dsimp only [σ]; rw [Real.rpow_add hp_pos, Real.rpow_one]
          have he : 1 - ((p : ℝ) ^ (1 / Real.log v))⁻¹ ≤ Real.log (p : ℝ) / Real.log v := by
            rw [Real.rpow_def_of_pos hp_pos, ← Real.exp_neg,
              show Real.log (p : ℝ) * (1 / Real.log v) = Real.log (p : ℝ) / Real.log v by ring]
            linarith [Real.add_one_le_exp (-(Real.log (p : ℝ) / Real.log v))]
          calc 1 / (p : ℝ) - 1 / (p : ℝ) ^ σ = (1 - ((p : ℝ) ^ (1 / Real.log v))⁻¹) / (p : ℝ) := by
                rw [hps]; field_simp
            _ ≤ (Real.log (p : ℝ) / Real.log v) / (p : ℝ) := div_le_div_of_nonneg_right he hp_pos.le
            _ = (Real.log (p : ℝ) / (p : ℝ)) / Real.log v := by ring
        have habs : |(f p * starRingEnd ℂ (archTwist t p)).re| ≤ 1 :=
          (Complex.abs_re_le_norm _).trans (by
            rw [norm_mul, Complex.norm_conj]
            exact (mul_le_mul (hf p) (norm_archTwist_le_one t p) (norm_nonneg _)
              zero_le_one).trans_eq (one_mul 1))
        have hsub : (f p * starRingEnd ℂ (archTwist t p)).re / (p : ℝ) ^ σ -
            (f p * starRingEnd ℂ (archTwist t p)).re / (p : ℝ) =
            -(f p * starRingEnd ℂ (archTwist t p)).re * (1 / (p : ℝ) - 1 / (p : ℝ) ^ σ) := by ring
        nlinarith [(abs_le.mp habs).1]
      have hsum_log : ∑ p ∈ primesInRange 0 v, (Real.log (p : ℝ) / (p : ℝ)) / Real.log v ≤ 15 := by
        rw [← Finset.sum_div, primesInRange_zero_eq_filter_Icc (by linarith),
          ← Nat.primesLE_eq_filter_Icc_one]
        have hm := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hv)).2
        have hlogv_ge : (1 / 2 : ℝ) < Real.log v :=
          (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
            (Real.log_le_log two_pos hv)
        rw [div_le_iff₀ hlogv_pos]; linarith
      have hms : ∑ p ∈ primesInRange 0 v, (f p * starRingEnd ℂ (archTwist t p)).re / (p : ℝ) =
          EulerProduct.mertensSecondSum v - distanceSq f (archTwist t) v := by
        rw [distanceSq_def, distanceSqOn_def, EulerProduct.mertensSecondSum_def]; dsimp only
        rw [Nat.primesLE_eq_filter_Icc_one, ← primesInRange_zero_eq_filter_Icc (by linarith),
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hm2 := (abs_le.mp
        (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hv)).2
      have h15 : 15 / Real.log v ≤ 15 / Real.log 2 := by gcongr
      have hMc : M_c = |EulerProduct.meisselMertensConstant| + 15 / Real.log 2 := rfl
      have hsum_add : ∑ p ∈ primesInRange 0 v,
          (f p * starRingEnd ℂ (archTwist t p)).re / (p : ℝ) ^ σ ≤
          (∑ p ∈ primesInRange 0 v, (f p * starRingEnd ℂ (archTwist t p)).re / (p : ℝ)) +
            ∑ p ∈ primesInRange 0 v, (Real.log (p : ℝ) / (p : ℝ)) / Real.log v := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hdiff_p
      rw [hms] at hsum_add; linarith [le_abs_self EulerProduct.meisselMertensConstant]
    have hP_sum : ∑ p ∈ P, ((f p * starRingEnd ℂ (archTwist t p)).re / ((p : ℕ) : ℝ) ^ σ +
        5 / ((p : ℕ) : ℝ) ^ 2) ≤
        M_c + 45 + 5 * S2 + Real.log (Real.log v) - distanceSq f (archTwist t) v := by
      have hPQ : ∑ p ∈ P, ((f p * starRingEnd ℂ (archTwist t p)).re / ((p : ℕ) : ℝ) ^ σ +
          5 / ((p : ℕ) : ℝ) ^ 2) =
          ∑ p ∈ Q, ((f p * starRingEnd ℂ (archTwist t p)).re / (p : ℝ) ^ σ + 5 / (p : ℝ) ^ 2) :=
        Finset.sum_nbij (fun p : Nat.Primes ↦ (p : ℕ))
          (fun p hp ↦ Finset.mem_image.mpr ⟨p, hp, rfl⟩)
          (fun a _ b _ h ↦ Subtype.ext h)
          (fun n hn ↦ by rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩)
          fun _ _ ↦ rfl
      rw [hPQ, Finset.sum_add_distrib,
        ← Finset.sum_filter_add_sum_filter_not Q (fun p : ℕ ↦ (p : ℝ) ≤ v), hQle_eq]
      have h5 : ∑ p ∈ Q, 5 / (p : ℝ) ^ 2 ≤ 5 * S2 := by
        rw [show ∑ p ∈ Q, 5 / (p : ℝ) ^ 2 = 5 * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        linarith
      linarith
    calc ‖∏ p ∈ P, ∑' e : ℕ, a ((p : ℕ) ^ e)‖
        = ∏ p ∈ P, ‖∑' e : ℕ, a ((p : ℕ) ^ e)‖ := norm_prod _ _
      _ ≤ ∏ p ∈ P, Real.exp ((f p * starRingEnd ℂ (archTwist t p)).re / ((p : ℕ) : ℝ) ^ σ +
            5 / ((p : ℕ) : ℝ) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p _ ↦ hfactor p)
      _ = Real.exp (∑ p ∈ P, ((f p * starRingEnd ℂ (archTwist t p)).re / ((p : ℕ) : ℝ) ^ σ +
            5 / ((p : ℕ) : ℝ) ^ 2)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (M_c + 45 + 5 * S2 + Real.log (Real.log v) - distanceSq f (archTwist t) v) :=
          Real.exp_le_exp.mpr hP_sum
      _ = Real.exp (M_c + 45 + 5 * S2) * Real.log v * Real.exp (-distanceSq f (archTwist t) v) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hlogv_pos]
  exact le_of_tendsto hprod.norm (Filter.eventually_atTop.mpr ⟨P₀, hfin⟩)

/-- **Plancherel identity in angular frequency**: for $g \in L^1(\mathbb{R}, \mathbb{C}) \cap
L^2(\mathbb{R}, \mathbb{C})$,
$\int_{\mathbb{R}} \|\int_{\mathbb{R}} e^{-ity} g(y)\,dy\|^2\,dt = 2\pi \int_{\mathbb{R}}
\|g(y)\|^2\,dy$. -/
theorem integral_norm_fourier_div_two_pi_sq {g : ℝ → ℂ} (hg₁ : Integrable g) (hg₂ : MemLp g 2) :
    ∫ t : ℝ, ‖∫ y : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) * g y‖ ^ 2 =
      2 * Real.pi * ∫ y : ℝ, ‖g y‖ ^ 2 := by
  have hF_eq : ∀ t : ℝ, ∫ y : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) * g y =
      𝓕 g (t / (2 * Real.pi)) := fun t ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    dsimp only; rw [smul_eq_mul]; congr 2
    have harg : -2 * Real.pi * y * (t / (2 * Real.pi)) = -(t * y) := by field_simp
    rw [harg]; push_cast; ring
  simp_rw [hF_eq]
  have hcomp : ∫ t : ℝ, ‖𝓕 g (t / (2 * Real.pi))‖ ^ 2 =
      |2 * Real.pi| • ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2 :=
    Measure.integral_comp_div (fun ξ : ℝ ↦ ‖𝓕 g ξ‖ ^ 2) (2 * Real.pi)
  rw [hcomp, smul_eq_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  congr 1
  have hplan := hg₁.eLpNorm_fourier_two_eq hg₂
  have hF2 : MemLp (𝓕 g) 2 := hg₁.memLp_fourier_two hg₂
  have hsq : ∀ {u : ℝ → ℂ}, MemLp u 2 →
      ∫ x : ℝ, ‖u x‖ ^ 2 = ((eLpNorm u 2 volume).toReal) ^ 2 := fun {u} hu ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hu.aestronglyMeasurable]
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, one_div]
    have hto : ((∫⁻ x : ℝ, ‖u x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹).toReal ^ 2 =
        (∫⁻ x : ℝ, ‖u x‖ₑ ^ (2 : ℝ)).toReal := by
      rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
    rw [hto, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hu.aestronglyMeasurable.norm.pow 2)]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm, ← ENNReal.rpow_natCast]; norm_num
  rw [hsq hF2, hsq hg₂, hplan]

/-- **Mellin–Plancherel identity for Dirichlet series**: if `a : ℕ → ℂ` satisfies
$\sum_{1 \le k \le n} \|a_k\| \le M n^r$ for some $M > 0$, $r \ge 0$, and $\sigma > r$, then
$$\int_{\mathbb{R}} \left\|\frac{L(a, \sigma + it)}{\sigma + it}\right\|^2 dt
  = 2\pi \int_1^\infty \frac{\|\sum_{1 \le k \le \lfloor u \rfloor} a_k\|^2}{u^{2\sigma + 1}}\,du.$$
-/
theorem integral_norm_LSeries_div_sq_eq {a : ℕ → ℂ} {M r σ : ℝ} (hM : 0 < M) (hr : 0 ≤ r)
    (hσ : r < σ) (hbound : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖a k‖ ≤ M * (n : ℝ) ^ r) :
    ∫ t : ℝ, ‖LSeries a ((σ : ℂ) + Complex.I * t) / ((σ : ℂ) + Complex.I * t)‖ ^ 2 =
      2 * Real.pi * ∫ u in Set.Ioi (1 : ℝ),
        ‖∑ k ∈ Finset.Icc 1 ⌊u⌋₊, a k‖ ^ 2 / u ^ (2 * σ + 1) := by
  let S : ℝ → ℂ := fun u ↦ ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, a k
  have hS_meas : Measurable S :=
    (measurable_of_countable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k)).comp
      (Monotone.measurable (fun _ _ h ↦ Nat.floor_mono h))
  let g : ℝ → ℂ := Set.indicator (Set.Ioi (0 : ℝ)) fun y ↦ S (Real.exp y) * Real.exp (-σ * y)
  have hg_meas : Measurable g :=
    (hS_meas.comp Real.measurable_exp |>.mul (Complex.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const_mul _)))).indicator measurableSet_Ioi
  have hS_bound : ∀ u : ℝ, 1 ≤ u → ‖S u‖ ≤ M * u ^ r := fun u hu ↦
    (norm_sum_le _ _).trans <| (hbound ⌊u⌋₊).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.floor_le (by linarith)) hr) hM.le
  have hg_bound : ∀ y : ℝ, 0 < y → ‖g y‖ ≤ M * Real.exp (-(σ - r) * y) := fun y hy ↦ by
    dsimp only [g]
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖S (Real.exp y)‖ * Real.exp (-σ * y)
        ≤ M * (Real.exp y) ^ r * Real.exp (-σ * y) :=
          mul_le_mul_of_nonneg_right (hS_bound _ (Real.one_le_exp hy.le)) (Real.exp_pos _).le
      _ = M * Real.exp (-(σ - r) * y) := by
          rw [← Real.exp_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hg₁ : Integrable g := by
    have hdom : Integrable (Set.indicator (Set.Ioi (0 : ℝ)) fun y : ℝ ↦
        M * Real.exp (-(σ - r) * y)) := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      exact (integrableOn_exp_mul_Ioi (by linarith : -(σ - r) < 0) 0).const_mul M
    refine hdom.mono' hg_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy)]; exact hg_bound y hy
    · simp [g, Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_lt.mp hy))]
  have hg₂ : MemLp g 2 := by
    rw [memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable]
    have hdom : Integrable (Set.indicator (Set.Ioi (0 : ℝ)) fun y : ℝ ↦
        M ^ 2 * Real.exp (-(2 * (σ - r)) * y)) := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      exact (integrableOn_exp_mul_Ioi (by linarith : -(2 * (σ - r)) < 0) 0).const_mul (M ^ 2)
    refine hdom.mono' (hg_meas.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy), Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖g y‖ ^ 2 ≤ (M * Real.exp (-(σ - r) * y)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hg_bound y hy) 2
        _ = M ^ 2 * Real.exp (-(2 * (σ - r)) * y) := by
            rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    · simp [g, Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_lt.mp hy))]
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖a k‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ r :=
    Asymptotics.isBigO_iff.mpr ⟨M, Filter.Eventually.of_forall fun n ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        Real.norm_of_nonneg (by positivity)]
      exact hbound n⟩
  have hL_eq : ∀ t : ℝ, LSeries a ((σ : ℂ) + Complex.I * t) / ((σ : ℂ) + Complex.I * t) =
      ∫ y : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) * g y := fun t ↦ by
    set s : ℂ := (σ : ℂ) + Complex.I * t
    have hs_re : r < s.re := by simp [s, hσ]
    have hs_ne : s ≠ 0 := fun h ↦ by
      have : s.re = 0 := by rw [h]; simp
      linarith [show (0 : ℝ) < s.re by linarith]
    rw [LSeries_eq_mul_integral' a hr hs_re hO, mul_div_cancel_left₀ _ hs_ne]
    have hsub := integral_comp_exp_Ioi (fun u : ℝ ↦ S u * (u : ℂ) ^ (-(s + 1))) 0
    rw [Real.exp_zero] at hsub; rw [← hsub]
    have hI : ∫ y : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) * g y =
        ∫ y in Set.Ioi (0 : ℝ), Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) *
          (S (Real.exp y) * Real.exp (-σ * y)) := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1; ext y; by_cases hy : 0 < y <;> simp [g, hy]
    rw [hI]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [Complex.real_smul, Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos] : -(Real.pi) < ((y : ℂ)).im)
        (by simp [Real.pi_pos.le] : ((y : ℂ)).im ≤ Real.pi)]
    dsimp only [s]; rw [show (Real.exp (-σ * y) : ℂ) = Complex.exp (-(σ : ℂ) * (y : ℂ)) by
      rw [Complex.ofReal_exp]; push_cast; ring]
    rw [← mul_assoc, mul_comm (Complex.exp (y : ℂ)) (S (Real.exp y)), mul_assoc, ← Complex.exp_add,
      mul_comm (Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))) (S (Real.exp y) * _), mul_assoc,
      ← Complex.exp_add]
    congr 2; ring
  simp_rw [hL_eq]
  rw [integral_norm_fourier_div_two_pi_sq hg₁ hg₂]; congr 1
  have hRHS := integral_comp_exp_Ioi (fun u : ℝ ↦ ‖S u‖ ^ 2 / u ^ (2 * σ + 1)) 0
  rw [Real.exp_zero] at hRHS; rw [← hRHS]
  have hL2 : ∫ y : ℝ, ‖g y‖ ^ 2 = ∫ y in Set.Ioi (0 : ℝ), ‖S (Real.exp y)‖ ^ 2 *
      Real.exp (-2 * σ * y) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : 0 < y
    · have hy' : y ∈ Set.Ioi (0 : ℝ) := hy
      simp only [g, Set.indicator_of_mem hy', norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_natCast_mul]
      congr 2; push_cast; ring
    · simp [g, Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_lt.mp hy))]
  rw [hL2]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [smul_eq_mul, ← Real.exp_mul, mul_comm (Real.exp y), div_mul_eq_mul_div, mul_div_assoc,
    ← Real.exp_sub]
  congr 2; ring

private lemma sum_Icc_one_div_rpow_le {α : ℝ} (hα : 0 < α) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ (1 + α) ≤ 1 + 1 / α := by
  have hstep : ∀ n : ℕ, 1 ≤ n → (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (1 + α) ≤
      ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α)) / α := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hint : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-(1 + α)) =
        ((n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α)) / α := by
      rw [integral_rpow (Or.inr ⟨by linarith, fun h ↦ by
        rcases Set.mem_uIcc.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith⟩),
        show -(1 + α) + 1 = -α by ring]
      field_simp; ring
    rw [← hint, show (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (1 + α) =
        ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((n + 1 : ℕ) : ℝ) ^ (-(1 + α)) by
      rw [intervalIntegral.integral_const, smul_eq_mul, Real.rpow_neg (by positivity), one_div]
      push_cast; ring]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hle]
        exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hn_pos.trans_le hx.1).ne'))
      fun t ht ↦ ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (hn_pos.trans_le ht.1).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (hn_pos.trans_le ht.1) _)
      (Real.rpow_le_rpow (hn_pos.trans_le ht.1).le ht.2 (by linarith))
  have hmain : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (k : ℝ) ^ (1 + α) ≤
      1 + (1 - ((m + 1 : ℕ) : ℝ) ^ (-α)) / α := fun m ↦ by
    induction m with
    | zero => simp
    | succ j ih =>
      rw [show Finset.Icc 1 (j + 2) = insert (j + 2) (Finset.Icc 1 (j + 1)) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have hs := hstep (j + 1) (Nat.succ_pos j)
      have hdiv : (1 - ((j + 1 : ℕ) : ℝ) ^ (-α)) / α +
          (((j + 1 : ℕ) : ℝ) ^ (-α) - ((j + 2 : ℕ) : ℝ) ^ (-α)) / α =
          (1 - ((j + 2 : ℕ) : ℝ) ^ (-α)) / α := by ring
      linarith
  rcases N with _ | m
  · simp only [Order.lt_one_iff, Icc_eq_empty_of_lt, sum_empty]; positivity
  · exact (hmain m).trans (by
      have := Real.rpow_nonneg (Nat.cast_nonneg (m + 1)) (-α)
      have : (1 - ((m + 1 : ℕ) : ℝ) ^ (-α)) / α ≤ 1 / α :=
        div_le_div_of_nonneg_right (by linarith) hα.le
      linarith)

/-- **Dyadic weighted Montgomery–Vaughan tail bound** for $L$-series of $1$-bounded sequences:
there exists an absolute constant $C > 0$ such that for all $1$-bounded $f : \mathbb{N} \to
\mathbb{C}$, $\sigma > 1$, and $T > 0$,
$$\int_{|t| \ge T} \left\|\frac{L(f, \sigma + it)}{\sigma + it}\right\|^2 dt
  \le C \left(\frac{1}{T} + \frac{1}{T^2} + \frac{1}{T^2 (\sigma - 1)}\right).$$ -/
theorem exists_integral_norm_LSeries_div_sq_tail_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℕ → ℂ}, (∀ n, ‖f n‖ ≤ 1) → ∀ {σ T : ℝ}, 1 < σ → 0 < T →
      ∫ t in {t : ℝ | T ≤ |t|},
        ‖LSeries f ((σ : ℂ) + Complex.I * t) / ((σ : ℂ) + Complex.I * t)‖ ^ 2 ≤
          C * (1 / T + 1 / T ^ 2 + 1 / (T ^ 2 * (σ - 1))) := by
  refine ⟨16 * (1 + 6 * Real.pi), by positivity, fun {f} hf {σ T} hσ hT ↦ ?_⟩
  have hsum_σ : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ σ) :=
    Real.summable_one_div_nat_rpow.mpr hσ
  have hterm_le : ∀ (n : ℕ) (t : ℝ), ‖LSeries.term f ((σ : ℂ) + Complex.I * t) n‖ ≤
      (1 : ℝ) / (n : ℝ) ^ σ := fun n t ↦ by
    by_cases hn : n = 0; · subst hn; simp [Real.rpow_nonneg]
    simp only [LSeries.term_of_ne_zero hn, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero]
    exact div_le_div_of_nonneg_right (hf n) (by positivity)
  have hL_cont : Continuous (fun t : ℝ ↦ LSeries f ((σ : ℂ) + Complex.I * t)) :=
    continuous_tsum (fun n ↦ by
      by_cases hn : n = 0; · subst hn; simpa using continuous_const
      simp_rw [LSeries.term_of_ne_zero hn]
      exact continuous_const.div (Continuous.const_cpow (by fun_prop)
        (Or.inl (Nat.cast_ne_zero.mpr hn))) fun t ↦
          Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))) hsum_σ hterm_le
  have hblock : ∀ t₀ D : ℝ, 0 ≤ D →
      ∫ t in t₀..(t₀ + D), ‖LSeries f ((σ : ℂ) + Complex.I * t)‖ ^ 2 ≤
        2 * D + 6 * Real.pi * (1 + 1 / (2 * (σ - 1))) := fun t₀ D hD ↦ by
    let coeff : ∀ {N : ℕ}, Fin N → ℂ :=
        fun i ↦ f (i.val + 1) / ((((i.val + 1 : ℕ) : ℝ) ^ σ : ℝ) : ℂ)
    let F : ℕ → ℝ → ℂ := fun N t ↦ ∑ i : Fin N, coeff i *
      Complex.exp (-((Real.log ((i.val + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I)
    have hF_eq : ∀ N t, F N t = ∑ n ∈ Finset.Icc 1 N, LSeries.term f ((σ : ℂ) + Complex.I * t) n :=
      fun N t ↦ Finset.sum_nbij (fun i : Fin N ↦ i.val + 1)
        (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by dsimp at h; omega))
        (fun n hn ↦ ⟨⟨n - 1, by have := Finset.mem_Icc.mp hn; omega⟩,
          Finset.mem_univ _, by dsimp; have := Finset.mem_Icc.mp hn; omega⟩)
        fun i _ ↦ by
          have hpos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
          dsimp only [coeff]
          rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero i.val),
            Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val)),
            show (((i.val + 1 : ℕ) : ℂ)) ^ (σ : ℂ) = ((((i.val + 1 : ℕ) : ℝ) ^ σ : ℝ) : ℂ) from
              (Complex.ofReal_cpow hpos.le σ).symm,
            Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val)),
            ← Complex.ofReal_natCast, ← Complex.ofReal_log hpos.le,
            div_mul_eq_div_div, div_eq_mul_inv (f _ / _) (Complex.exp _), ← Complex.exp_neg]
          congr 2; push_cast; ring
    have hF_mv : ∀ N : ℕ, ∫ t in t₀..(t₀ + D), ‖F N t‖ ^ 2 ≤
        2 * D + 6 * Real.pi * (1 + 1 / (2 * (σ - 1))) := fun N ↦ by
      let freq : Fin N → ℝ := fun i ↦ Real.log ((i.val + 1 : ℕ) : ℝ)
      let δ : Fin N → ℝ := fun i ↦ 1 / (2 * ((i.val + 1 : ℕ) : ℝ))
      have hsp : AnalyticNumberTheory.IsMinSpacedBy freq δ := by
        rw [AnalyticNumberTheory.isMinSpacedBy_iff]
        refine ⟨fun i ↦ by positivity, fun m n hmn ↦ ?_⟩
        have hm_pos : (0 : ℝ) < ((m.val + 1 : ℕ) : ℝ) := by positivity
        have hn_pos : (0 : ℝ) < ((n.val + 1 : ℕ) : ℝ) := by positivity
        dsimp only [freq, δ]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmn) with hlt | hgt
        · have hmn1 : ((m.val + 1 : ℕ) : ℝ) ≤ (n.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have hrat : ((m.val + 1 : ℕ) : ℝ) / ((n.val + 1 : ℕ) : ℝ) ≤
              1 - 1 / ((n.val + 1 : ℕ) : ℝ) := by
            rw [div_le_iff₀ hn_pos]; push_cast at hmn1 ⊢; field_simp; linarith
          have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hn_pos)
          rw [Real.log_div hm_pos.ne' hn_pos.ne'] at h1
          have h1p : (0 : ℝ) < 1 / ((n.val + 1 : ℕ) : ℝ) := by positivity
          rw [abs_of_neg (by linarith)]
          have : 1 / (2 * ((n.val + 1 : ℕ) : ℝ)) ≤ 1 / ((n.val + 1 : ℕ) : ℝ) := by gcongr; linarith
          linarith
        · have hnm1 : ((n.val + 2 : ℕ) : ℝ) ≤ ((m.val + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n.val + 2 ≤ m.val + 1)
          have hrat : ((n.val + 1 : ℕ) : ℝ) / ((m.val + 1 : ℕ) : ℝ) ≤
              1 - 1 / ((n.val + 2 : ℕ) : ℝ) := by
            calc ((n.val + 1 : ℕ) : ℝ) / ((m.val + 1 : ℕ) : ℝ)
                ≤ ((n.val + 1 : ℕ) : ℝ) / ((n.val + 2 : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_left hn_pos.le (by positivity) hnm1
              _ = 1 - 1 / ((n.val + 2 : ℕ) : ℝ) := by push_cast; field_simp; ring
          have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hm_pos)
          rw [Real.log_div hn_pos.ne' hm_pos.ne'] at h1
          have h1p : (0 : ℝ) < 1 / ((n.val + 2 : ℕ) : ℝ) := by positivity
          have hhalf : 1 / (2 * ((n.val + 1 : ℕ) : ℝ)) ≤ 1 / ((n.val + 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; linarith)
          rw [abs_of_pos (by linarith)]; linarith
      have hmv := AnalyticNumberTheory.intervalIntegral_norm_expSum_sq_le hsp (coeff (N := N)) t₀ hD
      have hterm : ∀ i : Fin N, ‖coeff i‖ ^ 2 * (D + 3 * Real.pi / δ i) ≤
          D * (1 / ((i.val + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ))) +
            6 * Real.pi * (1 / ((i.val + 1 : ℕ) : ℝ) ^ (1 + (2 * (σ - 1)))) := fun i ↦ by
        have hk_ge1 : (1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.val
        have hk_pos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
        have hbn : ‖coeff i‖ ^ 2 ≤ 1 / ((i.val + 1 : ℕ) : ℝ) ^ (2 * σ) := by
          dsimp only [coeff]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
            show (((i.val + 1 : ℕ) : ℝ) ^ σ) ^ 2 = ((i.val + 1 : ℕ) : ℝ) ^ (2 * σ) by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; congr 1; push_cast; ring]
          simpa using div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hf _) 2) (by positivity)
        have h1 : (1 : ℝ) / ((i.val + 1 : ℕ) : ℝ) ^ (2 * σ) ≤
            1 / ((i.val + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith))
        have h2 : (1 / ((i.val + 1 : ℕ) : ℝ) ^ (2 * σ)) * ((i.val + 1 : ℕ) : ℝ) =
            1 / ((i.val + 1 : ℕ) : ℝ) ^ (1 + (2 * (σ - 1))) := by
          rw [show (1 + 2 * (σ - 1) : ℝ) = 2 * σ - 1 by ring, Real.rpow_sub hk_pos,
            Real.rpow_one]; field_simp
        rw [show 3 * Real.pi / δ i = 6 * Real.pi * ((i.val + 1 : ℕ) : ℝ) by
          dsimp only [δ]; field_simp; ring]
        calc _ ≤ (1 / ((i.val + 1 : ℕ) : ℝ) ^ (2 * σ)) * (D + 6 * Real.pi * ((i.val +
            1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hbn (by positivity)
          _ = D * (1 / ((i.val + 1 : ℕ) : ℝ) ^ (2 * σ)) +
                6 * Real.pi * ((1 / ((i.val + 1 : ℕ) : ℝ) ^ (2 * σ)) * ((i.val + 1 : ℕ) : ℝ)) :=
                    by ring
          _ ≤ _ := by rw [h2]; gcongr
      have hre : ∀ α : ℝ, ∑ i : Fin N, (1 : ℝ) / ((i.val + 1 : ℕ) : ℝ) ^ (1 + α) =
          ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ (1 + α) := fun α ↦
        Finset.sum_nbij (fun i : Fin N ↦ i.val + 1)
          (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by dsimp at h; omega))
          (fun n hn ↦ ⟨⟨n - 1, by have := Finset.mem_Icc.mp hn; omega⟩,
            Finset.mem_univ _, by dsimp; have := Finset.mem_Icc.mp hn; omega⟩)
          fun _ _ ↦ rfl
      calc ∫ t in t₀..(t₀ + D), ‖F N t‖ ^ 2
          ≤ D * (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ (1 + (1 : ℝ))) +
              6 * Real.pi * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ (1 + (2 * (σ - 1))) := by
            rw [← hre, ← hre, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact hmv.trans (Finset.sum_le_sum fun i _ ↦ hterm i)
        _ ≤ D * (1 + 1 / 1) + 6 * Real.pi * (1 + 1 / (2 * (σ - 1))) := by
            gcongr
            exacts [sum_Icc_one_div_rpow_le zero_lt_one N,
              sum_Icc_one_div_rpow_le (by linarith) N]
        _ = 2 * D + 6 * Real.pi * (1 + 1 / (2 * (σ - 1))) := by ring
    have hlim : Tendsto (fun N ↦ ∫ t in t₀..(t₀ + D), ‖F N t‖ ^ 2) atTop
        (𝓝 (∫ t in t₀..(t₀ + D), ‖LSeries f ((σ : ℂ) + Complex.I * t)‖ ^ 2)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ σ) ^ 2)
        (Filter.Eventually.of_forall fun N ↦ (Continuous.aestronglyMeasurable (by
          have hterm : ∀ i : Fin N, Continuous (fun t : ℝ ↦ coeff i *
                Complex.exp (-((Real.log ((i.val + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I)) :=
            fun _ ↦ continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))
          have hFc : Continuous (F N) := by
            change Continuous (fun t : ℝ ↦ ∑ i ∈ (Finset.univ : Finset (Fin N)), _)
            generalize (Finset.univ : Finset (Fin N)) = S
            induction S using Finset.cons_induction with
            | empty => simpa using continuous_const
            | cons a s _ ih => simp_rw [Finset.sum_cons]; exact (hterm a).add ih
          exact hFc.norm.pow 2)))
        (Filter.Eventually.of_forall fun N ↦ Filter.Eventually.of_forall fun t _ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), hF_eq N t]
          refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
          exact (Finset.sum_le_sum fun n _ ↦ hterm_le n t).trans
            (hsum_σ.sum_le_tsum _ fun _ _ ↦ by positivity))
        intervalIntegrable_const (Filter.Eventually.of_forall fun t _ ↦ by
          have hs := (LSeriesSummable_of_bounded_of_one_lt_re (m := 1)
            (s := (σ : ℂ) + Complex.I * t) (fun n _ ↦ hf n)
            (by simpa using hσ)).hasSum.tendsto_sum_nat
          have hcongr : ∀ N, F N t = ∑ n ∈ Finset.range (N + 1),
              LSeries.term f ((σ : ℂ) + Complex.I * t) n := fun N ↦ by
            rw [hF_eq N t, show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
              Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
          simp_rw [hcongr]; exact (hs.comp (tendsto_add_atTop_nat 1)).norm.pow 2)
    exact le_of_tendsto hlim (Filter.Eventually.of_forall hF_mv)
  let g : ℝ → ℝ := fun t ↦
    ‖LSeries f ((σ : ℂ) + Complex.I * t) / ((σ : ℂ) + Complex.I * t)‖ ^ 2
  have hg_cont : Continuous g := (hL_cont.div (by fun_prop) fun t h ↦ by
    have : ((σ : ℂ) + Complex.I * t).re = 0 := by rw [h]; simp
    simp at this; linarith).norm.pow 2
  let b : ℕ → ℝ := fun j ↦
    (2 * ((2 : ℝ) ^ j * T) + 6 * Real.pi * (1 + 1 / (2 * (σ - 1)))) / (((2 : ℝ) ^ j * T) ^ 2)
  have hshell : ∀ (a c U : ℝ), 0 < U → c = a + U → (∀ t ∈ Set.Ioc a c, U ≤ |t|) →
      ∫ t in Set.Ioc a c, g t ≤ (2 * U + 6 * Real.pi * (1 + 1 / (2 * (σ - 1)))) / U ^ 2 := by
    intro a c U hU hc hdom
    have h1 : ∫ t in Set.Ioc a c, g t ≤
        (∫ t in a..(a + U), ‖LSeries f ((σ : ℂ) + Complex.I * t)‖ ^ 2) / U ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_div, ← hc]
      refine setIntegral_mono_on (hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (((hL_cont.norm.pow 2).div_const _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        measurableSet_Ioc fun t ht ↦ ?_
      dsimp only [g]; rw [norm_div, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hU 2) (pow_le_pow_left₀ hU.le
        ((hdom t ht).trans (by simpa using Complex.abs_im_le_norm ((σ : ℂ) + Complex.I * t))) 2)
    exact h1.trans (div_le_div_of_nonneg_right (hblock a U hU.le) (sq_nonneg U))
  have hb_eq : ∀ j : ℕ, b j = (2 / T) * (1 / 2 : ℝ) ^ j +
      (6 * Real.pi * (1 + 1 / (2 * (σ - 1))) / T ^ 2) * (1 / 4 : ℝ) ^ j := fun j ↦ by
    dsimp only [b]; have hpow : (2 : ℝ) ^ j ≠ 0 := by positivity
    rw [one_div_pow, one_div_pow,
      show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    field_simp
  have hb_sum : Summable b := by
    have h1 : Summable (fun j : ℕ ↦ (2 / T) * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 / T)
    have h2 : Summable (fun j : ℕ ↦ (6 * Real.pi * (1 + 1 / (2 * (σ - 1))) / T ^ 2) *
        (1 / 4 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    simpa only [← hb_eq] using h1.add h2
  have hb_tsum : ∑' j : ℕ, b j = 4 / T + 8 * Real.pi * (1 + 1 / (2 * (σ - 1))) / T ^ 2 := by
    simp_rw [hb_eq]
    rw [Summable.tsum_add ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hcov : {t : ℝ | T < |t|} ⊆
      (⋃ j : ℕ, Set.Icc ((2 : ℝ) ^ j * T) ((2 : ℝ) ^ (j + 1) * T)) ∪
      (⋃ j : ℕ, Set.Icc (-((2 : ℝ) ^ (j + 1) * T)) (-((2 : ℝ) ^ j * T))) := by
    intro t ht; change T < |t| at ht
    have hpos_k : ∀ y : ℝ, T < y → ∃ j : ℕ, (2 : ℝ) ^ j * T ≤ y ∧ y ≤ (2 : ℝ) ^ (j + 1) * T := by
      intro y hy
      have hlog : 0 < Real.log (y / T) / Real.log 2 :=
        div_pos (Real.log_pos ((one_lt_div hT).mpr hy)) (Real.log_pos one_lt_two)
      set k : ℕ := ⌊Real.log (y / T) / Real.log 2⌋₊
      have hlo : (2 : ℝ) ^ k * T ≤ y := by
        have h2 := Real.exp_le_exp.mpr ((le_div_iff₀ (Real.log_pos one_lt_two)).mp
          (Nat.floor_le hlog.le))
        rw [show (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) by rw [Real.log_pow],
          Real.exp_log (by positivity), Real.exp_log (div_pos (hT.trans hy) hT)] at h2
        exact (le_div_iff₀ hT).mp h2
      have hhi : y ≤ (2 : ℝ) ^ (k + 1) * T := by
        have h2 := Real.exp_lt_exp.mpr ((div_lt_iff₀ (Real.log_pos one_lt_two)).mp
          (Nat.lt_floor_add_one (Real.log (y / T) / Real.log 2)))
        rw [show ((k : ℝ) + 1) * Real.log 2 = Real.log ((2 : ℝ) ^ (k + 1)) by
            rw [Real.log_pow, Nat.cast_add, Nat.cast_one],
          Real.exp_log (div_pos (hT.trans hy) hT), Real.exp_log (by positivity)] at h2
        exact ((div_lt_iff₀ hT).mp h2).le
      exact ⟨k, hlo, hhi⟩
    rcases lt_or_ge 0 t with ht0 | ht0
    · obtain ⟨j, h1, h2⟩ := hpos_k t (by rwa [abs_of_pos ht0] at ht)
      exact Or.inl (Set.mem_iUnion.mpr ⟨j, h1, h2⟩)
    · obtain ⟨j, h1, h2⟩ := hpos_k (-t) (by rwa [abs_of_nonpos ht0] at ht)
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, by linarith, by linarith⟩)
  have hae_set : ({t : ℝ | T ≤ |t|} : Set ℝ) =ᵐ[volume] {t : ℝ | T < |t|} := by
    filter_upwards [compl_mem_ae_iff.mpr
      ((Set.toFinite ({T, -T} : Set ℝ)).measure_zero volume)] with t ht
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    refine ⟨fun h ↦ lt_of_le_of_ne h fun heq ↦ ?_, le_of_lt⟩
    rcases (abs_eq hT.le).mp heq.symm with h1 | h2
    · exact ht.1 h1
    · exact ht.2 h2
  have hlint_iUnion : ∀ (a c : ℕ → ℝ), (∀ j, ∫ t in Set.Ioc (a j) (c j), g t ≤ b j) →
      ∫⁻ t in ⋃ j : ℕ, Set.Icc (a j) (c j), ENNReal.ofReal (g t) ≤
        ENNReal.ofReal (∑' j : ℕ, b j) := fun a c hle ↦ by
    refine (lintegral_iUnion_le _ _).trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by dsimp only [b]; positivity) hb_sum]
    refine CompleteLattice.summable.tsum_le_tsum (fun j ↦ ?_) CompleteLattice.summable
    rw [← ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Icc
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), integral_Icc_eq_integral_Ioc]
    exact ENNReal.ofReal_le_ofReal (hle j)
  have hlint : ∫⁻ t in {t : ℝ | T < |t|}, ENNReal.ofReal (g t) ≤
      ENNReal.ofReal (2 * ∑' j : ℕ, b j) := by
    have hpos_s := hlint_iUnion (fun j ↦ (2 : ℝ) ^ j * T) (fun j ↦ (2 : ℝ) ^ (j + 1) * T) fun j ↦
      hshell _ _ ((2 : ℝ) ^ j * T) (by positivity) (by rw [pow_succ]; ring) fun t ht ↦ by
        rw [abs_of_pos ((by positivity : 0 < (2 : ℝ) ^ j * T).trans ht.1)]; exact ht.1.le
    have hneg_s := hlint_iUnion (fun j ↦ -((2 : ℝ) ^ (j + 1) * T)) (fun j ↦ -((2 : ℝ) ^ j * T))
      fun j ↦ hshell _ _ ((2 : ℝ) ^ j * T) (by positivity) (by rw [pow_succ]; ring) fun t ht ↦ by
        have hp : 0 < (2 : ℝ) ^ j * T := by positivity
        rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
    calc _ ≤ _ := (lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)
      _ ≤ ENNReal.ofReal (∑' j : ℕ, b j) + ENNReal.ofReal (∑' j : ℕ, b j) :=
          add_le_add hpos_s hneg_s
      _ = ENNReal.ofReal (2 * ∑' j : ℕ, b j) := by
          rw [← ENNReal.ofReal_add (tsum_nonneg fun j ↦ by dsimp only [b]; positivity)
            (tsum_nonneg fun j ↦ by dsimp only [b]; positivity), two_mul]
  rw [setIntegral_congr_set hae_set,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hg_cont.aestronglyMeasurable]
  calc (∫⁻ t in {t : ℝ | T < |t|}, ENNReal.ofReal (g t)).toReal
      ≤ (ENNReal.ofReal (2 * ∑' j : ℕ, b j)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    _ = 2 * (4 / T + 8 * Real.pi * (1 + 1 / (2 * (σ - 1))) / T ^ 2) := by
        rw [ENNReal.toReal_ofReal (mul_nonneg zero_le_two
          (tsum_nonneg fun j ↦ by dsimp only [b]; positivity)), hb_tsum]
    _ = 8 * (1 / T) + 16 * Real.pi * (1 / T ^ 2) + 8 * Real.pi * (1 / (T ^ 2 * (σ - 1))) := by
        field_simp; ring
    _ ≤ 16 * (1 + 6 * Real.pi) * (1 / T + 1 / T ^ 2 + 1 / (T ^ 2 * (σ - 1))) := by
        have : 0 < 1 / T := by positivity
        have : 0 < 1 / T ^ 2 := by positivity
        have : 0 < 1 / (T ^ 2 * (σ - 1)) := by positivity
        nlinarith [Real.pi_pos]

end AnalyticInfrastructure

end Pretentious
