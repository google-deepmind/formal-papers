/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Integral Landau Theorem for Nonnegative Mellin Transforms and Primitives on Rectangles

This module proves two analytic tools under standard Lean axioms:

1. **Holomorphic primitives on open rectangles**: every function holomorphic on an open
   axis-aligned rectangle $R = \{z \in \mathbb{C} \mid a < \mathrm{Re} z < b,\;
   c < \mathrm{Im} z < d\}$ admits a holomorphic primitive on $R$ taking any prescribed
   value at a chosen base point $z_0 \in R$.
2. **Integral Landau's theorem (half-plane / real-ray continuation form)**: if $h: \mathbb{R} \to
   \mathbb{R}$ is measurable and nonnegative on $(X_1, \infty)$ ($X_1 \ge 1$) with Mellin integral
   $I(s) = \int_{X_1}^\infty h(t)\,t^{-s}\,dt$ converging for $\mathrm{Re} s > 1$, and $I$
   extends holomorphically to an open horizontal strip around the real interval $(b, 2)$ ($b < 1$),
   then $I(s)$ converges absolutely and defines a holomorphic function on the entire half-plane
   $\{s \in \mathbb{C} \mid b < \mathrm{Re} s\}$.

## Main declarations

- `PaperLib.LSeries.exists_hasDerivAt_on_rect`: existence of a holomorphic primitive with
  prescribed base value on an open axis-aligned rectangle in $\mathbb{C}$.
- `PaperLib.LSeries.hasDerivAt_integral_log_pow_mul_cpow_neg`: differentiation under the integral
  sign for $s \mapsto \int_{X_1}^\infty h(t) (\log t)^k t^{-s}\,dt$ in the half-plane of
  convergence.
- `PaperLib.LSeries.integrableOn_and_differentiableOn_mellin_of_nonneg`: integral Landau theorem
  extending absolute convergence and holomorphy of $\int_{X_1}^\infty h(t)\,t^{-s}\,dt$ to the
  half-plane $\mathrm{Re} s > b$.

-, Section:
  - `PaperLib.LSeries.exists_hasDerivAt_on_rect`.
  - `PaperLib.LSeries.hasDerivAt_integral_log_pow_mul_cpow_neg`.
  -
    `PaperLib.LSeries.integrableOn_and_differentiableOn_mellin_of_nonneg`.

## References

- E. Landau (1905), *Über einen Satz von Tschebyschef*, Math. Ann. 61, 527–550,
  DOI `10.1007/BF01457670`.
- D. V. Widder (1941), *The Laplace Transform*, Princeton Mathematical Series 6, Princeton
  University Press, Chapter II, Theorem 5b, ISBN `978-0-691-07938-7`.
- G. Tenenbaum (2015), *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  Graduate Studies in Mathematics 163, American Mathematical Society, Chapter II.1, Theorem 10,
  DOI `10.1090/gsm/163`.
-/

public section

open Complex Filter MeasureTheory Metric Set
open scoped Topology

namespace PaperLib.LSeries

/-! ### 1. Holomorphic Primitives on Open Rectangles -/

private lemma isOpen_rect (a b c d : ℝ) :
    IsOpen {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

private lemma convex_rect (a b c d : ℝ) :
    Convex ℝ {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d} := by
  intro x hx y hy u v hu hv huv
  rcases hx with ⟨hxa, hxb, hxc, hxd⟩
  rcases hy with ⟨hya, hyb, hyc, hyd⟩
  simp only [mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    add_im, mul_im, add_zero]
  rcases hu.eq_or_lt with rfl | hu'
  · have hv1 : v = 1 := by linarith
    subst hv1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have ha : u * a + v * a = a := by rw [← add_mul, huv, one_mul]
    have hb : u * b + v * b = b := by rw [← add_mul, huv, one_mul]
    have hc : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
    have hd : u * d + v * d = d := by rw [← add_mul, huv, one_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **Holomorphic primitive on an open rectangle**: every function holomorphic on an open
axis-aligned rectangle $R = \{z \in \mathbb{C} \mid a < \mathrm{Re} z < b,\;
c < \mathrm{Im} z < d\}$ admits a primitive $g$ on $R$ with any prescribed value $y_0$ at
a base point $z_0 \in R$. -/
theorem exists_hasDerivAt_on_rect {a b c d : ℝ} {f : ℂ → ℂ} {z₀ : ℂ} (y₀ : ℂ)
    (hz₀ : z₀ ∈ {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d})
    (hf : DifferentiableOn ℂ f {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}) :
    ∃ g : ℂ → ℂ, g z₀ = y₀ ∧
      ∀ z ∈ {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}, HasDerivAt g (f z) z := by
  set R : Set ℂ := {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}
  have hRopen : IsOpen R := isOpen_rect a b c d
  have hcons : Complex.IsConservativeOn f R := hf.isConservativeOn
  have hcont : ContinuousOn f R := hf.continuousOn
  refine ⟨fun w ↦ Complex.wedgeIntegral z₀ w f + y₀, ?_, fun z hz ↦ ?_⟩
  · simp [Complex.wedgeIntegral]
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hRopen z hz
    have hcons_ball : Complex.IsConservativeOn f (ball z r) := hcons.mono hball
    have hcont_ball : ContinuousOn f (ball z r) := hcont.mono hball
    have hderiv_ball : HasDerivAt (fun w ↦ Complex.wedgeIntegral z w f) (f z) z :=
      hcons_ball.hasDerivAt_wedgeIntegral hcont_ball (mem_ball_self hr)
    have hderiv_shift :
        HasDerivAt (fun w ↦ Complex.wedgeIntegral z₀ z f + y₀ + Complex.wedgeIntegral z w f)
          (f z) z := by
      have := (hasDerivAt_const z (Complex.wedgeIntegral z₀ z f + y₀)).fun_add hderiv_ball
      rwa [zero_add] at this
    refine hderiv_shift.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
    have hwR : w ∈ R := hball hw
    have hmem_rect : ∀ p q : ℂ, p ∈ R → q ∈ R → (p.re + q.im * I : ℂ) ∈ R := by
      intro p q hp hq
      rcases hp with ⟨hpa, hpb, _, _⟩
      rcases hq with ⟨_, _, hqc, hqd⟩
      simp [R, hpa, hpb, hqc, hqd]
    have hIntH (x₁ x₂ y : ℝ) (h1 : (x₁ + y * I : ℂ) ∈ R) (h2 : (x₂ + y * I : ℂ) ∈ R) :
        IntervalIntegrable (fun x : ℝ ↦ f (x + y * I)) volume x₁ x₂ := by
      refine (hcont.comp ((continuous_ofReal.add continuous_const).continuousOn)
        (fun x hx ↦ ?_)).intervalIntegrable
      simp only [R, mem_ofPred_eq, Pi.add_apply, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add] at h1 h2 ⊢
      exact ⟨lt_of_lt_of_le (lt_min h1.1 h2.1) hx.1, lt_of_le_of_lt hx.2 (max_lt h1.2.1 h2.2.1),
        h1.2.2.1, h1.2.2.2⟩
    have hIntV (x y₁ y₂ : ℝ) (h1 : (x + y₁ * I : ℂ) ∈ R) (h2 : (x + y₂ * I : ℂ) ∈ R) :
        IntervalIntegrable (fun y : ℝ ↦ f (x + y * I)) volume y₁ y₂ := by
      refine (hcont.comp
        ((continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn)
        (fun y hy ↦ ?_)).intervalIntegrable
      simp only [R, mem_ofPred_eq, Pi.add_apply, Pi.mul_apply, add_re, ofReal_re, mul_re, I_re,
        mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im, mul_im,
        zero_add] at h1 h2 ⊢
      exact ⟨h1.1, h1.2.1, lt_of_lt_of_le (lt_min h1.2.2.1 h2.2.2.1) hy.1,
        lt_of_le_of_lt hy.2 (max_lt h1.2.2.2 h2.2.2.2)⟩
    have hI₁ : (∫ x in z₀.re..w.re, f (x + z₀.im * I)) =
        (∫ x in z₀.re..z.re, f (x + z₀.im * I)) + (∫ x in z.re..w.re, f (x + z₀.im * I)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hIntH z₀.re z.re z₀.im (by simpa [re_add_im] using hz₀) (hmem_rect z z₀ hz hz₀))
        (hIntH z.re w.re z₀.im (hmem_rect z z₀ hz hz₀) (hmem_rect w z₀ hwR hz₀))).symm
    have hI₂ : I • (∫ y in z₀.im..w.im, f (w.re + y * I)) =
        I • (∫ y in z₀.im..z.im, f (w.re + y * I)) +
          I • (∫ y in z.im..w.im, f (w.re + y * I)) := by
      rw [← smul_add, intervalIntegral.integral_add_adjacent_intervals
        (hIntV w.re z₀.im z.im (hmem_rect w z₀ hwR hz₀) (hmem_rect w z hwR hz))
        (hIntV w.re z.im w.im (hmem_rect w z hwR hz) (by simpa [re_add_im] using hwR))]
    have hRect : Complex.Rectangle (z.re + z₀.im * I) (w.re + z.im * I) ⊆ R := by
      intro p hp
      rcases hp with ⟨hpre, hpim⟩
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero, add_im, mul_im, zero_add] at hpre hpim
      exact ⟨lt_of_lt_of_le (lt_min hz.1 hwR.1) hpre.1,
        lt_of_le_of_lt hpre.2 (max_lt hz.2.1 hwR.2.1),
        lt_of_lt_of_le (lt_min hz₀.2.2.1 hz.2.2.1) hpim.1,
        lt_of_le_of_lt hpim.2 (max_lt hz₀.2.2.2 hz.2.2.2)⟩
    have hI₀ := hcons (z.re + z₀.im * I) (w.re + z.im * I) hRect
    rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq] at hI₀
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add] at hI₀
    simp only [Complex.wedgeIntegral, hI₁, hI₂]
    linear_combination hI₀

/-! ### 2. Differentiation under the Integral Sign for Nonnegative Mellin Integrals -/

private lemma pow_div_factorial_le_exp {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    u ^ k / (Nat.factorial k : ℝ) ≤ Real.exp u := by
  have hsum : HasSum (fun n : ℕ ↦ u ^ n / (Nat.factorial n : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  exact le_hasSum hsum k fun n _ ↦ div_nonneg (pow_nonneg hu n) (Nat.cast_nonneg _)

private lemma log_pow_mul_rpow_neg_le {t η : ℝ} (ht : 1 ≤ t) (hη : 0 < η) (k : ℕ) :
    (Real.log t) ^ k * t ^ (-η) ≤ (Nat.factorial k : ℝ) / η ^ k := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 := pow_div_factorial_le_exp (mul_nonneg hη.le hlog) k
  have hexp : Real.exp (η * Real.log t) = t ^ η := by
    rw [Real.rpow_def_of_pos ht0, mul_comm]
  rw [hexp, mul_pow] at h1
  have h2 : η ^ k * (Real.log t) ^ k ≤ t ^ η * (Nat.factorial k : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h1
  rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos ht0 η)
    (pow_pos hη k)]
  nlinarith

private lemma integrableOn_log_pow_mul_cpow_neg {X₁ σ₀ : ℝ} {h : ℝ → ℝ}
    (hX₁ : 1 ≤ X₁) (hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioi X₁)))
    (hnn : ∀ t ∈ Set.Ioi X₁, 0 ≤ h t)
    (hint : ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun t : ℝ ↦ h t * t ^ (-σ)) (Set.Ioi X₁))
    (k : ℕ) {s : ℂ} (hs : σ₀ < s.re) :
    IntegrableOn (fun t : ℝ ↦ (h t : ℂ) * (Real.log t : ℂ) ^ k * (t : ℂ) ^ (-s))
      (Set.Ioi X₁) := by
  set σ₁ : ℝ := (σ₀ + s.re) / 2
  set η : ℝ := (s.re - σ₀) / 2
  have hσ₁ : σ₀ < σ₁ := by dsimp only [σ₁]; linarith
  have hη : 0 < η := by dsimp only [η]; linarith
  have hdom : IntegrableOn (fun t : ℝ ↦ ((Nat.factorial k : ℝ) / η ^ k) * (h t * t ^ (-σ₁)))
      (Set.Ioi X₁) := (hint σ₁ hσ₁).const_mul _
  refine hdom.mono' ?_ ?_
  · have hm1 : AEStronglyMeasurable (fun t : ℝ ↦ (h t : ℂ)) (volume.restrict (Set.Ioi X₁)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas
    have hm2 : AEStronglyMeasurable (fun t : ℝ ↦ (Real.log t : ℂ) ^ k)
        (volume.restrict (Set.Ioi X₁)) :=
      ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).pow_const
        k).aestronglyMeasurable
    have hm3 : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-s))
        (volume.restrict (Set.Ioi X₁)) := by
      have hc : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi X₁) :=
        Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
          Or.inl (by simpa using (lt_of_lt_of_le zero_lt_one (hX₁.trans (Set.mem_Ioi.mp ht).le)))
      exact hc.aestronglyMeasurable measurableSet_Ioi
    exact (hm1.mul hm2).mul hm3
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := hX₁.trans (Set.mem_Ioi.mp ht).le
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn t ht),
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, neg_re]
    have hsplit : t ^ (-s.re) = t ^ (-η) * t ^ (-σ₁) := by
      rw [← Real.rpow_add ht0]
      congr 1
      dsimp only [η, σ₁]
      ring
    rw [hsplit]
    have hbd := log_pow_mul_rpow_neg_le ht1 hη k
    have hht := hnn t ht
    have htp : 0 ≤ t ^ (-σ₁) := Real.rpow_nonneg ht0.le _
    calc
      h t * Real.log t ^ k * (t ^ (-η) * t ^ (-σ₁))
          = (Real.log t ^ k * t ^ (-η)) * (h t * t ^ (-σ₁)) := by ring
      _ ≤ ((Nat.factorial k : ℝ) / η ^ k) * (h t * t ^ (-σ₁)) :=
        mul_le_mul_of_nonneg_right hbd (mul_nonneg hht htp)

/-- **Differentiation under the integral sign** for log-weighted Mellin integrals of a nonnegative
function on $(X_1, \infty)$ ($X_1 \ge 1$). -/
theorem hasDerivAt_integral_log_pow_mul_cpow_neg {X₁ σ₀ : ℝ} {h : ℝ → ℝ}
    (hX₁ : 1 ≤ X₁) (hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioi X₁)))
    (hnn : ∀ t ∈ Set.Ioi X₁, 0 ≤ h t)
    (hint : ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun t : ℝ ↦ h t * t ^ (-σ)) (Set.Ioi X₁))
    (k : ℕ) {s : ℂ} (hs : σ₀ < s.re) :
    HasDerivAt
      (fun z : ℂ ↦ ∫ t in Set.Ioi X₁, (h t : ℂ) * (Real.log t : ℂ) ^ k * (t : ℂ) ^ (-z))
      (-(∫ t in Set.Ioi X₁, (h t : ℂ) * (Real.log t : ℂ) ^ (k + 1) * (t : ℂ) ^ (-s))) s := by
  set δ : ℝ := (s.re - σ₀) / 4
  set σ₁ : ℝ := (σ₀ + s.re) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hσ₁ : σ₀ < σ₁ := by dsimp only [σ₁]; linarith
  have hderiv :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z t ↦ (h t : ℂ) * (Real.log t : ℂ) ^ k * (t : ℂ) ^ (-z))
      (F' := fun z t ↦ -((h t : ℂ) * (Real.log t : ℂ) ^ (k + 1) * (t : ℂ) ^ (-z)))
      (bound := fun t ↦ ((Nat.factorial (k + 1) : ℝ) / δ ^ (k + 1)) * (h t * t ^ (-σ₁)))
      (isOpen_ball.mem_nhds (mem_ball_self hδ))
      (Filter.Eventually.of_forall fun z ↦ by
        have hm1 : AEStronglyMeasurable (fun t : ℝ ↦ (h t : ℂ)) (volume.restrict (Set.Ioi X₁)) :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas
        have hm2 : AEStronglyMeasurable (fun t : ℝ ↦ (Real.log t : ℂ) ^ k)
            (volume.restrict (Set.Ioi X₁)) :=
          ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).pow_const
            k).aestronglyMeasurable
        have hm3 : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-z))
            (volume.restrict (Set.Ioi X₁)) := by
          have hc : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-z)) (Set.Ioi X₁) :=
            Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
              Or.inl (by
                simpa using (lt_of_lt_of_le zero_lt_one (hX₁.trans (Set.mem_Ioi.mp ht).le)))
          exact hc.aestronglyMeasurable measurableSet_Ioi
        exact (hm1.mul hm2).mul hm3)
      (integrableOn_log_pow_mul_cpow_neg hX₁ hmeas hnn hint k hs)
      ((integrableOn_log_pow_mul_cpow_neg hX₁ hmeas hnn hint
        (k + 1) hs).neg.aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
        have ht1 : 1 ≤ t := hX₁.trans (Set.mem_Ioi.mp ht).le
        have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
        have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
        have hz_re : σ₁ + δ ≤ z.re := by
          have hdist : |z.re - s.re| ≤ ‖z - s‖ := by
            simpa using Complex.abs_re_le_norm (z - s)
          rw [mem_ball, dist_eq_norm] at hz
          have := (abs_lt.mp (hdist.trans_lt hz)).1
          dsimp only [σ₁, δ] at this ⊢
          linarith
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn t ht),
          norm_pow, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
          Complex.norm_cpow_eq_rpow_re_of_pos ht0, neg_re]
        have hrpow_le : t ^ (-z.re) ≤ t ^ (-(σ₁ + δ)) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
        have hsplit : t ^ (-(σ₁ + δ)) = t ^ (-δ) * t ^ (-σ₁) := by
          rw [← Real.rpow_add ht0]
          congr 1
          ring
        have hbd := log_pow_mul_rpow_neg_le ht1 hδ (k + 1)
        have hht := hnn t ht
        have htp : 0 ≤ t ^ (-σ₁) := Real.rpow_nonneg ht0.le _
        calc
          h t * Real.log t ^ (k + 1) * t ^ (-z.re)
              ≤ h t * Real.log t ^ (k + 1) * (t ^ (-δ) * t ^ (-σ₁)) := by
                rw [← hsplit]
                exact mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hht (pow_nonneg hlog_nn _))
          _ = (Real.log t ^ (k + 1) * t ^ (-δ)) * (h t * t ^ (-σ₁)) := by ring
          _ ≤ ((Nat.factorial (k + 1) : ℝ) / δ ^ (k + 1)) * (h t * t ^ (-σ₁)) :=
            mul_le_mul_of_nonneg_right hbd (mul_nonneg hht htp))
      ((hint σ₁ hσ₁).const_mul _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
        have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (hX₁.trans (Set.mem_Ioi.mp ht).le)
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
        have hcpow : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (-w))
            ((t : ℂ) ^ (-z) * Complex.log (t : ℂ) * (-1)) z :=
          (hasDerivAt_id z).neg.const_cpow (Or.inl ht_ne)
        have hmul := hcpow.const_mul ((h t : ℂ) * (Real.log t : ℂ) ^ k)
        refine hmul.congr_deriv ?_
        rw [← Complex.ofReal_log ht0.le, pow_succ]
        ring)
  simpa [integral_neg] using hderiv.2

private lemma iteratedDeriv_mellin_eq {X₁ σ₀ : ℝ} {h : ℝ → ℝ}
    (hX₁ : 1 ≤ X₁) (hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioi X₁)))
    (hnn : ∀ t ∈ Set.Ioi X₁, 0 ≤ h t)
    (hint : ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun t : ℝ ↦ h t * t ^ (-σ)) (Set.Ioi X₁))
    (k : ℕ) {s : ℂ} (hs : σ₀ < s.re) :
    iteratedDeriv k
        (fun z : ℂ ↦ ∫ t in Set.Ioi X₁, (h t : ℂ) * (t : ℂ) ^ (-z)) s =
      (-1 : ℂ) ^ k *
        ∫ t in Set.Ioi X₁, (h t : ℂ) * (Real.log t : ℂ) ^ k * (t : ℂ) ^ (-s) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hUopen : IsOpen {z : ℂ | σ₀ < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hev :
        iteratedDeriv k (fun z : ℂ ↦ ∫ t in Set.Ioi X₁, (h t : ℂ) * (t : ℂ) ^ (-z)) =ᶠ[𝓝 s]
          fun z : ℂ ↦ (-1 : ℂ) ^ k *
            ∫ t in Set.Ioi X₁, (h t : ℂ) * (Real.log t : ℂ) ^ k * (t : ℂ) ^ (-z) := by
      filter_upwards [hUopen.mem_nhds hs] with z hz
      exact ih hz
    rw [hev.deriv_eq]
    have hd := (hasDerivAt_integral_log_pow_mul_cpow_neg hX₁ hmeas hnn hint k hs).const_mul
      ((-1 : ℂ) ^ k)
    rw [hd.deriv, pow_succ]
    ring

/-! ### 3. Integral Landau Theorem -/

private lemma integral_ofReal_eq {X₁ c : ℝ} {h : ℝ → ℝ}
    (hX₁ : 1 ≤ X₁) (k : ℕ) :
    (∫ t in Set.Ioi X₁, (h t : ℂ) * (Real.log t : ℂ) ^ k * (t : ℂ) ^ (-(c : ℂ))) =
      ((∫ t in Set.Ioi X₁, h t * (Real.log t) ^ k * t ^ (-c) : ℝ) : ℂ) := by
  have hcast :
      (fun t : ℝ ↦ ((h t * (Real.log t) ^ k * t ^ (-c) : ℝ) : ℂ)) =ᶠ[
        ae (volume.restrict (Set.Ioi X₁))]
        fun t : ℝ ↦ (h t : ℂ) * (Real.log t : ℂ) ^ k * (t : ℂ) ^ (-(c : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (hX₁.trans (Set.mem_Ioi.mp ht).le)
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow ht0.le]
    push_cast
    rfl
  rw [← integral_congr_ae hcast]
  simpa using (_root_.integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi X₁))
    (f := fun t : ℝ ↦ h t * (Real.log t) ^ k * t ^ (-c)))

private lemma exists_patch_at_abscissa {X₁ σ₀ : ℝ} {h : ℝ → ℝ} {F : ℂ → ℂ}
    (hX₁ : 1 ≤ X₁) (hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioi X₁)))
    (hnn : ∀ t ∈ Set.Ioi X₁, 0 ≤ h t)
    (hint : ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun t : ℝ ↦ h t * t ^ (-σ)) (Set.Ioi X₁))
    {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (ball (σ₀ : ℂ) r))
    (hFeq : ∀ s ∈ ball (σ₀ : ℂ) r, σ₀ < s.re →
      F s = ∫ t in Set.Ioi X₁, (h t : ℂ) * (t : ℂ) ^ (-s)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball (((σ₀ + 1 : ℝ) : ℂ)) (1 + δ)) ∧
        Set.EqOn G (fun s : ℂ ↦ ∫ t in Set.Ioi X₁, (h t : ℂ) * (t : ℂ) ^ (-s))
          {s : ℂ | σ₀ < s.re} := by
  set I : ℂ → ℂ := fun s ↦ ∫ t in Set.Ioi X₁, (h t : ℂ) * (t : ℂ) ^ (-s)
  set δ : ℝ := min (r ^ 2 / 4) 1
  have hδpos : 0 < δ := lt_min (by positivity) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδr : 3 * δ < r ^ 2 := by
    have h4 : δ ≤ r ^ 2 / 4 := min_le_left _ _
    nlinarith
  have hUopen : IsOpen {s : ℂ | σ₀ < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  set G : ℂ → ℂ := fun s ↦ if σ₀ < s.re then I s else F s with hGdef
  have hGU : Set.EqOn G I {s : ℂ | σ₀ < s.re} := fun s hs ↦
    ite_eq_left (Set.mem_ofPred.mp hs)
  have hGF : Set.EqOn G F (ball (σ₀ : ℂ) r) := by
    intro s hs
    by_cases hsσ : σ₀ < s.re
    · simpa [hGdef, hsσ] using (hFeq s hs hsσ).symm
    · simp [hGdef, hsσ]
  have hsub : ∀ s ∈ ball (((σ₀ + 1 : ℝ) : ℂ)) (1 + δ),
      σ₀ < s.re ∨ s ∈ ball (σ₀ : ℂ) r := by
    intro s hs
    by_cases hsσ : σ₀ < s.re
    · exact Or.inl hsσ
    replace hsσ := not_lt.mp hsσ
    refine Or.inr ?_
    rw [mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' hr]
    rw [mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' (by linarith)] at hs
    simp only [Complex.ofReal_re, Complex.ofReal_im] at hs ⊢
    nlinarith [sq_nonneg (s.im - 0), sq_nonneg (s.re - σ₀)]
  refine ⟨δ, hδpos, G, fun s hs ↦ ?_, hGU⟩
  rcases hsub s hs with hsU | hsF
  · have hev : G =ᶠ[𝓝 s] I :=
      Filter.eventuallyEq_of_mem (hUopen.mem_nhds hsU) hGU
    have hId : DifferentiableAt ℂ I s := by
      have hd := hasDerivAt_integral_log_pow_mul_cpow_neg hX₁ hmeas hnn hint 0 hsU
      simpa [I] using hd.differentiableAt
    exact (hev.differentiableAt_iff.mpr hId).differentiableWithinAt
  · have hev : G =ᶠ[𝓝 s] F :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hsF) hGF
    exact (hev.differentiableAt_iff.mpr
      (hF.differentiableAt (isOpen_ball.mem_nhds hsF))).differentiableWithinAt

/-- **Integral Landau's theorem (half-plane / rectangle continuation form)**: if $h : \mathbb{R} \to
\mathbb{R}$ is measurable and nonnegative on $(X_1, \infty)$ ($X_1 \ge 1$), its Mellin integral
$I(s) = \int_{X_1}^\infty h(t)\,t^{-s}\,dt$ converges for all real $\sigma > 1$, and $I$ extends
holomorphically to an open rectangle $\{s \in \mathbb{C} \mid b < \mathrm{Re} s < 2,\;
|\mathrm{Im} s| < \varepsilon\}$ ($\varepsilon > 0$), then $I(s)$ converges
absolutely and is complex-differentiable on the entire half-plane $\{s \in \mathbb{C} \mid
b < \mathrm{Re} s\}$. -/
theorem integrableOn_and_differentiableOn_mellin_of_nonneg {X₁ b ε : ℝ} {h : ℝ → ℝ} {F : ℂ → ℂ}
    (hX₁ : 1 ≤ X₁) (hε : 0 < ε)
    (hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioi X₁)))
    (hnn : ∀ t ∈ Set.Ioi X₁, 0 ≤ h t)
    (hint1 : ∀ σ : ℝ, 1 < σ → IntegrableOn (fun t : ℝ ↦ h t * t ^ (-σ)) (Set.Ioi X₁))
    (hF : DifferentiableOn ℂ F {s : ℂ | b < s.re ∧ s.re < 2 ∧ |s.im| < ε})
    (hFeq : ∀ s : ℂ, 1 < s.re → s.re < 2 → |s.im| < ε →
      F s = ∫ t in Set.Ioi X₁, (h t : ℂ) * (t : ℂ) ^ (-s)) :
    (∀ s : ℂ, b < s.re →
      IntegrableOn (fun t : ℝ ↦ (h t : ℂ) * (t : ℂ) ^ (-s)) (Set.Ioi X₁)) ∧
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ t in Set.Ioi X₁, (h t : ℂ) * (t : ℂ) ^ (-s))
      {s : ℂ | b < s.re} := by
  set I : ℂ → ℂ := fun s ↦ ∫ t in Set.Ioi X₁, (h t : ℂ) * (t : ℂ) ^ (-s)
  set S : Set ℝ := {σ : ℝ | IntegrableOn (fun t : ℝ ↦ h t * t ^ (-σ)) (Set.Ioi X₁)}
  have hS_up : ∀ {σ₁ σ₂ : ℝ}, σ₁ ∈ S → σ₁ ≤ σ₂ → σ₂ ∈ S := by
    intro σ₁ σ₂ h1 hle
    refine h1.mono' ?_ ?_
    · exact hmeas.mul ((ContinuousOn.aestronglyMeasurable
        (continuousOn_id.rpow_const fun t ht ↦
          Or.inl (lt_of_lt_of_le zero_lt_one (hX₁.trans (Set.mem_Ioi.mp ht).le)).ne')
        measurableSet_Ioi))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 ≤ t := hX₁.trans (Set.mem_Ioi.mp ht).le
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      rw [Real.norm_of_nonneg (mul_nonneg (hnn t ht) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
        (hnn t ht)
  have hreal_all : ∀ σ : ℝ, b < σ → σ ∈ S := by
    by_contra hnot
    push Not at hnot
    obtain ⟨σ₁, hbσ₁, hσ₁_not⟩ := hnot
    have hS_ne : S.Nonempty := ⟨2, hint1 2 (by norm_num)⟩
    have hS_bdd : BddBelow S := by
      refine ⟨σ₁, fun σ hσ ↦ ?_⟩
      by_contra hlt
      exact hσ₁_not (hS_up hσ (not_le.mp hlt).le)
    set σ₀ : ℝ := sInf S
    have hσ₁_le : σ₁ ≤ σ₀ := le_csInf hS_ne fun σ hσ ↦ by
      by_contra hlt
      exact hσ₁_not (hS_up hσ (not_le.mp hlt).le)
    have hσ₀_le1 : σ₀ ≤ 1 := by
      by_contra hgt
      have hmid : 1 < (1 + σ₀) / 2 := by linarith
      have hmem : (1 + σ₀) / 2 ∈ S := hint1 _ hmid
      have hle := csInf_le hS_bdd hmem
      linarith
    have hbσ₀ : b < σ₀ := lt_of_lt_of_le hbσ₁ hσ₁_le
    have hint_gt : ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun t : ℝ ↦ h t * t ^ (-σ)) (Set.Ioi X₁) := by
      intro σ hσ
      obtain ⟨σ', hσ'S, hσ'lt⟩ := exists_lt_of_csInf_lt hS_ne hσ
      exact hS_up hσ'S hσ'lt.le
    -- F agrees with I on the connected open rectangle {σ₀ < Re s < 2, |Im s| < ε}
    set Rσ : Set ℂ := {s : ℂ | σ₀ < s.re ∧ s.re < 2 ∧ -ε < s.im ∧ s.im < ε}
    have hRσ_open : IsOpen Rσ := isOpen_rect σ₀ 2 (-ε) ε
    have hRσ_conn : IsPreconnected Rσ := (convex_rect σ₀ 2 (-ε) ε).isPreconnected
    have hRσ_sub_F : Rσ ⊆ {s : ℂ | b < s.re ∧ s.re < 2 ∧ |s.im| < ε} := by
      intro s hs
      rcases hs with ⟨h1, h2, h3, h4⟩
      exact ⟨hbσ₀.trans h1, h2, abs_lt.mpr ⟨h3, h4⟩⟩
    have hF_an : AnalyticOnNhd ℂ F Rσ :=
      (hF.mono hRσ_sub_F).analyticOnNhd hRσ_open
    have hI_diff : DifferentiableOn ℂ I Rσ := fun s hs ↦ by
      have hd := hasDerivAt_integral_log_pow_mul_cpow_neg hX₁ hmeas hnn hint_gt 0 hs.1
      simpa [I] using hd.differentiableAt.differentiableWithinAt
    have hI_an : AnalyticOnNhd ℂ I Rσ := hI_diff.analyticOnNhd hRσ_open
    have hpt : ((3 / 2 : ℝ) : ℂ) ∈ Rσ := by
      simp only [Rσ, Set.mem_ofPred, ofReal_re, ofReal_im]
      exact ⟨by linarith, by norm_num, by linarith, hε⟩
    have hFI_ev : F =ᶠ[𝓝 ((3 / 2 : ℝ) : ℂ)] I := by
      set U1 : Set ℂ := {s : ℂ | 1 < s.re ∧ s.re < 2 ∧ -ε < s.im ∧ s.im < ε}
      have hU1_open : IsOpen U1 := isOpen_rect 1 2 (-ε) ε
      have hpt1 : ((3 / 2 : ℝ) : ℂ) ∈ U1 := by
        simp only [U1, Set.mem_ofPred, ofReal_re, ofReal_im]
        exact ⟨by norm_num, by norm_num, by linarith, hε⟩
      filter_upwards [hU1_open.mem_nhds hpt1] with s hs
      exact hFeq s hs.1 hs.2.1 (abs_lt.mpr hs.2.2)
    have hFI_eqOn : Set.EqOn F I Rσ :=
      hF_an.eqOn_of_preconnected_of_eventuallyEq hI_an hRσ_conn hpt hFI_ev
    -- Build a ball around σ₀ inside the domain of F
    set r : ℝ := min (min (σ₀ - b) (2 - σ₀)) ε
    have hr : 0 < r := lt_min (lt_min (by linarith) (by linarith)) hε
    have hball_sub_F : ball (σ₀ : ℂ) r ⊆ {s : ℂ | b < s.re ∧ s.re < 2 ∧ |s.im| < ε} := by
      intro s hs
      rw [mem_ball, dist_eq_norm] at hs
      have hre : |s.re - σ₀| < r :=
        (Complex.abs_re_le_norm (s - (σ₀ : ℂ))).trans_lt (by simpa using hs)
      have him : |s.im| < r := by
        simpa using (Complex.abs_im_le_norm (s - (σ₀ : ℂ))).trans_lt (by simpa using hs)
      have hr1 : r ≤ σ₀ - b := (min_le_left _ _).trans (min_le_left _ _)
      have hr2 : r ≤ 2 - σ₀ := (min_le_left _ _).trans (min_le_right _ _)
      have hr3 : r ≤ ε := min_le_right _ _
      refine ⟨?_, ?_, lt_of_lt_of_le him hr3⟩ <;> linarith [(abs_lt.mp hre).1, (abs_lt.mp hre).2]
    obtain ⟨δ, hδpos, G, hGdiff, hGU⟩ := exists_patch_at_abscissa hX₁ hmeas hnn hint_gt hr
      (hF.mono hball_sub_F) (fun s hs hσs ↦ by
        have hsF := hball_sub_F hs
        exact hFI_eqOn ⟨hσs, hsF.2.1, abs_lt.mp hsF.2.2⟩)
    -- Taylor expansion of G centered at c = σ₀ + 1 evaluated at x = c - y = σ₀ - δ/2 < σ₀
    set c : ℝ := σ₀ + 1
    set y : ℝ := 1 + δ / 2
    set x : ℝ := c - y
    have hy0 : 0 < y := by positivity
    have hxσ₀ : x < σ₀ := by dsimp only [x, c, y]; linarith
    have hxball : (x : ℂ) ∈ ball ((c : ℂ)) (1 + δ) := by
      rw [mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq]
      have hxc : x - c = -y := by dsimp only [x]; ring
      rw [hxc, abs_neg, abs_of_pos hy0]
      dsimp only [y]
      linarith
    have htaylor := Complex.hasSum_taylorSeries_on_ball hGdiff hxball
    have hUopen : IsOpen {s : ℂ | σ₀ < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hcU : (c : ℂ) ∈ {s : ℂ | σ₀ < s.re} := by
      simp only [Set.mem_ofPred, ofReal_re, c]
      linarith
    have hterm : ∀ k : ℕ,
        (Nat.factorial k : ℂ)⁻¹ • ((x : ℂ) - (c : ℂ)) ^ k • iteratedDeriv k G (c : ℂ) =
          ((y ^ k / (Nat.factorial k : ℝ) *
            (∫ t in Set.Ioi X₁, h t * (Real.log t) ^ k * t ^ (-c)) : ℝ) : ℂ) := by
      intro k
      have hdG : iteratedDeriv k G (c : ℂ) = iteratedDeriv k I (c : ℂ) :=
        hGU.iteratedDeriv_of_isOpen hUopen k hcU
      rw [hdG, iteratedDeriv_mellin_eq hX₁ hmeas hnn hint_gt k (by simp [c]),
        integral_ofReal_eq hX₁ k]
      have hxc : (x : ℂ) - (c : ℂ) = -((y : ℝ) : ℂ) := by
        exact_mod_cast (by dsimp only [x]; ring : x - c = -y)
      rw [hxc, smul_eq_mul, smul_eq_mul, neg_pow]
      push_cast
      have hneg1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        (↑k.factorial)⁻¹ * ((-1 : ℂ) ^ k * ↑y ^ k *
            ((-1 : ℂ) ^ k * ↑(∫ t in Set.Ioi X₁, h t * Real.log t ^ k * t ^ (-c))))
            = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
                (↑y ^ k / ↑k.factorial *
                  ↑(∫ t in Set.Ioi X₁, h t * Real.log t ^ k * t ^ (-c))) := by
              ring
        _ = ↑y ^ k / ↑k.factorial * ↑(∫ t in Set.Ioi X₁, h t * Real.log t ^ k * t ^ (-c)) := by
              rw [hneg1, one_mul]
    have hsummable_k : Summable (fun k : ℕ ↦ y ^ k / (Nat.factorial k : ℝ) *
        ∫ t in Set.Ioi X₁, h t * (Real.log t) ^ k * t ^ (-c)) :=
      Complex.summable_ofReal.mp (htaylor.congr_fun fun k ↦ (hterm k).symm).summable
    -- Tonelli (lintegral_tsum) proves IntegrableOn at x < σ₀
    set μ := volume.restrict (Set.Ioi X₁)
    have hterm_meas : ∀ k : ℕ,
        AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal
          (y ^ k / (Nat.factorial k : ℝ) * (h t * (Real.log t) ^ k * t ^ (-c)))) μ := by
      intro k
      have hm1 : AEMeasurable h μ := hmeas.aemeasurable
      have hm2 : AEMeasurable (fun t : ℝ ↦ (Real.log t) ^ k) μ :=
        (Real.measurable_log.pow_const k).aemeasurable
      have hm3 : AEMeasurable (fun t : ℝ ↦ t ^ (-c)) μ :=
        (measurable_id.pow_const (-c)).aemeasurable
      exact (((hm1.mul hm2).mul hm3).const_mul _).ennreal_ofReal
    have hlint_eq : ∀ k : ℕ,
        ∫⁻ t, ENNReal.ofReal
            (y ^ k / (Nat.factorial k : ℝ) * (h t * (Real.log t) ^ k * t ^ (-c))) ∂μ =
          ENNReal.ofReal (y ^ k / (Nat.factorial k : ℝ) *
            ∫ t in Set.Ioi X₁, h t * (Real.log t) ^ k * t ^ (-c)) := by
      intro k
      have hint_k : IntegrableOn (fun t : ℝ ↦ h t * (Real.log t) ^ k * t ^ (-c)) (Set.Ioi X₁) := by
        have hC := integrableOn_log_pow_mul_cpow_neg hX₁ hmeas hnn hint_gt k
          (s := (c : ℂ)) (by simp [c])
        refine hC.re.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
        have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (hX₁.trans (Set.mem_Ioi.mp ht).le)
        dsimp only
        rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        exact Complex.ofReal_re _
      have hint_scaled : Integrable (fun t : ℝ ↦
          y ^ k / (Nat.factorial k : ℝ) * (h t * (Real.log t) ^ k * t ^ (-c))) μ :=
        hint_k.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_scaled (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : 1 ≤ t := hX₁.trans (Set.mem_Ioi.mp ht).le
        have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
        exact mul_nonneg (div_nonneg (pow_nonneg hy0.le k) (Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg (hnn t ht) (pow_nonneg (Real.log_nonneg ht1) k))
            (Real.rpow_nonneg ht0.le _)))]
      rw [integral_const_mul]
    have hpt_tsum : ∀ t ∈ Set.Ioi X₁,
        (∑' k : ℕ, ENNReal.ofReal
          (y ^ k / (Nat.factorial k : ℝ) * (h t * (Real.log t) ^ k * t ^ (-c)))) =
          ENNReal.ofReal (h t * t ^ (-x)) := by
      intro t ht
      have ht1 : 1 ≤ t := hX₁.trans (Set.mem_Ioi.mp ht).le
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
      have h1 : HasSum (fun k : ℕ ↦ (y * Real.log t) ^ k / (Nat.factorial k : ℝ))
          (Real.exp (y * Real.log t)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp _
      have h2 := h1.mul_right (h t * t ^ (-c))
      have heq : Real.exp (y * Real.log t) * (h t * t ^ (-c)) = h t * t ^ (-x) := by
        have hyexp : Real.exp (y * Real.log t) = t ^ y := by
          rw [Real.rpow_def_of_pos ht0, mul_comm]
        rw [hyexp]
        have hxpow : t ^ y * t ^ (-c) = t ^ (-x) := by
          rw [← Real.rpow_add ht0]
          congr 1
          dsimp only [x]
          ring
        calc
          t ^ y * (h t * t ^ (-c)) = h t * (t ^ y * t ^ (-c)) := by ring
          _ = h t * t ^ (-x) := by rw [hxpow]
      rw [heq] at h2
      have h2' : HasSum (fun k : ℕ ↦
          y ^ k / (Nat.factorial k : ℝ) * (h t * (Real.log t) ^ k * t ^ (-c)))
          (h t * t ^ (-x)) :=
        h2.congr_fun fun k ↦ by rw [mul_pow]; ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg
        (div_nonneg (pow_nonneg hy0.le k) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (hnn t ht) (pow_nonneg hlog_nn k))
          (Real.rpow_nonneg ht0.le _))) h2'.summable, h2'.tsum_eq]
    have hlint_fin : ∫⁻ t, ENNReal.ofReal (h t * t ^ (-x)) ∂μ < ⊤ := by
      have hcongr : ∫⁻ t, ENNReal.ofReal (h t * t ^ (-x)) ∂μ =
          ∫⁻ t, ∑' k : ℕ, ENNReal.ofReal
            (y ^ k / (Nat.factorial k : ℝ) * (h t * (Real.log t) ^ k * t ^ (-c))) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (hpt_tsum t ht).symm
      rw [hcongr, lintegral_tsum hterm_meas]
      simp_rw [hlint_eq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg
        (div_nonneg (pow_nonneg hy0.le k) (Nat.cast_nonneg _))
        (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
          have ht1 : 1 ≤ t := hX₁.trans (Set.mem_Ioi.mp ht).le
          have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
          exact mul_nonneg (mul_nonneg (hnn t ht) (pow_nonneg (Real.log_nonneg ht1) k))
            (Real.rpow_nonneg ht0.le _))) hsummable_k]
      exact ENNReal.ofReal_lt_top
    have hx_mem : x ∈ S := by
      refine ⟨hmeas.mul ((ContinuousOn.aestronglyMeasurable
        (continuousOn_id.rpow_const fun t ht ↦
          Or.inl (lt_of_lt_of_le zero_lt_one (hX₁.trans (Set.mem_Ioi.mp ht).le)).ne')
        measurableSet_Ioi)), ?_⟩
      rw [HasFiniteIntegral]
      have hEq : ∫⁻ t, ‖h t * t ^ (-x)‖ₑ ∂μ = ∫⁻ t, ENNReal.ofReal (h t * t ^ (-x)) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (hX₁.trans (Set.mem_Ioi.mp ht).le)
        rw [Real.eNorm_of_nonneg (mul_nonneg (hnn t ht) (Real.rpow_nonneg ht0.le _))]
      rw [hEq]
      exact hlint_fin
    have hσ₀_le_x : σ₀ ≤ x := csInf_le hS_bdd hx_mem
    linarith
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · simpa using integrableOn_log_pow_mul_cpow_neg hX₁ hmeas hnn hreal_all 0 hs
  · have hd := hasDerivAt_integral_log_pow_mul_cpow_neg hX₁ hmeas hnn hreal_all 0 hs
    simpa [I] using hd.differentiableAt.differentiableWithinAt

end PaperLib.LSeries
