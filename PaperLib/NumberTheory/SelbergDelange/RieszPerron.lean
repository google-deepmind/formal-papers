module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.Basic

import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# Holomorphic Primitives on Rectangles and Exact Riesz–Perron Formulas

This module develops two foundational components of the analytic Selberg–Delange method
(following Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Ch. II.5;
Montgomery–Vaughan, *Multiplicative Number Theory I*, Ch. 5; and Davenport,
*Multiplicative Number Theory*):

1. Holomorphic primitives and holomorphic logarithms on open rectangles in $\mathbb{C}$ via
   Cauchy's rectangle theorem.
2. Iterated Riesz means of real arithmetic functions, their monotonicity and finite-difference
   bounds, and the exact $k$-fold Riesz–Perron vertical integral formula for $k \ge 1$.

## Main declarations

- `Complex.exists_hasDerivAt_openRect`: existence of a holomorphic primitive on an open rectangle.
- `Complex.exists_holomorphic_log_openRect`: existence of a holomorphic logarithm on an open
  rectangle for a nonvanishing holomorphic function.
- `ArithmeticFunction.rieszMean`: $k$-fold iterated Riesz mean of a real arithmetic function.
- `ArithmeticFunction.rieszMean_zero`, `ArithmeticFunction.rieszMean_succ`,
  `ArithmeticFunction.rieszMean_at_zero`, `ArithmeticFunction.rieszMean_nonneg`,
  `ArithmeticFunction.rieszMean_monoOn`, `ArithmeticFunction.rieszMean_one_eq_sum`,
  `ArithmeticFunction.rieszMean_diff_le`, `ArithmeticFunction.le_rieszMean_diff`,
  `ArithmeticFunction.rieszMean_zero_const_one`, `ArithmeticFunction.rieszMean_one_const_one_two`:
  basic API, monotonicity, finite-difference inequalities, and concrete evaluations.
- `ArithmeticFunction.rieszMean_eq_perronIntegral`: exact Riesz–Perron vertical integral formula
  for $k$-fold Riesz means ($k \ge 1$).

## References

* Greg Martin, Chau Nguyen, *The least primary factor of the multiplicative group*,
  arXiv:2403.02548 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology Interval

namespace Complex

/-! ### Part 1: Holomorphic primitives and logarithms on open rectangles -/

private lemma convex_openRect (a b c d : ℝ) :
    Convex ℝ (Set.Ioo a b ×ℂ Set.Ioo c d) := by
  intro x hx y hy u v hu hv huv
  refine ⟨?_, ?_⟩
  · change (u • x + v • y).re ∈ Set.Ioo a b
    simpa only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      smul_eq_mul] using convex_Ioo a b hx.1 hy.1 hu hv huv
  · change (u • x + v • y).im ∈ Set.Ioo c d
    simpa only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      smul_eq_mul] using convex_Ioo c d hx.2 hy.2 hu hv huv

private lemma uIcc_subset_Ioo_of_mem {a b x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    [[x, y]] ⊆ Set.Ioo a b := fun _ h ↦
  ⟨lt_of_lt_of_le (lt_min hx.1 hy.1) h.1, lt_of_le_of_lt h.2 (max_lt hx.2 hy.2)⟩

private lemma uIcc_reProdIm_subset_openRect {a b c d : ℝ} {z w : ℂ}
    (hz : z ∈ Set.Ioo a b ×ℂ Set.Ioo c d) (hw : w ∈ Set.Ioo a b ×ℂ Set.Ioo c d) :
    [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ Set.Ioo a b ×ℂ Set.Ioo c d := fun _ hζ ↦
  ⟨uIcc_subset_Ioo_of_mem hz.1 hw.1 hζ.1, uIcc_subset_Ioo_of_mem hz.2 hw.2 hζ.2⟩

private lemma intervalIntegrable_horiz_openRect {a b c d : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Set.Ioo a b ×ℂ Set.Ioo c d)) {u₁ u₂ v : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo a b) (hu₂ : u₂ ∈ Set.Ioo a b) (hv : v ∈ Set.Ioo c d) :
    IntervalIntegrable (fun u : ℝ ↦ f ((u : ℂ) + (v : ℂ) * I)) volume u₁ u₂ :=
  ContinuousOn.intervalIntegrable (hf.continuousOn.comp (by fun_prop) fun _ hu ↦
    ⟨by simpa using uIcc_subset_Ioo_of_mem hu₁ hu₂ hu, by simpa using hv⟩)

private lemma intervalIntegrable_vert_openRect {a b c d : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Set.Ioo a b ×ℂ Set.Ioo c d)) {u v₁ v₂ : ℝ}
    (hu : u ∈ Set.Ioo a b) (hv₁ : v₁ ∈ Set.Ioo c d) (hv₂ : v₂ ∈ Set.Ioo c d) :
    IntervalIntegrable (fun v : ℝ ↦ f ((u : ℂ) + (v : ℂ) * I)) volume v₁ v₂ :=
  ContinuousOn.intervalIntegrable (hf.continuousOn.comp (by fun_prop) fun _ hv ↦
    ⟨by simpa using hu, by simpa using uIcc_subset_Ioo_of_mem hv₁ hv₂ hv⟩)

private lemma abs_sub_le_of_mem_uIoc {x y t : ℝ} (ht : t ∈ Ι x y) : |t - x| ≤ |y - x| := by
  have hmem := Set.uIoc_subset_uIcc ht
  rcases le_or_gt x y with hxy | hxy
  · rw [Set.uIcc_of_le hxy] at hmem
    rw [abs_of_nonneg (sub_nonneg.mpr hmem.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith [hmem.2]
  · rw [Set.uIcc_of_ge hxy.le] at hmem
    rw [abs_of_nonpos (sub_nonpos.mpr hmem.2), abs_of_nonpos (sub_nonpos.mpr hxy.le)]
    linarith [hmem.1]

/-- Every holomorphic function on an open rectangle $(a, b) \times (c, d) \subset \mathbb{C}$
admits a holomorphic primitive vanishing at any prescribed base point $z_0$ in the rectangle. -/
theorem exists_hasDerivAt_openRect {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Set.Ioo a b ×ℂ Set.Ioo c d))
    {z₀ : ℂ} (hz₀ : z₀ ∈ Set.Ioo a b ×ℂ Set.Ioo c d) :
    ∃ F : ℂ → ℂ, F z₀ = 0 ∧ ∀ z ∈ Set.Ioo a b ×ℂ Set.Ioo c d, HasDerivAt F (f z) z := by
  let U : Set ℂ := Set.Ioo a b ×ℂ Set.Ioo c d
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  let F : ℂ → ℂ := fun z ↦
    (∫ u in z₀.re..z.re, f ((u : ℂ) + (z₀.im : ℂ) * I)) +
      I * ∫ v in z₀.im..z.im, f ((z.re : ℂ) + (v : ℂ) * I)
  refine ⟨F, by simp [F], fun z hz ↦ ?_⟩
  have hdiff_eq : ∀ w ∈ U, F w - F z =
      (∫ u in z.re..w.re, f ((u : ℂ) + (z.im : ℂ) * I)) +
        I * ∫ v in z.im..w.im, f ((w.re : ℂ) + (v : ℂ) * I) := fun w hw ↦ by
    have hrect := integral_boundary_rect_eq_zero_of_differentiableOn f
      ((z.re : ℂ) + (z₀.im : ℂ) * I) ((w.re : ℂ) + (z.im : ℂ) * I)
      (hf.mono (uIcc_reProdIm_subset_openRect
        (⟨by simpa using hz.1, by simpa using hz₀.2⟩ : (z.re : ℂ) + (z₀.im : ℂ) * I ∈ U)
        (⟨by simpa using hw.1, by simpa using hz.2⟩ : (w.re : ℂ) + (z.im : ℂ) * I ∈ U)))
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hrect
    have h_horiz := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_horiz_openRect hf hz₀.1 hz.1 hz₀.2)
      (intervalIntegrable_horiz_openRect hf hz.1 hw.1 hz₀.2)
    have h_vert := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_vert_openRect hf hw.1 hz₀.2 hz.2)
      (intervalIntegrable_vert_openRect hf hw.1 hz.2 hw.2)
    dsimp only [F]; linear_combination -h_horiz + hrect - I * h_vert
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball_sub⟩ := Metric.isOpen_iff.mp hU_open z hz
  obtain ⟨δ₂, hδ₂, hball_f⟩ := Metric.continuousAt_iff.mp
    (hf.continuousOn.continuousAt (hU_open.mem_nhds hz)) (ε / 2) (half_pos hε)
  refine Metric.eventually_nhds_iff.mpr
    ⟨min (min (b - a) (d - c)) (min δ₁ δ₂),
      lt_min (lt_min (sub_pos.mpr hab) (sub_pos.mpr hcd)) (lt_min hδ₁ hδ₂), fun w hw ↦ ?_⟩
  have hwU : w ∈ U :=
    hball_sub (lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_left _ _)))
  have hw_lt : ‖w - z‖ < δ₂ := dist_eq_norm w z ▸
    lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_right _ _))
  have h_sub_id : F w - F z - (w - z) * f z =
      (∫ u in z.re..w.re, (f ((u : ℂ) + (z.im : ℂ) * I) - f z)) +
        I * ∫ v in z.im..w.im, (f ((w.re : ℂ) + (v : ℂ) * I) - f z) := by
    rw [hdiff_eq w hwU,
      intervalIntegral.integral_sub (intervalIntegrable_horiz_openRect hf hz.1 hwU.1 hz.2)
        intervalIntegrable_const,
      intervalIntegral.integral_sub (intervalIntegrable_vert_openRect hf hwU.1 hz.2 hwU.2)
        intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, real_smul, real_smul]
    have hwz : w - z = ((w.re - z.re : ℝ) : ℂ) + I * ((w.im - z.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hwz]; ring
  rw [show (w - z) • f z = (w - z) * f z from smul_eq_mul _ _, h_sub_id]
  have h1 : ‖∫ u in z.re..w.re, (f ((u : ℂ) + (z.im : ℂ) * I) - f z)‖ ≤ (ε / 2) * ‖w - z‖ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun u hu ↦ ?_).trans ?_
    · have hdiff_u : (u : ℂ) + (z.im : ℂ) * I - z = ((u - z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      have hre_le : |w.re - z.re| ≤ ‖w - z‖ := by simpa [sub_re] using abs_re_le_norm (w - z)
      have hdist : dist ((u : ℂ) + (z.im : ℂ) * I) z < δ₂ := by
        rw [dist_eq_norm, hdiff_u, norm_real, Real.norm_eq_abs]
        exact (abs_sub_le_of_mem_uIoc hu).trans_lt (hre_le.trans_lt hw_lt)
      exact (dist_eq_norm (f ((u : ℂ) + (z.im : ℂ) * I)) (f z) ▸ hball_f hdist).le
    · exact mul_le_mul_of_nonneg_left (by simpa [sub_re] using abs_re_le_norm (w - z))
        (half_pos hε).le
  have h2 : ‖I * ∫ v in z.im..w.im, (f ((w.re : ℂ) + (v : ℂ) * I) - f z)‖ ≤
      (ε / 2) * ‖w - z‖ := by
    rw [norm_mul, norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun v hv ↦ ?_).trans ?_
    · have hnorm_le : ‖(w.re : ℂ) + (v : ℂ) * I - z‖ ≤ ‖w - z‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
          normSq_apply, normSq_apply]
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, sub_im, add_im, mul_im, zero_add]
        have hsq : (v - z.im) ^ 2 ≤ (w.im - z.im) ^ 2 := by
          rw [← sq_abs (v - z.im), ← sq_abs (w.im - z.im)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_of_mem_uIoc hv) 2
        nlinarith
      exact (dist_eq_norm (f ((w.re : ℂ) + (v : ℂ) * I)) (f z) ▸
        hball_f (dist_eq_norm ((w.re : ℂ) + (v : ℂ) * I) z ▸ hnorm_le.trans_lt hw_lt)).le
    · exact mul_le_mul_of_nonneg_left (by simpa [sub_im] using abs_im_le_norm (w - z))
        (half_pos hε).le
  exact (norm_add_le _ _).trans (by linarith)

/-- Every nonvanishing holomorphic function on an open rectangle $(a, b) \times (c, d)$ admits a
holomorphic logarithm matching a prescribed branch value $w_0$ at $z_0$. -/
theorem exists_holomorphic_log_openRect {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Set.Ioo a b ×ℂ Set.Ioo c d))
    (hne : ∀ z ∈ Set.Ioo a b ×ℂ Set.Ioo c d, f z ≠ 0)
    {z₀ w₀ : ℂ} (hz₀ : z₀ ∈ Set.Ioo a b ×ℂ Set.Ioo c d) (hw₀ : exp w₀ = f z₀) :
    ∃ g : ℂ → ℂ, g z₀ = w₀ ∧ DifferentiableOn ℂ g (Set.Ioo a b ×ℂ Set.Ioo c d) ∧
      (∀ z ∈ Set.Ioo a b ×ℂ Set.Ioo c d, HasDerivAt g (logDeriv f z) z) ∧
      (∀ z ∈ Set.Ioo a b ×ℂ Set.Ioo c d, exp (g z) = f z) := by
  let U : Set ℂ := Set.Ioo a b ×ℂ Set.Ioo c d
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hlog_diff : DifferentiableOn ℂ (logDeriv f) U :=
    (hf.deriv hU_open).div hf hne
  obtain ⟨F, hF0, hFd⟩ := exists_hasDerivAt_openRect hab hcd hlog_diff hz₀
  let g : ℂ → ℂ := fun z ↦ w₀ + F z
  have hgd : ∀ z ∈ U, HasDerivAt g (logDeriv f z) z := fun z hz ↦ by
    simpa [g] using (hFd z hz).const_add w₀
  have hq_deriv : ∀ z ∈ U, HasDerivAt (fun w ↦ f w * exp (-g w)) 0 z := fun z hz ↦ by
    have hfz : HasDerivAt f (deriv f z) z := (hf.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt
    have hgz : HasDerivAt (fun w ↦ exp (-g w)) (exp (-g z) * (-logDeriv f z)) z := by
      simpa using (hgd z hz).neg.cexp
    refine (hfz.mul hgz).congr_deriv ?_
    have hne_z : f z ≠ 0 := hne z hz
    rw [logDeriv_apply]
    field_simp
    ring
  have hq_const : ∀ z ∈ U, f z * exp (-g z) = 1 := fun z hz ↦ by
    have hconst := (convex_openRect a b c d).is_const_of_fderivWithin_eq_zero
      (fun w hw ↦ (hq_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ by
        rw [fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt hw)
          (hq_deriv w hw).differentiableAt, (hq_deriv w hw).hasFDerivAt.fderiv]
        ext; simp)
      hz hz₀
    rw [hconst]
    have hgz₀ : g z₀ = w₀ := by simp [g, hF0]
    rw [hgz₀, ← hw₀, ← exp_add, add_neg_cancel, exp_zero]
  refine ⟨g, by simp [g, hF0], fun z hz ↦ (hgd z hz).differentiableAt.differentiableWithinAt,
    hgd, fun z hz ↦ ?_⟩
  have h := congr_arg (· * exp (g z)) (hq_const z hz)
  simp only [one_mul, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h
  exact h.symm

end Complex

namespace ArithmeticFunction

/-! ### Part 2: Iterated Riesz means and the exact Riesz–Perron formula -/

/-- The $k$-fold iterated Riesz mean of an arithmetic function $f : \mathbb{N} \to \mathbb{R}$:
$R_0(f; x) = \sum_{1 \le n \le x} f(n)$ and $R_{k + 1}(f; x) = \int_0^x R_k(f; t)\,dt$. -/
noncomputable def rieszMean (f : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n
  | k + 1, x => ∫ t in (0 : ℝ)..x, rieszMean f k t

/-- Base case of `ArithmeticFunction.rieszMean` at order $k = 0$. -/
@[simp, grind =] lemma rieszMean_zero (f : ℕ → ℝ) (x : ℝ) :
    rieszMean f 0 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n := by rfl

/-- Recursive integral step of `ArithmeticFunction.rieszMean` at order $k + 1$. -/
@[simp, grind =] lemma rieszMean_succ (f : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    rieszMean f (k + 1) x = ∫ t in (0 : ℝ)..x, rieszMean f k t := by rfl

/-- At $x = 0$, every iterated Riesz mean vanishes. -/
@[simp, grind =] lemma rieszMean_at_zero (f : ℕ → ℝ) (k : ℕ) :
    rieszMean f k 0 = 0 := by
  cases k with
  | zero => simp [rieszMean_zero]
  | succ k => simp [rieszMean_succ]

private lemma rieszMean_zero_eq_sum_indicator (f : ℕ → ℝ) {x t : ℝ} (ht0 : 0 ≤ t) (htx : t ≤ x) :
    rieszMean f 0 t =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Set.Ici (n : ℝ)).indicator (fun _ ↦ f n) t := by
  rw [rieszMean_zero]
  have hsub : Finset.Icc 1 ⌊t⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono htx)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnt : (n : ℝ) ≤ t := (Nat.le_floor_iff ht0).mp (Finset.mem_Icc.mp hn).2
    rw [Set.indicator_of_mem hnt]
  · intro n _ hn
    by_cases h1 : 1 ≤ n
    · have hgt : t < (n : ℝ) := by
        by_contra hle; push Not at hle
        exact hn (Finset.mem_Icc.mpr ⟨h1, (Nat.le_floor_iff ht0).mpr hle⟩)
      rw [Set.indicator_of_notMem (not_le.mpr hgt)]
    · exfalso; exact h1 (Finset.mem_Icc.mp ‹n ∈ Finset.Icc 1 ⌊x⌋₊›).1

private lemma intervalIntegrable_const_indicator (n : ℕ) (c a b : ℝ) :
    IntervalIntegrable ((Set.Ici (n : ℝ)).indicator (fun _ ↦ c)) volume a b :=
  ⟨intervalIntegrable_const.1.indicator measurableSet_Ici,
    intervalIntegrable_const.2.indicator measurableSet_Ici⟩

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (a b : ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, g i t) = ∑ i ∈ s, ∫ t in a..b, g i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ j ∈ s, g j t) volume a b :=
      (funext fun t ↦ (Finset.sum_apply t s g).symm) ▸
        IntervalIntegrable.sum s (f := g) fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hg i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma intervalIntegrable_rieszMean_zero (f : ℕ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (rieszMean f 0) volume a b := by
  let M : ℝ := max a b
  have hsum : IntervalIntegrable
      (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊M⌋₊, (Set.Ici (n : ℝ)).indicator (fun _ ↦ f n) t)
      volume a b :=
    (funext fun t ↦ (Finset.sum_apply t (Finset.Icc 1 ⌊M⌋₊)
      (fun n u ↦ (Set.Ici (n : ℝ)).indicator (fun _ ↦ f n) u)).symm) ▸
      IntervalIntegrable.sum (Finset.Icc 1 ⌊M⌋₊) (f := fun n t ↦
        (Set.Ici (n : ℝ)).indicator (fun _ ↦ f n) t) fun n _ ↦
        intervalIntegrable_const_indicator n (f n) a b
  refine hsum.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have htu : t ∈ Set.uIcc a b := Set.uIoc_subset_uIcc ht
  exact (rieszMean_zero_eq_sum_indicator f (le_trans (le_min ha hb) htu.1) htu.2).symm

/-- Closed-form finite sum for the first Riesz mean:
$R_1(f; x) = \sum_{1 \le n \le x} f(n) (x - n)$ for $x \ge 0$. -/
theorem rieszMean_one_eq_sum (f : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    rieszMean f 1 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (x - n) := by
  rw [rieszMean_succ]
  have hcongr : (∫ t in (0 : ℝ)..x, rieszMean f 0 t) =
      ∫ t in (0 : ℝ)..x, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Set.Ici (n : ℝ)).indicator (fun _ ↦ f n) t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    exact rieszMean_zero_eq_sum_indicator f ht.1 ht.2
  rw [hcongr, intervalIntegral_finset_sum _ _ _ _ fun n _ ↦
    intervalIntegrable_const_indicator n (f n) 0 x]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hn).2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_const_indicator n (f n) 0 n)
    (intervalIntegrable_const_indicator n (f n) n x)]
  have hleft : (∫ t in (0 : ℝ)..(n : ℝ), (Set.Ici (n : ℝ)).indicator (fun _ ↦ f n) t) = 0 := by
    rw [intervalIntegral.integral_of_le hn0, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      Set.indicator_of_notMem (show t ∉ Set.Ici (n : ℝ) from not_le.mpr ht.2) _
  have hright : (∫ t in (n : ℝ)..x, (Set.Ici (n : ℝ)).indicator (fun _ ↦ f n) t) =
      f n * (x - n) := by
    rw [intervalIntegral.integral_of_le hnx]
    have heq : Set.EqOn ((Set.Ici (n : ℝ)).indicator (fun _ ↦ f n)) (fun _ ↦ f n)
        (Set.Ioc (n : ℝ) x) := fun _ ht ↦ Set.indicator_of_mem ht.1.le _
    rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le hnx,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hleft, zero_add, hright]

private lemma intervalIntegrable_rieszMean (f : ℕ → ℝ) (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (rieszMean f k) volume a b := by
  induction k generalizing a b with
  | zero => exact intervalIntegrable_rieszMean_zero f ha hb
  | succ k ih =>
    have h0 : (0 : ℝ) ≤ max a b := le_trans ha (le_max_left a b)
    have hsub : Set.uIcc a b ⊆ Set.uIcc 0 (max a b) := by
      rw [Set.uIcc_of_le h0]
      exact fun _ ht ↦ ⟨le_trans (le_min ha hb) ht.1, ht.2⟩
    have hcont : ContinuousOn (rieszMean f (k + 1)) (Set.uIcc a b) :=
      (intervalIntegral.continuousOn_primitive_interval' (ih le_rfl h0)
        (by rw [Set.uIcc_of_le h0]; exact ⟨le_rfl, h0⟩)).mono hsub
    exact hcont.intervalIntegrable

/-- Nonnegativity of all iterated Riesz means for a nonnegative arithmetic function. -/
theorem rieszMean_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ rieszMean f k x := by
  induction k generalizing x with
  | zero => exact Finset.sum_nonneg fun n _ ↦ hf n
  | succ k ih =>
    rw [rieszMean_succ]
    exact intervalIntegral.integral_nonneg hx fun _ ht ↦ ih ht.1

/-- Monotonicity of every iterated Riesz mean on $[0, \infty)$ for a nonnegative arithmetic
function. -/
theorem rieszMean_monoOn {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (k : ℕ) :
    MonotoneOn (rieszMean f k) (Set.Ici 0) := by
  induction k with
  | zero =>
    intro x _ y _ hxy
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
      fun n _ _ ↦ hf n
  | succ k _ =>
    intro x hx y hy hxy
    rw [rieszMean_succ, rieszMean_succ,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_rieszMean f k le_rfl hx)
        (intervalIntegrable_rieszMean f k hx hy)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy fun _ ht ↦
      rieszMean_nonneg hf k (le_trans hx ht.1))

/-- Backward finite-difference lower bound for iterated Riesz means of nonnegative functions. -/
theorem rieszMean_diff_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (k : ℕ) {x h : ℝ}
    (hh : 0 < h) (hhx : h ≤ x) :
    (rieszMean f (k + 1) x - rieszMean f (k + 1) (x - h)) / h ≤ rieszMean f k x := by
  have hx0 : 0 ≤ x - h := sub_nonneg.mpr hhx
  have hx_nonneg : 0 ≤ x := hh.le.trans hhx
  have hdiff : rieszMean f (k + 1) x - rieszMean f (k + 1) (x - h) =
      ∫ t in (x - h)..x, rieszMean f k t := by
    rw [rieszMean_succ, rieszMean_succ]
    exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rieszMean f k le_rfl hx0)
      (intervalIntegrable_rieszMean f k hx0 hx_nonneg)).symm
  rw [hdiff, div_le_iff₀ hh]
  calc ∫ t in (x - h)..x, rieszMean f k t
    _ ≤ ∫ _t in (x - h)..x, rieszMean f k x :=
      intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_rieszMean f k hx0 hx_nonneg) intervalIntegrable_const
        fun _ ht ↦ rieszMean_monoOn hf k (le_trans hx0 ht.1) hx_nonneg ht.2
    _ = rieszMean f k x * h := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Forward finite-difference upper bound for iterated Riesz means of nonnegative functions. -/
theorem le_rieszMean_diff {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (k : ℕ) {x h : ℝ}
    (hx : 0 ≤ x) (hh : 0 < h) :
    rieszMean f k x ≤ (rieszMean f (k + 1) (x + h) - rieszMean f (k + 1) x) / h := by
  have hxh : 0 ≤ x + h := by linarith
  have hdiff : rieszMean f (k + 1) (x + h) - rieszMean f (k + 1) x =
      ∫ t in x..(x + h), rieszMean f k t := by
    rw [rieszMean_succ, rieszMean_succ]
    exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rieszMean f k le_rfl hx)
      (intervalIntegrable_rieszMean f k hx hxh)).symm
  rw [hdiff, le_div_iff₀ hh]
  calc rieszMean f k x * h
    _ = ∫ _t in x..(x + h), rieszMean f k x := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ t in x..(x + h), rieszMean f k t :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (intervalIntegrable_rieszMean f k hx hxh)
        fun _ ht ↦ rieszMean_monoOn hf k hx (le_trans hx ht.1) ht.1

/-- Non-vacuity check: for the constant-one arithmetic function, $R_0(\mathbf{1}; x) = \lfloor x
\rfloor$. -/
theorem rieszMean_zero_const_one (x : ℝ) :
    rieszMean (fun _ ↦ (1 : ℝ)) 0 x = (⌊x⌋₊ : ℝ) := by
  simp [rieszMean_zero]

/-- Concrete evaluation check: $R_1(\mathbf{1}; 2) = 1$. -/
theorem rieszMean_one_const_one_two :
    rieszMean (fun _ ↦ (1 : ℝ)) 1 2 = 1 := by
  rw [rieszMean_one_eq_sum _ (by norm_num : (0 : ℝ) ≤ 2),
    show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
  norm_num [Finset.sum_Icc_succ_top]

private lemma integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹) := by
  have hcomp : Integrable (fun t : ℝ ↦ (1 + (c⁻¹ * t) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
  refine (hcomp.const_mul (c ^ 2)⁻¹).congr (Eventually.of_forall fun t ↦ ?_)
  have hc0 : c ≠ 0 := hc.ne'; field_simp

private lemma norm_sq_add_sq_le_norm_mul {c : ℝ} (hc : 0 < c) (t : ℝ) :
    c ^ 2 + t ^ 2 ≤ ‖((c : ℂ) + t * Complex.I) * ((c : ℂ) + t * Complex.I + 1)‖ := by
  rw [norm_mul]
  have h1 : ‖(c : ℂ) + t * Complex.I‖ = Real.sqrt (c ^ 2 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have h2 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + t * Complex.I + 1‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re, Complex.add_im,
      Complex.mul_im, zero_add, Complex.one_im]
    nlinarith
  calc c ^ 2 + t ^ 2
    _ = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
      (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ Real.sqrt (c ^ 2 + t ^ 2) * ‖(c : ℂ) + t * Complex.I + 1‖ :=
      mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = ‖(c : ℂ) + t * Complex.I‖ * ‖(c : ℂ) + t * Complex.I + 1‖ := by rw [h1]

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) {g : ι → ℝ} (hg : ∀ i ∈ s, 1 ≤ g i) :
    1 ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact one_le_mul_of_one_le_of_one_le (hg i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma norm_prod_range_ge_sq_add_sq {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    c ^ 2 + t ^ 2 ≤ ‖∏ j ∈ Finset.range (k + 1), (((c : ℂ) + t * Complex.I) + (j : ℂ))‖ := by
  have hk2 : 2 ≤ k + 1 := by omega
  have hsplit : ∏ j ∈ Finset.range (k + 1), (((c : ℂ) + t * Complex.I) + (j : ℂ)) =
      (((c : ℂ) + t * Complex.I) * ((c : ℂ) + t * Complex.I + 1)) *
        ∏ j ∈ Finset.Ico 2 (k + 1), (((c : ℂ) + t * Complex.I) + (j : ℂ)) := by
    rw [← Finset.prod_range_mul_prod_Ico _ hk2]; simp [Finset.prod_range_succ]
  rw [hsplit, norm_mul, norm_prod]
  have hge1 : 1 ≤ ∏ j ∈ Finset.Ico 2 (k + 1), ‖((c : ℂ) + t * Complex.I) + (j : ℂ)‖ := by
    refine one_le_prod_real _ fun j hj ↦ ?_
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    exact (show (1 : ℝ) ≤ (((c : ℂ) + t * Complex.I) + (j : ℂ)).re by simp; linarith).trans
      (Complex.re_le_norm _)
  exact (norm_sq_add_sq_le_norm_mul hc t).trans
    (le_mul_of_one_le_right (norm_nonneg _) hge1)

private lemma rieszPerron_kernel_one {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (u : ℂ) ^ ((c : ℂ) + t * Complex.I) /
          (((c : ℂ) + t * Complex.I) * ((c : ℂ) + t * Complex.I + 1)) =
      if 1 ≤ u then 1 - (u : ℂ)⁻¹ else 0 := by
  let g : ℝ → ℂ := fun t ↦ (u : ℂ) ^ ((c : ℂ) + t * Complex.I) /
    (((c : ℂ) + t * Complex.I) * ((c : ℂ) + t * Complex.I + 1))
  have hg_cont : Continuous g := by
    refine (Continuous.const_cpow (by fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))).div (by fun_prop) fun t ↦ ?_
    have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
    exact norm_ne_zero_iff.mp (hpos.trans_le (norm_sq_add_sq_le_norm_mul hc t)).ne'
  have hg_int : Integrable g := by
    refine ((integrable_inv_sq_add_sq hc).const_mul (u ^ c)).mono' hg_cont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only [g]
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu]
    have hre : ((c : ℂ) + t * Complex.I).re = c := by simp
    rw [hre, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (norm_sq_add_sq_le_norm_mul hc t))
      (Real.rpow_nonneg hu.le c)
  have hlim1 : Tendsto (fun T : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, g t)
      atTop (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, g t)) :=
    (intervalIntegral_tendsto_integral hg_int tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have hsplit : ∀ t : ℝ, g t = TauCeti.perronIntegrand u c t -
      (u : ℂ)⁻¹ * TauCeti.perronIntegrand u (c + 1) t := fun t ↦ by
    rw [TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_def]
    have hs0 : (c : ℂ) + t * Complex.I ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hs1 : (c : ℂ) + t * Complex.I + 1 ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hpow : (u : ℂ) ^ (((c + 1 : ℝ) : ℂ) + t * Complex.I) =
        (u : ℂ) * (u : ℂ) ^ ((c : ℂ) + t * Complex.I) := by
      rw [show (((c + 1 : ℝ) : ℂ) + t * Complex.I) = 1 + ((c : ℂ) + t * Complex.I) by
        push_cast; ring, Complex.cpow_add _ _ hu_ne, Complex.cpow_one]
    have hdenom : (((c + 1 : ℝ) : ℂ) + t * Complex.I) = (c : ℂ) + t * Complex.I + 1 := by
      push_cast; ring
    dsimp only [g]
    rw [hpow, hdenom]
    field_simp
    ring
  have htrunc_eq : ∀ T : ℝ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, g t =
      TauCeti.truncatedPerronKernel u c T -
        (u : ℂ)⁻¹ * TauCeti.truncatedPerronKernel u (c + 1) T := fun T ↦ by
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub
        (TauCeti.intervalIntegrable_perronIntegrand hu.ne' hc.ne' (-T) T)
        ((TauCeti.intervalIntegrable_perronIntegrand hu.ne' (by linarith) (-T) T).const_mul _),
      intervalIntegral.integral_const_mul, TauCeti.truncatedPerronKernel_def,
      TauCeti.truncatedPerronKernel_def]
    ring
  have hlim2 : Tendsto (fun T : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, g t)
      atTop (𝓝 (TauCeti.perronStep u - (u : ℂ)⁻¹ * TauCeti.perronStep u)) := by
    simp_rw [htrunc_eq]
    exact (TauCeti.tendsto_truncatedPerronKernel hu hc).sub
      ((TauCeti.tendsto_truncatedPerronKernel hu (by linarith)).const_mul _)
  rw [tendsto_nhds_unique hlim1 hlim2]
  rcases lt_trichotomy u 1 with hu1 | rfl | hu1
  · simp only [not_le.mpr hu1, ↓reduceIte, TauCeti.perronStep_of_lt_one hu1]; ring
  · simp only [le_rfl, ↓reduceIte, Complex.ofReal_one, inv_one, one_mul, sub_self]
  · simp only [hu1.le, ↓reduceIte, TauCeti.perronStep_of_one_lt hu1]; ring

private lemma LSeries_abs_le {f : ℕ → ℝ} {B : ℝ} (hf : ∀ n, |f n| ≤ B)
    {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ‖LSeries (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I)‖ ≤
      B * ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c) := by
  rw [LSeries]
  have hsum : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c)) := by
    refine (Real.summable_nat_rpow_inv.mpr hc).congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [Real.zero_rpow (by linarith : c ≠ 0)]
    · simp only [hn, ↓reduceIte, Real.rpow_neg (Nat.cast_nonneg n)]
  have hnorm_le : ∀ n : ℕ, ‖LSeries.term (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I) n‖ ≤
      B * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c)) := fun n ↦ by
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
        ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
      simp only [hn, ↓reduceIte, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hf n) (by positivity)
  have htsum : Summable (fun n : ℕ ↦
      ‖LSeries.term (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I) n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le (hsum.mul_left B)
  calc ‖∑' n : ℕ, LSeries.term (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I) n‖
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I) n‖ :=
      norm_tsum_le_tsum_norm htsum
    _ ≤ ∑' n : ℕ, B * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c)) :=
      htsum.tsum_le_tsum hnorm_le (hsum.mul_left B)
    _ = B * ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c) := tsum_mul_left

private lemma continuous_LSeries_vertical {f : ℕ → ℝ} {B : ℝ} (hf : ∀ n, |f n| ≤ B)
    {c : ℝ} (hc : 1 < c) :
    Continuous (fun t : ℝ ↦ LSeries (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I)) := by
  have habs : LSeries.abscissaOfAbsConv (fun n ↦ (f n : ℂ)) < c := by
    refine (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) fun s hs ↦
      LSeriesSummable_of_bounded_of_one_lt_re (m := max B 0)
        (fun n _ ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact (hf n).trans (le_max_left _ _))
        hs).trans_lt (by exact_mod_cast hc)
  have hdiff := LSeries_differentiableOn (fun n ↦ (f n : ℂ))
  refine continuousOn_univ.mp
    (hdiff.continuousOn.comp (f := fun t : ℝ ↦ (c : ℂ) + t * Complex.I) (by fun_prop) fun t _ ↦ ?_)
  change LSeries.abscissaOfAbsConv (fun n ↦ (f n : ℂ)) < ((c : ℂ) + t * Complex.I).re
  simpa using habs

private lemma rieszMean_one_eq_perronIntegral {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n, |f n| ≤ B) {c x : ℝ} (hc : 1 < c) (hx : 0 < x) :
    (rieszMean f 1 x : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I) *
          (x : ℂ) ^ (((c : ℂ) + t * Complex.I) + (1 : ℂ)) /
          (∏ j ∈ Finset.range 2, (((c : ℂ) + t * Complex.I) + (j : ℂ))) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  let F : ℕ → ℝ → ℂ := fun n t ↦
    LSeries.term (fun m ↦ (f m : ℂ)) ((c : ℂ) + t * Complex.I) n *
      (x : ℂ) ^ (((c : ℂ) + t * Complex.I) + 1) /
      (((c : ℂ) + t * Complex.I) * ((c : ℂ) + t * Complex.I + 1))
  have hterm_eq : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ,
      F n t = (f n : ℂ) * (x : ℂ) *
        (((x / n : ℝ) : ℂ) ^ ((c : ℂ) + t * Complex.I) /
          (((c : ℂ) + t * Complex.I) * ((c : ℂ) + t * Complex.I + 1))) := fun n hn t ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hdiv : ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + t * Complex.I) =
        (x : ℂ) ^ ((c : ℂ) + t * Complex.I) / (n : ℂ) ^ ((c : ℂ) + t * Complex.I) := by
      rw [← Complex.ofReal_natCast,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hx hn_pos).ne'),
        Complex.cpow_def_of_ne_zero hx_ne,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
        ← Complex.ofReal_log (div_pos hx hn_pos).le, ← Complex.ofReal_log hx.le,
        ← Complex.ofReal_log hn_pos.le, Real.log_div hx.ne' hn_pos.ne', Complex.ofReal_sub,
        sub_mul, Complex.exp_sub]
    dsimp only [F]
    rw [LSeries.term_of_ne_zero hn, hdiv, Complex.cpow_add _ _ hx_ne, Complex.cpow_one]; ring
  have hF_norm : ∀ n : ℕ, ∀ t : ℝ, ‖F n t‖ ≤
      (B * x ^ (c + 1) * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c))) * (c ^ 2 + t ^ 2)⁻¹ := by
    intro n t
    by_cases hn : n = 0
    · simp [F, LSeries.term, hn]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      dsimp only [F]
      rw [LSeries.term_of_ne_zero hn, norm_div, norm_mul, norm_div, Complex.norm_real,
        Real.norm_eq_abs, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp only [hn, ↓reduceIte, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re,
        Real.rpow_neg hn_pos.le, div_eq_mul_inv]
      have h1 : |f n| * ((n : ℝ) ^ c)⁻¹ * x ^ (c + 1) ≤
          B * x ^ (c + 1) * ((n : ℝ) ^ c)⁻¹ := by
        have := mul_le_mul_of_nonneg_right (hf n)
          (by positivity : 0 ≤ x ^ (c + 1) * ((n : ℝ) ^ c)⁻¹)
        linarith
      exact mul_le_mul h1 (inv_anti₀ (by positivity) (norm_sq_add_sq_le_norm_mul hc0 t))
        (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦ by
    have hcont : Continuous (F n) := by
      by_cases hn : n = 0
      · simp only [F, LSeries.term, hn, ↓reduceIte, zero_mul, zero_div]; exact continuous_const
      · rw [funext (hterm_eq n hn)]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        refine continuous_const.mul ((Continuous.const_cpow (by fun_prop)
          (Or.inl (Complex.ofReal_ne_zero.mpr (div_pos hx hn_pos).ne'))).div (by fun_prop)
            fun t ↦ ?_)
        exact norm_ne_zero_iff.mp ((by positivity : 0 < c ^ 2 + t ^ 2).trans_le
          (norm_sq_add_sq_le_norm_mul hc0 t)).ne'
    exact ((integrable_inv_sq_add_sq hc0).const_mul _).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall (hF_norm n))
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖) := by
    have hinv_sum : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c)) := by
      refine (Real.summable_nat_rpow_inv.mpr hc).congr fun n ↦ ?_
      by_cases hn : n = 0
      · subst hn; simp [Real.zero_rpow (by linarith : c ≠ 0)]
      · simp only [hn, ↓reduceIte, Real.rpow_neg (Nat.cast_nonneg n)]
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hinv_sum.mul_left (B * x ^ (c + 1))).mul_right (∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹))
    calc ∫ t : ℝ, ‖F n t‖
      _ ≤ ∫ t : ℝ, (B * x ^ (c + 1) * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c))) *
            (c ^ 2 + t ^ 2)⁻¹ :=
        integral_mono (hF_int n).norm ((integrable_inv_sq_add_sq hc0).const_mul _) (hF_norm n)
      _ = B * x ^ (c + 1) * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c)) *
            ∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹ := integral_const_mul _ _
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm
  have hrhs_tsum : ∀ t : ℝ, (∑' n : ℕ, F n t) =
      LSeries (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I) *
        (x : ℂ) ^ (((c : ℂ) + t * Complex.I) + (1 : ℂ)) /
        (∏ j ∈ Finset.range 2, (((c : ℂ) + t * Complex.I) + (j : ℂ))) := fun t ↦ by
    have hprod2 : ∏ j ∈ Finset.range 2, (((c : ℂ) + t * Complex.I) + (j : ℂ)) =
        ((c : ℂ) + t * Complex.I) * ((c : ℂ) + t * Complex.I + 1) := by
      simp [Finset.prod_range_succ]
    rw [hprod2, LSeries]; simp_rw [F, mul_div_assoc, tsum_mul_right]
  simp_rw [← hrhs_tsum]
  rw [← hswap, ← tsum_mul_left, rieszMean_one_eq_sum f hx.le]
  have hlhs_term : ∀ n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F n t =
      if n ∈ Finset.Icc 1 ⌊x⌋₊ then ((f n * (x - n) : ℝ) : ℂ) else 0 := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [F, LSeries.term]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      simp_rw [hterm_eq n hn]
      rw [integral_const_mul, ← mul_assoc, mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹), mul_assoc,
        rieszPerron_kernel_one (div_pos hx hn_pos) hc0]
      by_cases hnx : (n : ℝ) ≤ x
      · have hmem : n ∈ Finset.Icc 1 ⌊x⌋₊ :=
          Finset.mem_Icc.mpr ⟨hn1, (Nat.le_floor_iff hx.le).mpr hnx⟩
        simp only [(one_le_div hn_pos).mpr hnx, hmem, ↓reduceIte]
        have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
        push_cast; field_simp
      · have hnmem : n ∉ Finset.Icc 1 ⌊x⌋₊ := fun hm ↦
          hnx ((Nat.le_floor_iff hx.le).mp (Finset.mem_Icc.mp hm).2)
        simp only [not_le.mpr ((div_lt_one hn_pos).mpr (not_le.mp hnx)), hnmem, ↓reduceIte,
          mul_zero]
  simp_rw [hlhs_term]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) (fun n hn ↦ by simp [hn])]
  push_cast
  exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]

/-- Exact $k$-fold Riesz–Perron vertical integral formula: for any bounded real arithmetic function
$f$, integer order $k \ge 1$, abscissa $c > 1$, and $x > 0$,
$$R_k(f; x) = \frac{1}{2\pi} \int_{-\infty}^{\infty}
  \frac{L(f, c + it)\, x^{c + it + k}}{\prod_{j=0}^{k} (c + it + j)}\, dt.$$ -/
theorem rieszMean_eq_perronIntegral {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, |f n| ≤ B)
    {k : ℕ} (hk : 1 ≤ k) {c x : ℝ} (hc : 1 < c) (hx : 0 < x) :
    (rieszMean f k x : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, LSeries (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I) *
          (x : ℂ) ^ (((c : ℂ) + t * Complex.I) + (k : ℂ)) /
          (∏ j ∈ Finset.range (k + 1), (((c : ℂ) + t * Complex.I) + (j : ℂ))) := by
  induction k, hk using Nat.le_induction generalizing x with
  | base => simpa using rieszMean_one_eq_perronIntegral hB hf hc hx
  | succ k hk ih =>
    have hc0 : 0 < c := zero_lt_one.trans hc
    rw [rieszMean_succ, ← intervalIntegral.integral_ofReal]
    let G : ℝ → ℝ → ℂ := fun y t ↦
      LSeries (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I) *
        (y : ℂ) ^ (((c : ℂ) + t * Complex.I) + (k : ℂ)) /
        (∏ j ∈ Finset.range (k + 1), (((c : ℂ) + t * Complex.I) + (j : ℂ)))
    have hcongr : (∫ y in (0 : ℝ)..x, (rieszMean f k y : ℂ)) =
        ∫ y in (0 : ℝ)..x, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, G y t := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hx.le]
      exact Eventually.of_forall fun y hy ↦ ih hy.1
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    let M_L : ℝ := B * ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c)
    have hML_nonneg : 0 ≤ M_L := mul_nonneg hB (tsum_nonneg fun n ↦ by
      split_ifs <;> positivity)
    have hmeas_prod : (volume.restrict (Set.uIoc 0 x)).prod (volume : Measure ℝ) =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Set.uIoc 0 x ×ˢ Set.univ) := by
      rw [Measure.restrict_prod_eq_prod_univ]
    have hG_meas : AEStronglyMeasurable (Function.uncurry G)
        ((volume.restrict (Set.uIoc 0 x)).prod volume) := by
      have hcont : ContinuousOn (Function.uncurry G) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
        have hL : ContinuousOn (fun p : ℝ × ℝ ↦
            LSeries (fun n ↦ (f n : ℂ)) ((c : ℂ) + p.2 * Complex.I))
            (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
          ((continuous_LSeries_vertical hf hc).comp continuous_snd).continuousOn
        have hpow : ContinuousOn (fun p : ℝ × ℝ ↦
            (p.1 : ℂ) ^ (((c : ℂ) + p.2 * Complex.I) + (k : ℂ)))
            (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
          ContinuousOn.cpow (Complex.continuous_ofReal.comp continuous_fst).continuousOn
            (by fun_prop) fun p hp ↦ Complex.ofReal_mem_slitPlane.mpr hp.1
        have hden : ContinuousOn (fun p : ℝ × ℝ ↦
            ∏ j ∈ Finset.range (k + 1), (((c : ℂ) + p.2 * Complex.I) + (j : ℂ)))
            (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by fun_prop
        refine (hL.mul hpow).div hden fun p _ ↦ ?_
        exact norm_ne_zero_iff.mp ((by positivity : 0 < c ^ 2 + p.2 ^ 2).trans_le
          (norm_prod_range_ge_sq_add_sq hc0 hk p.2)).ne'
      have hsub : Set.uIoc 0 x ×ˢ (Set.univ : Set ℝ) ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) := by
        rw [Set.uIoc_of_le hx.le]; exact Set.prod_mono Set.Ioc_subset_Ioi_self Subset.rfl
      rw [hmeas_prod]
      exact (hcont.mono hsub).aestronglyMeasurable (measurableSet_uIoc.prod MeasurableSet.univ)
    have hG_int : Integrable (Function.uncurry G)
        ((volume.restrict (Set.uIoc 0 x)).prod volume) := by
      have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 x)) :=
        isFiniteMeasure_restrict.mpr (by rw [Set.uIoc_of_le hx.le]; exact measure_Ioc_lt_top.ne)
      have hdom : Integrable (fun p : ℝ × ℝ ↦ (M_L * x ^ (c + k)) * (c ^ 2 + p.2 ^ 2)⁻¹)
          ((volume.restrict (Set.uIoc 0 x)).prod volume) :=
        (integrable_const (M_L * x ^ (c + k))).mul_prod (integrable_inv_sq_add_sq hc0)
      refine hdom.mono' hG_meas ?_
      rw [hmeas_prod]
      filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod MeasurableSet.univ)] with p hp
      have hp1 : p.1 ∈ Set.Ioc 0 x := Set.uIoc_of_le hx.le ▸ hp.1
      dsimp only [Function.uncurry, G]
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp1.1]
      have hre : (((c : ℂ) + p.2 * Complex.I) + (k : ℂ)).re = c + k := by simp
      rw [hre, div_eq_mul_inv]
      have hpow_le : p.1 ^ (c + (k : ℝ)) ≤ x ^ (c + (k : ℝ)) :=
        Real.rpow_le_rpow hp1.1.le hp1.2 (by positivity)
      have hnum_le : ‖LSeries (fun n ↦ (f n : ℂ)) ((c : ℂ) + p.2 * Complex.I)‖ *
          p.1 ^ (c + (k : ℝ)) ≤ M_L * x ^ (c + (k : ℝ)) :=
        mul_le_mul (LSeries_abs_le hf hc p.2) hpow_le (Real.rpow_nonneg hp1.1.le _) hML_nonneg
      exact mul_le_mul hnum_le
        (inv_anti₀ (by positivity) (norm_prod_range_ge_sq_add_sq hc0 hk p.2))
        (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    rw [MeasureTheory.intervalIntegral_integral_swap hG_int]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [G]
    simp_rw [mul_div_right_comm, intervalIntegral.integral_const_mul]
    have hre : -1 < (((c : ℂ) + t * Complex.I) + (k : ℂ)).re := by simp; linarith
    rw [integral_cpow (Or.inl hre)]
    have hne0 : ((c : ℂ) + t * Complex.I) + (k : ℂ) + 1 ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hpow_eq : ((c : ℂ) + t * Complex.I) + ((k + 1 : ℕ) : ℂ) =
        ((c : ℂ) + t * Complex.I) + (k : ℂ) + 1 := by push_cast; ring
    rw [Complex.ofReal_zero, Complex.zero_cpow hne0, sub_zero,
      Finset.prod_range_succ (n := k + 1), hpow_eq, div_mul_div_comm, mul_div_right_comm]

end ArithmeticFunction
