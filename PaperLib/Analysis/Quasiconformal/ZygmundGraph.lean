module

public import PaperLib.Analysis.FunctionalSpaces.ZygmundClass
public import PaperLib.Analysis.Quasiconformal.Quasisymmetric
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Quasisymmetric, Asymptotically Conformal, and Chord-Arc Graphs of Zygmund and BMO Functions

This module studies the natural complex graph embedding $F(x) = x + i f(x)$ of a real-valued
function $f \colon \mathbb{R} \to \mathbb{R}$, proving direct characterizations in Lean with
standard axioms for
Zygmund, little Zygmund, and locally absolutely continuous functions with $\mathrm{BMO}$ derivative.

## Main declarations

* `Complex.graphEmbedding`: the graph embedding $x \mapsto x + i f(x)$ from $\mathbb{R}$ into
  $\mathbb{C}$, with real/imaginary projections, Euclidean distance formula, and embedding /
  unbounded Jordan curve criteria (`Complex.isEmbedding_graphEmbedding`,
  `Complex.isUnboundedJordanParam_graphEmbedding`).
* `Complex.isWeaklyQuasisymmetric_graphEmbedding_of_isZygmundWith`,
  `Complex.isQuasisymmetric_graphEmbedding_of_isZygmund`: every Zygmund function
  $f \in \Lambda_*(\mathbb{R})$ has a weakly quasisymmetric and globally quasisymmetric graph
  embedding (direct proof via logarithmic slope comparison).
* `Complex.isAsymptoticallySymmetric_graphEmbedding_of_isLittleZygmund`,
  `Complex.isAsymptoticallyConformalParam_graphEmbedding_of_isLittleZygmund`: every little Zygmund
  function $f \in \lambda_*(\mathbb{R})$ has an asymptotically symmetric and asymptotically
  conformal graph embedding.
* `Complex.eVariationOn_graphEmbedding_eq_integral`,
  `Complex.eVariationOn_graphEmbedding_le_integral`: exact arc-length formula
  $\mathrm{eVariationOn}(F, [a, b]) = \int_a^b \sqrt{1 + g(t)^2}\,dt$ for locally absolutely
  continuous functions with locally integrable derivative $g$.
* `Complex.isChordArcParam_graphEmbedding_of_memBMO`: if $f$ is locally absolutely continuous with
  $f' \in \mathrm{BMO}(\mathbb{R})$, then its graph embedding is a chord-arc parameterization.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Graph Embedding `Complex.graphEmbedding` -/

/-- The natural complex graph embedding $F(x) = x + i f(x)$ of a function `f : ℝ → ℝ`. -/
def graphEmbedding (f : ℝ → ℝ) (x : ℝ) : ℂ :=
  (x : ℂ) + (f x : ℂ) * I

/-- Definitional unfolding of `Complex.graphEmbedding` as a function. -/
theorem graphEmbedding_def (f : ℝ → ℝ) :
    graphEmbedding f = fun x : ℝ ↦ (x : ℂ) + (f x : ℂ) * I := rfl

/-- Pointwise evaluation formula for `Complex.graphEmbedding`. -/
theorem graphEmbedding_apply (f : ℝ → ℝ) (x : ℝ) :
    graphEmbedding f x = (x : ℂ) + (f x : ℂ) * I := rfl

@[simp, grind =]
theorem re_graphEmbedding (f : ℝ → ℝ) (x : ℝ) : (graphEmbedding f x).re = x := by
  simp [graphEmbedding]

@[simp, grind =]
theorem im_graphEmbedding (f : ℝ → ℝ) (x : ℝ) : (graphEmbedding f x).im = f x := by
  simp [graphEmbedding]

@[simp]
theorem graphEmbedding_zero : graphEmbedding (fun _ ↦ (0 : ℝ)) = Complex.ofReal := by
  ext x; simp [graphEmbedding]

/-- Exact Euclidean distance between two points on the graph of `f`. -/
theorem norm_graphEmbedding_sub (f : ℝ → ℝ) (x y : ℝ) :
    ‖graphEmbedding f x - graphEmbedding f y‖ = Real.sqrt ((x - y) ^ 2 + (f x - f y) ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [sq]

/-- The horizontal displacement `|x - y|` is bounded by the graph distance. -/
theorem abs_sub_le_norm_graphEmbedding_sub (f : ℝ → ℝ) (x y : ℝ) :
    |x - y| ≤ ‖graphEmbedding f x - graphEmbedding f y‖ := by
  simpa using Complex.abs_re_le_norm (graphEmbedding f x - graphEmbedding f y)

/-- The vertical displacement `|f x - f y|` is bounded by the graph distance. -/
theorem abs_f_sub_le_norm_graphEmbedding_sub (f : ℝ → ℝ) (x y : ℝ) :
    |f x - f y| ≤ ‖graphEmbedding f x - graphEmbedding f y‖ := by
  simpa using Complex.abs_im_le_norm (graphEmbedding f x - graphEmbedding f y)

/-- Upper triangle bound on the graph distance by the sum of horizontal and vertical
displacements. -/
theorem norm_graphEmbedding_sub_le (f : ℝ → ℝ) (x y : ℝ) :
    ‖graphEmbedding f x - graphEmbedding f y‖ ≤ |x - y| + |f x - f y| := by
  have hEq : graphEmbedding f x - graphEmbedding f y =
      ((x - y : ℝ) : ℂ) + ((f x - f y : ℝ) : ℂ) * I := by
    simp [graphEmbedding]; ring
  rw [hEq]
  calc ‖((x - y : ℝ) : ℂ) + ((f x - f y : ℝ) : ℂ) * I‖
      ≤ ‖((x - y : ℝ) : ℂ)‖ + ‖((f x - f y : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ = |x - y| + |f x - f y| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs]

/-- For any continuous `f : ℝ → ℝ`, the graph map `Complex.graphEmbedding f` is a topological
embedding of `ℝ` into `ℂ`. -/
theorem isEmbedding_graphEmbedding {f : ℝ → ℝ} (hf : Continuous f) :
    Topology.IsEmbedding (graphEmbedding f) := by
  have hcont : Continuous (graphEmbedding f) :=
    Complex.continuous_ofReal.add ((Complex.continuous_ofReal.comp hf).mul continuous_const)
  have hleft : Function.LeftInverse Complex.re (graphEmbedding f) := re_graphEmbedding f
  refine ⟨Topology.IsInducing.of_comp hcont Complex.continuous_re ?_, hleft.injective⟩
  have hcomp : Complex.re ∘ graphEmbedding f = id := funext (re_graphEmbedding f)
  rw [hcomp]
  exact Topology.IsInducing.id

/-- For any continuous `f : ℝ → ℝ`, `Complex.graphEmbedding f` is an unbounded Jordan
parameterization. -/
theorem isUnboundedJordanParam_graphEmbedding {f : ℝ → ℝ} (hf : Continuous f) :
    IsUnboundedJordanParam (graphEmbedding f) := by
  refine ⟨isEmbedding_graphEmbedding hf, ?_, ?_⟩
  · refine tendsto_atTop_mono (fun t ↦ ?_) tendsto_id
    exact (le_abs_self t).trans (by simpa using Complex.abs_re_le_norm (graphEmbedding f t))
  · refine tendsto_atTop_mono (fun t ↦ ?_) tendsto_neg_atBot_atTop
    exact (neg_le_abs t).trans (by simpa using Complex.abs_re_le_norm (graphEmbedding f t))

/-! ### 2. Quasisymmetry of Zygmund Graphs -/

private lemma abs_secondDiff_sign_bound {M R : ℝ} {f : ℝ → ℝ} (hM : 0 ≤ M)
    (hdiff : ∀ y h : ℝ, 0 < h → h ≤ R → |Real.secondDiff f y h| ≤ M * h)
    {x s : ℝ} (hs : 0 < s) (hsR : s ≤ R) {σ τ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    |(f (x + σ * s) - f x) - (σ * τ) * (f (x + τ * s) - f x)| ≤ M * s := by
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · simp [mul_nonneg hM hs.le]
  · have hEq : (f (x + 1 * s) - f x) - 1 * -1 * (f (x + -1 * s) - f x) =
        Real.secondDiff f x s := by
      rw [Real.secondDiff_apply]; ring_nf
    rw [hEq]; exact hdiff x s hs hsR
  · have hEq : (f (x + -1 * s) - f x) - -1 * 1 * (f (x + 1 * s) - f x) =
        Real.secondDiff f x s := by
      rw [Real.secondDiff_apply]; ring_nf
    rw [hEq]; exact hdiff x s hs hsR
  · simp [mul_nonneg hM hs.le]

private lemma exists_sign_mul_abs (x y : ℝ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ y = x + σ * |x - y| := by
  by_cases h : x ≤ y
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · push Not at h
    refine ⟨-1, Or.inr rfl, ?_⟩
    rw [abs_of_pos (sub_pos.mpr h)]; ring

/-- Every Zygmund function `f` with constant `M` has a weakly `(2 + 3 * M / 2)`-quasisymmetric
graph embedding. -/
theorem isWeaklyQuasisymmetric_graphEmbedding_of_isZygmundWith {M : ℝ} {f : ℝ → ℝ}
    (hf : Real.IsZygmundWith M f) :
    Metric.IsWeaklyQuasisymmetricWith (2 + 3 * M / 2) (graphEmbedding f) := by
  obtain ⟨hf_cont, hM, hf_diff⟩ := Real.isZygmundWith_iff.mp hf
  refine ⟨by linarith, isEmbedding_graphEmbedding hf_cont, fun x a b hab ↦ ?_⟩
  set r : ℝ := |x - a|
  set s : ℝ := |x - b|
  have hrs : r ≤ s := by simpa [r, s, Real.dist_eq] using hab
  rcases eq_or_lt_of_le (abs_nonneg (x - b)) with hs0 | hs
  · have hxb : x = b := sub_eq_zero.mp (abs_eq_zero.mp hs0.symm)
    have hr0 : r = 0 := le_antisymm (hrs.trans hs0.symm.le) (abs_nonneg _)
    have hxa : x = a := sub_eq_zero.mp (abs_eq_zero.mp hr0)
    subst hxb; subst hxa; simp
  · obtain ⟨σ, hσ, ha⟩ := exists_sign_mul_abs x a
    obtain ⟨τ, hτ, hb⟩ := exists_sign_mul_abs x b
    have hr_nonneg : 0 ≤ r := abs_nonneg _
    have hchord : |f (x + σ * r) - f x| ≤ |f (x + σ * s) - f x| + M * s / 2 := by
      have htri_ratio : ∀ y : ℝ, |y - (f x + (f (x + σ * s) - f x) / s * r)| ≤ s / 2 * M →
          |y - f x| ≤ |f (x + σ * s) - f x| + M * s / 2 := fun y hbd ↦ by
        have htri : |y - f x| ≤ |(f (x + σ * s) - f x) / s * r| +
            |y - (f x + (f (x + σ * s) - f x) / s * r)| := by
          have h1 := abs_add_le ((f (x + σ * s) - f x) / s * r)
            (y - (f x + (f (x + σ * s) - f x) / s * r))
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h1
        have hratio : |(f (x + σ * s) - f x) / s * r| ≤ |f (x + σ * s) - f x| := by
          rw [abs_mul, abs_div, abs_of_pos hs, abs_of_nonneg hr_nonneg, div_mul_eq_mul_div,
            div_le_iff₀ hs]
          exact mul_le_mul_of_nonneg_left hrs (abs_nonneg _)
        linarith
      refine htri_ratio _ ?_
      rcases hσ with rfl | rfl
      · have hbd := Real.abs_sub_affine_le_of_secondDiff_le (lt_add_of_pos_right x hs) hM
          hf_cont.continuousOn (fun y h hh _ _ _ ↦ hf_diff y h hh)
          (t := x + r) ⟨by linarith, by linarith⟩
        simpa [one_mul, show x + s - x = s by ring, show x + r - x = r by ring] using hbd
      · have hbd := Real.abs_sub_affine_le_of_secondDiff_le (sub_lt_self x hs) hM
          hf_cont.continuousOn (fun y h hh _ _ _ ↦ hf_diff y h hh)
          (t := x - r) ⟨by linarith, by linarith⟩
        have haff : f (x - s) + (f x - f (x - s)) / (x - (x - s)) * (x - r - (x - s)) =
            f x + (f (x - s) - f x) / s * r := by
          have hs_ne : s ≠ 0 := hs.ne'
          rw [show x - (x - s) = s by ring, show x - r - (x - s) = s - r by ring]
          field_simp [hs_ne]; ring
        rw [haff, show x - (x - s) = s by ring] at hbd
        simpa [neg_one_mul, ← sub_eq_add_neg] using hbd
    have hflip : |f (x + σ * s) - f x| ≤ |f (x + τ * s) - f x| + M * s := by
      have hsd := abs_secondDiff_sign_bound (R := s) (x := x) hM (fun y h hh _ ↦ hf_diff y h hh)
        hs le_rfl hσ hτ
      have htri := abs_add_le ((σ * τ) * (f (x + τ * s) - f x))
        ((f (x + σ * s) - f x) - (σ * τ) * (f (x + τ * s) - f x))
      have hστ : |σ * τ| = 1 := by
        rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
      rw [add_sub_cancel, abs_mul, hστ, one_mul] at htri
      linarith
    have hfb : |f a - f x| ≤ |f b - f x| + 3 * M * s / 2 := by
      rw [ha, hb]; linarith
    have hs_le : s ≤ dist (graphEmbedding f x) (graphEmbedding f b) := by
      rw [dist_eq_norm]; exact abs_sub_le_norm_graphEmbedding_sub f x b
    have hfb_le : |f b - f x| ≤ dist (graphEmbedding f x) (graphEmbedding f b) := by
      rw [dist_eq_norm, norm_sub_rev]; exact abs_f_sub_le_norm_graphEmbedding_sub f b x
    calc dist (graphEmbedding f x) (graphEmbedding f a)
        = ‖graphEmbedding f a - graphEmbedding f x‖ := by rw [dist_eq_norm, norm_sub_rev]
      _ ≤ |a - x| + |f a - f x| := norm_graphEmbedding_sub_le f a x
      _ = r + |f a - f x| := by rw [abs_sub_comm]
      _ ≤ s + (|f b - f x| + 3 * M * s / 2) := by linarith
      _ ≤ (2 + 3 * M / 2) * dist (graphEmbedding f x) (graphEmbedding f b) := by nlinarith

private lemma mul_abs_log_le_sqrt_add_sq {u : ℝ} (hu : 0 < u) :
    u * |Real.log u| ≤ Real.sqrt u + u ^ 2 := by
  rcases le_or_gt u 1 with hu1 | hu1
  · have hlog_neg : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
    have hv_pos : 0 < (Real.sqrt u)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hu)
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogv : Real.log (Real.sqrt u)⁻¹ ≤ (Real.sqrt u)⁻¹ / 2 := by
      have hsplit : Real.log (Real.sqrt u)⁻¹ =
          Real.log 2 + Real.log ((Real.sqrt u)⁻¹ / 2) := by
        rw [← Real.log_mul (by norm_num) (half_pos hv_pos).ne']
        congr 1; ring
      linarith [Real.log_le_sub_one_of_pos (half_pos hv_pos)]
    have habs : |Real.log u| = 2 * Real.log (Real.sqrt u)⁻¹ := by
      rw [abs_of_nonpos hlog_neg, Real.log_inv, Real.log_sqrt hu.le]
      ring
    have hmul : u * |Real.log u| ≤ Real.sqrt u := by
      calc u * |Real.log u|
          = u * (2 * Real.log (Real.sqrt u)⁻¹) := by rw [habs]
        _ ≤ u * (Real.sqrt u)⁻¹ := by nlinarith
        _ = (Real.sqrt u * Real.sqrt u) * (Real.sqrt u)⁻¹ := by rw [Real.mul_self_sqrt hu.le]
        _ = Real.sqrt u := by
            rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hu).ne', mul_one]
    linarith [sq_nonneg u]
  · have hlog_pos : 0 ≤ Real.log u := Real.log_nonneg hu1.le
    rw [abs_of_nonneg hlog_pos]
    have hle : u * Real.log u ≤ u ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hu]) hu.le
    linarith [Real.sqrt_nonneg u]

private lemma exists_dyadic_bounds_local {r : ℝ} (hr : 1 ≤ r) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.log r / Real.log 2 ∧ (2 : ℝ) ^ n ≤ r ∧ r < (2 : ℝ) ^ (n + 1) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let n : ℕ := ⌊Real.log r / Real.log 2⌋₊
  have hn_le : (n : ℝ) ≤ Real.log r / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hr) hlog2.le)
  have hn_gt : Real.log r / Real.log 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨n, hn_le, ?_, ?_⟩
  · have h1 := Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp hn_le)
    rwa [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hr0] at h1
  · have h1 := Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp hn_gt)
    rwa [Real.exp_log hr0, ← Nat.cast_succ, Real.exp_natCast_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1

private lemma abs_slope_dyadic_sub_le_local {M R : ℝ} {f : ℝ → ℝ}
    (hdiff : ∀ y h : ℝ, 0 < h → h ≤ R → |Real.secondDiff f y h| ≤ M * h)
    (x : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) (hn : (2 : ℝ) ^ n * h ≤ 2 * R) :
    |(f (x + (2 : ℝ) ^ n * h) - f x) / ((2 : ℝ) ^ n * h) - (f (x + h) - f x) / h| ≤
      (n : ℝ) * M / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let s : ℝ := (2 : ℝ) ^ n * h
    have hs_pos : 0 < s := mul_pos (by positivity) hh
    have hs_le : s ≤ R := by
      have h2s : (2 : ℝ) ^ (n + 1) * h = 2 * s := by dsimp [s]; rw [pow_succ', mul_assoc]
      linarith
    have hih := ih (by linarith)
    have hstep :
        (f (x + (2 : ℝ) ^ (n + 1) * h) - f x) / ((2 : ℝ) ^ (n + 1) * h) -
          (f (x + s) - f x) / s = Real.secondDiff f (x + s) s / (2 * s) := by
      have h2s : (2 : ℝ) ^ (n + 1) * h = 2 * s := by dsimp [s]; rw [pow_succ', mul_assoc]
      rw [h2s, Real.secondDiff_apply, show x + s + s = x + 2 * s by ring,
        show x + s - s = x by ring]
      field_simp [hs_pos.ne']; ring
    have hstep_bd : |Real.secondDiff f (x + s) s / (2 * s)| ≤ M / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hs_pos,
        div_le_iff₀ (mul_pos (by norm_num) hs_pos)]
      linarith [hdiff (x + s) s hs_pos hs_le]
    have htri := abs_add_le
      ((f (x + (2 : ℝ) ^ (n + 1) * h) - f x) / ((2 : ℝ) ^ (n + 1) * h) - (f (x + s) - f x) / s)
      ((f (x + s) - f x) / s - (f (x + h) - f x) / h)
    rw [sub_add_sub_cancel, hstep] at htri
    push_cast; linarith

private lemma abs_slope_sub_le_local {M R : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hM : 0 ≤ M)
    (hdiff : ∀ y h : ℝ, 0 < h → h ≤ R → |Real.secondDiff f y h| ≤ M * h)
    (x : ℝ) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (hsR : s ≤ R) :
    |(f (x + s) - f x) / s - (f (x + t) - f x) / t| ≤
      M * (2 + Real.log (s / t) / Real.log 2) := by
  have hs : 0 < s := lt_of_lt_of_le ht hts
  obtain ⟨n, hn_le, hpow_le, hpow_gt⟩ := exists_dyadic_bounds_local ((one_le_div ht).mpr hts)
  let u : ℝ := (2 : ℝ) ^ n * t
  have hu_pos : 0 < u := mul_pos (by positivity) ht
  have hu_le : u ≤ s := (le_div_iff₀ ht).mp hpow_le
  have hs_lt : s < 2 * u := by
    have h1 := (div_lt_iff₀ ht).mp hpow_gt
    dsimp [u]; rw [pow_succ'] at h1; linarith
  have hdy : |(f (x + u) - f x) / u - (f (x + t) - f x) / t| ≤ (n : ℝ) * M / 2 :=
    abs_slope_dyadic_sub_le_local hdiff x ht n (by linarith)
  have hchord : |(f (x + s) - f x) / s - (f (x + u) - f x) / u| ≤ M := by
    have hbd := Real.abs_sub_affine_le_of_secondDiff_le (lt_add_of_pos_right x hs) hM
      hf.continuousOn (fun y r hr0 hrh _ _ ↦ hdiff y r hr0 (by linarith))
      (t := x + u) ⟨by linarith, by linarith⟩
    have halg : f (x + u) - (f x + (f (x + s) - f x) / (x + s - x) * (x + u - x)) =
        u * ((f (x + u) - f x) / u - (f (x + s) - f x) / s) := by
      rw [show x + s - x = s by ring, show x + u - x = u by ring]
      field_simp [hu_pos.ne', hs.ne']; ring
    rw [halg, abs_mul, abs_of_pos hu_pos, abs_sub_comm, show x + s - x = s by ring] at hbd
    nlinarith
  have htri := abs_add_le
    ((f (x + s) - f x) / s - (f (x + u) - f x) / u)
    ((f (x + u) - f x) / u - (f (x + t) - f x) / t)
  rw [sub_add_sub_cancel] at htri
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma abs_slope_sub_signed_le_local {M R : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hM : 0 ≤ M)
    (hdiff : ∀ y h : ℝ, 0 < h → h ≤ R → |Real.secondDiff f y h| ≤ M * h)
    (x : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrR : r ≤ R) (hsR : s ≤ R)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    |(f (x + σ * r) - f x) / r - (f (x + σ * s) - f x) / s| ≤
      M * (2 + |Real.log (r / s)| / Real.log 2) := by
  have hpos : ∀ {g : ℝ → ℝ}, Continuous g →
      (∀ y h : ℝ, 0 < h → h ≤ R → |Real.secondDiff g y h| ≤ M * h) → ∀ x₀ : ℝ,
      |(g (x₀ + r) - g x₀) / r - (g (x₀ + s) - g x₀) / s| ≤
        M * (2 + |Real.log (r / s)| / Real.log 2) := fun {g} hg hgd x₀ ↦ by
    rcases le_total r s with hrs | hsr
    · have hlog : Real.log (s / r) = |Real.log (r / s)| := by
        rw [abs_of_nonpos (Real.log_nonpos (div_pos hr hs).le ((div_le_one hs).mpr hrs)),
          ← Real.log_inv, inv_div]
      rw [abs_sub_comm, ← hlog]
      exact abs_slope_sub_le_local hg hM hgd x₀ hr hrs hsR
    · have hlog : Real.log (r / s) = |Real.log (r / s)| :=
        (abs_of_nonneg (Real.log_nonneg ((one_le_div hs).mpr hsr))).symm
      rw [← hlog]
      exact abs_slope_sub_le_local hg hM hgd x₀ hs hsr hrR
  rcases hσ with rfl | rfl
  · simpa [one_mul] using hpos hf hdiff x
  · have hneg_diff : ∀ y h : ℝ, 0 < h → h ≤ R →
        |Real.secondDiff (fun z ↦ f (-z)) y h| ≤ M * h := fun y h hh hhR ↦ by
      have hsd : Real.secondDiff (fun z ↦ f (-z)) y h = Real.secondDiff f (-y) h := by
        rw [Real.secondDiff_apply, Real.secondDiff_apply]
        rw [show -(y + h) = -y - h by ring, show -(y - h) = -y + h by ring]; ring
      rw [hsd]; exact hdiff (-y) h hh hhR
    have hres := hpos (hf.comp continuous_neg) hneg_diff (-x)
    simpa [show -(-x + r) = x + -1 * r by ring, show -(-x + s) = x + -1 * s by ring] using hres

private lemma abs_diff_sub_linear_le_local {M R : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hM : 0 ≤ M)
    (hdiff : ∀ y h : ℝ, 0 < h → h ≤ R → |Real.secondDiff f y h| ≤ M * h)
    (x : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrR : r ≤ R) (hsR : s ≤ R)
    {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    |(f (x + σ * r) - f x) - (σ * τ) * (r / s) * (f (x + τ * s) - f x)| ≤
      M * s * (3 * (r / s) + (r / s * |Real.log (r / s)|) / Real.log 2) := by
  have h1 := abs_slope_sub_signed_le_local hf hM hdiff x hr hs hrR hsR hσ
  have h2 := abs_secondDiff_sign_bound hM hdiff (x := x) hs hsR hσ hτ
  have hsplit : (f (x + σ * r) - f x) - (σ * τ) * (r / s) * (f (x + τ * s) - f x) =
      r * ((f (x + σ * r) - f x) / r - (f (x + σ * s) - f x) / s) +
        (r / s) * ((f (x + σ * s) - f x) - (σ * τ) * (f (x + τ * s) - f x)) := by
    field_simp [hr.ne', hs.ne']; ring
  rw [hsplit]
  calc |r * ((f (x + σ * r) - f x) / r - (f (x + σ * s) - f x) / s) +
          (r / s) * ((f (x + σ * s) - f x) - (σ * τ) * (f (x + τ * s) - f x))|
      ≤ |r * ((f (x + σ * r) - f x) / r - (f (x + σ * s) - f x) / s)| +
          |(r / s) * ((f (x + σ * s) - f x) - (σ * τ) * (f (x + τ * s) - f x))| := abs_add_le _ _
    _ = r * |(f (x + σ * r) - f x) / r - (f (x + σ * s) - f x) / s| +
          (r / s) * |(f (x + σ * s) - f x) - (σ * τ) * (f (x + τ * s) - f x)| := by
        rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (div_pos hr hs)]
    _ ≤ r * (M * (2 + |Real.log (r / s)| / Real.log 2)) + (r / s) * (M * s) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hr.le)
          (mul_le_mul_of_nonneg_left h2 (div_pos hr hs).le)
    _ = M * s * (3 * (r / s) + (r / s * |Real.log (r / s)|) / Real.log 2) := by
        field_simp [hs.ne']; ring

/-- Every Zygmund function $f \in \Lambda_*(\mathbb{R})$ has a globally quasisymmetric graph
embedding. -/
theorem isQuasisymmetric_graphEmbedding_of_isZygmund {f : ℝ → ℝ} (hf : Real.IsZygmund f) :
    Metric.IsQuasisymmetric (graphEmbedding f) := by
  obtain ⟨M, hMf⟩ := Real.isZygmund_iff_exists_isZygmundWith.mp hf
  obtain ⟨hf_cont, hM, hf_diff⟩ := Real.isZygmundWith_iff.mp hMf
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let η : ℝ → ℝ := fun t ↦ (2 + 3 * M) * t + (M / Real.log 2) * (Real.sqrt t + t ^ 2)
  have hη : Metric.IsDistortionFun η := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((continuous_const.mul continuous_id).add
        (continuous_const.mul (Real.continuous_sqrt.add (continuous_pow 2)))).continuousOn
    · intro t₁ ht₁ t₂ ht₂ hlt
      dsimp [η]
      have h1 : (2 + 3 * M) * t₁ < (2 + 3 * M) * t₂ := by nlinarith
      have h2 : Real.sqrt t₁ ≤ Real.sqrt t₂ := Real.sqrt_le_sqrt hlt.le
      have h3 : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith [ht₁.out]
      have h4 : (M / Real.log 2) * (Real.sqrt t₁ + t₁ ^ 2) ≤
          (M / Real.log 2) * (Real.sqrt t₂ + t₂ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hM hlog2.le)
      linarith
    · simp [η]
    · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (by linarith : 0 < 2 + 3 * M))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      dsimp [η]
      have hnonneg : 0 ≤ (M / Real.log 2) * (Real.sqrt t + t ^ 2) :=
        mul_nonneg (div_nonneg hM hlog2.le) (add_nonneg (Real.sqrt_nonneg t) (sq_nonneg t))
      linarith
  refine ⟨η, hη, isEmbedding_graphEmbedding hf_cont, fun x a b t ht hxb hdist ↦ ?_⟩
  set r : ℝ := |x - a|
  set s : ℝ := |x - b|
  have hs : 0 < s := abs_pos.mpr (sub_ne_zero.mpr hxb)
  have hrs : r ≤ t * s := by simpa [r, s, Real.dist_eq] using hdist
  rcases eq_or_lt_of_le (abs_nonneg (x - a)) with hr0 | hr
  · have hxa : x = a := sub_eq_zero.mp (abs_eq_zero.mp hr0.symm)
    subst hxa
    simpa [dist_self] using mul_nonneg (hη.nonneg ht.le) dist_nonneg
  · obtain ⟨σ, hσ, ha⟩ := exists_sign_mul_abs x a
    obtain ⟨τ, hτ, hb⟩ := exists_sign_mul_abs x b
    set u : ℝ := r / s
    have hu_pos : 0 < u := div_pos hr hs
    have hu_le : u ≤ t := (div_le_iff₀ hs).mpr hrs
    have hdiff_bd := abs_diff_sub_linear_le_local (R := max r s) hf_cont hM
      (fun y h hh _ ↦ hf_diff y h hh) x hr hs (le_max_left r s) (le_max_right r s) hσ hτ
    have hlog_bd : u * |Real.log u| ≤ Real.sqrt t + t ^ 2 :=
      (mul_abs_log_le_sqrt_add_sq hu_pos).trans
        (add_le_add (Real.sqrt_le_sqrt hu_le) (by nlinarith))
    have hστ : |σ * τ| = 1 := by rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
    have hfa : |f a - f x| ≤ u * |f b - f x| +
        M * s * (3 * t + (Real.sqrt t + t ^ 2) / Real.log 2) := by
      rw [ha, hb]
      have htri := abs_add_le ((σ * τ) * u * (f (x + τ * s) - f x))
        ((f (x + σ * r) - f x) - (σ * τ) * u * (f (x + τ * s) - f x))
      rw [add_sub_cancel, abs_mul, abs_mul, hστ, one_mul, abs_of_pos hu_pos] at htri
      have hmono : M * s * (3 * u + (u * |Real.log u|) / Real.log 2) ≤
          M * s * (3 * t + (Real.sqrt t + t ^ 2) / Real.log 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM hs.le)
        have hdiv := div_le_div_of_nonneg_right hlog_bd hlog2.le
        linarith
      linarith
    have hs_le : s ≤ dist (graphEmbedding f x) (graphEmbedding f b) := by
      rw [dist_eq_norm]; exact abs_sub_le_norm_graphEmbedding_sub f x b
    have hfb_le : |f b - f x| ≤ dist (graphEmbedding f x) (graphEmbedding f b) := by
      rw [dist_eq_norm, norm_sub_rev]; exact abs_f_sub_le_norm_graphEmbedding_sub f b x
    have hcoef_nonneg : 0 ≤ M * (3 * t + (Real.sqrt t + t ^ 2) / Real.log 2) :=
      mul_nonneg hM (add_nonneg (by positivity) (div_nonneg (by positivity) hlog2.le))
    have hnorm : dist (graphEmbedding f x) (graphEmbedding f a) ≤ r + |f a - f x| := by
      rw [dist_eq_norm, norm_sub_rev]; dsimp only [r]; rw [abs_sub_comm]
      exact norm_graphEmbedding_sub_le f a x
    have hufb_le : u * |f b - f x| ≤ t * dist (graphEmbedding f x) (graphEmbedding f b) :=
      mul_le_mul hu_le hfb_le (abs_nonneg _) ht.le
    have herr_le : M * s * (3 * t + (Real.sqrt t + t ^ 2) / Real.log 2) ≤
        M * (3 * t + (Real.sqrt t + t ^ 2) / Real.log 2) *
          dist (graphEmbedding f x) (graphEmbedding f b) := by
      nlinarith
    have hr_le : r ≤ t * dist (graphEmbedding f x) (graphEmbedding f b) :=
      hrs.trans (mul_le_mul_of_nonneg_left hs_le ht.le)
    have hη_eq : (2 * t + M * (3 * t + (Real.sqrt t + t ^ 2) / Real.log 2)) *
        dist (graphEmbedding f x) (graphEmbedding f b) =
        η t * dist (graphEmbedding f x) (graphEmbedding f b) := by dsimp [η]; ring
    linarith

/-! ### 3. Asymptotic Symmetry and Asymptotic Conformality of Little Zygmund Graphs -/

/-- Every little Zygmund function $f \in \lambda_*(\mathbb{R})$ has an asymptotically symmetric
graph embedding. -/
theorem isAsymptoticallySymmetric_graphEmbedding_of_isLittleZygmund {f : ℝ → ℝ}
    (hf : Real.IsLittleZygmund f) :
    Metric.IsAsymptoticallySymmetric (graphEmbedding f) := by
  obtain ⟨hf_zyg, hlittle⟩ := Real.isLittleZygmund_iff.mp hf
  have hf_cont : Continuous f := (Real.isZygmund_iff.mp hf_zyg).1
  refine ⟨isQuasisymmetric_graphEmbedding_of_isZygmund hf_zyg, fun ε hε t ht ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := 3 * t + (Real.sqrt t + t ^ 2) / Real.log 2
  have hC_pos : 0 < C := by
    linarith [div_nonneg (add_nonneg (Real.sqrt_nonneg t) (sq_nonneg t)) hlog2.le]
  set ω : ℝ := ε * t / C
  have hω_pos : 0 < ω := div_pos (mul_pos hε ht) hC_pos
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := hlittle ω hω_pos
  refine ⟨δ₀ / 3, by positivity, fun c x hx a ha b hb hxb hdist ↦ ?_⟩
  set r : ℝ := |x - a|
  set s : ℝ := |x - b|
  have hs : 0 < s := abs_pos.mpr (sub_ne_zero.mpr hxb)
  have hrs : r ≤ t * s := by simpa [r, s, Real.dist_eq] using hdist
  rcases eq_or_lt_of_le (abs_nonneg (x - a)) with hr0 | hr
  · have hxa : x = a := sub_eq_zero.mp (abs_eq_zero.mp hr0.symm)
    subst hxa
    simpa [dist_self] using mul_nonneg (mul_nonneg (by linarith) ht.le) dist_nonneg
  · have hball_dist : ∀ y ∈ Metric.ball c (δ₀ / 3), |x - y| ≤ 2 * (δ₀ / 3) := fun y hy ↦ by
      have h1 : dist x y < 2 * (δ₀ / 3) := by
        calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
          _ = dist x c + dist y c := by rw [dist_comm c y]
          _ < δ₀ / 3 + δ₀ / 3 := add_lt_add hx hy
          _ = 2 * (δ₀ / 3) := by ring
      exact le_of_lt (by simpa [Real.dist_eq] using h1)
    have hdiff_loc : ∀ y h : ℝ, 0 < h → h ≤ 2 * (δ₀ / 3) → |Real.secondDiff f y h| ≤ ω * h :=
      fun y h hh hhle ↦ by
        have h1 := hδ₀_spec y h (by rwa [abs_of_pos hh]) (by rw [abs_of_pos hh]; linarith)
        rwa [abs_of_pos hh] at h1
    obtain ⟨σ, hσ, ha_eq⟩ := exists_sign_mul_abs x a
    obtain ⟨τ, hτ, hb_eq⟩ := exists_sign_mul_abs x b
    set u : ℝ := r / s
    have hu_pos : 0 < u := div_pos hr hs
    have hu_le : u ≤ t := (div_le_iff₀ hs).mpr hrs
    set E : ℝ := (f (x + σ * r) - f x) - (σ * τ) * u * (f (x + τ * s) - f x)
    have hE_bd : |E| ≤ ε * t * s := by
      have h1 := abs_diff_sub_linear_le_local hf_cont hω_pos.le hdiff_loc x hr hs
        (hball_dist a ha) (hball_dist b hb) hσ hτ
      have hlog_bd : u * |Real.log u| ≤ Real.sqrt t + t ^ 2 :=
        (mul_abs_log_le_sqrt_add_sq hu_pos).trans
          (add_le_add (Real.sqrt_le_sqrt hu_le) (by nlinarith))
      have hmono : ω * s * (3 * u + (u * |Real.log u|) / Real.log 2) ≤ ω * s * C := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hω_pos.le hs.le)
        dsimp [C]; linarith [div_le_div_of_nonneg_right hlog_bd hlog2.le]
      calc |E| ≤ ω * s * (3 * u + (u * |Real.log u|) / Real.log 2) := h1
        _ ≤ ω * s * C := hmono
        _ = ε * t * s := by dsimp [ω]; field_simp [hC_pos.ne']
    have hdecomp : graphEmbedding f a - graphEmbedding f x =
        ((σ * τ * u : ℝ) : ℂ) * (graphEmbedding f b - graphEmbedding f x) + (E : ℂ) * I := by
      have hτsq : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
      apply Complex.ext
      · simp only [sub_re, add_re, mul_re, re_graphEmbedding, ofReal_re, ofReal_im, I_re, I_im,
          zero_mul, mul_zero, sub_zero, add_zero]
        rw [ha_eq, hb_eq]; dsimp [u]
        rw [show x + σ * r - x = σ * r by ring, show x + τ * s - x = τ * s by ring]
        calc σ * r = σ * (τ * τ) * (r / s * s) := by rw [hτsq, div_mul_cancel₀ _ hs.ne']; ring
          _ = σ * τ * (r / s) * (τ * s) := by ring
      · simp only [sub_im, add_im, mul_im, im_graphEmbedding, ofReal_re, ofReal_im, I_re, I_im,
          zero_mul, add_zero, mul_one]
        rw [ha_eq, hb_eq]; dsimp [E]; ring
    have hστ : |σ * τ| = 1 := by
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
    have hs_le : s ≤ dist (graphEmbedding f x) (graphEmbedding f b) := by
      rw [dist_eq_norm]; exact abs_sub_le_norm_graphEmbedding_sub f x b
    calc dist (graphEmbedding f x) (graphEmbedding f a)
        = ‖graphEmbedding f a - graphEmbedding f x‖ := by rw [dist_eq_norm, norm_sub_rev]
      _ = ‖((σ * τ * u : ℝ) : ℂ) * (graphEmbedding f b - graphEmbedding f x) + (E : ℂ) * I‖ := by
          rw [hdecomp]
      _ ≤ ‖((σ * τ * u : ℝ) : ℂ) * (graphEmbedding f b - graphEmbedding f x)‖ +
          ‖(E : ℂ) * I‖ := norm_add_le _ _
      _ = u * dist (graphEmbedding f x) (graphEmbedding f b) + |E| := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hστ, one_mul, abs_of_pos hu_pos,
            ← dist_eq_norm, dist_comm]
      _ ≤ t * dist (graphEmbedding f x) (graphEmbedding f b) + ε * t * s :=
          add_le_add (mul_le_mul_of_nonneg_right hu_le dist_nonneg) hE_bd
      _ ≤ t * dist (graphEmbedding f x) (graphEmbedding f b) +
          ε * t * dist (graphEmbedding f x) (graphEmbedding f b) := by gcongr
      _ = (1 + ε) * t * dist (graphEmbedding f x) (graphEmbedding f b) := by ring

/-- Every little Zygmund function $f \in \lambda_*(\mathbb{R})$ has an asymptotically conformal
graph parameterization. -/
theorem isAsymptoticallyConformalParam_graphEmbedding_of_isLittleZygmund {f : ℝ → ℝ}
    (hf : Real.IsLittleZygmund f) :
    IsAsymptoticallyConformalParam (graphEmbedding f) := by
  obtain ⟨hf_zyg, hlittle⟩ := Real.isLittleZygmund_iff.mp hf
  have hf_cont : Continuous f := (Real.isZygmund_iff.mp hf_zyg).1
  refine ⟨isUnboundedJordanParam_graphEmbedding hf_cont, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_spec⟩ := hlittle ε hε
  refine ⟨δ, hδ, fun s t u hst hu hdist ↦ ?_⟩
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  have hts_le_norm : t - s ≤ ‖graphEmbedding f t - graphEmbedding f s‖ := by
    have h := abs_sub_le_norm_graphEmbedding_sub f t s
    rwa [abs_of_pos hts_pos] at h
  have hts_le_δ : t - s ≤ δ := hts_le_norm.trans hdist
  set L : ℝ := f s + (f t - f s) / (t - s) * (u - s)
  have hchord : |f u - L| ≤ (t - s) / 2 * ε :=
    Real.abs_sub_affine_le_of_secondDiff_le hst hε.le hf_cont.continuousOn
      (fun y h hh hle _ _ ↦ by
        have h1 := hδ_spec y h (by rwa [abs_of_pos hh]) (by rw [abs_of_pos hh]; linarith)
        rwa [abs_of_pos hh] at h1)
      hu
  set w₀ : ℂ := (u : ℂ) + (L : ℂ) * I
  set lam : ℝ := (u - s) / (t - s)
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hu.1) hts_pos.le
  have hlam1 : lam ≤ 1 := (div_le_one hts_pos).mpr (sub_le_sub_right hu.2 s)
  have hw_left : w₀ - graphEmbedding f s =
      (lam : ℂ) * (graphEmbedding f t - graphEmbedding f s) := by
    apply Complex.ext
    · simp only [w₀, sub_re, add_re, mul_re, re_graphEmbedding, ofReal_re, ofReal_im, I_re, I_im,
        zero_mul, mul_zero, sub_zero, add_zero]
      dsimp [lam]; rw [div_mul_cancel₀ _ hts_pos.ne']
    · simp only [w₀, sub_im, add_im, mul_im, im_graphEmbedding, ofReal_re, ofReal_im, I_re, I_im,
        zero_mul, add_zero, mul_one]
      dsimp [L, lam]; ring
  have hw_right : graphEmbedding f t - w₀ =
      ((1 - lam : ℝ) : ℂ) * (graphEmbedding f t - graphEmbedding f s) := by
    have h1 : graphEmbedding f t - w₀ =
        (graphEmbedding f t - graphEmbedding f s) - (w₀ - graphEmbedding f s) := by ring
    rw [h1, hw_left, Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hsum_w₀ : ‖w₀ - graphEmbedding f s‖ + ‖graphEmbedding f t - w₀‖ =
      ‖graphEmbedding f t - graphEmbedding f s‖ := by
    rw [hw_left, hw_right, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlam0, abs_of_nonneg (by linarith)]
    ring
  have herr : ‖graphEmbedding f u - w₀‖ = |f u - L| := by
    have hEq : graphEmbedding f u - w₀ = ((f u - L : ℝ) : ℂ) * I := by
      simp [graphEmbedding, w₀]; ring
    rw [hEq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have htri1 : ‖graphEmbedding f u - graphEmbedding f s‖ ≤
      ‖w₀ - graphEmbedding f s‖ + ‖graphEmbedding f u - w₀‖ := by
    have hEq : graphEmbedding f u - graphEmbedding f s =
        (w₀ - graphEmbedding f s) + (graphEmbedding f u - w₀) := by ring
    rw [hEq]; exact norm_add_le _ _
  have htri2 : ‖graphEmbedding f t - graphEmbedding f u‖ ≤
      ‖graphEmbedding f t - w₀‖ + ‖graphEmbedding f u - w₀‖ := by
    have hEq : graphEmbedding f t - graphEmbedding f u =
        (graphEmbedding f t - w₀) - (graphEmbedding f u - w₀) := by ring
    rw [hEq]; exact norm_sub_le _ _
  have h2err : 2 * ‖graphEmbedding f u - w₀‖ ≤ ε * ‖graphEmbedding f t - graphEmbedding f s‖ := by
    rw [herr]; nlinarith
  linarith

/-! ### 4. Arc-Length Formula and Chord-Arc Graph Theorem -/

private lemma intervalIntegrable_of_locallyIntegrable {E : Type*} [NormedAddCommGroup E]
    {h : ℝ → E} (hh : LocallyIntegrable h volume) (a b : ℝ) :
    IntervalIntegrable h volume a b :=
  (hh.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

private lemma locallyIntegrable_norm {E : Type*} [NormedAddCommGroup E]
    {h : ℝ → E} (hh : LocallyIntegrable h volume) :
    LocallyIntegrable (fun t ↦ ‖h t‖) volume :=
  locallyIntegrableOn_univ.mp (locallyIntegrableOn_univ.mpr hh).norm

/-- Every locally absolutely continuous function `f` with locally integrable derivative `g` is
continuous. -/
theorem continuous_of_isLocallyACWithDeriv {f g : ℝ → ℝ}
    (hac : Real.IsLocallyACWithDeriv f g) : Continuous f := by
  have hprim : Continuous (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, g t) :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ intervalIntegrable_of_locallyIntegrable hac.1 a b) 0
  have heq : f = fun x ↦ f 0 + ∫ t in (0 : ℝ)..x, g t := by
    ext x; linarith [hac.2 0 x]
  rw [heq]
  exact continuous_const.add hprim

private lemma norm_one_add_ofReal_mul_I (y : ℝ) :
    ‖(1 : ℂ) + (y : ℂ) * I‖ = Real.sqrt (1 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [sq]

private lemma locallyIntegrable_graphDeriv {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) :
    LocallyIntegrable (fun t : ℝ ↦ (1 : ℂ) + (g t : ℂ) * I) volume := by
  have hgC : LocallyIntegrable (fun t : ℝ ↦ (g t : ℂ)) volume :=
    locallyIntegrableOn_univ.mp (Complex.ofRealCLM.locallyIntegrableOn_comp
      (locallyIntegrableOn_univ.mpr hg))
  have hgI : LocallyIntegrable (fun t : ℝ ↦ (g t : ℂ) * I) volume := by
    have h := hgC.smul I
    exact h.congr (.of_forall fun t ↦ by simp [smul_eq_mul, mul_comm])
  exact (locallyIntegrable_const (1 : ℂ)).add hgI

private lemma graphEmbedding_sub_eq_integral {f g : ℝ → ℝ}
    (hac : Real.IsLocallyACWithDeriv f g) (u v : ℝ) :
    graphEmbedding f v - graphEmbedding f u = ∫ t in u..v, ((1 : ℂ) + (g t : ℂ) * I) := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℂ)) volume u v := intervalIntegrable_const
  have hgC : LocallyIntegrable (fun t : ℝ ↦ (g t : ℂ)) volume :=
    locallyIntegrableOn_univ.mp (Complex.ofRealCLM.locallyIntegrableOn_comp
      (locallyIntegrableOn_univ.mpr hac.1))
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (g t : ℂ) * I) volume u v :=
    intervalIntegrable_of_locallyIntegrable
      ((hgC.smul I).congr (.of_forall fun t ↦ by simp [smul_eq_mul, mul_comm])) u v
  have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
    (intervalIntegrable_of_locallyIntegrable hac.1 u v)
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const, hcomm, ← hac.2 u v]
  simp only [Complex.real_smul, mul_one, Complex.ofReal_sub, graphEmbedding]
  ring

/-- Upper bound on the total variation of a locally absolutely continuous graph by the arc-length
integral $\int_a^b \sqrt{1 + g(t)^2}\,dt$. -/
theorem eVariationOn_graphEmbedding_le_integral {f g : ℝ → ℝ}
    (hac : Real.IsLocallyACWithDeriv f g) (a b : ℝ) :
    eVariationOn (graphEmbedding f) (Icc a b) ≤
      ENNReal.ofReal (∫ t in a..b, Real.sqrt (1 + g t ^ 2)) := by
  set φ : ℝ → ℂ := fun t ↦ (1 : ℂ) + (g t : ℂ) * I
  have hφ_loc : LocallyIntegrable φ volume := locallyIntegrable_graphDeriv hac.1
  have hnorm_loc : LocallyIntegrable (fun t : ℝ ↦ Real.sqrt (1 + g t ^ 2)) volume := by
    simpa only [φ, norm_one_add_ofReal_mul_I] using locallyIntegrable_norm hφ_loc
  rw [eVariationOn]
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  have hterm : ∀ i ∈ Finset.range n,
      edist (graphEmbedding f (u (i + 1))) (graphEmbedding f (u i)) ≤
        ENNReal.ofReal (∫ t in u i..u (i + 1), Real.sqrt (1 + g t ^ 2)) := fun i _ ↦ by
    rw [edist_dist, dist_eq_norm, graphEmbedding_sub_eq_integral hac (u i) (u (i + 1))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := φ) (hu_mono (Nat.le_succ i))
    simpa only [φ, norm_one_add_ofReal_mul_I] using hle
  have hnonneg : ∀ i ∈ Finset.range n,
      0 ≤ ∫ t in u i..u (i + 1), Real.sqrt (1 + g t ^ 2) := fun i _ ↦
    intervalIntegral.integral_nonneg (hu_mono (Nat.le_succ i)) fun _ _ ↦ Real.sqrt_nonneg _
  calc ∑ i ∈ Finset.range n, edist (graphEmbedding f (u (i + 1))) (graphEmbedding f (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (∫ t in u i..u (i + 1), Real.sqrt (1 + g t ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, ∫ t in u i..u (i + 1), Real.sqrt (1 + g t ^ 2)) :=
        (ENNReal.ofReal_sum_of_nonneg hnonneg).symm
    _ = ENNReal.ofReal (∫ t in u 0..u n, Real.sqrt (1 + g t ^ 2)) := by
        rw [intervalIntegral.sum_integral_adjacent_intervals
          (fun k _ ↦ intervalIntegrable_of_locallyIntegrable hnorm_loc (u k) (u (k + 1)))]
    _ ≤ ENNReal.ofReal (∫ t in a..b, Real.sqrt (1 + g t ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ ∫ t in a..u 0, Real.sqrt (1 + g t ^ 2) :=
          intervalIntegral.integral_nonneg (hu_mem 0).1 fun _ _ ↦ Real.sqrt_nonneg _
        have h2 : 0 ≤ ∫ t in u n..b, Real.sqrt (1 + g t ^ 2) :=
          intervalIntegral.integral_nonneg (hu_mem n).2 fun _ _ ↦ Real.sqrt_nonneg _
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_locallyIntegrable hnorm_loc a (u 0))
          (intervalIntegrable_of_locallyIntegrable hnorm_loc (u 0) (u n))
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_locallyIntegrable hnorm_loc a (u n))
          (intervalIntegrable_of_locallyIntegrable hnorm_loc (u n) b)
        linarith

/-- Exact arc-length formula for a locally absolutely continuous graph: for `a ≤ b`,
`eVariationOn (graphEmbedding f) (Icc a b) = ENNReal.ofReal (∫ t in a..b, √(1 + g(t)^2))`. -/
theorem eVariationOn_graphEmbedding_eq_integral {f g : ℝ → ℝ}
    (hac : Real.IsLocallyACWithDeriv f g) {a b : ℝ} (hab : a ≤ b) :
    eVariationOn (graphEmbedding f) (Icc a b) =
      ENNReal.ofReal (∫ t in a..b, Real.sqrt (1 + g t ^ 2)) := by
  refine le_antisymm (eVariationOn_graphEmbedding_le_integral hac a b) ?_
  set F : ℝ → ℂ := graphEmbedding f
  set φ : ℝ → ℂ := fun t ↦ (1 : ℂ) + (g t : ℂ) * I
  have hφ_loc : LocallyIntegrable φ volume := locallyIntegrable_graphDeriv hac.1
  have hnorm_loc : LocallyIntegrable (fun t : ℝ ↦ Real.sqrt (1 + g t ^ 2)) volume := by
    simpa only [φ, norm_one_add_ofReal_mul_I] using locallyIntegrable_norm hφ_loc
  have hfin : ∀ x ∈ Icc a b, eVariationOn F (Icc a x) < ∞ := fun x _ ↦
    (eVariationOn_graphEmbedding_le_integral hac a x).trans_lt ENNReal.ofReal_lt_top
  set V : ℝ → ℝ := fun x ↦ (eVariationOn F (Icc a x)).toReal
  have hVa : V a = 0 := by
    dsimp [V]
    rw [eVariationOn.subsingleton F (by simp : (Icc a a).Subsingleton), ENNReal.toReal_zero]
  have hV_mono : MonotoneOn V (Icc a b) := fun x _ y hy hxy ↦
    ENNReal.toReal_mono (hfin y hy).ne (eVariationOn.mono F (Icc_subset_Icc_right hxy))
  have hV_step : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → ‖F y - F x‖ ≤ V y - V x := by
    intro x y hax hxy hyb
    have hsplit : eVariationOn F (Icc a x) + eVariationOn F (Icc x y) =
        eVariationOn F (Icc a y) := by
      simpa [Set.univ_inter] using
        eVariationOn.Icc_add_Icc F (s := Set.univ) hax hxy (Set.mem_univ x)
    have hfin_xy : eVariationOn F (Icc x y) < ∞ :=
      (eVariationOn_graphEmbedding_le_integral hac x y).trans_lt ENNReal.ofReal_lt_top
    have htoReal : V x + (eVariationOn F (Icc x y)).toReal = V y := by
      dsimp [V]
      rw [← ENNReal.toReal_add (hfin x ⟨hax, hxy.trans hyb⟩).ne hfin_xy.ne, hsplit]
    have hed : ‖F y - F x‖ ≤ (eVariationOn F (Icc x y)).toReal := by
      have h1 := ENNReal.toReal_mono hfin_xy.ne
        (eVariationOn.edist_le F (s := Icc x y) ⟨hxy, le_rfl⟩ ⟨le_rfl, hxy⟩)
      rwa [edist_dist, dist_eq_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h1
    linarith
  have hV_uIcc : MonotoneOn V (uIcc a b) := by rwa [uIcc_of_le hab]
  have hV_int : IntervalIntegrable (deriv V) volume a b := hV_uIcc.intervalIntegrable_deriv
  have hV_mem := hV_uIcc.intervalIntegral_deriv_mem_uIcc
  have hV_le : ∫ t in a..b, deriv V t ≤ V b := by
    have h0 : 0 ≤ V b - V a := sub_nonneg.mpr (hV_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    rw [uIcc_of_le h0, mem_Icc, hVa, sub_zero] at hV_mem
    exact hV_mem.2
  have hae_le : (fun t ↦ Real.sqrt (1 + g t ^ 2)) ≤ᵐ[volume.restrict (Icc a b)] deriv V := by
    rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc,
      MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hφ_loc,
      hV_mono.ae_differentiableWithinAt_of_mem] with t htF htV ht_mem
    have hF_deriv : HasDerivAt F (φ t) t := by
      have hEq : F = fun x ↦ F a + ∫ s in a..x, φ s := by
        ext x; rw [← graphEmbedding_sub_eq_integral hac a x]; ring
      rw [hEq]
      exact (htF a).const_add (F a)
    have hV_deriv : HasDerivAt V (deriv V t) t :=
      ((htV (Ioo_subset_Icc_self ht_mem)).differentiableAt
        (Icc_mem_nhds ht_mem.1 ht_mem.2)).hasDerivAt
    have ht_norm : Tendsto (fun y : ℝ ↦ ‖slope F t y‖) (𝓝[>] t) (𝓝 ‖φ t‖) :=
      (hF_deriv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).norm
    have ht_V : Tendsto (slope V t) (𝓝[>] t) (𝓝 (deriv V t)) :=
      hV_deriv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)
    have hev : ∀ᶠ y in 𝓝[>] t, ‖slope F t y‖ ≤ slope V t y := by
      filter_upwards [Ioo_mem_nhdsGT ht_mem.2] with y hy
      have hy_pos : 0 < y - t := sub_pos.mpr hy.1
      rw [slope_def_module, slope_def_field, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hy_pos), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hV_step t y ht_mem.1.le hy.1.le hy.2.le)
        (inv_pos.mpr hy_pos).le
    have hle := le_of_tendsto_of_tendsto ht_norm ht_V hev
    rwa [norm_one_add_ofReal_mul_I] at hle
  have hint_le : ∫ t in a..b, Real.sqrt (1 + g t ^ 2) ≤ ∫ t in a..b, deriv V t :=
    intervalIntegral.integral_mono_ae_restrict hab
      (intervalIntegrable_of_locallyIntegrable hnorm_loc a b) hV_int hae_le
  have hreal_le : ∫ t in a..b, Real.sqrt (1 + g t ^ 2) ≤ (eVariationOn F (Icc a b)).toReal :=
    hint_le.trans hV_le
  calc ENNReal.ofReal (∫ t in a..b, Real.sqrt (1 + g t ^ 2))
      ≤ ENNReal.ofReal (eVariationOn F (Icc a b)).toReal := ENNReal.ofReal_le_ofReal hreal_le
    _ = eVariationOn F (Icc a b) := ENNReal.ofReal_toReal (hfin b ⟨hab, le_rfl⟩).ne

/-- If `f` is locally absolutely continuous with derivative `g ∈ BMO(ℝ)`, then
`Complex.graphEmbedding f` is a chord-arc parameterization. -/
theorem isChordArcParam_graphEmbedding_of_memBMO {f g : ℝ → ℝ}
    (hac : Real.IsLocallyACWithDeriv f g) (hg : TauCeti.MemBMO g volume) :
    IsChordArcParam (graphEmbedding f) := by
  refine ⟨isUnboundedJordanParam_graphEmbedding (continuous_of_isLocallyACWithDeriv hac),
    fun s t hst ↦ ?_,
    1 + (TauCeti.bmoSeminorm g volume).toReal,
    by linarith [ENNReal.toReal_nonneg (a := TauCeti.bmoSeminorm g volume)],
    fun s t hst ↦ ?_⟩
  · rw [eVariationOn_graphEmbedding_eq_integral hac hst]; exact ENNReal.ofReal_lt_top
  · rw [eVariationOn_graphEmbedding_eq_integral hac hst,
      ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hst fun _ _ ↦ Real.sqrt_nonneg _)]
    rcases hst.eq_or_lt with rfl | hlt
    · simp
    · set c : ℝ := (s + t) / 2
      set r : ℝ := (t - s) / 2
      have hlen : 0 < t - s := sub_pos.mpr hlt
      have hball : Metric.ball c r = Ioo s t := by
        rw [Real.ball_eq_Ioo]; congr 1 <;> dsimp [c, r] <;> ring
      have hvol : volume (Metric.ball c r) = ENNReal.ofReal (t - s) := by
        rw [hball, Real.volume_Ioo]
      set m : ℝ := ⨍ x in Metric.ball c r, g x ∂volume
      have hm_eq : m = (f t - f s) / (t - s) := by
        dsimp [m]
        rw [setAverage_eq, hball, Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal hlen.le, MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
          ← intervalIntegral.integral_of_le hlt.le, ← hac.2 s t, smul_eq_mul, inv_mul_eq_div]
      have hchord_len : (t - s) * Real.sqrt (1 + m ^ 2) =
          ‖graphEmbedding f t - graphEmbedding f s‖ := by
        rw [norm_graphEmbedding_sub]
        have hsq : ((t - s) * Real.sqrt (1 + m ^ 2)) ^ 2 = (t - s) ^ 2 + (f t - f s) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), hm_eq]; field_simp [hlen.ne']
        rw [← Real.sqrt_sq (mul_nonneg hlen.le (Real.sqrt_nonneg _)), hsq]
      have hpw : ∀ x : ℝ, Real.sqrt (1 + g x ^ 2) ≤ Real.sqrt (1 + m ^ 2) + |g x - m| :=
        fun x ↦ by
          have htri : ‖(1 : ℂ) + (g x : ℂ) * I‖ ≤
              ‖(1 : ℂ) + (m : ℂ) * I‖ + ‖((g x - m : ℝ) : ℂ) * I‖ := by
            rw [show (1 : ℂ) + (g x : ℂ) * I =
                ((1 : ℂ) + (m : ℂ) * I) + ((g x - m : ℝ) : ℂ) * I by simp; ring]
            exact norm_add_le _ _
          simpa only [norm_one_add_ofReal_mul_I, norm_mul, Complex.norm_real, Complex.norm_I,
            mul_one, Real.norm_eq_abs] using htri
      have hφ_loc : LocallyIntegrable (fun x : ℝ ↦ Real.sqrt (1 + g x ^ 2)) volume := by
        simpa only [norm_one_add_ofReal_mul_I] using
          locallyIntegrable_norm (locallyIntegrable_graphDeriv hac.1)
      have habs_int : IntervalIntegrable (fun x : ℝ ↦ |g x - m|) volume s t :=
        intervalIntegrable_of_locallyIntegrable
          ((locallyIntegrable_norm (hac.1.sub (locallyIntegrable_const m))).congr
            (.of_forall fun _ ↦ rfl)) s t
      have hint_le : ∫ x in s..t, Real.sqrt (1 + g x ^ 2) ≤
          (t - s) * Real.sqrt (1 + m ^ 2) + ∫ x in s..t, |g x - m| := by
        calc ∫ x in s..t, Real.sqrt (1 + g x ^ 2)
            ≤ ∫ x in s..t, (Real.sqrt (1 + m ^ 2) + |g x - m|) :=
              intervalIntegral.integral_mono_on hlt.le
                (intervalIntegrable_of_locallyIntegrable hφ_loc s t)
                (intervalIntegrable_const.add habs_int) fun x _ ↦ hpw x
          _ = (t - s) * Real.sqrt (1 + m ^ 2) + ∫ x in s..t, |g x - m| := by
              rw [intervalIntegral.integral_add intervalIntegrable_const habs_int,
                intervalIntegral.integral_const, smul_eq_mul]
      have hbmo_int : ∫ x in s..t, |g x - m| ≤
          (TauCeti.bmoSeminorm g volume).toReal * (t - s) := by
        have hosc := TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm g volume c r
        rw [setLAverage_eq, ENNReal.div_le_iff
          (by rw [hvol]; exact (ENNReal.ofReal_pos.mpr hlen).ne')
          (by rw [hvol]; exact ENNReal.ofReal_ne_top)] at hosc
        have hint_ball : Integrable (fun x ↦ g x - m) (volume.restrict (Metric.ball c r)) := by
          rw [hball]
          exact ((hac.1.sub (locallyIntegrable_const m)).integrableOn_isCompact
            isCompact_Icc).mono_set Ioo_subset_Icc_self
        have heq_lint : ENNReal.ofReal (∫ x in s..t, |g x - m|) =
            ∫⁻ x in Metric.ball c r, ‖g x - m‖ₑ ∂volume := by
          rw [intervalIntegral.integral_of_le hlt.le, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
            ← hball]
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hint_ball
        rw [← heq_lint, hvol] at hosc
        have htoReal := ENNReal.toReal_mono
          (ENNReal.mul_ne_top hg.bmoSeminorm_ne_top ENNReal.ofReal_ne_top) hosc
        rwa [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ abs_nonneg _),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hlen.le] at htoReal
      have hlen_le : t - s ≤ ‖graphEmbedding f t - graphEmbedding f s‖ := by
        have h := abs_sub_le_norm_graphEmbedding_sub f t s; rwa [abs_of_pos hlen] at h
      have hbm_le : (TauCeti.bmoSeminorm g volume).toReal * (t - s) ≤
          (TauCeti.bmoSeminorm g volume).toReal * ‖graphEmbedding f t - graphEmbedding f s‖ :=
        mul_le_mul_of_nonneg_left hlen_le ENNReal.toReal_nonneg
      linarith

end Complex
