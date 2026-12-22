module

public import PaperLib.Analysis.Calculus.AbsolutelyMonotone.Basic
public import PaperLib.Combinatorics.Analytic.Pringsheim

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Bernstein's Analyticity Theorem and Real-Interval Pringsheim Continuation

This module establishes two fundamental analytic theorems connecting `AbsolutelyMonotoneOn` on open
positive intervals `(0, R)` with `PowerSeries.HasNonnegCoeffs`:

1. **Bernstein's power-series representation and real-analyticity theorem**
   (Widder, *The Laplace Transform*, 1941, Ch. IV, §2, Theorem 3a): if `U : ℝ → ℝ` is absolutely
   monotone on `(0, R)` (`0 < R`), then every iterated derivative `iteratedDeriv n U` converges as
   `x → 0⁺` to `sInf (iteratedDeriv n U '' Set.Ioo 0 R) ≥ 0`, the canonical boundary formal power
   series `PaperLib.AbsolutelyMonotoneOn.originSeries U R` has nonnegative coefficients, radius of
   convergence at least `R`, and sums to `U x` at every `x ∈ (0, R)`. Consequently,
   `(originSeries U R).evalAt` is a canonical real-analytic extension of `U` to `(-R, R)`, `U` is
   real-analytic on `(0, R)`, and `originSeries U R` is the unique formal power series on the open
   disc of radius `R` representing `U` on `(0, R)`. Conversely, every `f : ℝ⟦X⟧` with nonnegative
   coefficients on the open disc of radius `R` evaluates to an absolutely monotone function on
   `[0, R)` and `(0, R)`.
2. **Real-interval Vivanti–Pringsheim analytic continuation**: if `f : ℝ⟦X⟧` has nonnegative
   coefficients, positive convergence radius `0 < f.radius`, and agrees eventually along `𝓝[>] 0`
   (or `𝓝 0`) with a function `g : ℝ → ℝ` real-analytic on `(0, S)` (`0 < S`), then
   `ENNReal.ofReal S ≤ f.radius`, `f.OnOpenDisc S`, and `f.evalAt y = g y` for all `y ∈ (0, S)`.
   A factorial counterexample shows that `0 < f.radius` cannot be omitted under totalized `tsum`
   evaluation.

## Main definitions

* `PaperLib.AbsolutelyMonotoneOn.originSeries`: the canonical boundary-limit formal power series
  of a function `U : ℝ → ℝ` on `(0, R)`.

## Main results

* Open-disc analyticity, term-by-term derivatives, and converse absolute monotonicity:
  `PaperLib.PowerSeries.ofReal_le_radius_iff_onOpenDisc`,
  `PaperLib.PowerSeries.OnOpenDisc.analyticOnNhd_evalAt_Ioo`,
  `PaperLib.PowerSeries.OnOpenDisc.hasDerivAt_evalAt_of_abs_lt`,
  `PaperLib.PowerSeries.OnOpenDisc.deriv_evalAt`,
  `PaperLib.PowerSeries.OnOpenDisc.iteratedDeriv_evalAt`,
  `PaperLib.PowerSeries.OnOpenDisc.iteratedDeriv_evalAt_zero`,
  `PaperLib.PowerSeries.OnOpenDisc.absolutelyMonotoneOn_evalAt_of_subset_Ico`,
  `PaperLib.PowerSeries.OnOpenDisc.absolutelyMonotoneOn_evalAt_Ico`, and
  `PaperLib.PowerSeries.OnOpenDisc.absolutelyMonotoneOn_evalAt_Ioo`.
* Canonical boundary Taylor series and Bernstein's analyticity theorem:
  `PaperLib.AbsolutelyMonotoneOn.originSeries_def`,
  `PaperLib.AbsolutelyMonotoneOn.coeff_originSeries`,
  `PaperLib.AbsolutelyMonotoneOn.constantCoeff_originSeries`,
  `PaperLib.AbsolutelyMonotoneOn.sInf_image_iteratedDeriv_nonneg`,
  `PaperLib.AbsolutelyMonotoneOn.sInf_image_iteratedDeriv_le`,
  `PaperLib.AbsolutelyMonotoneOn.tendsto_iteratedDeriv_nhdsGT_zero`,
  `PaperLib.AbsolutelyMonotoneOn.hasNonnegCoeffs_originSeries`,
  `PaperLib.AbsolutelyMonotoneOn.sum_coeff_originSeries_mul_pow_le`,
  `PaperLib.AbsolutelyMonotoneOn.sub_sum_coeff_originSeries_le`,
  `PaperLib.AbsolutelyMonotoneOn.hasSum_originSeries`,
  `PaperLib.AbsolutelyMonotoneOn.le_radius_originSeries`,
  `PaperLib.AbsolutelyMonotoneOn.onOpenDisc_originSeries`,
  `PaperLib.AbsolutelyMonotoneOn.evalAt_originSeries_eq`,
  `PaperLib.AbsolutelyMonotoneOn.analyticOnNhd_evalAt_originSeries`,
  `PaperLib.AbsolutelyMonotoneOn.analyticOnNhd_Ioo`,
  `PaperLib.AbsolutelyMonotoneOn.eq_originSeries_of_evalAt_eq_on_Ioo`, and
  `PaperLib.absolutelyMonotoneOn_Ioo_iff_exists_powerSeries`.
* Real-interval Vivanti–Pringsheim continuation and positive-radius sharpness:
  `PaperLib.PowerSeries.le_radius_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo`,
  `PaperLib.PowerSeries.onOpenDisc_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo`,
  `PaperLib.PowerSeries.evalAt_eq_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo`,
  `PaperLib.PowerSeries.le_radius_of_hasNonnegCoeffs_of_eventuallyEq_nhds_zero`,
  `PaperLib.PowerSeries.onOpenDisc_of_hasNonnegCoeffs_of_eventuallyEq_nhds_zero`,
  `PaperLib.PowerSeries.evalAt_eq_of_hasNonnegCoeffs_of_eventuallyEq_nhds_zero`,
  `PaperLib.PowerSeries.le_radius_of_hasNonnegCoeffs_of_absolutelyMonotoneOn_Ioo`,
  `PaperLib.PowerSeries.eq_originSeries_of_hasNonnegCoeffs_of_absolutelyMonotoneOn_Ioo`, and
  `PaperLib.PowerSeries.exists_hasNonnegCoeffs_radius_eq_zero_evalAt_eq_zero`.

## References

* D. V. Widder, *The Laplace Transform*, Princeton Mathematical Series, Vol. 6,
  Princeton University Press, Princeton, NJ, 1941.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, New York, 1987.
* Oleksandr Volkov, Yurii Volkov, Nataliia Voinalovych, *Study of power series distributions
  with specified covariances*, arXiv:2511.01081 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Set Filter
open scoped ContDiff ENNReal NNReal Nat PowerSeries Topology

/-! ### Open-Disc Analyticity, Term-by-Term Differentiation, and Converse Absolute Monotonicity -/

namespace PowerSeries

open _root_.PowerSeries

/-- Over any normed ring `R`, `ENNReal.ofReal r ≤ f.radius` holds if and only if `f` lies on the
open disc of radius `r` (`f.OnOpenDisc r`). -/
theorem ofReal_le_radius_iff_onOpenDisc {R : Type*} [NormedRing R] {f : R⟦X⟧} {r : ℝ} :
    ENNReal.ofReal r ≤ f.radius ↔ f.OnOpenDisc r := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ENNReal.ofReal_of_nonpos hr, onOpenDisc_of_nonpos hr]
  · refine ⟨fun hrad ↦ onOpenDisc_iff.mpr fun s hs0 hsr ↦ ?_, fun hf ↦ ?_⟩
    · refine isRestricted_of_lt_radius ?_
      have hlt : ENNReal.ofReal s < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr).mpr hsr
      rw [Real.eNorm_eq_ofReal hs0.le]
      exact hlt.trans_le hrad
    · refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
      rcases eq_or_ne s 0 with rfl | hs0
      · exact bot_le
      · have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs0)
        have hs_lt : (s : ℝ) < r := by
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr] at hs
          exact hs
        have hrest : f.IsRestricted (s : ℝ) := onOpenDisc_iff.mp hf (s : ℝ) hs_pos hs_lt
        simpa using le_radius_of_isRestricted hrest

private lemma hasFPowerSeriesOnBall_evalAt {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    (hR₀ : 0 < R₀) :
    HasFPowerSeriesOnBall f.evalAt
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ coeff n f) 0 (ENNReal.ofReal R₀) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ fun n ↦ coeff n f
  have hp_rad : ENNReal.ofReal R₀ ≤ p.radius := by
    rw [← radius_eq_radius_ofScalars ℝ f]
    exact ofReal_le_radius_iff_onOpenDisc.mpr hf
  have hr_pos : 0 < ENNReal.ofReal R₀ := ENNReal.ofReal_pos.mpr hR₀
  have hp_pos : 0 < p.radius := hr_pos.trans_le hp_rad
  have hsum : f.evalAt = p.sum := funext (evalAt_eq_ofScalarsSum f)
  exact hsum ▸ (p.hasFPowerSeriesOnBall hp_pos).mono hr_pos hp_rad

/-- If `f : ℝ⟦X⟧` lies on the open disc of radius `R₀`, then `f.evalAt` is real-analytic on the
symmetric open interval `(-R₀, R₀)`. -/
theorem OnOpenDisc.analyticOnNhd_evalAt_Ioo {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀) :
    AnalyticOnNhd ℝ f.evalAt (Ioo (-R₀) R₀) := by
  rcases le_or_gt R₀ 0 with hR₀ | hR₀
  · rw [Ioo_eq_empty (by linarith)]
    exact analyticOnNhd_empty
  · have hball := (hasFPowerSeriesOnBall_evalAt hf hR₀).analyticOnNhd
    have hball_eq : Metric.ball (0 : ℝ) R₀ = Ioo (-R₀) R₀ := by
      ext y
      simp [Metric.mem_ball, abs_lt]
    rwa [Metric.eball_ofReal, hball_eq] at hball

/-- Term-by-term differentiation on the open disc: if `f : ℝ⟦X⟧` lies on the open disc of radius
`R₀` and `|x| < R₀`, then `f.evalAt` has derivative `(d⁄dX f).evalAt x` at `x`. -/
theorem OnOpenDisc.hasDerivAt_evalAt_of_abs_lt {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀) {x : ℝ}
    (hx : |x| < R₀) : HasDerivAt f.evalAt ((d⁄dX f).evalAt x) x := by
  obtain ⟨r, hxr, hrR₀⟩ := exists_between hx
  have hr : 0 < r := (abs_nonneg x).trans_lt hxr
  have hR₀ : 0 < R₀ := hr.trans hrR₀
  let g : ℕ → ℝ → ℝ := fun n z ↦ coeff n f * z ^ n
  let g' : ℕ → ℝ → ℝ := fun n z ↦ coeff n f * ((n : ℝ) * z ^ (n - 1))
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ‖coeff (n - 1) (d⁄dX f)‖ * r ^ (n - 1)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hsum := hf.derivative.summable_norm_coeff_mul_pow (t := r)
      (by rw [abs_of_pos hr]; exact hrR₀)
    exact hsum.congr fun m ↦ by simp [u]
  have hg_deriv : ∀ n y, y ∈ Ioo (-r) r → HasDerivAt (g n) (g' n y) y := fun n y _ ↦
    (hasDerivAt_pow n y).const_mul (coeff n f)
  have hg'_bound : ∀ n y, y ∈ Ioo (-r) r → ‖g' n y‖ ≤ u n := by
    intro n y hy
    rcases n with _ | m
    · simp [g', u]
    · have hy_abs : |y| ≤ r := (abs_lt.mpr hy).le
      have hterm : g' (m + 1) y = coeff m (d⁄dX f) * y ^ m := by
        simp only [g', Nat.add_sub_cancel, coeff_derivative]
        push_cast
        ring
      rw [hterm]
      simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy_abs m) (abs_nonneg _)
  have hg0 : Summable fun n ↦ g n 0 :=
    hf.summable_coeff_mul_pow (t := (0 : ℝ)) (by simpa using hR₀)
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg_deriv
    hg'_bound ⟨by linarith, hr⟩ hg0 (abs_lt.mp hxr)
  have hfeq : (f.evalAt : ℝ → ℝ) = fun z ↦ ∑' n, g n z := by
    ext z
    simp [evalAt_def, g]
  have hsum_d : HasSum (fun m ↦ coeff m (d⁄dX f) * x ^ m) ((d⁄dX f).evalAt x) := by
    have h0 := hf.derivative.hasSum_evalAt (b := x) (by rwa [Real.norm_eq_abs])
    simpa only [smul_eq_mul] using h0
  have hsum_g' : HasSum (fun n ↦ g' n x) ((d⁄dX f).evalAt x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, g', Nat.cast_zero, zero_mul, mul_zero, sub_zero]
    refine hsum_d.congr_fun fun m ↦ ?_
    simp only [Nat.add_sub_cancel, coeff_derivative]
    push_cast
    ring
  rw [hfeq, ← hsum_g'.tsum_eq]
  exact htsum

/-- If `f : ℝ⟦X⟧` lies on the open disc of radius `R₀` and `|x| < R₀`, then
`deriv f.evalAt x = (d⁄dX f).evalAt x`. -/
theorem OnOpenDisc.deriv_evalAt {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀) {x : ℝ}
    (hx : |x| < R₀) : _root_.deriv f.evalAt x = (d⁄dX f).evalAt x :=
  (OnOpenDisc.hasDerivAt_evalAt_of_abs_lt hf hx).deriv

private lemma onOpenDisc_iterate_derivative {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀) (n : ℕ) :
    ((d⁄dX)^[n] f).OnOpenDisc R₀ := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih hf.derivative

private lemma hasNonnegCoeffs_iterate_derivative (f : ℝ⟦X⟧) [hf : HasNonnegCoeffs f] (n : ℕ) :
    HasNonnegCoeffs ((d⁄dX)^[n] f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (d⁄dX f)

private lemma factorial_mul_coeff_iterate_derivative (f : ℝ⟦X⟧) (n k : ℕ) :
    (k ! : ℝ) * coeff k ((d⁄dX)^[n] f) = ((k + n)! : ℝ) * coeff (k + n) f := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_derivative]
    have hstep : (k ! : ℝ) * (coeff (k + 1) ((d⁄dX)^[n] f) * ((k : ℝ) + 1)) =
        ((k + 1)! : ℝ) * coeff (k + 1) ((d⁄dX)^[n] f) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hstep, ih (k + 1), show k + 1 + n = k + (n + 1) by omega]

/-- For `f : ℝ⟦X⟧` on the open disc of radius `R₀`, the `n`-th iterated derivative of `f.evalAt`
at any `x` with `|x| < R₀` equals `((d⁄dX)^[n] f).evalAt x`. -/
theorem OnOpenDisc.iteratedDeriv_evalAt {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀) (n : ℕ)
    {x : ℝ} (hx : |x| < R₀) :
    _root_.iteratedDeriv n f.evalAt x = ((d⁄dX)^[n] f).evalAt x := by
  induction n generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    have hnhds : Ioo (-R₀) R₀ ∈ 𝓝 x := isOpen_Ioo.mem_nhds (abs_lt.mp hx)
    have hev : _root_.iteratedDeriv n f.evalAt =ᶠ[𝓝 x] ((d⁄dX)^[n] f).evalAt := by
      filter_upwards [hnhds] with y hy using ih (abs_lt.mpr hy)
    rw [iteratedDeriv_succ, hev.deriv_eq,
      OnOpenDisc.deriv_evalAt (onOpenDisc_iterate_derivative hf n) hx,
      ← Function.iterate_succ_apply' (d⁄dX) n f]

/-- At the origin (`0 < R₀`), the `n`-th iterated derivative of `f.evalAt` equals
`n! * coeff n f`. -/
theorem OnOpenDisc.iteratedDeriv_evalAt_zero {f : ℝ⟦X⟧} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
    (hR₀ : 0 < R₀) (n : ℕ) :
    _root_.iteratedDeriv n f.evalAt 0 = (n ! : ℝ) * coeff n f := by
  rw [OnOpenDisc.iteratedDeriv_evalAt hf n (by simpa using hR₀), evalAt_at_zero]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, ← coeff_zero_eq_constantCoeff]
  have h0 := factorial_mul_coeff_iterate_derivative f n 0
  simpa using h0

/-- Converse Bernstein theorem on subsets of `[0, R₀)`: every `f : ℝ⟦X⟧` with nonnegative
coefficients lying on the open disc of radius `R₀` evaluates to an absolutely monotone function on
any subset `s ⊆ [0, R₀)`. -/
theorem OnOpenDisc.absolutelyMonotoneOn_evalAt_of_subset_Ico {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {R₀ : ℝ} (hf : f.OnOpenDisc R₀) {s : Set ℝ} (hs : s ⊆ Ico 0 R₀) :
    AbsolutelyMonotoneOn f.evalAt s := by
  rcases le_or_gt R₀ 0 with hR₀ | hR₀
  · have hIco : Ico (0 : ℝ) R₀ = ∅ := Ico_eq_empty (by linarith)
    have hsemp : s = ∅ := eq_empty_of_subset (hIco ▸ hs) rfl
    rw [hsemp]
    exact PaperLib.AbsolutelyMonotoneOn.empty f.evalAt
  · have hsub : s ⊆ Ioo (-R₀) R₀ := fun x hx ↦ ⟨by linarith [(hs hx).1], (hs hx).2⟩
    refine PaperLib.AbsolutelyMonotoneOn.of_contDiffOn_isOpen isOpen_Ioo hsub
      ((OnOpenDisc.analyticOnNhd_evalAt_Ioo hf).contDiffOn isOpen_Ioo.uniqueDiffOn)
      fun n x hx ↦ ?_
    have hx_mem : x ∈ Ico 0 R₀ := hs hx
    have hx_abs : |x| < R₀ := by
      rw [abs_of_nonneg hx_mem.1]
      exact hx_mem.2
    rw [OnOpenDisc.iteratedDeriv_evalAt hf n hx_abs]
    have hnn : HasNonnegCoeffs ((d⁄dX)^[n] f) := hasNonnegCoeffs_iterate_derivative f n
    exact @evalAt_nonneg _ hnn _ (onOpenDisc_iterate_derivative hf n) _ hx_mem.1 hx_mem.2

/-- Every `f : ℝ⟦X⟧` with nonnegative coefficients on the open disc of radius `R₀` defines an
absolutely monotone function `f.evalAt` on `[0, R₀)`. -/
theorem OnOpenDisc.absolutelyMonotoneOn_evalAt_Ico {f : ℝ⟦X⟧} [HasNonnegCoeffs f] {R₀ : ℝ}
    (hf : f.OnOpenDisc R₀) : AbsolutelyMonotoneOn f.evalAt (Ico 0 R₀) :=
  OnOpenDisc.absolutelyMonotoneOn_evalAt_of_subset_Ico hf Subset.rfl

/-- Every `f : ℝ⟦X⟧` with nonnegative coefficients on the open disc of radius `R₀` defines an
absolutely monotone function `f.evalAt` on `(0, R₀)`. -/
theorem OnOpenDisc.absolutelyMonotoneOn_evalAt_Ioo {f : ℝ⟦X⟧} [HasNonnegCoeffs f] {R₀ : ℝ}
    (hf : f.OnOpenDisc R₀) : AbsolutelyMonotoneOn f.evalAt (Ioo 0 R₀) :=
  OnOpenDisc.absolutelyMonotoneOn_evalAt_of_subset_Ico hf Ioo_subset_Ico_self

end PowerSeries

/-! ### Bernstein's Real-Analyticity and Power-Series Representation Theorem -/

namespace AbsolutelyMonotoneOn

/-- The canonical boundary-limit formal power series of a function `U : ℝ → ℝ` on `(0, R)`, with
`n`-th coefficient `sInf (iteratedDeriv n U '' Set.Ioo 0 R) / n!`. When `0 < R` and `U` is
absolutely monotone on `(0, R)`, `sInf (iteratedDeriv n U '' Set.Ioo 0 R)` is the right-hand limit
`lim_{x → 0⁺} U⁽ⁿ⁾(x) ≥ 0` and `originSeries U R` converges to `U` throughout `(0, R)`. -/
noncomputable def originSeries (U : ℝ → ℝ) (R : ℝ) : ℝ⟦X⟧ :=
  _root_.PowerSeries.mk fun n ↦ sInf (_root_.iteratedDeriv n U '' Ioo 0 R) / (n ! : ℝ)

/-- Unfolding characterization of `PaperLib.AbsolutelyMonotoneOn.originSeries`. -/
theorem originSeries_def (U : ℝ → ℝ) (R : ℝ) :
    originSeries U R =
      _root_.PowerSeries.mk fun n ↦ sInf (_root_.iteratedDeriv n U '' Ioo 0 R) / (n ! : ℝ) := by
  rfl

/-- The `n`-th coefficient of `originSeries U R` is `sInf (iteratedDeriv n U '' Ioo 0 R) / n!`. -/
@[simp, grind =]
theorem coeff_originSeries (U : ℝ → ℝ) (R : ℝ) (n : ℕ) :
    _root_.PowerSeries.coeff n (originSeries U R) =
      sInf (_root_.iteratedDeriv n U '' Ioo 0 R) / (n ! : ℝ) := by
  rw [originSeries_def, _root_.PowerSeries.coeff_mk]

/-- The constant coefficient of `originSeries U R` is `sInf (U '' Ioo 0 R)`. -/
@[simp]
theorem constantCoeff_originSeries (U : ℝ → ℝ) (R : ℝ) :
    _root_.PowerSeries.constantCoeff (originSeries U R) = sInf (U '' Ioo 0 R) := by
  simp [originSeries_def]

section Bernstein

variable {U : ℝ → ℝ} {R : ℝ}

/-- For `0 < R` and `U` absolutely monotone on `(0, R)`, the greatest lower bound of
`iteratedDeriv n U` on `(0, R)` is nonnegative. -/
theorem sInf_image_iteratedDeriv_nonneg (hR : 0 < R) (hU : AbsolutelyMonotoneOn U (Ioo 0 R))
    (n : ℕ) : 0 ≤ sInf (_root_.iteratedDeriv n U '' Ioo 0 R) := by
  have hne : (_root_.iteratedDeriv n U '' Ioo 0 R).Nonempty :=
    ⟨_root_.iteratedDeriv n U (R / 2), R / 2, ⟨half_pos hR, half_lt_self hR⟩, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨x, hx, rfl⟩
  exact iteratedDeriv_nonneg_Ioo hU n hx

/-- Every point `x ∈ (0, R)` bounds `sInf (iteratedDeriv n U '' Ioo 0 R)` from above. -/
theorem sInf_image_iteratedDeriv_le (hU : AbsolutelyMonotoneOn U (Ioo 0 R)) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo 0 R) :
    sInf (_root_.iteratedDeriv n U '' Ioo 0 R) ≤ _root_.iteratedDeriv n U x := by
  have hbdd : BddBelow (_root_.iteratedDeriv n U '' Ioo 0 R) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact iteratedDeriv_nonneg_Ioo hU n hy
  exact csInf_le hbdd ⟨x, hx, rfl⟩

/-- As `x → 0⁺`, the `n`-th iterated derivative of an absolutely monotone function `U` on `(0, R)`
(`0 < R`) converges to `sInf (iteratedDeriv n U '' Ioo 0 R)`. -/
theorem tendsto_iteratedDeriv_nhdsGT_zero (hR : 0 < R) (hU : AbsolutelyMonotoneOn U (Ioo 0 R))
    (n : ℕ) :
    Tendsto (_root_.iteratedDeriv n U) (𝓝[>] 0)
      (𝓝 (sInf (_root_.iteratedDeriv n U '' Ioo 0 R))) := by
  let S := _root_.iteratedDeriv n U '' Ioo 0 R
  have hne : S.Nonempty :=
    ⟨_root_.iteratedDeriv n U (R / 2), R / 2, ⟨half_pos hR, half_lt_self hR⟩, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact iteratedDeriv_nonneg_Ioo hU n hy
  have hmono : MonotoneOn (_root_.iteratedDeriv n U) (Ioo 0 R) :=
    monotoneOn_iteratedDeriv_Ioo hU n
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hR] with x hx
    exact hb.trans_le (sInf_image_iteratedDeriv_le hU n hx)
  · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀b⟩ := (csInf_lt_iff hbdd hne).mp hb
    filter_upwards [Ioo_mem_nhdsGT hx₀.1] with x hx
    have hxR : x ∈ Ioo 0 R := ⟨hx.1, hx.2.trans hx₀.2⟩
    exact (hmono hxR hx₀ hx.2.le).trans_lt hx₀b

/-- When `0 < R` and `U` is absolutely monotone on `(0, R)`, `originSeries U R` has nonnegative
coefficients. -/
theorem hasNonnegCoeffs_originSeries (hR : 0 < R) (hU : AbsolutelyMonotoneOn U (Ioo 0 R)) :
    _root_.PowerSeries.HasNonnegCoeffs (originSeries U R) := by
  rw [_root_.PowerSeries.hasNonnegCoeffs_iff]
  intro n
  rw [coeff_originSeries]
  exact div_nonneg (sInf_image_iteratedDeriv_nonneg hR hU n) (Nat.cast_nonneg _)

private lemma taylor_integral_identity_Ioo (hU : AbsolutelyMonotoneOn U (Ioo 0 R)) (n : ℕ)
    {a x : ℝ} (ha0 : 0 < a) (hax : a < x) (hxR : x < R) :
    U x - ∑ k ∈ Finset.range (n + 1), (_root_.iteratedDeriv k U a / (k ! : ℝ)) * (x - a) ^ k =
      ∫ t in a..x, ((x - t) ^ n / (n ! : ℝ)) * _root_.iteratedDeriv (n + 1) U t := by
  have hsub : Icc a x ⊆ Ioo 0 R := fun t ht ↦ ⟨ha0.trans_le ht.1, ht.2.trans_lt hxR⟩
  have huIcc : uIcc a x = Icc a x := uIcc_of_le hax.le
  have hcd : ContDiffOn ℝ (n + 1 : ℕ) U (uIcc a x) :=
    (hU.contDiffOn.mono (huIcc ▸ hsub)).of_le (by exact_mod_cast le_top)
  have hrem := taylor_integral_remainder hcd
  have hwithin : ∀ (k : ℕ) {t : ℝ}, t ∈ Icc a x →
      _root_.iteratedDerivWithin k U (Icc a x) t = _root_.iteratedDeriv k U t := by
    intro k t ht
    have hcat : ContDiffAt ℝ (k : WithTop ℕ∞) U t :=
      (hU.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds (hsub ht))).of_le (by exact_mod_cast le_top)
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hax) hcat ht
  have hlhs : taylorWithinEval U n (uIcc a x) a x =
      ∑ k ∈ Finset.range (n + 1), (_root_.iteratedDeriv k U a / (k ! : ℝ)) * (x - a) ^ k := by
    rw [huIcc, taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hwithin k (left_mem_Icc.mpr hax.le), smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hlhs] at hrem
  rw [hrem]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [huIcc] at ht ⊢
  rw [hwithin (n + 1) ht, smul_eq_mul]

private lemma intervalIntegrable_taylor_kernel (hU : AbsolutelyMonotoneOn U (Ioo 0 R)) (n : ℕ)
    (y : ℝ) {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hbR : b < R) :
    IntervalIntegrable (fun t ↦ ((y - t) ^ n / (n ! : ℝ)) * _root_.iteratedDeriv (n + 1) U t)
      MeasureTheory.volume a b := by
  have hsub : uIcc a b ⊆ Ioo 0 R := by
    rw [uIcc_of_le hab]
    exact fun t ht ↦ ⟨ha0.trans_le ht.1, ht.2.trans_lt hbR⟩
  have hcd_iter : ContDiffOn ℝ ∞ (_root_.iteratedDeriv (n + 1) U) (Ioo 0 R) :=
    (iteratedDeriv hU isOpen_Ioo (n + 1)).contDiffOn
  have hcont : ContinuousOn
      (fun t ↦ ((y - t) ^ n / (n ! : ℝ)) * _root_.iteratedDeriv (n + 1) U t) (uIcc a b) :=
    (((continuousOn_const.sub continuousOn_id).pow n).div_const _).mul
      (hcd_iter.continuousOn.mono hsub)
  exact hcont.intervalIntegrable

private lemma tendsto_taylor_sum_nhdsGT_zero (hR : 0 < R) (hU : AbsolutelyMonotoneOn U (Ioo 0 R))
    (n : ℕ) (x : ℝ) :
    Tendsto
      (fun a ↦ ∑ k ∈ Finset.range (n + 1), (_root_.iteratedDeriv k U a / (k ! : ℝ)) * (x - a) ^ k)
      (𝓝[>] 0)
      (𝓝 (∑ k ∈ Finset.range (n + 1), _root_.PowerSeries.coeff k (originSeries U R) * x ^ k)) := by
  have hterm : ∀ k : ℕ, Tendsto
      (fun a : ℝ ↦ (_root_.iteratedDeriv k U a / (k ! : ℝ)) * (x - a) ^ k)
      (𝓝[>] 0) (𝓝 (_root_.PowerSeries.coeff k (originSeries U R) * x ^ k)) := by
    intro k
    rw [coeff_originSeries]
    have h1 := (tendsto_iteratedDeriv_nhdsGT_zero hR hU k).div_const (k ! : ℝ)
    have h2 : Tendsto (fun a : ℝ ↦ (x - a) ^ k) (𝓝[>] 0) (𝓝 (x ^ k)) := by
      have hsub : Tendsto (fun a : ℝ ↦ x - a) (𝓝 0) (𝓝 (x - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at hsub
      exact (hsub.mono_left nhdsWithin_le_nhds).pow k
    exact h1.mul h2
  induction n with
  | zero =>
    have hfn : (fun a : ℝ ↦ ∑ k ∈ Finset.range (0 + 1),
        (_root_.iteratedDeriv k U a / (k ! : ℝ)) * (x - a) ^ k) =
        fun a : ℝ ↦ (_root_.iteratedDeriv 0 U a / (0 ! : ℝ)) * (x - a) ^ 0 :=
      funext fun _ ↦ Finset.sum_range_one _
    rw [hfn, Finset.sum_range_one]
    exact hterm 0
  | succ m ih =>
    have hfn : (fun a : ℝ ↦ ∑ k ∈ Finset.range (m + 1 + 1),
        (_root_.iteratedDeriv k U a / (k ! : ℝ)) * (x - a) ^ k) =
        fun a : ℝ ↦ (∑ k ∈ Finset.range (m + 1),
          (_root_.iteratedDeriv k U a / (k ! : ℝ)) * (x - a) ^ k) +
          (_root_.iteratedDeriv (m + 1) U a / ((m + 1)! : ℝ)) * (x - a) ^ (m + 1) :=
      funext fun _ ↦ Finset.sum_range_succ _ (m + 1)
    rw [hfn, Finset.sum_range_succ _ (m + 1)]
    exact ih.add (hterm (m + 1))

/-- Every partial sum of `originSeries U R` at `x ∈ (0, R)` is bounded above by `U x`. -/
theorem sum_coeff_originSeries_mul_pow_le (hU : AbsolutelyMonotoneOn U (Ioo 0 R)) (n : ℕ)
    {x : ℝ} (hx : x ∈ Ioo 0 R) :
    ∑ k ∈ Finset.range (n + 1), _root_.PowerSeries.coeff k (originSeries U R) * x ^ k ≤ U x := by
  have hR : 0 < R := hx.1.trans hx.2
  refine le_of_tendsto (tendsto_taylor_sum_nhdsGT_zero hR hU n x) ?_
  filter_upwards [Ioo_mem_nhdsGT hx.1] with a ha
  have hid := taylor_integral_identity_Ioo hU n ha.1 ha.2 hx.2
  have hnn : 0 ≤ ∫ t in a..x, ((x - t) ^ n / (n ! : ℝ)) * _root_.iteratedDeriv (n + 1) U t := by
    refine intervalIntegral.integral_nonneg ha.2.le fun t ht ↦ ?_
    have ht_Ioo : t ∈ Ioo 0 R := ⟨ha.1.trans_le ht.1, ht.2.trans_lt hx.2⟩
    have hxt : 0 ≤ x - t := sub_nonneg.mpr ht.2
    have hd : 0 ≤ _root_.iteratedDeriv (n + 1) U t := iteratedDeriv_nonneg_Ioo hU (n + 1) ht_Ioo
    positivity
  linarith

/-- Quantitative Bernstein–Taylor remainder bound: for `0 < x < r < R`, the `n`-th remainder of
`originSeries U R` at `x` is at most `(x / r) ^ n * U r`. -/
theorem sub_sum_coeff_originSeries_le (hU : AbsolutelyMonotoneOn U (Ioo 0 R)) (n : ℕ)
    {x r : ℝ} (hx0 : 0 < x) (hxr : x < r) (hrR : r < R) :
    U x - ∑ k ∈ Finset.range (n + 1), _root_.PowerSeries.coeff k (originSeries U R) * x ^ k ≤
      (x / r) ^ n * U r := by
  have hr0 : 0 < r := hx0.trans hxr
  have hR : 0 < R := hr0.trans hrR
  have htend : Tendsto
      (fun a ↦ U x - ∑ k ∈ Finset.range (n + 1),
        (_root_.iteratedDeriv k U a / (k ! : ℝ)) * (x - a) ^ k)
      (𝓝[>] 0)
      (𝓝 (U x - ∑ k ∈ Finset.range (n + 1),
        _root_.PowerSeries.coeff k (originSeries U R) * x ^ k)) :=
    tendsto_const_nhds.sub (tendsto_taylor_sum_nhdsGT_zero hR hU n x)
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hx0] with a ha
  rw [taylor_integral_identity_Ioo hU n ha.1 ha.2 (hxr.trans hrR)]
  have hint_ax_x := intervalIntegrable_taylor_kernel hU n x ha.1 ha.2.le (hxr.trans hrR)
  have hint_ax_r := intervalIntegrable_taylor_kernel hU n r ha.1 ha.2.le (hxr.trans hrR)
  have hint_xr_r := intervalIntegrable_taylor_kernel hU n r hx0 hxr.le hrR
  have hpt : ∀ t ∈ Icc a x,
      ((x - t) ^ n / (n ! : ℝ)) * _root_.iteratedDeriv (n + 1) U t ≤
        (x / r) ^ n * (((r - t) ^ n / (n ! : ℝ)) * _root_.iteratedDeriv (n + 1) U t) := by
    intro t ht
    have ht_pos : 0 ≤ t := ha.1.le.trans ht.1
    have hxt : 0 ≤ x - t := sub_nonneg.mpr ht.2
    have hlin : x - t ≤ (x / r) * (r - t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
      nlinarith
    have hpow : (x - t) ^ n ≤ (x / r) ^ n * (r - t) ^ n := by
      calc (x - t) ^ n ≤ ((x / r) * (r - t)) ^ n := pow_le_pow_left₀ hxt hlin n
        _ = (x / r) ^ n * (r - t) ^ n := mul_pow _ _ _
    have hd : 0 ≤ _root_.iteratedDeriv (n + 1) U t :=
      iteratedDeriv_nonneg_Ioo hU (n + 1) ⟨ha.1.trans_le ht.1, ht.2.trans_lt (hxr.trans hrR)⟩
    calc ((x - t) ^ n / (n ! : ℝ)) * _root_.iteratedDeriv (n + 1) U t
        ≤ (((x / r) ^ n * (r - t) ^ n) / (n ! : ℝ)) * _root_.iteratedDeriv (n + 1) U t := by
          gcongr
      _ = (x / r) ^ n * (((r - t) ^ n / (n ! : ℝ)) * _root_.iteratedDeriv (n + 1) U t) := by
          ring
  have hmono_int : ∫ t in a..x, ((x - t) ^ n / (n ! : ℝ)) * _root_.iteratedDeriv (n + 1) U t ≤
      (x / r) ^ n * ∫ t in a..x, ((r - t) ^ n / (n ! : ℝ)) * _root_.iteratedDeriv (n + 1) U t := by
    refine (intervalIntegral.integral_mono_on ha.2.le hint_ax_x
      (hint_ax_r.const_mul ((x / r) ^ n)) hpt).trans_eq ?_
    exact intervalIntegral.integral_const_mul _ _
  have htail_nn : 0 ≤
      ∫ t in x..r, ((r - t) ^ n / (n ! : ℝ)) * _root_.iteratedDeriv (n + 1) U t := by
    refine intervalIntegral.integral_nonneg hxr.le fun t ht ↦ ?_
    have hrt : 0 ≤ r - t := sub_nonneg.mpr ht.2
    have hd : 0 ≤ _root_.iteratedDeriv (n + 1) U t :=
      iteratedDeriv_nonneg_Ioo hU (n + 1) ⟨hx0.trans_le ht.1, ht.2.trans_lt hrR⟩
    positivity
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint_ax_r hint_xr_r).symm
  have har_le_Ur :
      ∫ t in a..r, ((r - t) ^ n / (n ! : ℝ)) * _root_.iteratedDeriv (n + 1) U t ≤ U r := by
    rw [← taylor_integral_identity_Ioo hU n ha.1 (ha.2.trans hxr) hrR]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1),
        (_root_.iteratedDeriv k U a / (k ! : ℝ)) * (r - a) ^ k := by
      refine Finset.sum_nonneg fun k _ ↦ ?_
      have hd : 0 ≤ _root_.iteratedDeriv k U a :=
        iteratedDeriv_nonneg_Ioo hU k ⟨ha.1, ha.2.trans (hxr.trans hrR)⟩
      have hra : 0 ≤ r - a := sub_nonneg.mpr (ha.2.trans hxr).le
      positivity
    linarith
  have hax_le_Ur :
      ∫ t in a..x, ((r - t) ^ n / (n ! : ℝ)) * _root_.iteratedDeriv (n + 1) U t ≤ U r := by
    linarith
  have hxr_nn : 0 ≤ (x / r) ^ n := by positivity
  exact hmono_int.trans (mul_le_mul_of_nonneg_left hax_le_Ur hxr_nn)

/-- **Bernstein's power-series representation theorem**: for any `U : ℝ → ℝ` absolutely monotone on
`(0, R)` and every `x ∈ (0, R)`, the canonical origin series `originSeries U R` sums to `U x`. -/
theorem hasSum_originSeries (hU : AbsolutelyMonotoneOn U (Ioo 0 R)) {x : ℝ} (hx : x ∈ Ioo 0 R) :
    HasSum (fun n ↦ _root_.PowerSeries.coeff n (originSeries U R) * x ^ n) (U x) := by
  have hR : 0 < R := hx.1.trans hx.2
  have hnn_ser : _root_.PowerSeries.HasNonnegCoeffs (originSeries U R) :=
    hasNonnegCoeffs_originSeries hR hU
  have hterm_nn : ∀ n : ℕ, 0 ≤ _root_.PowerSeries.coeff n (originSeries U R) * x ^ n := fun n ↦
    mul_nonneg (hnn_ser.coeff_nonneg n) (pow_nonneg hx.1.le n)
  rw [hasSum_iff_tendsto_nat_of_nonneg hterm_nn, ← tendsto_add_atTop_iff_nat 1]
  set r : ℝ := (x + R) / 2
  have hxr : x < r := by dsimp [r]; linarith [hx.2]
  have hrR : r < R := by dsimp [r]; linarith [hx.2]
  have hr0 : 0 < r := hx.1.trans hxr
  have hq0 : 0 ≤ x / r := div_nonneg hx.1.le hr0.le
  have hq1 : x / r < 1 := (div_lt_one hr0).mpr hxr
  have hpow_zero : Tendsto (fun n : ℕ ↦ (x / r) ^ n * U r) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (U r)
  have hsub_zero : Tendsto
      (fun n : ℕ ↦ U x - ∑ k ∈ Finset.range (n + 1),
        _root_.PowerSeries.coeff k (originSeries U R) * x ^ k)
      atTop (𝓝 0) :=
    squeeze_zero
      (fun n ↦ sub_nonneg.mpr (sum_coeff_originSeries_mul_pow_le hU n hx))
      (fun n ↦ sub_sum_coeff_originSeries_le hU n hx.1 hxr hrR)
      hpow_zero
  have hlim := (tendsto_const_nhds (x := U x)).sub hsub_zero
  simpa only [sub_sub_cancel, sub_zero] using hlim

/-- For `0 < R` and `U` absolutely monotone on `(0, R)`, `originSeries U R` has radius of
convergence at least `ENNReal.ofReal R`. -/
theorem le_radius_originSeries (hR : 0 < R) (hU : AbsolutelyMonotoneOn U (Ioo 0 R)) :
    ENNReal.ofReal R ≤ (originSeries U R).radius := by
  have hnn_ser : _root_.PowerSeries.HasNonnegCoeffs (originSeries U R) :=
    hasNonnegCoeffs_originSeries hR hU
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · exact bot_le
  · have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
    have hr_lt : (r : ℝ) < R := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr
      exact hr
    have hsum := hasSum_originSeries hU (x := (r : ℝ)) ⟨hr_pos, hr_lt⟩
    refine _root_.PowerSeries.le_radius_of_bound (U r) fun n ↦ ?_
    rw [Real.norm_of_nonneg (hnn_ser.coeff_nonneg n)]
    exact hsum.summable.le_tsum n (fun m _ ↦
      mul_nonneg (hnn_ser.coeff_nonneg m) (pow_nonneg hr_pos.le m)) |>.trans_eq hsum.tsum_eq

/-- For any `U` absolutely monotone on `(0, R)`, `originSeries U R` lies on the open disc of radius
`R`. -/
theorem onOpenDisc_originSeries (hU : AbsolutelyMonotoneOn U (Ioo 0 R)) :
    (originSeries U R).OnOpenDisc R := by
  rcases le_or_gt R 0 with hR | hR
  · exact _root_.PowerSeries.onOpenDisc_of_nonpos hR _
  · exact PaperLib.PowerSeries.ofReal_le_radius_iff_onOpenDisc.mp (le_radius_originSeries hR hU)

/-- On `(0, R)`, `(originSeries U R).evalAt` agrees pointwise with `U`. -/
theorem evalAt_originSeries_eq (hU : AbsolutelyMonotoneOn U (Ioo 0 R)) {x : ℝ}
    (hx : x ∈ Ioo 0 R) : (originSeries U R).evalAt x = U x := by
  rw [_root_.PowerSeries.evalAt_def]
  simpa only [smul_eq_mul] using (hasSum_originSeries hU hx).tsum_eq

/-- `(originSeries U R).evalAt` is real-analytic on the symmetric interval `(-R, R)`, providing a
canonical real-analytic extension of `U` from `(0, R)` to `(-R, R)`. -/
theorem analyticOnNhd_evalAt_originSeries (hU : AbsolutelyMonotoneOn U (Ioo 0 R)) :
    AnalyticOnNhd ℝ (originSeries U R).evalAt (Ioo (-R) R) :=
  PaperLib.PowerSeries.OnOpenDisc.analyticOnNhd_evalAt_Ioo (onOpenDisc_originSeries hU)

/-- **Bernstein's real-analyticity theorem**: every function `U : ℝ → ℝ` absolutely monotone on an
open interval `(0, R)` is real-analytic on `(0, R)`. -/
theorem analyticOnNhd_Ioo (hU : AbsolutelyMonotoneOn U (Ioo 0 R)) :
    AnalyticOnNhd ℝ U (Ioo 0 R) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [Ioo_eq_empty (by linarith)]
    exact analyticOnNhd_empty
  · have hsub : Ioo 0 R ⊆ Ioo (-R) R := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    exact ((analyticOnNhd_evalAt_originSeries hU).mono hsub).congr isOpen_Ioo
      fun x hx ↦ evalAt_originSeries_eq hU hx

/-- Uniqueness of the representing power series: if `U` is absolutely monotone on `(0, R)` (`0 < R`)
and `f : ℝ⟦X⟧` lies on the open disc of radius `R` with `f.evalAt x = U x` for all `x ∈ (0, R)`,
then `f = originSeries U R`. -/
theorem eq_originSeries_of_evalAt_eq_on_Ioo (hR : 0 < R) (hU : AbsolutelyMonotoneOn U (Ioo 0 R))
    {f : ℝ⟦X⟧} (hf : f.OnOpenDisc R) (heq : ∀ x ∈ Ioo 0 R, f.evalAt x = U x) :
    f = originSeries U R := by
  ext n
  let F : ℝ → ℝ := f.evalAt
  have hcont_iter : ContinuousAt (_root_.iteratedDeriv n F) (0 : ℝ) := by
    have hcd : ContDiffOn ℝ ∞ (_root_.iteratedDeriv n F) (Ioo (-R) R) := by
      have h0 : ContDiffOn ℝ ∞ F (Ioo (-R) R) :=
        (PaperLib.PowerSeries.OnOpenDisc.analyticOnNhd_evalAt_Ioo hf).contDiffOn
          isOpen_Ioo.uniqueDiffOn
      clear heq hU
      induction n with
      | zero => simpa [F, iteratedDeriv_zero] using h0
      | succ k ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv_of_isOpen isOpen_Ioo (by simp)
    exact hcd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hR⟩)
  have htend_f : Tendsto (_root_.iteratedDeriv n F) (𝓝[>] 0)
      (𝓝 (_root_.iteratedDeriv n F 0)) :=
    hcont_iter.tendsto.mono_left nhdsWithin_le_nhds
  have hev_iter : _root_.iteratedDeriv n F =ᶠ[𝓝[>] 0] _root_.iteratedDeriv n U := by
    filter_upwards [Ioo_mem_nhdsGT hR] with x hx
    have hev_x : F =ᶠ[𝓝 x] U := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using heq y hy
    exact hev_x.iteratedDeriv_eq n
  have htend_U := tendsto_iteratedDeriv_nhdsGT_zero hR hU n
  have hlim_eq : _root_.iteratedDeriv n F 0 =
      sInf (_root_.iteratedDeriv n U '' Ioo 0 R) :=
    tendsto_nhds_unique (htend_f.congr' hev_iter) htend_U
  rw [show _root_.iteratedDeriv n F 0 = (n ! : ℝ) * _root_.PowerSeries.coeff n f from
    PaperLib.PowerSeries.OnOpenDisc.iteratedDeriv_evalAt_zero hf hR n] at hlim_eq
  rw [coeff_originSeries, ← hlim_eq]
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (mul_div_cancel_left₀ (_root_.PowerSeries.coeff n f) hfac).symm

end Bernstein

end AbsolutelyMonotoneOn

/-- **Bernstein's power-series characterization on `(0, R)`**: for `0 < R`, a function `U : ℝ → ℝ`
is absolutely monotone on `(0, R)` if and only if there exists a formal power series `f : ℝ⟦X⟧` with
nonnegative coefficients lying on the open disc of radius `R` such that `f.evalAt x = U x` for all
`x ∈ (0, R)`. -/
theorem absolutelyMonotoneOn_Ioo_iff_exists_powerSeries {U : ℝ → ℝ} {R : ℝ} (hR : 0 < R) :
    AbsolutelyMonotoneOn U (Ioo 0 R) ↔
      ∃ f : ℝ⟦X⟧, _root_.PowerSeries.HasNonnegCoeffs f ∧ f.OnOpenDisc R ∧
        ∀ x ∈ Ioo 0 R, f.evalAt x = U x := by
  refine ⟨fun hU ↦ ⟨AbsolutelyMonotoneOn.originSeries U R,
    AbsolutelyMonotoneOn.hasNonnegCoeffs_originSeries hR hU,
    AbsolutelyMonotoneOn.onOpenDisc_originSeries hU,
    fun x hx ↦ AbsolutelyMonotoneOn.evalAt_originSeries_eq hU hx⟩, ?_⟩
  rintro ⟨f, hf_nn, hf_disc, heq⟩
  exact AbsolutelyMonotoneOn.congr
    (@PaperLib.PowerSeries.OnOpenDisc.absolutelyMonotoneOn_evalAt_Ioo f hf_nn R hf_disc)
    heq isOpen_Ioo.uniqueDiffOn

/-! ### Real-Interval Vivanti–Pringsheim Analytic Continuation -/

namespace PowerSeries

open _root_.PowerSeries

private lemma eqOn_Ioo_of_onOpenDisc_of_eventuallyEq_nhdsGT {f : ℝ⟦X⟧} {t S : ℝ} (ht : 0 < t)
    (htS : t ≤ S) (hf_t : f.OnOpenDisc t) {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g (Ioo 0 S))
    (hev : g =ᶠ[𝓝[>] 0] f.evalAt) :
    ∀ x ∈ Ioo 0 t, g x = f.evalAt x := by
  have hg_t : AnalyticOnNhd ℝ g (Ioo 0 t) := hg.mono (Ioo_subset_Ioo_right htS)
  have hf_an : AnalyticOnNhd ℝ f.evalAt (Ioo 0 t) :=
    (OnOpenDisc.analyticOnNhd_evalAt_Ioo hf_t).mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨W, hW_open, h0W, hW_eq⟩ := mem_nhdsWithin.mp hev
  obtain ⟨ε, hε_pos, hεW⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
  set x₀ : ℝ := min (t / 2) (ε / 2)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos ht) (half_pos hε_pos)
  have hx₀_lt_t : x₀ < t := (min_le_left _ _).trans_lt (half_lt_self ht)
  have hx₀_lt_ε : x₀ < ε := (min_le_right _ _).trans_lt (half_lt_self hε_pos)
  have hev_x₀ : g =ᶠ[𝓝 x₀] f.evalAt := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hx₀_pos, lt_min hx₀_lt_t hx₀_lt_ε⟩] with y hy
    refine hW_eq ⟨hεW ?_, hy.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy.1]
    exact hy.2.trans_le (min_le_right _ _)
  exact hg_t.eqOn_of_preconnected_of_eventuallyEq hf_an isPreconnected_Ioo
    ⟨hx₀_pos, hx₀_lt_t⟩ hev_x₀

private lemma exists_complex_analyticAt_of_real_analyticAt {g : ℝ → ℝ} {r : ℝ}
    (hg_r : AnalyticAt ℝ g r) :
    ∃ (δ : ℝ) (G_loc : ℂ → ℂ), 0 < δ ∧ AnalyticAt ℂ G_loc (r : ℂ) ∧
      ∀ x : ℝ, |x - r| < δ → G_loc (x : ℂ) = (g x : ℂ) := by
  obtain ⟨p, δ₀, hp⟩ := hg_r
  obtain ⟨δ_nn, hδ_nn_pos, hδ_nn_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let δ : ℝ := δ_nn
  have hδ_pos : 0 < δ := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hδ_nn_pos)
  have hδ_ofReal : ENNReal.ofReal δ = (δ_nn : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  let c : ℕ → ℝ := fun n ↦ p n (fun _ ↦ (1 : ℝ))
  let q : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((c n : ℝ) : ℂ)
  have hq_rad : p.radius ≤ q.radius := by
    refine FormalMultilinearSeries.radius_le_of_le fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real]
    simp [c]
  have hδ_le_q : ENNReal.ofReal δ ≤ q.radius :=
    (hδ_ofReal.trans_lt (hδ_nn_lt.trans_le hp.r_le)).le.trans hq_rad
  have hq_pos : 0 < q.radius := (ENNReal.ofReal_pos.mpr hδ_pos).trans_le hδ_le_q
  have hq0 : HasFPowerSeriesOnBall q.sum q 0 (ENNReal.ofReal δ) :=
    (q.hasFPowerSeriesOnBall hq_pos).mono (ENNReal.ofReal_pos.mpr hδ_pos) hδ_le_q
  let G_loc : ℂ → ℂ := fun z ↦ q.sum (z - (r : ℂ))
  have hG_ball : HasFPowerSeriesOnBall G_loc q (r : ℂ) (ENNReal.ofReal δ) := by
    simpa [G_loc] using hq0.comp_sub (r : ℂ)
  refine ⟨δ, G_loc, hδ_pos, hG_ball.analyticAt, fun x hx ↦ ?_⟩
  have hx_eball : x - r ∈ Metric.eball (0 : ℝ) δ₀ := by
    have hx_ball : x - r ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal δ) := by
      rw [Metric.eball_ofReal, Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hx
    exact Metric.eball_subset_eball (hδ_ofReal.trans_lt hδ_nn_lt).le hx_ball
  have hsum_real : HasSum (fun n ↦ c n * (x - r) ^ n) (g x) := by
    have h0 := hp.hasSum hx_eball
    rw [add_sub_cancel] at h0
    refine h0.congr_fun fun n ↦ ?_
    have hsmul : (fun _ : Fin n ↦ x - r) = fun _ : Fin n ↦ (x - r) • (1 : ℝ) := by
      ext
      simp
    rw [hsmul, (p n).map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, c, smul_eq_mul, mul_comm]
  have hq_sum_eq : G_loc (x : ℂ) =
      ∑' n : ℕ, ((c n : ℝ) : ℂ) • ((x : ℂ) - (r : ℂ)) ^ n := by
    change q.sum ((x : ℂ) - (r : ℂ)) = _
    exact FormalMultilinearSeries.ofScalars_sum_eq _ _
  rw [hq_sum_eq, ← hsum_real.tsum_eq, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  simp

/-- **Real-interval Vivanti–Pringsheim continuation theorem** (radius form): if `f : ℝ⟦X⟧` has
nonnegative coefficients and positive convergence radius `0 < f.radius`, and `g : ℝ → ℝ` is
real-analytic on `(0, S)` (`0 < S`) with `g =ᶠ[𝓝[>] 0] f.evalAt`, then
`ENNReal.ofReal S ≤ f.radius`. -/
theorem le_radius_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {S : ℝ} (hS : 0 < S) {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g (Ioo 0 S))
    (hrad : 0 < f.radius) (hev : g =ᶠ[𝓝[>] 0] f.evalAt) :
    ENNReal.ofReal S ≤ f.radius := by
  by_contra hnot
  have hlt : f.radius < ENNReal.ofReal S := lt_of_not_ge hnot
  have hne_top : f.radius ≠ ⊤ := (hlt.trans_le (le_top)).ne
  set r : ℝ := f.radius.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hrad.ne' hne_top
  have hrad_eq : f.radius = ENNReal.ofReal r := (ENNReal.ofReal_toReal hne_top).symm
  have hrS : r < S := (ENNReal.ofReal_lt_ofReal_iff hS).mp (hrad_eq ▸ hlt)
  have hf_r : f.OnOpenDisc r := ofReal_le_radius_iff_onOpenDisc.mp hrad_eq.symm.le
  have heq_r : ∀ x ∈ Ioo 0 r, g x = f.evalAt x :=
    eqOn_Ioo_of_onOpenDisc_of_eventuallyEq_nhdsGT hr_pos hrS.le hf_r hg hev
  obtain ⟨δ, G_loc, hδ_pos, hG_loc_an, hG_loc_real⟩ :=
    exists_complex_analyticAt_of_real_analyticAt (hg r ⟨hr_pos, hrS⟩)
  classical
  let G : ℂ → ℂ := fun z ↦
    if z ∈ Metric.ball (r : ℂ) δ then G_loc z else (f.map (algebraMap ℝ ℂ)).evalAt z
  have hG_an : AnalyticAt ℂ G (r : ℂ) := by
    refine hG_loc_an.congr ?_
    filter_upwards [Metric.ball_mem_nhds (r : ℂ) hδ_pos] with z hz
    dsimp only [G]
    split_ifs
    rfl
  refine not_exists_analyticAt_radius_of_hasNonnegCoeffs hr_pos hrad_eq ⟨G, hG_an, fun x hx ↦ ?_⟩
  dsimp only [G]
  split_ifs with hball
  · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hball
    rw [hG_loc_real x hball, heq_r x hx]
  · rw [evalAt_map_algebraMap, evalAt_complex_ofReal]

/-- **Real-interval Vivanti–Pringsheim continuation theorem** (`OnOpenDisc` form): under the
hypotheses of `le_radius_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo`, `f` lies on the open disc of
radius `S`. -/
theorem onOpenDisc_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {S : ℝ} (hS : 0 < S) {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g (Ioo 0 S))
    (hrad : 0 < f.radius) (hev : g =ᶠ[𝓝[>] 0] f.evalAt) :
    f.OnOpenDisc S :=
  ofReal_le_radius_iff_onOpenDisc.mp
    (le_radius_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo hS hg hrad hev)

/-- **Real-interval Vivanti–Pringsheim continuation theorem** (pointwise evaluation form): if
`f : ℝ⟦X⟧` has nonnegative coefficients, `0 < f.radius`, `g : ℝ → ℝ` is real-analytic on `(0, S)`
(`0 < S`), and `g =ᶠ[𝓝[>] 0] f.evalAt`, then `f.evalAt y = g y` for every `y ∈ (0, S)`. -/
theorem evalAt_eq_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {S : ℝ} (hS : 0 < S) {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g (Ioo 0 S))
    (hrad : 0 < f.radius) (hev : g =ᶠ[𝓝[>] 0] f.evalAt) {y : ℝ} (hy : y ∈ Ioo 0 S) :
    f.evalAt y = g y :=
  (eqOn_Ioo_of_onOpenDisc_of_eventuallyEq_nhdsGT hS le_rfl
    (onOpenDisc_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo hS hg hrad hev) hg hev y hy).symm

/-- Two-sided neighborhood convenience wrapper for
`le_radius_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo` from `g =ᶠ[𝓝 0] f.evalAt`. -/
theorem le_radius_of_hasNonnegCoeffs_of_eventuallyEq_nhds_zero {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {S : ℝ} (hS : 0 < S) {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g (Ioo 0 S))
    (hrad : 0 < f.radius) (hev : g =ᶠ[𝓝 0] f.evalAt) :
    ENNReal.ofReal S ≤ f.radius :=
  le_radius_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo hS hg hrad
    (hev.filter_mono nhdsWithin_le_nhds)

/-- Two-sided neighborhood convenience wrapper for
`onOpenDisc_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo` from `g =ᶠ[𝓝 0] f.evalAt`. -/
theorem onOpenDisc_of_hasNonnegCoeffs_of_eventuallyEq_nhds_zero {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {S : ℝ} (hS : 0 < S) {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g (Ioo 0 S))
    (hrad : 0 < f.radius) (hev : g =ᶠ[𝓝 0] f.evalAt) :
    f.OnOpenDisc S :=
  onOpenDisc_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo hS hg hrad
    (hev.filter_mono nhdsWithin_le_nhds)

/-- Two-sided neighborhood convenience wrapper for
`evalAt_eq_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo` from `g =ᶠ[𝓝 0] f.evalAt`. -/
theorem evalAt_eq_of_hasNonnegCoeffs_of_eventuallyEq_nhds_zero {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {S : ℝ} (hS : 0 < S) {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g (Ioo 0 S))
    (hrad : 0 < f.radius) (hev : g =ᶠ[𝓝 0] f.evalAt) {y : ℝ} (hy : y ∈ Ioo 0 S) :
    f.evalAt y = g y :=
  evalAt_eq_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo hS hg hrad
    (hev.filter_mono nhdsWithin_le_nhds) hy

/-- Combining Bernstein's analyticity theorem with real-interval Vivanti–Pringsheim continuation: if
`f : ℝ⟦X⟧` has nonnegative coefficients, `0 < f.radius`, and agrees along `𝓝[>] 0` with an
absolutely monotone function `U` on `(0, S)` (`0 < S`), then `ENNReal.ofReal S ≤ f.radius`. -/
theorem le_radius_of_hasNonnegCoeffs_of_absolutelyMonotoneOn_Ioo {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    {S : ℝ} (hS : 0 < S) {U : ℝ → ℝ} (hU : AbsolutelyMonotoneOn U (Ioo 0 S))
    (hrad : 0 < f.radius) (hev : U =ᶠ[𝓝[>] 0] f.evalAt) :
    ENNReal.ofReal S ≤ f.radius :=
  le_radius_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo hS
    (PaperLib.AbsolutelyMonotoneOn.analyticOnNhd_Ioo hU) hrad hev

/-- If `f : ℝ⟦X⟧` has nonnegative coefficients, `0 < f.radius`, and agrees along `𝓝[>] 0` with an
absolutely monotone function `U` on `(0, S)` (`0 < S`), then `f` equals `U`'s canonical boundary
series `PaperLib.AbsolutelyMonotoneOn.originSeries U S`. -/
theorem eq_originSeries_of_hasNonnegCoeffs_of_absolutelyMonotoneOn_Ioo {f : ℝ⟦X⟧}
    [HasNonnegCoeffs f] {S : ℝ} (hS : 0 < S) {U : ℝ → ℝ} (hU : AbsolutelyMonotoneOn U (Ioo 0 S))
    (hrad : 0 < f.radius) (hev : U =ᶠ[𝓝[>] 0] f.evalAt) :
    f = PaperLib.AbsolutelyMonotoneOn.originSeries U S :=
  PaperLib.AbsolutelyMonotoneOn.eq_originSeries_of_evalAt_eq_on_Ioo hS hU
    (onOpenDisc_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo hS
      (PaperLib.AbsolutelyMonotoneOn.analyticOnNhd_Ioo hU) hrad hev)
    fun x hx ↦ evalAt_eq_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo (y := x) hS
      (PaperLib.AbsolutelyMonotoneOn.analyticOnNhd_Ioo hU) hrad hev hx

private lemma not_tendsto_factorial_mul_pow_zero {x : ℝ} (hx : x ≠ 0) :
    ¬Tendsto (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n ! : ℝ) * x ^ n) atTop (𝓝 0) := by
  intro htend
  have hnorm : Tendsto (fun n : ℕ ↦ ‖if n = 0 then (0 : ℝ) else (n ! : ℝ) * x ^ n‖)
      atTop (𝓝 0) := by
    simpa using htend.norm
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|x|⁻¹)
  set N : ℕ := max N₀ 1
  have hN_pos : 1 ≤ N := le_max_right _ _
  have hNx : 1 ≤ (N : ℝ) * |x| := by
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    have hgt : |x|⁻¹ < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    exact (inv_lt_iff_one_lt_mul₀ hx_pos).mp hgt |>.le
  have hge : ∀ n ≥ N, (N ! : ℝ) * |x| ^ N ≤ ‖if n = 0 then (0 : ℝ) else (n ! : ℝ) * x ^ n‖ := by
    intro n hn
    have hnorm_fac : ∀ k : ℕ, k ≠ 0 →
        ‖if k = 0 then (0 : ℝ) else (k ! : ℝ) * x ^ k‖ = (k ! : ℝ) * |x| ^ k := by
      intro k hk
      split_ifs with hk0
      · exact absurd hk0 hk
      · have hfn : (0 : ℝ) ≤ (k ! : ℝ) := Nat.cast_nonneg _
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hfn]
    induction n, hn using Nat.le_induction with
    | base =>
      rw [hnorm_fac N (by omega)]
    | succ m hm ih =>
      rw [hnorm_fac m (by omega)] at ih
      rw [hnorm_fac (m + 1) (by omega)]
      have h1x : 1 ≤ ((m + 1 : ℕ) : ℝ) * |x| := by
        have hNm : (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        exact hNx.trans (mul_le_mul_of_nonneg_right hNm (abs_nonneg x))
      calc (N ! : ℝ) * |x| ^ N ≤ (m ! : ℝ) * |x| ^ m := ih
        _ = 1 * ((m ! : ℝ) * |x| ^ m) := (one_mul _).symm
        _ ≤ (((m + 1 : ℕ) : ℝ) * |x|) * ((m ! : ℝ) * |x| ^ m) :=
          mul_le_mul_of_nonneg_right h1x (by positivity)
        _ = ((m + 1)! : ℝ) * |x| ^ (m + 1) := by
          rw [Nat.factorial_succ, pow_succ]
          push_cast
          ring
  have hpos_bound : 0 < (N ! : ℝ) * |x| ^ N := by
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    positivity
  have hlim_ge : (N ! : ℝ) * |x| ^ N ≤ 0 :=
    ge_of_tendsto hnorm (eventually_atTop.mpr ⟨N, hge⟩)
  linarith

/-- Sharpness of `0 < f.radius` in `le_radius_of_hasNonnegCoeffs_of_analyticOnNhd_Ioo`: the formal
factorial series `∑_{n ≥ 1} n! X^n` has nonnegative coefficients and totalized evaluation
`f.evalAt x = 0` at every `x : ℝ` (agreeing everywhere with the entire zero function), yet has
radius of convergence `0`. -/
theorem exists_hasNonnegCoeffs_radius_eq_zero_evalAt_eq_zero :
    ∃ f : ℝ⟦X⟧, HasNonnegCoeffs f ∧ f.radius = 0 ∧ ∀ x : ℝ, f.evalAt x = 0 := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (n ! : ℝ)
  refine ⟨mk a, ?_, ?_, ?_⟩
  · rw [hasNonnegCoeffs_mk_iff]
    intro n
    dsimp [a]
    split_ifs <;> positivity
  · rw [← nonpos_iff_eq_zero]
    refine le_of_not_gt fun hpos ↦ ?_
    obtain ⟨r, hr_pos, hrest⟩ := radius_pos_iff.mp hpos
    rw [isRestricted_iff'] at hrest
    refine not_tendsto_factorial_mul_pow_zero hr_pos.ne' ?_
    refine hrest.congr fun n ↦ ?_
    rw [coeff_mk]
    dsimp [a]
    split_ifs with hn
    · simp
    · have hfn : (0 : ℝ) ≤ (n ! : ℝ) := Nat.cast_nonneg _
      rw [abs_of_nonneg hfn]
  · intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [a]
    · rw [evalAt_def]
      refine tsum_eq_zero_of_not_summable fun hsum ↦ ?_
      refine not_tendsto_factorial_mul_pow_zero hx ?_
      refine hsum.tendsto_atTop_zero.congr fun n ↦ ?_
      rw [coeff_mk, smul_eq_mul]
      dsimp [a]
      split_ifs <;> simp

end PowerSeries

end PaperLib
