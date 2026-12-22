module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.LaplaceTransform.Truncated

/-!
# Müntz–Szász Uniqueness for the Laplace Transform and $L^1(0, 1)$ Completeness

This module establishes the complex-analytic Müntz–Szász uniqueness theorem for unilateral Laplace
transforms and the corresponding completeness of Müntz power systems in $L^1(0, 1)$:

1. **Right-half-plane Blaschke uniqueness** (`Complex.eq_zero_of_rightHalfPlane_of_not_summable`):
   a bounded continuous function on $\{\mathrm{Re}\,z \ge 0\}$ that is holomorphic on
   $\{\mathrm{Re}\,z > 0\}$ and vanishes along an injective positive sequence $(\lambda_k)$ with
   $\sum_k \lambda_k / (1 + \lambda_k^2) = \infty$ vanishes identically on $(0, \infty)$.
2. **Complex Laplace transform regularity** (`LaplaceTransform.norm_laplaceTransform_le`,
   `LaplaceTransform.differentiableOn_laplaceTransform`,
   `LaplaceTransform.continuousOn_laplaceTransform`): for $h \in L^1(0, \infty)$, the canonical
   complex unilateral Laplace transform `LaplaceTransform.laplaceTransform h`
   ($z \mapsto \int_0^\infty e^{-z x} h(x)\,dx$) is bounded, continuous on
   $\{\mathrm{Re}\,z \ge 0\}$, and holomorphic on $\{\mathrm{Re}\,z > 0\}$ as a uniform limit of
   entire truncated integrals.
3. **Laplace uniqueness and $L^1(0, 1)$ Müntz completeness**: combining Blaschke uniqueness with
   full half-line Lerch uniqueness yields almost-everywhere vanishing of $h \in L^1(0, \infty)$
   (and $g \in L^1(0, 1)$ via $t = e^{-x}$) from vanishing along a Müntz sequence, together with
   abscissa-shifted, strictly monotone, and two-function versions, plus positive and sharpness
   witnesses.

## Main declarations

- `Complex.eq_zero_of_rightHalfPlane_of_not_summable`: right-half-plane Blaschke vanishing theorem.
- `Real.not_summable_div_one_add_sq_of_boundedBelow_of_not_summable_inv`: divergence transfer from
  $\sum \lambda_k^{-1} = \infty$ when $\lambda_k \ge \delta > 0$.
- `LaplaceTransform.norm_laplaceTransform_le`,
  `LaplaceTransform.differentiableOn_laplaceTransform`,
  `LaplaceTransform.continuousOn_laplaceTransform`: closed and open right-half-plane regularity for
  `LaplaceTransform.laplaceTransform` on $L^1(0, \infty)$.
- `MeasureTheory.ae_eq_zero_of_laplace_eq_zero_of_integrableOn`: half-line Lerch uniqueness for
  $L^1(0, \infty)$ functions vanishing at all $s > 0$.
- `MeasureTheory.ae_eq_zero_of_laplace_eq_zero_of_not_summable_div_one_add_sq`,
  `MeasureTheory.ae_eq_zero_of_laplace_eq_zero_of_not_summable_inv`: Müntz–Szász uniqueness for
  $L^1(0, \infty)$ Laplace transforms.
- `MeasureTheory.ae_eq_zero_of_integral_Ioo_zero_one_mul_rpow_eq_zero`,
  `MeasureTheory.ae_eq_zero_of_integral_Ioo_zero_one_mul_rpow_eq_zero_of_not_summable_inv`:
  completeness of $\{t^{\lambda_k}\}$ in $L^1(0, 1)$.
- `MeasureTheory.ae_eq_zero_of_laplace_eq_zero_of_gt`,
  `MeasureTheory.ae_eq_zero_of_laplace_eq_zero_of_strictMono_not_summable_inv`,
  `MeasureTheory.ae_eq_of_laplace_eq_of_strictMono_not_summable_inv`: shifted and strictly monotone
  Müntz Laplace uniqueness theorems.
- `MeasureTheory.ae_eq_of_laplace_eq_of_strictMono_not_summable_inv_witness`,
  `MeasureTheory.ae_eq_zero_of_integral_Ioo_zero_one_mul_inv_succ_rpow_eq_zero`,
  `MeasureTheory.exists_integrableOn_laplace_zero_muntz_counterexample`: positive and sharpness
  witnesses.

## References

* Gwo Dong Lin, Xiaoling Dou, *An Identity for Two Integral Transforms Applied to the Uniqueness
  of a Distribution via its Laplace-Stieltjes Transform*, arXiv:2012.00960 (2020) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ComplexOrder

/-! ### Section 1: Right-Half-Plane Blaschke Division Uniqueness -/

namespace Complex

private lemma norm_unit_factor_on_imag {w : ℂ} {c : ℝ} (hc : 0 < c) (hw : w.re = 0) :
    ‖(w + (c : ℂ)) / (w - (c : ℂ))‖ = 1 := by
  have hsq : ‖w + (c : ℂ)‖ ^ 2 = ‖w - (c : ℂ)‖ ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply, hw]
  have hne : ‖w - (c : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    have := congrArg Complex.re h
    simp [hw] at this
    linarith)
  rw [norm_div, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq, div_self hne]

private lemma norm_mul_dslope_disk_le {G G' : ℂ → ℂ} {M c R : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hRc : c < R)
    (hdiff' : DifferentiableOn ℂ G' {w : ℂ | 0 < w.re})
    (hcont' : ContinuousOn G' {w : ℂ | 0 ≤ w.re})
    (hbd : ∀ w : ℂ, 0 ≤ w.re → ‖G w‖ ≤ M)
    (hform : ∀ w : ℂ, w ≠ (c : ℂ) → G' w = (w + (c : ℂ)) / (w - (c : ℂ)) * G w)
    {z : ℂ} (hzpos : 0 < z.re) (hRz : ‖z‖ < R) :
    ‖G' z‖ ≤ (R + c) / (R - c) * M := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ ‖w‖ < R}
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU_open : IsOpen U := hopen.inter (isOpen_lt continuous_norm continuous_const)
  have hU_bdd : Bornology.IsBounded U := (isBounded_ball (x := (0 : ℂ)) (r := R)).subset
    fun w hw ↦ by simpa [Metric.mem_ball, dist_zero_right] using hw.2
  have hU_re : closure U ⊆ {w : ℂ | 0 ≤ w.re} :=
    closure_minimal (fun w hw ↦ hw.1.le) (isClosed_le continuous_const Complex.continuous_re)
  have hU_norm : closure U ⊆ {w : ℂ | ‖w‖ ≤ R} :=
    closure_minimal (fun w hw ↦ hw.2.le) (isClosed_le continuous_norm continuous_const)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd
    ⟨hdiff'.mono fun w hw ↦ hw.1, hcont'.mono hU_re⟩ (fun w hw ↦ ?_)
    (subset_closure ⟨hzpos, hRz⟩)
  have hw_re : 0 ≤ w.re := hU_re hw.1
  have hw_norm : ‖w‖ ≤ R := hU_norm hw.1
  have hw_notU : w ∉ U := by
    have h := hw.2
    rwa [hU_open.interior_eq] at h
  by_cases hre0 : w.re = 0
  · have hwne : w ≠ (c : ℂ) := fun h ↦ by
      have := congrArg Complex.re h
      simp [hre0] at this
      linarith
    rw [hform w hwne, norm_mul, norm_unit_factor_on_imag hc hre0, one_mul]
    exact (hbd w hw_re).trans (le_mul_of_one_le_left hM
      (by rw [one_le_div (sub_pos.mpr hRc)]; linarith))
  · have hwR : ‖w‖ = R := by
      by_contra hneR
      exact hw_notU ⟨lt_of_le_of_ne hw_re (Ne.symm hre0), lt_of_le_of_ne hw_norm hneR⟩
    have hc_norm : ‖(c : ℂ)‖ = c := by simp [abs_of_pos hc]
    have hwne : w ≠ (c : ℂ) := fun h ↦ by rw [h, hc_norm] at hwR; linarith
    rw [hform w hwne, norm_mul, norm_div]
    have hnum : ‖w + (c : ℂ)‖ ≤ R + c := (norm_add_le _ _).trans_eq (by rw [hwR, hc_norm])
    have hden : R - c ≤ ‖w - (c : ℂ)‖ := by
      have := norm_sub_norm_le w (c : ℂ)
      rwa [hwR, hc_norm] at this
    exact mul_le_mul (div_le_div₀ (by linarith) hnum (sub_pos.mpr hRc) hden)
      (hbd w hw_re) (norm_nonneg _) (div_nonneg (by linarith) (sub_pos.mpr hRc).le)

private lemma norm_mul_dslope_le_of_rightHalfPlane {G : ℂ → ℂ} {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (hcont : ContinuousOn G {z : ℂ | 0 ≤ z.re}) (hbd : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ M)
    (hzero : G (c : ℂ) = 0) :
    let G' : ℂ → ℂ := fun z ↦ (z + (c : ℂ)) * dslope G (c : ℂ) z
    DifferentiableOn ℂ G' {z : ℂ | 0 < z.re} ∧ ContinuousOn G' {z : ℂ | 0 ≤ z.re} ∧
    (∀ z : ℂ, 0 ≤ z.re → ‖G' z‖ ≤ M) ∧
    (∀ z : ℂ, z ≠ (c : ℂ) → G' z = (z + (c : ℂ)) / (z - (c : ℂ)) * G z) := by
  intro G'
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff' : DifferentiableOn ℂ G' {z : ℂ | 0 < z.re} :=
    (differentiableOn_id.add (differentiableOn_const _)).mul
      ((Complex.differentiableOn_dslope (hopen.mem_nhds (by simpa using hc))).mpr hdiff)
  have hform : ∀ z : ℂ, z ≠ (c : ℂ) → G' z = (z + (c : ℂ)) / (z - (c : ℂ)) * G z := fun z hz ↦ by
    dsimp only [G']
    rw [dslope_of_ne G hz, slope_def_field, hzero, sub_zero]
    ring
  have hcont' : ContinuousOn G' {z : ℂ | 0 ≤ z.re} := fun z hz ↦ by
    by_cases hzpos : 0 < z.re
    · exact (hdiff'.differentiableAt (hopen.mem_nhds hzpos)).continuousAt.continuousWithinAt
    · have hzne : z ≠ (c : ℂ) := fun h ↦ by rw [h] at hzpos; simp at hzpos; linarith
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (((continuousWithinAt_id.add continuousWithinAt_const).div
          (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr hzne)).mul
          (hcont z hz)) ?_ (hform z hzne)
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzne)] with w hw using hform w hw
  have hbd' : ∀ z : ℂ, 0 ≤ z.re → ‖G' z‖ ≤ M := fun z hz ↦ by
    rcases eq_or_lt_of_le hz with hre0 | hzpos
    · have hzne : z ≠ (c : ℂ) := fun h ↦ by
        have := congrArg Complex.re h
        simp [← hre0] at this
        linarith
      rw [hform z hzne, norm_mul, norm_unit_factor_on_imag hc hre0.symm, one_mul]
      exact hbd z hz
    · have htend : Tendsto (fun R : ℝ ↦ (R + c) / (R - c) * M) atTop (𝓝 M) := by
        have h1 : Tendsto (fun R : ℝ ↦ (1 + c / R) / (1 - c / R)) atTop
            (𝓝 ((1 + 0) / (1 - 0))) :=
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).div
            (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
        rw [add_zero, sub_zero, div_one] at h1
        simpa [one_mul] using (h1.congr' (by
          filter_upwards [eventually_gt_atTop (max c 1)] with R hR
          have hRc : c < R := (le_max_left c 1).trans_lt hR
          field_simp [(hc.trans hRc).ne', (sub_pos.mpr hRc).ne'])).mul tendsto_const_nhds
      refine ge_of_tendsto htend ?_
      filter_upwards [eventually_gt_atTop (max ‖z‖ c)] with R hR
      exact norm_mul_dslope_disk_le hM hc ((le_max_right _ _).trans_lt hR)
        hdiff' hcont' hbd hform hzpos ((le_max_left _ _).trans_lt hR)
  exact ⟨hdiff', hcont', hbd', hform⟩

private lemma norm_le_mul_prod_blaschke_of_rightHalfPlane {G : ℂ → ℂ} {M : ℝ}
    {lam : ℕ → ℝ} (hM : 0 ≤ M) (hinj : Function.Injective lam) (hpos : ∀ k, 0 < lam k)
    (hdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (hcont : ContinuousOn G {z : ℂ | 0 ≤ z.re}) (hbd : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ M)
    (hzero : ∀ k, G (lam k : ℂ) = 0) :
    ∀ N : ℕ, ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H {z : ℂ | 0 < z.re} ∧ ContinuousOn H {z : ℂ | 0 ≤ z.re} ∧
      (∀ z : ℂ, 0 ≤ z.re → ‖H z‖ ≤ M) ∧ (∀ k, N ≤ k → H (lam k : ℂ) = 0) ∧
      (∀ x : ℝ, 0 < x →
        ‖G (x : ℂ)‖ = (∏ k ∈ Finset.range N, |x - lam k| / (x + lam k)) * ‖H (x : ℂ)‖) := by
  intro N
  induction N with
  | zero => exact ⟨G, hdiff, hcont, hbd, fun k _ ↦ hzero k, fun _ _ ↦ by simp⟩
  | succ N ih =>
    obtain ⟨H, hHd, hHc, hHb, hHz, hHp⟩ := ih
    obtain ⟨hd', hc', hb', hf⟩ :=
      norm_mul_dslope_le_of_rightHalfPlane hM (hpos N) hHd hHc hHb (hHz N le_rfl)
    refine ⟨fun z ↦ (z + (lam N : ℂ)) * dslope H (lam N : ℂ) z, hd', hc', hb',
      fun k hk ↦ ?_, fun x hx ↦ ?_⟩
    · have hne : (lam k : ℂ) ≠ (lam N : ℂ) := by
        exact_mod_cast hinj.ne (by omega : k ≠ N)
      rw [hf _ hne, hHz k (Nat.le_of_succ_le hk), mul_zero]
    · rw [hHp x hx, Finset.prod_range_succ, mul_assoc]
      congr 1
      by_cases hxN : x = lam N
      · subst hxN
        simp [hHz N le_rfl]
      · have hne : (x : ℂ) ≠ (lam N : ℂ) := by exact_mod_cast hxN
        have hsum : 0 < x + lam N := by linarith [hpos N]
        rw [hf (x : ℂ) hne, norm_mul, norm_div, ← Complex.ofReal_add, ← Complex.ofReal_sub,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hsum]
        field_simp [hsum.ne', abs_ne_zero.mpr (sub_ne_zero.mpr hxN)]

/-- Right-half-plane Blaschke uniqueness (Müntz–Szász): if `G : ℂ → ℂ` is bounded by `M` and
continuous on the closed right half-plane `{z : ℂ | 0 ≤ z.re}`, holomorphic on the open right
half-plane `{z : ℂ | 0 < z.re}`, and vanishes along an injective positive sequence `lam : ℕ → ℝ`
with `¬ Summable (fun k ↦ lam k / (1 + (lam k) ^ 2))`, then `G (x : ℂ) = 0` for all `x > 0`. -/
theorem eq_zero_of_rightHalfPlane_of_not_summable {G : ℂ → ℂ} {M : ℝ} {lam : ℕ → ℝ}
    (hM : 0 ≤ M) (hinj : Function.Injective lam) (hpos : ∀ k, 0 < lam k)
    (hdiv : ¬ Summable (fun k ↦ lam k / (1 + (lam k) ^ 2)))
    (hdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (hcont : ContinuousOn G {z : ℂ | 0 ≤ z.re})
    (hbd : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ M)
    (hzero : ∀ k, G (lam k : ℂ) = 0)
    {x : ℝ} (hx : 0 < x) : G (x : ℂ) = 0 := by
  let cx : ℝ := 2 * x / (x ^ 2 + 1)
  have hcx : 0 < cx := by positivity
  have hfac (k : ℕ) : (|x - lam k| / (x + lam k)) ^ 2 ≤
      Real.exp (-cx * (lam k / (1 + (lam k) ^ 2))) := by
    have hden : 0 < x + lam k := by linarith [hpos k]
    have h1 : (|x - lam k| / (x + lam k)) ^ 2 = 1 - 4 * x * lam k / (x + lam k) ^ 2 := by
      rw [div_pow, sq_abs]
      field_simp [hden.ne']
      ring
    have h2 : cx * (lam k / (1 + (lam k) ^ 2)) ≤ 4 * x * lam k / (x + lam k) ^ 2 := by
      dsimp only [cx]
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (x + lam k) ^ 2 ≤ 2 * (x ^ 2 + 1) * (1 + (lam k) ^ 2) := by
        nlinarith [sq_nonneg (x - lam k), sq_nonneg (x * lam k)]
      nlinarith [mul_pos hx (hpos k)]
    rw [h1]
    linarith [Real.add_one_le_exp (-cx * (lam k / (1 + (lam k) ^ 2)))]
  have hsq_le (N : ℕ) : ‖G (x : ℂ)‖ ^ 2 ≤
      M ^ 2 * Real.exp (-cx * ∑ k ∈ Finset.range N, lam k / (1 + (lam k) ^ 2)) := by
    obtain ⟨H, _, _, hHb, _, hHp⟩ :=
      norm_le_mul_prod_blaschke_of_rightHalfPlane hM hinj hpos hdiff hcont hbd hzero N
    have hbdN : ‖G (x : ℂ)‖ ≤ M * ∏ k ∈ Finset.range N, |x - lam k| / (x + lam k) := by
      rw [hHp x hx, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hHb (x : ℂ) (by simpa using hx.le))
        (Finset.prod_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (by linarith [hpos k]))
    calc ‖G (x : ℂ)‖ ^ 2 ≤ (M * ∏ k ∈ Finset.range N, |x - lam k| / (x + lam k)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbdN 2
      _ = M ^ 2 * ∏ k ∈ Finset.range N, (|x - lam k| / (x + lam k)) ^ 2 := by
          rw [mul_pow, Finset.prod_pow]
      _ ≤ M ^ 2 * ∏ k ∈ Finset.range N, Real.exp (-cx * (lam k / (1 + (lam k) ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun k _ ↦ hfac k) (sq_nonneg M)
      _ = M ^ 2 * Real.exp (-cx * ∑ k ∈ Finset.range N, lam k / (1 + (lam k) ^ 2)) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
  have htend_sum := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦
    div_nonneg (hpos k).le (by positivity)).mp hdiv
  have htend : Tendsto (fun N : ℕ ↦
      M ^ 2 * Real.exp (-cx * ∑ k ∈ Finset.range N, lam k / (1 + (lam k) ^ 2))) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop hcx htend_sum)).const_mul (M ^ 2)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (ge_of_tendsto htend (Eventually.of_forall hsq_le)) (sq_nonneg _)))

end Complex

/-! ### Section 2: Divergence Transfer for Lower-Bounded Müntz Sequences -/

namespace Real

/-- If `lam : ℕ → ℝ` is bounded below by `δ > 0` and `∑ k, 1 / lam k` diverges, then
`∑ k, lam k / (1 + (lam k) ^ 2)` also diverges. -/
theorem not_summable_div_one_add_sq_of_boundedBelow_of_not_summable_inv
    {lam : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hbd : ∀ k, δ ≤ lam k)
    (hdiv : ¬ Summable (fun k ↦ 1 / lam k)) :
    ¬ Summable (fun k ↦ lam k / (1 + (lam k) ^ 2)) := by
  intro hs
  apply hdiv
  refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg zero_le_one (hδ.trans_le (hbd k)).le)
    (fun k ↦ ?_) (hs.mul_left (1 + 1 / δ ^ 2))
  have hk : 0 < lam k := hδ.trans_le (hbd k)
  have hsq : δ ^ 2 ≤ (lam k) ^ 2 := by nlinarith [hbd k]
  have hle : 1 + (lam k) ^ 2 ≤ (1 + 1 / δ ^ 2) * (lam k) ^ 2 := by
    have h1 : 1 ≤ (1 / δ ^ 2) * (lam k) ^ 2 := by
      rw [one_div, inv_mul_eq_div, one_le_div (sq_pos_of_pos hδ)]
      exact hsq
    linarith
  rw [one_div, mul_div_assoc', le_div_iff₀ (by positivity : 0 < 1 + (lam k) ^ 2),
    inv_mul_eq_div, div_le_iff₀ hk]
  calc 1 + (lam k) ^ 2 ≤ (1 + 1 / δ ^ 2) * (lam k) ^ 2 := hle
    _ = (1 + 1 / δ ^ 2) * lam k * lam k := by ring

end Real

/-! ### Section 3: Complex Unilateral Laplace Transform Regularity and Lerch Uniqueness -/

namespace LaplaceTransform

private lemma integrableOn_cexp_neg_mul_of_integrableOn {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ioi 0)) {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (h x : ℂ)) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (h x : ℂ))
      (volume.restrict (Set.Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable)
  refine hh.norm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hx.le))

/-- Uniform bound on the closed right half-plane `{z : ℂ | 0 ≤ z.re}` for
`LaplaceTransform.laplaceTransform h` when `h ∈ L¹(0, ∞)`. -/
theorem norm_laplaceTransform_le {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ioi 0)) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖laplaceTransform h z‖ ≤ ∫ x in Set.Ioi (0 : ℝ), |h x| := by
  rw [laplaceTransform_def]
  refine norm_integral_le_of_norm_le hh.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hx.le))

private lemma tendsto_setIntegral_Ioi_abs_atTop {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ioi 0)) :
    Tendsto (fun n : ℕ ↦ ∫ x in Set.Ioi (n : ℝ), |h x|) atTop (𝓝 0) := by
  let φ : ℕ → ℝ → ℝ := fun n x ↦ (Set.Ioi (n : ℝ)).indicator (fun y ↦ |h y|) x
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (φ n) (volume.restrict (Set.Ioi 0)) := fun n ↦
    hh.norm.aestronglyMeasurable.indicator measurableSet_Ioi
  have hbound : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Set.Ioi 0), ‖φ n x‖ ≤ |h x| := fun n ↦
    Eventually.of_forall fun x ↦ by
      dsimp only [φ]
      exact (norm_indicator_le_norm_self _ _).trans_eq (by simp [abs_abs])
  have hlim : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), Tendsto (fun n ↦ φ n x) atTop (𝓝 0) := by
    refine Eventually.of_forall fun x ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hxn : x ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    have hnot : x ∉ Set.Ioi (n : ℝ) := not_lt.mpr hxn
    simp [φ, Set.indicator_of_notMem hnot]
  have htend := tendsto_integral_of_dominated_convergence (fun x ↦ |h x|)
    hmeas hh.norm hbound hlim
  simpa using htend.congr fun n ↦ by
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
      max_eq_right (Nat.cast_nonneg n)]

private lemma tendstoUniformlyOn_laplaceTransform {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ioi 0)) :
    TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        ∫ x in (0 : ℝ)..(n : ℝ), Complex.exp (-z * (x : ℂ)) * (h x : ℂ))
      (laplaceTransform h) atTop {z : ℂ | 0 ≤ z.re} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_setIntegral_Ioi_abs_atTop hh).eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_eq_norm, laplaceTransform_def,
    ← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_cexp_neg_mul_of_integrableOn hh hz)
      (Nat.cast_nonneg n), sub_sub_cancel]
  have htail : ‖∫ x in Set.Ioi (n : ℝ), Complex.exp (-z * (x : ℂ)) * (h x : ℂ)‖ ≤
      ∫ x in Set.Ioi (n : ℝ), |h x| := by
    refine norm_integral_le_of_norm_le
      (hh.mono_set (Set.Ioi_subset_Ioi (Nat.cast_nonneg n))).norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : (n : ℝ) < x)
    have hx0 : 0 ≤ x := (Nat.cast_nonneg n).trans hx.le
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hx0))
  exact lt_of_le_of_lt htail hn

private lemma differentiable_truncated_laplaceTransform (h : ℝ → ℝ) (n : ℕ) :
    Differentiable ℂ fun z : ℂ ↦
      ∫ x in (0 : ℝ)..(n : ℝ), Complex.exp (-z * (x : ℂ)) * (h x : ℂ) := by
  have heq : (fun z : ℂ ↦ ∫ x in (0 : ℝ)..(n : ℝ), Complex.exp (-z * (x : ℂ)) * (h x : ℂ)) =
      fun z : ℂ ↦ ∫ x in (0 : ℝ)..(n : ℝ), (h x : ℂ) * Complex.exp (-z * (x : ℂ)) := by
    ext z
    exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [heq]
  exact TauCeti.differentiable_intervalIntegral_mul_cexp_neg_mul

/-- If `h ∈ L¹(0, ∞)`, then `LaplaceTransform.laplaceTransform h` is complex differentiable on
`{z : ℂ | 0 < z.re}`. -/
theorem differentiableOn_laplaceTransform {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioi 0)) :
    DifferentiableOn ℂ (laplaceTransform h) {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub : {z : ℂ | 0 < z.re} ⊆ {z : ℂ | 0 ≤ z.re} := fun _ (hz : 0 < _) ↦ hz.le
  have hloc := ((tendstoUniformlyOn_laplaceTransform hh).mono hsub).tendstoLocallyUniformlyOn
  exact hloc.differentiableOn
    (.of_forall fun n ↦ (differentiable_truncated_laplaceTransform h n).differentiableOn) hopen

/-- If `h ∈ L¹(0, ∞)`, then `LaplaceTransform.laplaceTransform h` is continuous on
`{z : ℂ | 0 ≤ z.re}`. -/
theorem continuousOn_laplaceTransform {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioi 0)) :
    ContinuousOn (laplaceTransform h) {z : ℂ | 0 ≤ z.re} :=
  (tendstoUniformlyOn_laplaceTransform hh).continuousOn
    (.of_forall fun n ↦ (differentiable_truncated_laplaceTransform h n).continuous.continuousOn)

end LaplaceTransform

namespace MeasureTheory

private lemma integrableOn_exp_neg_nat_mul_of_integrableOn {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0)) (c : ℝ) (hc : 0 ≤ c) :
    IntegrableOn (fun x ↦ f x * Real.exp (-(c * x))) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ f x * Real.exp (-(c * x)))
      (volume.restrict (Set.Ioi 0)) :=
    hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  refine hf.norm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith))

private lemma integral_exp_neg_one_comp_exp_eq_zero_of_continuous {w : ℝ → ℝ}
    (hw : IntegrableOn w (Set.Ioi 0))
    (hmom : ∀ n : ℕ, ∫ x in Set.Ioi 0, Real.exp (-((n : ℝ) * x)) * w x = 0)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ∫ x in Set.Ioi 0, ψ (Real.exp (-x)) * w x = 0 := by
  have hpoly : ∀ P : Polynomial ℝ, ∫ x in Set.Ioi 0, P.eval (Real.exp (-x)) * w x = 0 := by
    intro P
    have hsplit : (fun x ↦ P.eval (Real.exp (-x)) * w x) =
        fun x ↦ ∑ n ∈ Finset.range (P.natDegree + 1),
          P.coeff n * (Real.exp (-((n : ℝ) * x)) * w x) := by
      ext x
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← exp_natCast_mul]
      ring_nf
    have hint_term : ∀ n ∈ Finset.range (P.natDegree + 1),
        IntegrableOn (fun x ↦ P.coeff n * (Real.exp (-((n : ℝ) * x)) * w x)) (Set.Ioi 0) := by
      intro n _
      refine ((integrableOn_exp_neg_nat_mul_of_integrableOn hw n
        (Nat.cast_nonneg n)).congr_fun ?_ measurableSet_Ioi).const_mul _
      intro x _
      ring
    rw [hsplit, integral_finsetSum _ hint_term]
    exact Finset.sum_eq_zero fun n _ ↦ by rw [integral_const_mul, hmom n, mul_zero]
  have hwψ : IntegrableOn (fun x ↦ ψ (Real.exp (-x)) * w x) (Set.Ioi 0) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
      hψ.continuousOn
    refine (hw.norm.const_mul (max C 0)).mono'
      (((hψ.comp (by fun_prop)).aestronglyMeasurable).mul hw.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hmem : Real.exp (-x) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hC _ hmem).trans (le_max_left C 0)) (norm_nonneg _)
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let M := (∫ x in Set.Ioi (0 : ℝ), ‖w x‖) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) one_pos
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 ψ hψ.continuousOn
    (ε / M) (div_pos hε hM)
  have hP_int : IntegrableOn (fun x ↦ P.eval (Real.exp (-x)) * w x) (Set.Ioi 0) := by
    have hcontP : Continuous fun u : ℝ ↦ P.eval u := P.continuous
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
      hcontP.continuousOn
    refine (hw.norm.const_mul (max C 0)).mono'
      (((hcontP.comp (by fun_prop)).aestronglyMeasurable).mul hw.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hmem : Real.exp (-x) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hC _ hmem).trans (le_max_left C 0)) (norm_nonneg _)
  have hdiff_eq : (∫ x in Set.Ioi (0 : ℝ), ψ (Real.exp (-x)) * w x) =
      ∫ x in Set.Ioi (0 : ℝ), (ψ (Real.exp (-x)) - P.eval (Real.exp (-x))) * w x := by
    have heq : (fun x ↦ (ψ (Real.exp (-x)) - P.eval (Real.exp (-x))) * w x) =
        fun x ↦ ψ (Real.exp (-x)) * w x - P.eval (Real.exp (-x)) * w x := by
      ext x
      ring
    rw [heq, integral_sub hwψ hP_int, hpoly P, sub_zero]
  rw [hdiff_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hsub_int : IntegrableOn (fun x ↦ (ψ (Real.exp (-x)) - P.eval (Real.exp (-x))) * w x)
      (Set.Ioi 0) :=
    (hwψ.sub hP_int).congr_fun (fun x _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hle : ∫ x in Set.Ioi (0 : ℝ), ‖(ψ (Real.exp (-x)) - P.eval (Real.exp (-x))) * w x‖ ≤
      ∫ x in Set.Ioi (0 : ℝ), (ε / M) * ‖w x‖ := by
    refine integral_mono_ae hsub_int.norm (hw.norm.const_mul (ε / M)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hmem : Real.exp (-x) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    rw [norm_mul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hP _ hmem).le (norm_nonneg _)
  refine hle.trans ?_
  rw [integral_const_mul, div_mul_eq_mul_div, div_le_iff₀ hM]
  nlinarith [le_of_lt hε]

/-- Full half-line Lerch uniqueness for `L¹(0, ∞)` functions: if `f` is integrable on `(0, ∞)`
and `∫ x in Set.Ioi 0, f x * Real.exp (-(s * x)) = 0` for all `s > 0`, then `f =ᵐ[Ioi 0] 0`. -/
theorem ae_eq_zero_of_laplace_eq_zero_of_integrableOn {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0))
    (hlap : ∀ s > (0 : ℝ), ∫ x in Set.Ioi 0, f x * Real.exp (-(s * x)) = 0) :
    f =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
  let w : ℝ → ℝ := fun x ↦ f x * Real.exp (-x)
  have hw_int : IntegrableOn w (Set.Ioi 0) := by
    simpa [w] using integrableOn_exp_neg_nat_mul_of_integrableOn hf 1 zero_le_one
  have hmom : ∀ n : ℕ, ∫ x in Set.Ioi 0, Real.exp (-((n : ℝ) * x)) * w x = 0 := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have heq : (fun x ↦ Real.exp (-((n : ℝ) * x)) * w x) =
        fun x ↦ f x * Real.exp (-(((n : ℝ) + 1) * x)) := by
      ext x
      dsimp only [w]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    rw [heq]
    exact hlap ((n : ℝ) + 1) hpos
  have hIoc : ∀ b : ℝ, 0 < b → ∫ x in Set.Ioc 0 b, w x = 0 := fun b _ ↦ by
    let ψ : ℕ → ℝ → ℝ := fun k u ↦ min 1 (max 0 (((k : ℝ) + 1) * (u - Real.exp (-b)) + 1))
    have hψ_cont : ∀ k, Continuous (ψ k) := fun k ↦ by fun_prop
    have hψ_zero : ∀ k, ∫ x in Set.Ioi (0 : ℝ), ψ k (Real.exp (-x)) * w x = 0 := fun k ↦
      integral_exp_neg_one_comp_exp_eq_zero_of_continuous hw_int hmom (hψ_cont k)
    have hmeas : ∀ k, AEStronglyMeasurable (fun x ↦ ψ k (Real.exp (-x)) * w x)
        (volume.restrict (Set.Ioi 0)) := fun k ↦
      ((hψ_cont k).comp (by fun_prop)).aestronglyMeasurable.mul hw_int.aestronglyMeasurable
    have hbound : ∀ k, ∀ᵐ x ∂volume.restrict (Set.Ioi 0),
        ‖ψ k (Real.exp (-x)) * w x‖ ≤ ‖w x‖ := fun k ↦
      Eventually.of_forall fun x ↦ by
        have h0 : 0 ≤ ψ k (Real.exp (-x)) := le_min zero_le_one (le_max_left 0 _)
        have h1 : ψ k (Real.exp (-x)) ≤ 1 := min_le_left 1 _
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0]
        exact mul_le_of_le_one_left (norm_nonneg _) h1
    have hlim : ∀ᵐ x ∂volume.restrict (Set.Ioi 0),
        Tendsto (fun k ↦ ψ k (Real.exp (-x)) * w x) atTop (𝓝 ((Set.Iic b).indicator w x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rcases le_or_gt x b with hxb | hbx
      · have hexp : 0 ≤ Real.exp (-x) - Real.exp (-b) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hxb))
        have hψ_one : ∀ k : ℕ, ψ k (Real.exp (-x)) = 1 := fun k ↦ by
          have hk : 1 ≤ ((k : ℝ) + 1) * (Real.exp (-x) - Real.exp (-b)) + 1 := by
            linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) hexp]
          simp only [ψ, max_eq_right (zero_le_one.trans hk), min_eq_left hk]
        simp only [hψ_one, one_mul, Set.indicator_of_mem (Set.mem_Iic.mpr hxb), tendsto_const_nhds]
      · have hexp : Real.exp (-x) - Real.exp (-b) < 0 :=
          sub_neg.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hbx))
        have hψ_ev : ∀ᶠ k : ℕ in atTop, ψ k (Real.exp (-x)) * w x = 0 := by
          have h_atBot :
              Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * (Real.exp (-x) - Real.exp (-b)) + 1)
                atTop atBot :=
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const_of_neg
              hexp |>.atBot_add tendsto_const_nhds
          filter_upwards [h_atBot.eventually (eventually_le_atBot 0)] with k hk
          simp only [ψ, max_eq_left hk, min_eq_right zero_le_one, zero_mul]
        rw [Set.indicator_of_notMem (by simp [not_le.mpr hbx])]
        exact tendsto_const_nhds.congr' (hψ_ev.mono fun _ hk ↦ hk.symm)
    have htend := tendsto_integral_of_dominated_convergence (fun x ↦ ‖w x‖)
      hmeas hw_int.norm hbound hlim
    simp only [hψ_zero] at htend
    have hind : (∫ x in Set.Ioi (0 : ℝ), (Set.Iic b).indicator w x) = ∫ x in Set.Ioc 0 b, w x := by
      rw [setIntegral_indicator measurableSet_Iic, Set.inter_comm, Set.Iic_inter_Ioi]
    rw [hind] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), w x = 0 := by simpa [w] using hlap 1 one_pos
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  have hw_μ : Integrable w μ := hw_int
  have hIic : ∀ b : ℝ, ∫ x in Set.Iic b, w x ∂μ = 0 := fun b ↦ by
    rw [Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    rcases le_or_gt b 0 with hb | hb
    · rw [Set.Ioc_eq_empty (not_lt.mpr hb), Measure.restrict_empty, integral_zero_measure]
    · exact hIoc b hb
  have h_all : ∀ s : Set ℝ, MeasurableSet s → ∫ x in s, w x ∂μ = 0 := by
    intro s hs
    have hgen : (inferInstance : MeasurableSpace ℝ) =
        MeasurableSpace.generateFrom (Set.range Set.Iic) :=
      (BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iic (α := ℝ))
    refine MeasurableSpace.induction_on_inter hgen isPiSystem_Iic
      (C := fun t _ ↦ ∫ x in t, w x ∂μ = 0) ?_ ?_ ?_ ?_ s hs
    · simp
    · rintro _ ⟨b, rfl⟩
      exact hIic b
    · intro t ht h_int_t
      have hsum := integral_add_compl ht hw_μ
      rw [h_int_t, zero_add, hIoi] at hsum
      exact hsum
    · intro g hg_disj hg_meas hg_zero
      rw [integral_iUnion hg_meas hg_disj hw_μ.integrableOn]
      simp [hg_zero]
  have hw_ae := hw_μ.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ h_all s hs
  refine hw_ae.mono fun x hx ↦ ?_
  dsimp only [w, Pi.zero_apply] at hx ⊢
  exact (mul_eq_zero.mp hx).resolve_right (Real.exp_pos _).ne'

/-! ### Section 4: Müntz Laplace Uniqueness and $L^1(0, 1)$ Completeness -/

/-- **Müntz–Szász uniqueness for Laplace transforms (full condition):** if `h ∈ L¹(0, ∞)` has
vanishing Laplace transform along an injective positive sequence `lam : ℕ → ℝ` with
`∑ k, lam k / (1 + (lam k) ^ 2) = ∞`, then `h = 0` almost everywhere on `(0, ∞)`. -/
theorem ae_eq_zero_of_laplace_eq_zero_of_not_summable_div_one_add_sq
    {h : ℝ → ℝ} {lam : ℕ → ℝ}
    (hh : IntegrableOn h (Set.Ioi 0)) (hinj : Function.Injective lam)
    (hpos : ∀ k, 0 < lam k)
    (hdiv : ¬ Summable (fun k ↦ lam k / (1 + (lam k) ^ 2)))
    (hlap : ∀ k, ∫ x in Set.Ioi 0, h x * Real.exp (-(lam k * x)) = 0) :
    h =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
  have hall : ∀ s > (0 : ℝ), ∫ x in Set.Ioi 0, h x * Real.exp (-(s * x)) = 0 := fun s hs ↦ by
    have hM : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), |h x| := integral_nonneg fun _ ↦ abs_nonneg _
    have hreal_lap (r : ℝ) :
        LaplaceTransform.realLaplaceTransform h r =
          ∫ x in Set.Ioi (0 : ℝ), h x * Real.exp (-(r * x)) := by
      rw [LaplaceTransform.realLaplaceTransform_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [neg_mul, mul_comm]
    have hzero : ∀ k, LaplaceTransform.laplaceTransform h (lam k : ℂ) = 0 := fun k ↦ by
      rw [LaplaceTransform.laplaceTransform_ofReal, hreal_lap, hlap k, Complex.ofReal_zero]
    have hG := Complex.eq_zero_of_rightHalfPlane_of_not_summable hM hinj hpos hdiv
      (LaplaceTransform.differentiableOn_laplaceTransform hh)
      (LaplaceTransform.continuousOn_laplaceTransform hh)
      (fun _ hz ↦ LaplaceTransform.norm_laplaceTransform_le hh hz) hzero hs
    rw [LaplaceTransform.laplaceTransform_ofReal, hreal_lap, Complex.ofReal_eq_zero] at hG
    exact hG
  exact ae_eq_zero_of_laplace_eq_zero_of_integrableOn hh hall

/-- **Müntz–Szász uniqueness for Laplace transforms (reciprocal condition):** if `h ∈ L¹(0, ∞)`
has vanishing Laplace transform along an injective sequence `lam : ℕ → ℝ` bounded below by
`δ > 0` with `∑ k, 1 / lam k = ∞`, then `h = 0` almost everywhere on `(0, ∞)`. -/
theorem ae_eq_zero_of_laplace_eq_zero_of_not_summable_inv
    {h : ℝ → ℝ} {lam : ℕ → ℝ} {δ : ℝ}
    (hh : IntegrableOn h (Set.Ioi 0)) (hinj : Function.Injective lam)
    (hδ : 0 < δ) (hbd : ∀ k, δ ≤ lam k)
    (hdiv : ¬ Summable (fun k ↦ 1 / lam k))
    (hlap : ∀ k, ∫ x in Set.Ioi 0, h x * Real.exp (-(lam k * x)) = 0) :
    h =ᵐ[volume.restrict (Set.Ioi 0)] 0 :=
  ae_eq_zero_of_laplace_eq_zero_of_not_summable_div_one_add_sq hh hinj
    (fun k ↦ hδ.trans_le (hbd k))
    (Real.not_summable_div_one_add_sq_of_boundedBelow_of_not_summable_inv hδ hbd hdiv) hlap

private lemma exp_neg_image_Ioi : (fun x : ℝ ↦ Real.exp (-x)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  refine ⟨fun ⟨x, hx, htx⟩ ↦ ?_, fun ⟨ht0, ht1⟩ ↦ ?_⟩
  · subst htx
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
  · refine ⟨-Real.log t, neg_pos.mpr (Real.log_neg ht0 ht1), ?_⟩
    rw [neg_neg, Real.exp_log ht0]

private lemma exp_neg_hasDerivWithinAt (x : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-x)) (Set.Ioi 0) x := by
  simpa using (hasDerivAt_neg x).exp.hasDerivWithinAt

private lemma exp_neg_injOn : Set.InjOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) :=
  fun _ _ _ _ h ↦ neg_inj.mp (Real.exp_injective h)

/-- **Completeness of Müntz powers in $L^1(0, 1)$ (full condition):** if `g ∈ L¹(0, 1)` satisfies
`∫ t in Set.Ioo 0 1, t ^ (lam k) * g t = 0` for an injective positive sequence `lam : ℕ → ℝ`
with `∑ k, lam k / (1 + (lam k) ^ 2) = ∞`, then `g = 0` almost everywhere on `(0, 1)`. -/
theorem ae_eq_zero_of_integral_Ioo_zero_one_mul_rpow_eq_zero
    {g : ℝ → ℝ} {lam : ℕ → ℝ}
    (hg : IntegrableOn g (Set.Ioo 0 1)) (hinj : Function.Injective lam)
    (hpos : ∀ k, 0 < lam k)
    (hdiv : ¬ Summable (fun k ↦ lam k / (1 + (lam k) ^ 2)))
    (hint : ∀ k, ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (lam k) * g t = 0) :
    g =ᵐ[volume.restrict (Set.Ioo 0 1)] 0 := by
  let h : ℝ → ℝ := fun x ↦ Real.exp (-x) * g (Real.exp (-x))
  have habs_deriv (x : ℝ) : |-Real.exp (-x)| = Real.exp (-x) := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
  have hh_int : IntegrableOn h (Set.Ioi 0) := by
    have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun x _ ↦ exp_neg_hasDerivWithinAt x) exp_neg_injOn g).mp
      (by rwa [exp_neg_image_Ioi])
    simpa [h, habs_deriv, smul_eq_mul] using hcov
  have hlap : ∀ k, ∫ x in Set.Ioi 0, h x * Real.exp (-(lam k * x)) = 0 := fun k ↦ by
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ ↦ exp_neg_hasDerivWithinAt x) exp_neg_injOn (fun t ↦ t ^ (lam k) * g t)
    rw [exp_neg_image_Ioi, hint k] at hcov
    have hcongr : (∫ x in Set.Ioi (0 : ℝ), h x * Real.exp (-(lam k * x))) =
        ∫ x in Set.Ioi (0 : ℝ),
          |-Real.exp (-x)| • ((Real.exp (-x)) ^ lam k * g (Real.exp (-x))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [habs_deriv, smul_eq_mul, ← Real.exp_mul]
      dsimp only [h]
      ring_nf
    rw [hcongr, ← hcov]
  have hh_ae := ae_eq_zero_of_laplace_eq_zero_of_not_summable_div_one_add_sq hh_int hinj hpos hdiv
    hlap
  have hnorm_zero : ∫ t in Set.Ioo (0 : ℝ) 1, |g t| = 0 := by
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ ↦ exp_neg_hasDerivWithinAt x) exp_neg_injOn (fun t ↦ |g t|)
    rw [exp_neg_image_Ioi] at hcov
    rw [hcov]
    have heq_abs : (fun x ↦ |-Real.exp (-x)| • |g (Real.exp (-x))|) = fun x ↦ |h x| := by
      ext x
      rw [habs_deriv, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [heq_abs]
    exact integral_eq_zero_of_ae (hh_ae.mono fun x hx ↦ by simp [hx])
  have hg_abs_ae : (fun t ↦ |g t|) =ᵐ[volume.restrict (Set.Ioo 0 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _) hg.abs).mp
      hnorm_zero
  exact hg_abs_ae.mono fun t ht ↦ abs_eq_zero.mp ht

/-- **Completeness of Müntz powers in $L^1(0, 1)$ (reciprocal condition):** if `g ∈ L¹(0, 1)`
satisfies `∫ t in Set.Ioo 0 1, t ^ (lam k) * g t = 0` for an injective sequence `lam : ℕ → ℝ`
bounded below by `δ > 0` with `∑ k, 1 / lam k = ∞`, then `g = 0` almost everywhere on `(0, 1)`.
-/
theorem ae_eq_zero_of_integral_Ioo_zero_one_mul_rpow_eq_zero_of_not_summable_inv
    {g : ℝ → ℝ} {lam : ℕ → ℝ} {δ : ℝ}
    (hg : IntegrableOn g (Set.Ioo 0 1)) (hinj : Function.Injective lam)
    (hδ : 0 < δ) (hbd : ∀ k, δ ≤ lam k)
    (hdiv : ¬ Summable (fun k ↦ 1 / lam k))
    (hint : ∀ k, ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (lam k) * g t = 0) :
    g =ᵐ[volume.restrict (Set.Ioo 0 1)] 0 :=
  ae_eq_zero_of_integral_Ioo_zero_one_mul_rpow_eq_zero hg hinj
    (fun k ↦ hδ.trans_le (hbd k))
    (Real.not_summable_div_one_add_sq_of_boundedBelow_of_not_summable_inv hδ hbd hdiv) hint

/-- Abscissa-shifted half-line Laplace uniqueness: if `x ↦ f x * Real.exp (-(s * x))` is
integrable on `(0, ∞)` and has zero integral for all `s > a`, then `f = 0` almost everywhere on
`(0, ∞)`. -/
theorem ae_eq_zero_of_laplace_eq_zero_of_gt {f : ℝ → ℝ} {a : ℝ}
    (hf_int : ∀ s > a, IntegrableOn (fun x ↦ f x * Real.exp (-(s * x))) (Set.Ioi 0))
    (hf_lap : ∀ s > a, ∫ x in Set.Ioi 0, f x * Real.exp (-(s * x)) = 0) :
    f =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
  let h : ℝ → ℝ := fun x ↦ f x * Real.exp (-((a + 1) * x))
  have hh_int : IntegrableOn h (Set.Ioi 0) := hf_int (a + 1) (by linarith)
  have hh_lap : ∀ s > (0 : ℝ), ∫ x in Set.Ioi 0, h x * Real.exp (-(s * x)) = 0 := fun s hs ↦ by
    have heq : (fun x ↦ h x * Real.exp (-(s * x))) =
        fun x ↦ f x * Real.exp (-((s + (a + 1)) * x)) := by
      ext x
      dsimp only [h]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [heq]
    exact hf_lap (s + (a + 1)) (by linarith)
  have hh_ae := ae_eq_zero_of_laplace_eq_zero_of_integrableOn hh_int hh_lap
  refine hh_ae.mono fun x hx ↦ ?_
  dsimp only [h, Pi.zero_apply] at hx ⊢
  exact (mul_eq_zero.mp hx).resolve_right (Real.exp_pos _).ne'

/-- **Müntz–Szász Laplace uniqueness along strictly increasing sequences:** if `n : ℕ → ℝ` is
strictly increasing with `0 < n 0` and `∑ j, 1 / n j = ∞`, and `f : ℝ → ℝ` has integrable
Laplace modes at all `n j` with `∫ x in Set.Ioi 0, f x * Real.exp (-(n j * x)) = 0`, then
`f = 0` almost everywhere on `(0, ∞)`. -/
theorem ae_eq_zero_of_laplace_eq_zero_of_strictMono_not_summable_inv
    {f : ℝ → ℝ} {n : ℕ → ℝ}
    (hn_mono : StrictMono n) (hn0 : 0 < n 0)
    (hdiv : ¬ Summable (fun j ↦ 1 / n j))
    (hf_int : ∀ j, IntegrableOn (fun x ↦ f x * Real.exp (-(n j * x))) (Set.Ioi 0))
    (hf_lap : ∀ j, ∫ x in Set.Ioi 0, f x * Real.exp (-(n j * x)) = 0) :
    f =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
  let h : ℝ → ℝ := fun x ↦ f x * Real.exp (-(n 0 * x))
  let lam : ℕ → ℝ := fun j ↦ n (j + 1) - n 0
  have hδ : 0 < n 1 - n 0 := sub_pos.mpr (hn_mono Nat.zero_lt_one)
  have hinj : Function.Injective lam := fun a b hab ↦
    Nat.succ_injective (hn_mono.injective (sub_left_inj.mp hab))
  have hbd : ∀ j, n 1 - n 0 ≤ lam j := fun j ↦
    sub_le_sub_right (hn_mono.monotone (Nat.succ_le_succ (Nat.zero_le j))) (n 0)
  have hdiv_lam : ¬ Summable (fun j ↦ 1 / lam j) := by
    intro hs
    apply hdiv
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hs
    · exact div_nonneg zero_le_one (hn0.trans (hn_mono (Nat.succ_pos j))).le
    · have hj_pos : 0 < lam j := hδ.trans_le (hbd j)
      exact one_div_le_one_div_of_le hj_pos (sub_le_self _ hn0.le)
  have hh_lap : ∀ j, ∫ x in Set.Ioi 0, h x * Real.exp (-(lam j * x)) = 0 := fun j ↦ by
    have heq : (fun x ↦ h x * Real.exp (-(lam j * x))) =
        fun x ↦ f x * Real.exp (-(n (j + 1) * x)) := by
      ext x
      dsimp only [h, lam]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [heq]
    exact hf_lap (j + 1)
  have hh_ae := ae_eq_zero_of_laplace_eq_zero_of_not_summable_inv (hf_int 0) hinj hδ hbd
    hdiv_lam hh_lap
  refine hh_ae.mono fun x hx ↦ ?_
  dsimp only [h, Pi.zero_apply] at hx ⊢
  exact (mul_eq_zero.mp hx).resolve_right (Real.exp_pos _).ne'

/-- **Two-function Müntz–Szász Laplace uniqueness:** if `n : ℕ → ℝ` is strictly increasing with
`0 < n 0` and `∑ j, 1 / n j = ∞`, and `f, g : ℝ → ℝ` have integrable Laplace modes with equal
integrals at all `n j`, then `f = g` almost everywhere on `(0, ∞)`. -/
theorem ae_eq_of_laplace_eq_of_strictMono_not_summable_inv
    {f g : ℝ → ℝ} {n : ℕ → ℝ}
    (hn_mono : StrictMono n) (hn0 : 0 < n 0)
    (hdiv : ¬ Summable (fun j ↦ 1 / n j))
    (hf_int : ∀ j, IntegrableOn (fun x ↦ f x * Real.exp (-(n j * x))) (Set.Ioi 0))
    (hg_int : ∀ j, IntegrableOn (fun x ↦ g x * Real.exp (-(n j * x))) (Set.Ioi 0))
    (heq : ∀ j, ∫ x in Set.Ioi 0, f x * Real.exp (-(n j * x)) =
      ∫ x in Set.Ioi 0, g x * Real.exp (-(n j * x))) :
    f =ᵐ[volume.restrict (Set.Ioi 0)] g := by
  have hsub_int : ∀ j, IntegrableOn (fun x ↦ (f - g) x * Real.exp (-(n j * x))) (Set.Ioi 0) :=
    fun j ↦ ((hf_int j).sub (hg_int j)).congr_fun (fun x _ ↦ by simp [sub_mul]) measurableSet_Ioi
  have hsub_lap : ∀ j, ∫ x in Set.Ioi 0, (f - g) x * Real.exp (-(n j * x)) = 0 := fun j ↦ by
    have hpt : (fun x ↦ (f - g) x * Real.exp (-(n j * x))) =
        fun x ↦ f x * Real.exp (-(n j * x)) - g x * Real.exp (-(n j * x)) := by
      ext x
      simp [sub_mul]
    rw [hpt, integral_sub (hf_int j) (hg_int j), heq j, sub_self]
  exact (ae_eq_zero_of_laplace_eq_zero_of_strictMono_not_summable_inv hn_mono hn0 hdiv hsub_int
    hsub_lap).mono fun x hx ↦ sub_eq_zero.mp hx

/-! ### Section 5: Positive and Sharpness Witnesses -/

/-- Positive non-vacuity witness: `f x = Real.exp (-x)` along the harmonic Müntz sequence
`n j = (j : ℝ) + 1` satisfies all hypotheses of
`ae_eq_of_laplace_eq_of_strictMono_not_summable_inv` with non-vanishing moments `(j + 2)⁻¹` and
`¬ f =ᵐ[volume.restrict (Set.Ioi 0)] 0`. -/
theorem ae_eq_of_laplace_eq_of_strictMono_not_summable_inv_witness :
    let f : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let n : ℕ → ℝ := fun j ↦ (j : ℝ) + 1
    StrictMono n ∧ 0 < n 0 ∧ ¬ Summable (fun j ↦ 1 / n j) ∧
      (∀ j, IntegrableOn (fun x ↦ f x * Real.exp (-(n j * x))) (Set.Ioi 0)) ∧
      (∀ j, ∫ x in Set.Ioi 0, f x * Real.exp (-(n j * x)) = ((j : ℝ) + 2)⁻¹) ∧
      ¬ f =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
  intro f n
  have hmode (j : ℕ) : (fun x ↦ f x * Real.exp (-(n j * x))) =
      fun x ↦ Real.exp (-((j : ℝ) + 2) * x) := by
    ext x
    dsimp only [f, n]
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨fun a b hab ↦ by simpa [n] using hab, by simp [n], ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · have h := (summable_nat_add_iff 1 (f := fun j : ℕ ↦ ((j : ℝ))⁻¹)).not.mpr
      Real.not_summable_natCast_inv
    simpa [n, one_div] using h
  · rw [hmode j]
    exact exp_neg_integrableOn_Ioi 0 (by positivity)
  · rw [hmode j]
    have ha : -((j : ℝ) + 2) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [integral_exp_mul_Ioi ha 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp
  · intro h0
    have hpt := Measure.eqOn_open_of_ae_eq h0 isOpen_Ioi (by fun_prop) continuousOn_const
      (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one)
    exact (Real.exp_pos (-1)).ne' hpt

/-- Positive witness for the full Müntz condition without positive lower bound: the
zero-accumulating exponents `lam k = ((k : ℝ) + 1)⁻¹` satisfy
`∑ k, lam k / (1 + (lam k) ^ 2) = ∞`, so any `g ∈ L¹(0, 1)` orthogonal to `{t ^ ((k + 1)⁻¹)}`
vanishes a.e. on `(0, 1)`. -/
theorem ae_eq_zero_of_integral_Ioo_zero_one_mul_inv_succ_rpow_eq_zero {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioo 0 1))
    (hint : ∀ k : ℕ, ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (((k : ℝ) + 1)⁻¹) * g t = 0) :
    g =ᵐ[volume.restrict (Set.Ioo 0 1)] 0 := by
  let lam : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hinj : Function.Injective lam := fun a b hab ↦
    Nat.cast_injective (add_right_cancel (inv_injective hab))
  have hpos : ∀ k, 0 < lam k := fun k ↦ inv_pos.mpr (by positivity)
  have hdiv : ¬ Summable (fun k ↦ lam k / (1 + (lam k) ^ 2)) := by
    intro hs
    have hharm : ¬ Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * ((k : ℝ) + 1)⁻¹) := by
      intro h
      have h' := h.mul_left 2
      simp_rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul] at h'
      exact ((summable_nat_add_iff 1 (f := fun k : ℕ ↦ ((k : ℝ))⁻¹)).not.mpr
        Real.not_summable_natCast_inv) (by simpa using h')
    apply hharm
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hs
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlam_le : lam k ≤ 1 := inv_le_one_of_one_le₀ hk1
    have hden : 1 + (lam k) ^ 2 ≤ 2 := by nlinarith [hpos k, hlam_le]
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (hpos k).le (by positivity) hden
  exact ae_eq_zero_of_integral_Ioo_zero_one_mul_rpow_eq_zero hg hinj hpos hdiv hint

/-- Sharpness counterexample: the Müntz divergence hypothesis cannot be dropped. Along the lacunary
sequence `lam k = 2 ^ (k + 1) - 1` (which satisfies `StrictMono lam`, `1 ≤ lam k`, and
`Summable (fun k ↦ 1 / lam k)`), there exists `h ∈ L¹(0, ∞)` whose Laplace transform vanishes at
every `lam k`, yet `¬ h =ᵐ[volume.restrict (Set.Ioi 0)] 0`. -/
theorem exists_integrableOn_laplace_zero_muntz_counterexample :
    let lam : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (k + 1) - 1
    StrictMono lam ∧ 0 < lam 0 ∧ (∀ k, 1 ≤ lam k) ∧ Summable (fun k ↦ 1 / lam k) ∧
      ∃ h : ℝ → ℝ, IntegrableOn h (Set.Ioi 0) ∧
        (∀ k : ℕ, ∫ x in Set.Ioi 0, h x * Real.exp (-(lam k * x)) = 0) ∧
        ¬ h =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
  intro lam
  have hmono : StrictMono lam := fun a b hab ↦ by
    dsimp only [lam]
    exact sub_lt_sub_right (pow_lt_pow_right₀ (by norm_num) (Nat.succ_lt_succ hab)) 1
  have hlam0 : 0 < lam 0 := by simp [lam]
  have hbd : ∀ k, 1 ≤ lam k := fun k ↦ by
    have := hmono.monotone (Nat.zero_le k)
    have : lam 0 = 1 := by simp [lam]; norm_num
    linarith
  have hsum : Summable (fun k ↦ 1 / lam k) := by
    refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg zero_le_one (by linarith [hbd k]))
      (fun k ↦ ?_) (summable_geometric_two)
    dsimp only [lam]
    rw [one_div, one_div]
    have h2k : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) - 1 := by
      rw [pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
    simpa [inv_pow] using inv_anti₀ (by positivity) h2k
  let θ (t : ℝ) : ℝ := 2 * Real.pi * Real.log t / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  have hs_meas : AEStronglyMeasurable (fun t ↦ Real.sin (θ t)) (volume.restrict (Set.Ioi 0)) :=
    (Real.continuous_sin.measurable.comp
      ((measurable_const.mul Real.measurable_log).div_const _)).aestronglyMeasurable
  have hc_meas : AEStronglyMeasurable (fun t ↦ Real.cos (θ t)) (volume.restrict (Set.Ioi 0)) :=
    (Real.continuous_cos.measurable.comp
      ((measurable_const.mul Real.measurable_log).div_const _)).aestronglyMeasurable
  have hs_int : IntegrableOn (fun u ↦ Real.exp (-u) * Real.sin (θ u)) (Set.Ioi 0) :=
    hexp1.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hs_meas)
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _))
  have hc_int : IntegrableOn (fun u ↦ Real.exp (-u) * Real.cos (θ u)) (Set.Ioi 0) :=
    hexp1.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hc_meas)
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
  let Is := ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * Real.sin (θ u)
  let Ic := ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * Real.cos (θ u)
  have hbuild : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → a * Is + b * Ic = 0 →
      ∃ h : ℝ → ℝ, IntegrableOn h (Set.Ioi 0) ∧
        (∀ k : ℕ, ∫ x in Set.Ioi 0, h x * Real.exp (-(lam k * x)) = 0) ∧
        ¬ h =ᵐ[volume.restrict (Set.Ioi 0)] 0 := fun a b hab horth ↦ by
    let h (t : ℝ) : ℝ := Real.exp (-t) * (a * Real.sin (θ t) + b * Real.cos (θ t))
    have hh_int : IntegrableOn h (Set.Ioi 0) := by
      have heq : h = fun t ↦ a * (Real.exp (-t) * Real.sin (θ t)) +
          b * (Real.exp (-t) * Real.cos (θ t)) := by
        ext t
        dsimp only [h]
        ring
      rw [heq]
      exact (hs_int.const_mul a).add (hc_int.const_mul b)
    refine ⟨h, hh_int, fun k ↦ ?_, fun h0 ↦ ?_⟩
    · have h2k : 0 < (2 : ℝ) ^ (k + 1) := by positivity
      have hcomp := integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ Real.exp (-u) *
          (a * Real.sin (θ (((2 : ℝ) ^ (k + 1))⁻¹ * u)) +
            b * Real.cos (θ (((2 : ℝ) ^ (k + 1))⁻¹ * u)))) 0 h2k
      rw [mul_zero, smul_eq_mul] at hcomp
      have hper : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) *
            (a * Real.sin (θ (((2 : ℝ) ^ (k + 1))⁻¹ * u)) +
              b * Real.cos (θ (((2 : ℝ) ^ (k + 1))⁻¹ * u))) =
          ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) *
            (a * Real.sin (θ u) + b * Real.cos (θ u)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
        have hθ : θ (((2 : ℝ) ^ (k + 1))⁻¹ * u) = θ u + ((-(k + 1 : ℤ)) : ℤ) * (2 * Real.pi) := by
          dsimp only [θ]
          rw [Real.log_mul (inv_ne_zero h2k.ne') hu.ne', Real.log_inv, Real.log_pow]
          push_cast
          field_simp [hlog2.ne']
          ring
        rw [hθ, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
      have hsubst : (fun t ↦ h t * Real.exp (-(lam k * t))) = fun t ↦
          Real.exp (-((2 : ℝ) ^ (k + 1) * t)) *
            (a * Real.sin (θ (((2 : ℝ) ^ (k + 1))⁻¹ * ((2 : ℝ) ^ (k + 1) * t))) +
              b * Real.cos (θ (((2 : ℝ) ^ (k + 1))⁻¹ * ((2 : ℝ) ^ (k + 1) * t)))) := by
        ext t
        dsimp only [h, lam]
        rw [inv_mul_cancel_left₀ h2k.ne', mul_right_comm, ← Real.exp_add]
        congr 1
        ring_nf
      rw [hsubst, hcomp, hper]
      have hsplit : (fun u ↦ Real.exp (-u) * (a * Real.sin (θ u) + b * Real.cos (θ u))) =
          fun u ↦ a * (Real.exp (-u) * Real.sin (θ u)) +
            b * (Real.exp (-u) * Real.cos (θ u)) := by
        ext u
        ring
      rw [hsplit, integral_add (hs_int.const_mul a) (hc_int.const_mul b),
        integral_const_mul, integral_const_mul, horth, mul_zero]
    · have hcont : ContinuousOn h (Set.Ioi 0) := by
        have hθc : ContinuousOn θ (Set.Ioi 0) :=
          (continuousOn_const.mul (Real.continuousOn_log.mono fun t ht ↦
            ne_of_gt (Set.mem_Ioi.mp ht))).div_const _
        exact (Continuous.continuousOn (by fun_prop)).mul
          ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hθc)).add
            (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hθc)))
      have hpt := Measure.eqOn_open_of_ae_eq h0 isOpen_Ioi hcont continuousOn_const
      have h1 := hpt (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one)
      have hb0 : b = 0 := by
        have hθ1 : θ 1 = 0 := by simp [θ]
        dsimp only [h] at h1
        rw [hθ1, Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_add] at h1
        exact (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne'
      have ht2_pos : 0 < Real.exp (Real.log 2 / 4) := Real.exp_pos _
      have h2 := hpt ht2_pos
      have ha0 : a = 0 := by
        have hθ2 : θ (Real.exp (Real.log 2 / 4)) = Real.pi / 2 := by
          dsimp only [θ]
          rw [Real.log_exp]
          field_simp [hlog2.ne']
          ring
        dsimp only [h] at h2
        rw [hθ2, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero, add_zero] at h2
        exact (mul_eq_zero.mp h2).resolve_left (Real.exp_pos _).ne'
      rcases hab with ha | hb <;> contradiction
  refine ⟨hmono, hlam0, hbd, hsum, ?_⟩
  by_cases h0 : Is = 0 ∧ Ic = 0
  · exact hbuild 1 0 (Or.inl one_ne_zero) (by simp [h0.1, h0.2])
  · exact hbuild Ic (-Is) ((not_and_or.mp h0).symm.imp id neg_ne_zero.mpr) (by ring)

end MeasureTheory

end
