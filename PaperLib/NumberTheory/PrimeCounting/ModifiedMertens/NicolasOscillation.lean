module

public import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.MertensThetaTail
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.SchoenfeldTheta
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Nicolas's Oscillation Theorem and Conditional RH Bounds for Modified Mertens Remainders

This module proves the unconditional two-sided $\Omega_\pm$-oscillation of both the Chebyshev tail
integral `PaperLib.EulerProduct.mertensThetaTail` ($H(x)$) and Nicolas's modified Mertens
remainder `PaperLib.EulerProduct.modifiedMertensRem` ($Q(x)$) whenever `RiemannHypothesis` fails,
together with sharp conditional upper bounds on $R(x) - Q(x)$, $Q(x)$, and $R(x)$ under
`RiemannHypothesis`.

## Main declarations

- `PaperLib.EulerProduct.exists_mertensThetaTail_oscillation_of_not_rh`
- `PaperLib.EulerProduct.exists_modifiedMertensRem_oscillation_of_not_rh`
- `PaperLib.EulerProduct.exists_abs_mertensLogRem_sub_modifiedMertensRem_lt_of_rh`
- `PaperLib.EulerProduct.exists_abs_modifiedMertensRem_lt_of_rh`
- `PaperLib.EulerProduct.exists_abs_mertensLogRem_lt_of_rh`
- `PaperLib.EulerProduct.exists_abs_modifiedMertensRem_lt_rpow_of_rh`

## References

* Gennadiy Kalyabin, *Remainder in the Modified Mertens Formula and Ramanujan Inequality*,
  arXiv:2201.02663 (2022) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset MeasureTheory Set
open scoped Topology

namespace PaperLib.EulerProduct

open _root_.EulerProduct

/-! ### Section 1: Landau's Positivity Theorem for Laplace Transforms -/

section LandauPositivity

private lemma norm_cexp_neg_mul_ofReal (z : ℂ) (v : ℝ) :
    ‖Complex.exp (-z * (v : ℂ))‖ = Real.exp (-z.re * v) := by rw [Complex.norm_exp]; simp

private lemma cexp_neg_ofReal_mul (c v : ℝ) :
    Complex.exp (-(c : ℂ) * (v : ℂ)) = ((Real.exp (-c * v) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]

private lemma tendsto_log_pow_mul_rpow_neg (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ (Real.log t) ^ k * t ^ (-a)) atTop (𝓝 0) := by
  cases k with
  | zero => simpa using tendsto_rpow_neg_atTop ha
  | succ m =>
    set δ : ℝ := a / (2 * ((m + 1 : ℕ) : ℝ))
    have hδ : 0 < δ := by positivity
    refine squeeze_zero_norm' ?_ (by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (half_pos ha)).const_mul (δ ^ (m + 1))⁻¹)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg ht) _)
      (by positivity))]
    have hrp : (t ^ δ) ^ (m + 1) = t ^ (a / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; dsimp only [δ]; field_simp
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_nonneg ht) (Real.log_le_rpow_div ht0.le hδ) (m + 1))
      (by positivity)).trans_eq (by
        rw [div_pow, show (t ^ δ) ^ (m + 1) / δ ^ (m + 1) * t ^ (-a) =
          (δ ^ (m + 1))⁻¹ * ((t ^ δ) ^ (m + 1) * t ^ (-a)) by ring, hrp, ← Real.rpow_add ht0]
        congr 2; ring)

private lemma integrableOn_pow_mul_exp_of_integrableOn {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v) {σ' σ : ℝ} (hσ' : σ' < σ)
    (hint : IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ' * v)) (Set.Ioi 0)) (k : ℕ) :
    IntegrableOn (fun v : ℝ ↦ v ^ k * w v * Real.exp (-σ * v)) (Set.Ioi 0) := by
  set ε : ℝ := σ - σ'
  have hε : 0 < ε := sub_pos.mpr hσ'
  refine MeasureTheory.Integrable.mono' (hint.const_mul ((Nat.factorial k : ℝ) / ε ^ k))
    (((continuous_pow k).measurable.mul hw_meas).mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hv.le k) (hw_nonneg v hv.le))
    (Real.exp_pos _).le)]
  have hfac : v ^ k * Real.exp (-ε * v) ≤ (Nat.factorial k : ℝ) / ε ^ k := by
    have hexp := Real.pow_div_factorial_le_exp (ε * v) (mul_nonneg hε.le hv.le) k
    rw [mul_pow, div_le_iff₀ (by positivity)] at hexp
    rw [show -ε * v = -(ε * v) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _),
      div_mul_eq_mul_div, le_div_iff₀ (pow_pos hε k)]; nlinarith
  rw [show v ^ k * w v * Real.exp (-σ * v) =
    (v ^ k * Real.exp (-ε * v)) * (w v * Real.exp (-σ' * v)) by
      rw [show -σ * v = -ε * v + -σ' * v by simp [ε]; ring, Real.exp_add]; ring]
  exact mul_le_mul_of_nonneg_right hfac (mul_nonneg (hw_nonneg v hv.le) (Real.exp_pos _).le)

private lemma hasDerivAt_laplace_iter {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v) {σ₀ : ℝ}
    (hA : ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0))
    (k : ℕ) {z₀ : ℂ} (hz₀ : σ₀ < z₀.re) :
    HasDerivAt
      (fun z : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ), (-v : ℂ) ^ k * (w v : ℂ) * Complex.exp (-z * v))
      (∫ v in Set.Ioi (0 : ℝ), (-v : ℂ) ^ (k + 1) * (w v : ℂ) * Complex.exp (-z₀ * v)) z₀ := by
  set d₀ : ℝ := (z₀.re - σ₀) / 3
  have hd₀ : 0 < d₀ := div_pos (sub_pos.mpr hz₀) (by norm_num)
  set σ : ℝ := σ₀ + d₀
  set σ' : ℝ := (σ₀ + σ) / 2
  have hmeas_m : ∀ (m : ℕ) (z : ℂ), AEStronglyMeasurable
      (fun v : ℝ ↦ (-v : ℂ) ^ m * (w v : ℂ) * Complex.exp (-z * v))
      (volume.restrict (Set.Ioi 0)) := fun m z ↦
    (((Complex.continuous_ofReal.measurable.neg.pow_const m).mul
      (Complex.continuous_ofReal.measurable.comp hw_meas)).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
  have hint_k : ∀ m : ℕ, IntegrableOn (fun v : ℝ ↦ v ^ m * w v * Real.exp (-σ * v)) (Set.Ioi 0) :=
    fun m ↦ integrableOn_pow_mul_exp_of_integrableOn hw_meas hw_nonneg
      (by simp [σ', σ]; linarith) (hA σ' (by simp [σ', σ]; linarith)) m
  have hdom : ∀ (m : ℕ) {z : ℂ}, σ ≤ z.re → ∀ v : ℝ, 0 < v →
      ‖(-v : ℂ) ^ m * (w v : ℂ) * Complex.exp (-z * v)‖ ≤ v ^ m * w v * Real.exp (-σ * v) := by
    intro m z hz v hv
    simp only [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hv, abs_of_nonneg (hw_nonneg v hv.le), norm_cexp_neg_mul_ofReal]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith) hv.le)) (mul_nonneg (pow_nonneg hv.le m) (hw_nonneg v hv.le))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun z v ↦ (-v : ℂ) ^ (k + 1) * (w v : ℂ) * Complex.exp (-z * v))
    (Metric.ball_mem_nhds z₀ hd₀) (Eventually.of_forall (hmeas_m k))
    ((hint_k k).mono' (hmeas_m k z₀) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact hdom k (by simp only [σ, d₀]; linarith) v hv))
    (hmeas_m (k + 1) z₀)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v) z hz
      have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
      have h2 : ‖z - z₀‖ < (z₀.re - σ₀) / 3 := by
        simpa [Metric.mem_ball, dist_eq_norm, d₀] using hz
      exact hdom (k + 1) (by simp only [σ, d₀]; linarith [(abs_lt.mp (h1.trans_lt h2)).1]) v hv)
    (hint_k (k + 1))
    (Eventually.of_forall fun v z _ ↦ by
      have hexp : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u * v))
          ((-v : ℂ) * Complex.exp (-z * v)) z :=
        ((hasDerivAt_neg z).mul_const (v : ℂ)).cexp.congr_deriv (by ring)
      exact (hexp.const_mul ((-v : ℂ) ^ k * (w v : ℂ))).congr_deriv (by rw [pow_succ]; ring))).2

private lemma iteratedDeriv_laplace {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v) {σ₀ : ℝ}
    (hA : ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0))
    (k : ℕ) {z : ℂ} (hz : σ₀ < z.re) :
    iteratedDeriv k (fun u : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-u * v)) z =
      ∫ v in Set.Ioi (0 : ℝ), (-v : ℂ) ^ k * (w v : ℂ) * Complex.exp (-z * v) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, (Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz) fun _ hu ↦ ih hu).deriv_eq]
    exact (hasDerivAt_laplace_iter hw_meas hw_nonneg hA k hz).deriv

private lemma differentiableOn_laplace_of_analyticAt_pos {w : ℝ → ℝ} {b : ℝ} {F : ℂ → ℂ}
    (hb : b < 1) (hw_meas : Measurable w) (hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v)
    (hw_int : ∀ σ : ℝ, b < σ → IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0))
    (hF_an : ∀ σ : ℝ, 0 < σ → AnalyticAt ℂ F σ)
    (hLF : ∀ z : ℂ, 2 < z.re →
      (∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v)) = F z) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v))
      {z : ℂ | 0 < z.re} := by
  set A : Set ℝ :=
    {σ : ℝ | 0 < σ ∧ IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Set.Ioi 0)}
  have hA_one : (1 : ℝ) ∈ A := ⟨zero_lt_one, hw_int 1 hb⟩
  have hA_bdd : BddBelow A := ⟨0, fun _ (h : _ ∈ A) ↦ h.1.le⟩
  set σ₀ : ℝ := sInf A
  have hσ₀_nn : 0 ≤ σ₀ := le_csInf ⟨1, hA_one⟩ fun _ (h : _ ∈ A) ↦ h.1.le
  have hσ₀_le1 : σ₀ ≤ 1 := csInf_le hA_bdd hA_one
  have hA_gt : ∀ {σ : ℝ}, σ₀ < σ → σ ∈ A := fun {σ} hσ ↦ by
    obtain ⟨σ', hσ'A, hσ'⟩ := (csInf_lt_iff hA_bdd ⟨1, hA_one⟩).mp hσ
    refine ⟨lt_of_le_of_lt hσ₀_nn hσ, hσ'A.2.mono'
      (hw_meas.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nonneg v hv.le) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hv.le])) (hw_nonneg v hv.le)
  set H : ℂ → ℂ := fun z ↦ ∫ v in Set.Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v)
  have hH_diff : DifferentiableOn ℂ H {z : ℂ | σ₀ < z.re} := fun z hz ↦ by
    simpa [H] using (hasDerivAt_laplace_iter hw_meas hw_nonneg (fun _ hσ ↦ (hA_gt hσ).2) 0
      hz).differentiableAt.differentiableWithinAt
  have hH_an : ∀ z : ℂ, σ₀ < z.re → AnalyticAt ℂ H z :=
    hH_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have hHF_Ioi : ∀ s : ℝ, σ₀ < s → H =ᶠ[𝓝 (s : ℂ)] F := by
    let U₁ : Set ℝ := {s : ℝ | σ₀ < s ∧ H =ᶠ[𝓝 (s : ℂ)] F}
    let U₂ : Set ℝ := {s : ℝ | σ₀ < s ∧ ¬ (H =ᶠ[𝓝 (s : ℂ)] F)}
    have hU₁_open : IsOpen U₁ := isOpen_iff_mem_nhds.mpr fun s ⟨hs, hev⟩ ↦ by
      rcases eventually_nhds_iff.mp hev with ⟨O, hO_eq, hO_open, hsO⟩
      exact Filter.mem_of_superset
        (((hO_open.preimage continuous_ofReal).inter isOpen_Ioi).mem_nhds ⟨hsO, hs⟩)
        fun _ ⟨hs'O, hs'⟩ ↦ ⟨hs', eventually_nhds_iff.mpr ⟨O, hO_eq, hO_open, hs'O⟩⟩
    have hU₂_open : IsOpen U₂ := isOpen_iff_mem_nhds.mpr fun s ⟨hs, hnev⟩ ↦ by
      obtain ⟨r₁, hr₁, hHr₁⟩ := (hH_an (s : ℂ) (by simpa using hs)).exists_ball_analyticOnNhd
      obtain ⟨r₂, hr₂, hFr₂⟩ := (hF_an s (lt_of_le_of_lt hσ₀_nn hs)).exists_ball_analyticOnNhd
      set r : ℝ := min r₁ r₂
      refine Filter.mem_of_superset
        (((Metric.isOpen_ball.preimage continuous_ofReal).inter isOpen_Ioi).mem_nhds
          ⟨Metric.mem_ball_self (lt_min hr₁ hr₂), hs⟩) fun s' ⟨hs'B, hs'⟩ ↦
        ⟨hs', fun hev' ↦ hnev (Filter.eventuallyEq_of_mem
          (Metric.ball_mem_nhds (s : ℂ) (lt_min hr₁ hr₂))
          (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
            (hHr₁.mono (Metric.ball_subset_ball (min_le_left r₁ r₂)))
            (hFr₂.mono (Metric.ball_subset_ball (min_le_right r₁ r₂)))
            (convex_ball (s : ℂ) r).isPreconnected hs'B hev'))⟩
    have h3_in : (3 : ℝ) ∈ U₁ := ⟨by linarith, Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 2 < (3 : ℂ).re))
      fun z hz ↦ hLF z hz⟩
    intro s hs
    rcases isPreconnected_Ioi.subset_or_subset hU₁_open hU₂_open
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
        (fun t ht ↦ by by_cases h : H =ᶠ[𝓝 (t : ℂ)] F <;>
          [exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, h⟩]) with h1 | h2
    · exact (h1 hs).2
    · exact absurd h3_in.2 (h2 (by change σ₀ < 3; linarith)).2
  have hσ₀_zero : σ₀ = 0 := by
    by_contra hne
    have hσ₀_pos : 0 < σ₀ := lt_of_le_of_ne hσ₀_nn (Ne.symm hne)
    obtain ⟨r, hr, hFr⟩ := (hF_an σ₀ hσ₀_pos).exists_ball_analyticOnNhd
    set d₀ : ℝ := min (r ^ 2 / 4) (min 1 σ₀)
    have hd₀_pos : 0 < d₀ := lt_min (by positivity) (lt_min one_pos hσ₀_pos)
    let G : ℂ → ℂ := fun z ↦ if σ₀ < z.re then H z else F z
    have hGU : Set.EqOn G H {z : ℂ | σ₀ < z.re} :=
      fun _ (hz : σ₀ < _) ↦ ite_eq_left_iff.mpr fun h ↦ absurd hz h
    have hHF_ball : Set.EqOn H F (Metric.ball (σ₀ : ℂ) r ∩ {z : ℂ | σ₀ < z.re}) := by
      set s₀ : ℝ := σ₀ + min (r / 2) 1
      have hs₀_gt : σ₀ < s₀ := lt_add_of_pos_right σ₀ (lt_min (by positivity) one_pos)
      have hs₀_mem : (s₀ : ℂ) ∈ Metric.ball (σ₀ : ℂ) r ∩ {z : ℂ | σ₀ < z.re} := by
        refine ⟨?_, by simpa using hs₀_gt⟩
        rw [Metric.mem_ball, Complex.dist_eq_re_im]
        simp only [ofReal_re, ofReal_im, sub_zero, sq, mul_zero, add_zero, s₀,
          add_sub_cancel_left]
        rw [Real.sqrt_mul_self (le_min (by positivity) zero_le_one)]
        linarith [min_le_left (r / 2) 1]
      exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (f := H) (g := F) (U := Metric.ball (σ₀ : ℂ) r ∩ {z : ℂ | σ₀ < z.re})
        (fun z hz ↦ hH_an z hz.2) (hFr.mono Set.inter_subset_left)
        ((convex_ball (σ₀ : ℂ) r).inter (convex_halfSpace_re_gt σ₀)).isPreconnected hs₀_mem
        (hHF_Ioi s₀ hs₀_gt)
    have hGF : Set.EqOn G F (Metric.ball (σ₀ : ℂ) r) := fun z hz ↦ by
      by_cases hzs : σ₀ < z.re
      · simpa [G, hzs] using hHF_ball ⟨hz, hzs⟩
      · simp [G, hzs]
    have hG_diff : DifferentiableOn ℂ G (Metric.ball (((σ₀ + 1 : ℝ) : ℂ)) (1 + d₀)) := by
      have hd₀_r : 3 * d₀ < r ^ 2 := by have h4 : d₀ ≤ r ^ 2 / 4 := min_le_left _ _; nlinarith
      intro z hz
      by_cases hzU : σ₀ < z.re
      · exact ((Filter.eventuallyEq_of_mem
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hzU)
          hGU).differentiableAt_iff.mpr (hH_an z hzU).differentiableAt).differentiableWithinAt
      · replace hzU := not_lt.mp hzU
        have hzF : z ∈ Metric.ball (σ₀ : ℂ) r := by
          rw [Metric.mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' hr]
          rw [Metric.mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' (by linarith)] at hz
          simp only [ofReal_re, ofReal_im] at hz ⊢
          have hd₀_le_1 : d₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
          nlinarith [sq_nonneg (z.im - 0), sq_nonneg (z.re - σ₀)]
        exact ((Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzF)
          hGF).differentiableAt_iff.mpr (hFr z hzF).differentiableAt).differentiableWithinAt
    set c : ℝ := σ₀ + 1
    set y : ℝ := 1 + d₀ / 2
    set x : ℝ := c - y
    have hy0 : 0 < y := by simp only [y]; linarith
    have hx_pos : 0 < x := by
      have : d₀ ≤ σ₀ := (min_le_right _ _).trans (min_le_right _ _); simp only [x, c, y]; linarith
    have hx_lt : x < σ₀ := by simp only [x, c, y]; linarith
    have hxball : (x : ℂ) ∈ Metric.ball (c : ℂ) (1 + d₀) := by
      rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq,
        show x - c = -y by simp [x], abs_neg, abs_of_pos hy0]; simp only [y]; linarith
    have htaylor := Complex.hasSum_taylorSeries_on_ball hG_diff hxball
    have hc_gt : σ₀ < c := by simp [c]
    have hterm_eq : ∀ k : ℕ,
        (Nat.factorial k : ℂ)⁻¹ • ((x : ℂ) - (c : ℂ)) ^ k • iteratedDeriv k G (c : ℂ) =
          ((y ^ k / (Nat.factorial k : ℝ) *
            ∫ v in Set.Ioi (0 : ℝ), v ^ k * w v * Real.exp (-c * v) : ℝ) : ℂ) := fun k ↦ by
      rw [hGU.iteratedDeriv_of_isOpen (isOpen_lt continuous_const Complex.continuous_re) k
          (by simpa using hc_gt),
        iteratedDeriv_laplace hw_meas hw_nonneg (fun _ hσ ↦ (hA_gt hσ).2) k
          (by simpa using hc_gt),
        show (x : ℂ) - (c : ℂ) = -((y : ℝ) : ℂ) by exact_mod_cast (by simp [x] : x - c = -y),
        smul_eq_mul, smul_eq_mul, neg_pow]
      have hcast_int :
          ∫ v in Set.Ioi (0 : ℝ), (-v : ℂ) ^ k * (w v : ℂ) * Complex.exp (-(c : ℂ) * v) =
          (-1 : ℂ) ^ k *
            ((∫ v in Set.Ioi (0 : ℝ), v ^ k * w v * Real.exp (-c * v) : ℝ) : ℂ) := by
        rw [setIntegral_congr_fun measurableSet_Ioi (fun v _ ↦ by
            rw [cexp_neg_ofReal_mul, neg_eq_neg_one_mul (v : ℂ), mul_pow]; push_cast; ring :
            EqOn _ (fun v ↦ (-1 : ℂ) ^ k * ((v ^ k * w v * Real.exp (-c * v) : ℝ) : ℂ)) _),
          integral_const_mul]
        exact congrArg ((-1 : ℂ) ^ k * ·) (integral_ofReal (𝕜 := ℂ)
          (μ := volume.restrict (Set.Ioi (0 : ℝ))) (f := fun v ↦ v ^ k * w v * Real.exp (-c * v)))
      rw [hcast_int]; push_cast
      rw [show (Nat.factorial k : ℂ)⁻¹ * ((-1 : ℂ) ^ k * (y : ℂ) ^ k * ((-1 : ℂ) ^ k *
            (∫ v in Set.Ioi (0 : ℝ), v ^ k * w v * Real.exp (-c * v) : ℝ))) =
          ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((y : ℂ) ^ k / (Nat.factorial k : ℂ) *
            (∫ v in Set.Ioi (0 : ℝ), v ^ k * w v * Real.exp (-c * v) : ℝ)) by ring,
        ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_mul]
    have hsumm_k : Summable (fun k : ℕ ↦ y ^ k / (Nat.factorial k : ℝ) *
        ∫ v in Set.Ioi (0 : ℝ), v ^ k * w v * Real.exp (-c * v)) :=
      Complex.summable_ofReal.mp (htaylor.congr_fun fun k ↦ (hterm_eq k).symm).summable
    set f_k : ℕ → ℝ → ENNReal := fun k v ↦
      ENNReal.ofReal (y ^ k / (Nat.factorial k : ℝ) * (v ^ k * w v * Real.exp (-c * v)))
    have hf_meas : ∀ k : ℕ, Measurable (f_k k) := fun k ↦
      ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul (((continuous_pow k).measurable.mul hw_meas).mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))))
    have hlint_eq : ∀ k : ℕ, ∫⁻ v in Set.Ioi (0 : ℝ), f_k k v = ENNReal.ofReal (y ^ k /
        (Nat.factorial k : ℝ) * ∫ v in Set.Ioi (0 : ℝ), v ^ k * w v * Real.exp (-c * v)) :=
      fun k ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_pow_mul_exp_of_integrableOn hw_meas hw_nonneg
            (by linarith : (σ₀ + c) / 2 < c) (hA_gt (by linarith)).2 k).const_mul _)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
              exact mul_nonneg (div_nonneg (pow_nonneg hy0.le k) (Nat.cast_nonneg _))
                (mul_nonneg (mul_nonneg (pow_nonneg hv.le k) (hw_nonneg v hv.le))
                  (Real.exp_pos _).le)),
          integral_const_mul]
    have htsum_pt : ∀ v ∈ Set.Ioi (0 : ℝ),
        (∑' k : ℕ, f_k k v) = ENNReal.ofReal (w v * Real.exp (-x * v)) :=
      fun v (hv : 0 < v) ↦ by
        have hhs : HasSum
            (fun k : ℕ ↦ y ^ k / (Nat.factorial k : ℝ) * (v ^ k * w v * Real.exp (-c * v)))
            (w v * Real.exp (-x * v)) := by
          rw [← show Real.exp (y * v) * (w v * Real.exp (-c * v)) = w v * Real.exp (-x * v) by
            rw [mul_left_comm, ← Real.exp_add, show y * v + -c * v = -x * v by simp [x]; ring]]
          exact ((by rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _ :
            HasSum (fun k : ℕ ↦ (y * v) ^ k / (Nat.factorial k : ℝ)) (Real.exp (y * v))).mul_right
            (w v * Real.exp (-c * v))).congr_fun fun k ↦ by rw [mul_pow]; ring
        exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg
          (div_nonneg (pow_nonneg hy0.le k) (Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg (pow_nonneg hv.le k) (hw_nonneg v hv.le))
            (Real.exp_pos _).le)) hhs.summable).symm.trans (congrArg ENNReal.ofReal hhs.tsum_eq)
    have hlint_x : ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (w v * Real.exp (-x * v)) < ⊤ := by
      rw [setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ (htsum_pt v hv).symm,
        lintegral_tsum fun k ↦ (hf_meas k).aemeasurable]
      simp_rw [hlint_eq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg
        (div_nonneg (pow_nonneg hy0.le k) (Nat.cast_nonneg _))
        (setIntegral_nonneg measurableSet_Ioi fun v hv ↦
          mul_nonneg (mul_nonneg (pow_nonneg hv.le k) (hw_nonneg v hv.le))
            (Real.exp_pos _).le)) hsumm_k]
      exact ENNReal.ofReal_lt_top
    have hint_x : IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-x * v)) (Set.Ioi 0) :=
      ⟨(hw_meas.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable,
        lt_of_le_of_lt (lintegral_mono_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
          rw [Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (hw_nonneg v hv.le) (Real.exp_pos _).le)])) hlint_x⟩
    exact absurd (csInf_le hA_bdd ⟨hx_pos, hint_x⟩) (not_le.mpr hx_lt)
  simpa [hσ₀_zero] using hH_diff

end LandauPositivity

/-! ### Section 2: Landau Singularity Theorem for `mertensThetaTail` -/

section LandauTailOscillation

private lemma exists_zero_upper_right_strip_of_not_rh (hnot : ¬ RiemannHypothesis) :
    ∃ ρ₀ : ℂ, 1 / 2 < ρ₀.re ∧ ρ₀.re < 1 ∧ 0 < ρ₀.im ∧ riemannZeta ρ₀ = 0 := by
  rw [riemannHypothesis_iff_strip] at hnot; push Not at hnot
  obtain ⟨s₁, hs₁_pos, hs₁_lt1, hs₁_zero, hs₁_ne⟩ := hnot
  obtain ⟨s₂, hs₂_gt, hs₂_lt1, hs₂_zero⟩ :
      ∃ s₂ : ℂ, 1 / 2 < s₂.re ∧ s₂.re < 1 ∧ riemannZeta s₂ = 0 := by
    rcases lt_or_gt_of_ne hs₁_ne with hlt | hgt
    · exact ⟨1 - s₁, by simp; linarith, by simp; linarith,
        (riemannZeta_one_sub_eq_zero_iff hs₁_pos hs₁_lt1).mpr hs₁_zero⟩
    · exact ⟨s₁, hgt, hs₁_lt1, hs₁_zero⟩
  have hs₂_im_ne : s₂.im ≠ 0 := fun him0 ↦ by
    have hreal : s₂ = (s₂.re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [hreal] at hs₂_zero
    exact riemannZeta_ne_zero_of_real_mem_Ioo (by linarith) hs₂_lt1 hs₂_zero
  rcases lt_or_gt_of_ne hs₂_im_ne with him_neg | him_pos
  · refine ⟨starRingEnd ℂ s₂, by simpa using hs₂_gt, by simpa using hs₂_lt1,
      by simp; linarith, ?_⟩
    exact (riemannZeta_one_sub_eq_zero_iff (by simp; linarith) (by simpa using hs₂_lt1)).mp
      ((riemannZeta_one_sub_conj_eq_zero_iff (by linarith) hs₂_lt1).mpr hs₂_zero)
  · exact ⟨s₂, hs₂_gt, hs₂_lt1, him_pos, hs₂_zero⟩

private lemma laplace_shifted_mertensThetaTail_eq {x₁ b C sgn : ℝ} (hx₁ : 2 ≤ x₁) (hb : 0 < b)
    {z : ℂ} (hz : b < z.re) :
    (∫ u in Set.Ioi (0 : ℝ),
        ((sgn * Real.exp (b * u) * mertensThetaTail (max 2 (x₁ * Real.exp u)) +
          C * x₁ ^ (-b) : ℝ) : ℂ) * Complex.exp (-z * u)) =
      (sgn : ℂ) *
          ((mertensThetaTail x₁ : ℂ) - (x₁ : ℂ) ^ (z - b) * tailMellinK x₁ (z - b)) / (z - b) +
        ((C * x₁ ^ (-b) : ℝ) : ℂ) / z := by
  have hx₁_pos : 0 < x₁ := by linarith
  set s : ℂ := z - (b : ℂ)
  have hs_re : 0 < s.re := by simp [s]; linarith
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs_re
  have hz_re : 0 < z.re := hb.trans hz
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_re
  set h : ℝ → ℝ :=
    fun t ↦ (Chebyshev.theta t - t) * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
  have hint_h : IntegrableOn h (Set.Ioi x₁) := integrableOn_mertensThetaTail hx₁
  have hint_cexp : IntegrableOn (fun u : ℝ ↦ Complex.exp (-z * u)) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).mono'
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _; rw [norm_cexp_neg_mul_ofReal]
  have hval_cexp : (∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * u)) = 1 / z := by
    have h0 : Tendsto (fun u : ℝ ↦ Real.exp (-z.re * u) / ‖-z‖) atTop (𝓝 0) :=
      ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (by linarith : -z.re < 0))).div_const ‖-z‖).trans_eq (by simp)
    have hlim : Tendsto (fun u : ℝ ↦ Complex.exp (-z * u) / (-z)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (h0.congr fun u ↦ by rw [norm_div, norm_cexp_neg_mul_ofReal])
    have hd : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun v : ℝ ↦ Complex.exp (-z * v) / (-z)) (Complex.exp (-z * u)) u := fun u _ ↦
      ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-z) :
        HasDerivAt (fun v : ℝ ↦ -z * (v : ℂ)) (-z) u).cexp.div_const (-z)).congr_deriv
          (by field_simp [hz_ne])
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_cexp hlim]; simp [div_eq_mul_inv]
  have hint_prod : Integrable
      (Function.uncurry fun u t : ℝ ↦
        if x₁ * Real.exp u < t then (h t : ℂ) * Complex.exp (-s * u) else 0)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi x₁))) := by
    have hm_h : Measurable h := (Chebyshev.theta_mono.measurable.sub measurable_id).mul
      ((Real.measurable_log.add measurable_const).div
        ((measurable_id.pow_const 2).mul (Real.measurable_log.pow_const 2)))
    refine ((integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) 0).mul_prod hint_h.abs).mono'
      (Measurable.ite (measurableSet_lt (measurable_const.mul
        (Real.continuous_exp.measurable.comp measurable_fst)) measurable_snd)
        ((Complex.continuous_ofReal.measurable.comp (hm_h.comp measurable_snd)).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))))
        measurable_const).aestronglyMeasurable ?_
    filter_upwards with ⟨u, t⟩
    simp only [Function.uncurry_apply_pair]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_neg_mul_ofReal, mul_comm]
    · simp only [norm_zero]; exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hfub := MeasureTheory.integral_integral_swap hint_prod
  have hlhs_fub :
      ∫ u in Set.Ioi (0 : ℝ), (mertensThetaTail (x₁ * Real.exp u) : ℂ) * Complex.exp (-s * u) =
      ∫ u in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi x₁,
        if x₁ * Real.exp u < t then (h t : ℂ) * Complex.exp (-s * u) else 0 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hge : x₁ ≤ x₁ * Real.exp u := by nlinarith [Real.one_le_exp hu.le]
    have hof : (mertensThetaTail (x₁ * Real.exp u) : ℂ) =
        ∫ t in Set.Ioi (x₁ * Real.exp u), (h t : ℂ) := by
      rw [mertensThetaTail_def]; exact (integral_ofReal (f := h)).symm
    rw [hof, ← integral_mul_const, ← Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hge),
      ← setIntegral_indicator measurableSet_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [Set.indicator]
  have hrhs_fub :
      ∫ t in Set.Ioi x₁, ∫ u in Set.Ioi (0 : ℝ),
        (if x₁ * Real.exp u < t then (h t : ℂ) * Complex.exp (-s * u) else 0) =
      ((mertensThetaTail x₁ : ℂ) - (x₁ : ℂ) ^ s * tailMellinK x₁ s) / s := by
    have hinner : ∀ t ∈ Set.Ioi x₁,
        (∫ u in Set.Ioi (0 : ℝ),
          if x₁ * Real.exp u < t then (h t : ℂ) * Complex.exp (-s * u) else 0) =
        (h t : ℂ) * ((1 - (x₁ : ℂ) ^ s * (t : ℂ) ^ (-s)) / s) := fun t (ht : x₁ < t) ↦ by
      have ht0 : 0 < t := hx₁_pos.trans ht
      have hlog_pos : 0 < Real.log (t / x₁) := Real.log_pos ((one_lt_div hx₁_pos).mpr ht)
      have hiff : ∀ u : ℝ, x₁ * Real.exp u < t ↔ u < Real.log (t / x₁) := fun u ↦ by
        rw [← lt_div_iff₀' hx₁_pos, Real.lt_log_iff_exp_lt (div_pos ht0 hx₁_pos)]
      have hrew : (∫ u in Set.Ioi (0 : ℝ),
            if x₁ * Real.exp u < t then (h t : ℂ) * Complex.exp (-s * u) else 0) =
          (h t : ℂ) * ∫ u in (0 : ℝ)..Real.log (t / x₁), Complex.exp (-s * u) := by
        rw [intervalIntegral.integral_of_le hlog_pos.le, ← integral_const_mul,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc,
          show Set.Ioo (0 : ℝ) (Real.log (t / x₁)) = Set.Ioi 0 ∩ Set.Iio (Real.log (t / x₁))
            from rfl, ← setIntegral_indicator measurableSet_Iio]
        exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp [Set.indicator, hiff u]
      have hftc : ∫ u in (0 : ℝ)..Real.log (t / x₁), Complex.exp (-s * u) =
          (1 - (x₁ : ℂ) ^ s * (t : ℂ) ^ (-s)) / s := by
        have hint_i : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (-s * u)) volume
            0 (Real.log (t / x₁)) :=
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun v : ℝ ↦ Complex.exp (-s * v) / (-s)) (fun u _ ↦
            ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-s) :
              HasDerivAt (fun v : ℝ ↦ -s * (v : ℂ)) (-s) u).cexp.div_const (-s)).congr_deriv
                (by field_simp [hs_ne])) hint_i]
        have hexp_eq : Complex.exp (-s * (Real.log (t / x₁) : ℂ)) =
            (x₁ : ℂ) ^ s * (t : ℂ) ^ (-s) := by
          rw [Real.log_div ht0.ne' hx₁_pos.ne', Complex.ofReal_sub,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx₁_pos.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
            Complex.ofReal_log hx₁_pos.le, Complex.ofReal_log ht0.le, ← Complex.exp_add]
          congr 1; ring
        rw [hexp_eq]; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        field_simp [hs_ne]; ring
      rw [hrew, hftc]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner]
    have hint_hc : IntegrableOn (fun t : ℝ ↦ (h t : ℂ)) (Set.Ioi x₁) := hint_h.ofReal
    have hint_ht : IntegrableOn (fun t : ℝ ↦ (h t : ℂ) * (t : ℂ) ^ (-s)) (Set.Ioi x₁) := by
      have hc_cp : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi x₁) := fun t ht ↦
        (Complex.continuousAt_ofReal_cpow_const t (-s)
          (Or.inr (hx₁_pos.trans ht).ne')).continuousWithinAt
      refine hint_h.abs.mono'
        (hint_hc.aestronglyMeasurable.mul (hc_cp.aestronglyMeasurable measurableSet_Ioi)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x₁ < t)
      have ht1 : 1 < t := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht1), Complex.neg_re]
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)) (abs_nonneg _)).trans_eq
          (mul_one _)
    have hK_eq : ∫ t in Set.Ioi x₁, (h t : ℂ) * (t : ℂ) ^ (-s) = tailMellinK x₁ s := by
      rw [tailMellinK_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : x₁ < t) ↦ ?_
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hx₁_pos.trans ht).ne'
      have hcp : (t : ℂ) ^ (-(2 + s)) = ((t : ℂ) ^ 2)⁻¹ * (t : ℂ) ^ (-s) := by
        rw [show -(2 + s) = -((2 : ℕ) : ℂ) + (-s) by push_cast; ring,
          Complex.cpow_add _ _ ht_ne, Complex.cpow_neg, Complex.cpow_natCast]
      rw [hcp]; simp only [h]; push_cast
      field_simp [ht_ne, Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith)).ne']
    have halg_int :
        ∫ t in Set.Ioi x₁, (h t : ℂ) * ((1 - (x₁ : ℂ) ^ s * (t : ℂ) ^ (-s)) / s) =
        ((∫ t in Set.Ioi x₁, (h t : ℂ)) -
          (x₁ : ℂ) ^ s * ∫ t in Set.Ioi x₁, (h t : ℂ) * (t : ℂ) ^ (-s)) / s := by
      rw [← integral_const_mul, ← MeasureTheory.integral_sub hint_hc (hint_ht.const_mul _),
        ← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    have hof : ∫ t in Set.Ioi x₁, (h t : ℂ) = (mertensThetaTail x₁ : ℂ) := by
      rw [mertensThetaTail_def]; exact integral_ofReal
    rw [halg_int, hK_eq, hof]
  have hint_main : IntegrableOn
      (fun u : ℝ ↦ ((sgn * Real.exp (b * u) *
        mertensThetaTail (max 2 (x₁ * Real.exp u)) : ℝ) : ℂ) * Complex.exp (-z * u))
      (Set.Ioi 0) := by
    have hcont_H : Continuous (fun u : ℝ ↦ mertensThetaTail (max 2 (x₁ * Real.exp u))) :=
      continuousOn_mertensThetaTail.comp_continuous
        (continuous_const.max (continuous_const.mul Real.continuous_exp)) fun _ ↦ le_max_left _ _
    obtain ⟨M, _, hM⟩ := exists_abs_mertensThetaTail_le
    refine ((integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) 0).const_mul (|sgn| * M)).mono'
      ((Complex.continuous_ofReal.measurable.comp ((measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul
          hcont_H.measurable)).mul (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), norm_cexp_neg_mul_ofReal]
    have hexp : Real.exp (b * u) * Real.exp (-z.re * u) = Real.exp (-s.re * u) := by
      rw [← Real.exp_add]; congr 1; simp [s]; ring
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hM _ (le_max_left _ _)) (by positivity)) (Real.exp_pos _).le).trans_eq
        (by rw [← hexp]; ring)
  have hpt_eq : ∀ u : ℝ, 0 < u →
      ((sgn * Real.exp (b * u) * mertensThetaTail (max 2 (x₁ * Real.exp u)) : ℝ) : ℂ) *
        Complex.exp (-z * u) =
      (sgn : ℂ) * ((mertensThetaTail (x₁ * Real.exp u) : ℂ) * Complex.exp (-s * u)) :=
    fun u hu ↦ by
      rw [max_eq_right (hx₁.trans (by nlinarith [Real.one_le_exp hu.le]))]
      have hexp : ((Real.exp (b * u) : ℝ) : ℂ) * Complex.exp (-z * u) = Complex.exp (-s * u) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; simp [s]; ring
      rw [Complex.ofReal_mul, Complex.ofReal_mul]
      linear_combination (sgn : ℂ) * (mertensThetaTail (x₁ * Real.exp u) : ℂ) * hexp
  have hsplit_L :
      (∫ u in Set.Ioi (0 : ℝ),
        ((sgn * Real.exp (b * u) * mertensThetaTail (max 2 (x₁ * Real.exp u)) +
          C * x₁ ^ (-b) : ℝ) : ℂ) * Complex.exp (-z * u)) =
      (sgn : ℂ) * (∫ u in Set.Ioi (0 : ℝ),
        (mertensThetaTail (x₁ * Real.exp u) : ℂ) * Complex.exp (-s * u)) +
      (∫ u in Set.Ioi (0 : ℝ), ((C * x₁ ^ (-b) : ℝ) : ℂ) * Complex.exp (-z * u)) := by
    rw [← integral_const_mul,
      ← MeasureTheory.integral_add (hint_main.congr_fun hpt_eq measurableSet_Ioi)
        (hint_cexp.const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      rw [Complex.ofReal_add, add_mul, hpt_eq u hu]
  rw [hsplit_L, hlhs_fub, hfub, hrhs_fub, integral_const_mul, hval_cexp]; ring

private lemma pole_order_contradiction_at_zeta_zero {ρ₀ : ℂ} {E : ℂ → ℂ}
    (hρ₀_ne0 : ρ₀ ≠ 0) (hρ₀_ne1 : ρ₀ ≠ 1) (hρ₀_zero : riemannZeta ρ₀ = 0)
    (hE_an : AnalyticAt ℂ E ρ₀)
    (hid : ∀ᶠ w in 𝓝 ρ₀,
      w * (deriv (deriv riemannZeta₁) w * riemannZeta₁ w - (deriv riemannZeta₁ w) ^ 2) -
        (w + 1) * deriv riemannZeta₁ w * riemannZeta₁ w =
      w ^ 2 * (riemannZeta₁ w) ^ 2 * E w) : False := by
  have hm_pos : 0 < analyticOrderNatAt riemannZeta₁ ρ₀ :=
    RiemannZeta.zetaZeroOrder_pos_of_eq_zero hρ₀_zero hρ₀_ne1
  set k : ℕ := analyticOrderNatAt riemannZeta₁ ρ₀ - 1
  have hord_eq : analyticOrderAt riemannZeta₁ ρ₀ = ((k + 1 : ℕ) : ENat) := by
    rw [show k + 1 = analyticOrderNatAt riemannZeta₁ ρ₀ by omega,
      ← ENat.natCast_toNat (RiemannZeta.analyticOrderAt_riemannZeta₁_ne_top ρ₀)]; rfl
  obtain ⟨g, hg_an, hg_ne, hζ_fac⟩ :=
    (RiemannZeta.analyticAt_riemannZeta₁ ρ₀).analyticOrderAt_eq_natCast.mp hord_eq
  set h : ℂ → ℂ := fun w ↦ ((k + 1 : ℕ) : ℂ) * g w + (w - ρ₀) * deriv g w
  have hh_an : AnalyticAt ℂ h ρ₀ :=
    (analyticAt_const.mul hg_an).add ((analyticAt_id.sub analyticAt_const).mul hg_an.deriv)
  have hζ_ev : riemannZeta₁ =ᶠ[𝓝 ρ₀] fun w ↦ (w - ρ₀) ^ (k + 1) * g w :=
    hζ_fac.mono fun _ hw ↦ by simpa [smul_eq_mul] using hw
  have hζ'_ev : deriv riemannZeta₁ =ᶠ[𝓝 ρ₀] fun w ↦ (w - ρ₀) ^ k * h w := by
    filter_upwards [hζ_ev.eventuallyEq_nhds, hg_an.eventually_analyticAt] with w hw hgw
    rw [hw.deriv_eq]
    have hd1 : HasDerivAt (fun u : ℂ ↦ (u - ρ₀) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (w - ρ₀) ^ k) w := by
      simpa using ((hasDerivAt_id w).sub_const ρ₀).fun_pow (k + 1)
    rw [(hd1.fun_mul hgw.differentiableAt.hasDerivAt).deriv]; simp only [h, pow_succ]; ring
  have hζ''_mul_ev :
      (fun w ↦ deriv (deriv riemannZeta₁) w * riemannZeta₁ w) =ᶠ[𝓝 ρ₀]
        fun w ↦ (w - ρ₀) ^ (2 * k) *
          ((k : ℂ) * h w * g w + (w - ρ₀) * deriv h w * g w) := by
    filter_upwards [hζ_ev, hζ'_ev.eventuallyEq_nhds, hh_an.eventually_analyticAt]
      with w hw hdw hhw
    rw [hw, hdw.deriv_eq]
    have hdh : HasDerivAt h (deriv h w) w := hhw.differentiableAt.hasDerivAt
    cases k with
    | zero =>
      have hd : HasDerivAt (fun u : ℂ ↦ (u - ρ₀) ^ 0 * h u) (deriv h w) w := by simpa using hdh
      rw [hd.deriv]; simp; ring
    | succ j =>
      have hdp : HasDerivAt (fun u : ℂ ↦ (u - ρ₀) ^ (j + 1))
          (((j + 1 : ℕ) : ℂ) * (w - ρ₀) ^ j) w := by
        simpa using ((hasDerivAt_id w).sub_const ρ₀).fun_pow (j + 1)
      rw [(hdp.fun_mul hdh).deriv]
      have hp1 : (w - ρ₀) ^ j * (w - ρ₀) ^ (j + 1 + 1) = (w - ρ₀) ^ (2 * (j + 1)) := by
        rw [← pow_add]; congr 1; omega
      have hp2 : (w - ρ₀) ^ (j + 1) * (w - ρ₀) ^ (j + 1 + 1) =
          (w - ρ₀) ^ (2 * (j + 1)) * (w - ρ₀) := by rw [← pow_add, ← pow_succ]; congr 1; omega
      linear_combination (((j + 1 : ℕ) : ℂ) * h w * g w) * hp1 + (deriv h w * g w) * hp2
  set Ψ : ℂ → ℂ := fun w ↦
    w * ((k : ℂ) * h w * g w + (w - ρ₀) * deriv h w * g w - (h w) ^ 2) -
      (w + 1) * (w - ρ₀) * h w * g w - w ^ 2 * (w - ρ₀) ^ 2 * (g w) ^ 2 * E w
  have hΨ_cont : ContinuousAt Ψ ρ₀ := by
    have hsub : AnalyticAt ℂ (fun w : ℂ ↦ w - ρ₀) ρ₀ := analyticAt_id.sub analyticAt_const
    exact (((analyticAt_id.mul ((((analyticAt_const.mul hh_an).mul hg_an).add
      ((hsub.mul hh_an.deriv).mul hg_an)).sub (hh_an.pow 2))).sub
      ((((analyticAt_id.add analyticAt_const).mul hsub).mul hh_an).mul hg_an)).sub
      ((((analyticAt_id.pow 2).mul (hsub.pow 2)).mul (hg_an.pow 2)).mul hE_an)).continuousAt
  have hΨ_zero_punct : ∀ᶠ w in 𝓝[≠] ρ₀, Ψ w = 0 := by
    have hnear : ∀ᶠ w in 𝓝 ρ₀, (w - ρ₀) ^ (2 * k) * Ψ w = 0 := by
      filter_upwards [hid, hζ_ev, hζ'_ev, hζ''_mul_ev] with w h1 h2 h3 h4
      have hpow_sq : ((w - ρ₀) ^ k) ^ 2 = (w - ρ₀) ^ (2 * k) := by rw [← pow_mul]; congr 1; ring
      have hpow_12 : (w - ρ₀) ^ k * (w - ρ₀) ^ (k + 1) = (w - ρ₀) ^ (2 * k) * (w - ρ₀) := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      have hpow_22 : ((w - ρ₀) ^ (k + 1)) ^ 2 = (w - ρ₀) ^ (2 * k) * (w - ρ₀) ^ 2 := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have hcomb : (w - ρ₀) ^ (2 * k) * Ψ w =
          (w * (deriv (deriv riemannZeta₁) w * riemannZeta₁ w - (deriv riemannZeta₁ w) ^ 2) -
            (w + 1) * deriv riemannZeta₁ w * riemannZeta₁ w) -
          w ^ 2 * (riemannZeta₁ w) ^ 2 * E w := by
        rw [h4, h3, h2]; simp only [Ψ, mul_pow]; rw [hpow_sq, hpow_22]
        linear_combination -(w + 1) * h w * g w * hpow_12
      rw [hcomb, h1, sub_self]
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hne
    exact (mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hne))
  have hΨ_ρ₀ : Ψ ρ₀ = 0 :=
    tendsto_nhds_unique (hΨ_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hΨ_zero_punct.mono fun _ h ↦ h.symm))
  have hΨ_eval : Ψ ρ₀ = -(((k + 1 : ℕ) : ℂ) * ρ₀ * (g ρ₀) ^ 2) := by
    simp only [Ψ, h, sub_self, zero_mul, mul_zero, add_zero, zero_pow two_ne_zero]
    push_cast; ring
  rw [hΨ_eval, neg_eq_zero] at hΨ_ρ₀
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) hρ₀_ne0)
    (pow_ne_zero 2 hg_ne) hΨ_ρ₀

private lemma not_one_sided_mertensThetaTail_of_zero {ρ₀ : ℂ} {b C x₁ sgn : ℝ}
    (hρ₀_lt1 : ρ₀.re < 1) (hρ₀_im : 0 < ρ₀.im) (hρ₀_zero : riemannZeta ρ₀ = 0)
    (hb_lo : 1 - ρ₀.re < b) (hb_hi : b < 1 / 2)
    (hC : 0 ≤ C) (hx₁ : 2 ≤ x₁) (hsgn : sgn = 1 ∨ sgn = -1)
    (hbound : ∀ x : ℝ, x₁ ≤ x → 0 ≤ sgn * mertensThetaTail x + C * x ^ (-b)) : False := by
  have hb_pos : 0 < b := by linarith
  have hx₁_pos : 0 < x₁ := by linarith
  have hsgn_sq : (sgn : ℂ) * (sgn : ℂ) = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  set σ₁ : ℝ := (-b - 1 / 2) / 2
  obtain ⟨r, hr_pos, Q_ext, hQ_ext_diff, hQ_ext_eq⟩ := exists_analytic_quotient_tailMellinK
    (σ₁ := σ₁) hx₁ (by dsimp only [σ₁]; linarith) (by dsimp only [σ₁]; linarith)
  set R_Q : Set ℂ := {s : ℂ | σ₁ < s.re ∧ s.re < 3 ∧ |s.im| < r}
  have hRQ_open : IsOpen R_Q :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  set w : ℝ → ℝ := fun u ↦
    sgn * Real.exp (b * u) * mertensThetaTail (max 2 (x₁ * Real.exp u)) + C * x₁ ^ (-b)
  have hw_cont : Continuous w :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (continuousOn_mertensThetaTail.comp_continuous
        (continuous_const.max (continuous_const.mul Real.continuous_exp))
        fun _ ↦ le_max_left _ _)).add continuous_const
  have hw_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ w u := fun u hu ↦ by
    have hx_ge : x₁ ≤ x₁ * Real.exp u := by nlinarith [Real.one_le_exp hu]
    have hrew : w u = Real.exp (b * u) *
        (sgn * mertensThetaTail (x₁ * Real.exp u) + C * (x₁ * Real.exp u) ^ (-b)) := by
      simp only [w, max_eq_right (hx₁.trans hx_ge)]
      rw [Real.mul_rpow hx₁_pos.le (Real.exp_pos u).le, ← Real.exp_mul,
        show u * (-b) = -(b * u) by ring, mul_add]
      have hcan : Real.exp (b * u) * (C * (x₁ ^ (-b) * Real.exp (-(b * u)))) = C * x₁ ^ (-b) := by
        rw [show Real.exp (b * u) * (C * (x₁ ^ (-b) * Real.exp (-(b * u)))) =
          C * x₁ ^ (-b) * (Real.exp (b * u) * Real.exp (-(b * u))) by ring,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [hcan]; ring
    rw [hrew]; exact mul_nonneg (Real.exp_pos _).le (hbound (x₁ * Real.exp u) hx_ge)
  have hw_int : ∀ σ : ℝ, b < σ →
      IntegrableOn (fun u : ℝ ↦ w u * Real.exp (-σ * u)) (Set.Ioi 0) := fun σ hσ ↦ by
    obtain ⟨M, _, hM⟩ := exists_abs_mertensThetaTail_le
    refine ((integrableOn_exp_mul_Ioi (by linarith : b - σ < 0) 0).const_mul
      (|sgn| * M + C * x₁ ^ (-b))).mono' (hw_cont.measurable.mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nonneg u hu.le) (Real.exp_pos _).le)]
    have h1 : sgn * Real.exp (b * u) * mertensThetaTail (max 2 (x₁ * Real.exp u)) ≤
        |sgn| * M * Real.exp (b * u) :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_left (hM _ (le_max_left _ _)) (by positivity)).trans_eq
          (by ring))
    have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ C * x₁ ^ (-b))
      (Real.one_le_exp (mul_nonneg hb_pos.le hu.le))
    have hw_le : w u ≤ (|sgn| * M + C * x₁ ^ (-b)) * Real.exp (b * u) := by
      dsimp only [w]; linarith
    exact (mul_le_mul_of_nonneg_right hw_le (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  set L : ℂ → ℂ := fun z ↦ ∫ u in Set.Ioi (0 : ℝ), (w u : ℂ) * Complex.exp (-z * u)
  set F_ext : ℂ → ℂ := fun z ↦
    if z.re < 2 then (sgn : ℂ) * Q_ext (z - (b : ℂ)) + ((C * x₁ ^ (-b) : ℝ) : ℂ) / z else L z
  have hL_diff_gt_b : DifferentiableOn ℂ L {z : ℂ | b < z.re} := fun z hz ↦ by
    simpa [L] using (hasDerivAt_laplace_iter hw_cont.measurable hw_nonneg hw_int 0
      hz).differentiableAt.differentiableWithinAt
  have hF_an : ∀ σ : ℝ, 0 < σ → AnalyticAt ℂ F_ext σ := fun σ hσ ↦ by
    rcases lt_or_ge σ 2 with hlt2 | hge2
    · set V_L : Set ℂ := {z : ℂ | z.re < 2 ∧ 0 < z.re} ∩ {z : ℂ | z - (b : ℂ) ∈ R_Q}
      have hleft_diff : DifferentiableOn ℂ
          (fun z : ℂ ↦ (sgn : ℂ) * Q_ext (z - (b : ℂ)) + ((C * x₁ ^ (-b) : ℝ) : ℂ) / z) V_L :=
        fun z hz ↦ (((hQ_ext_diff.differentiableAt (hRQ_open.mem_nhds hz.2)).comp z
          ((hasDerivAt_id z).sub_const (b : ℂ)).differentiableAt).const_mul (sgn : ℂ) |>.fun_add
            ((differentiableAt_const _).fun_div differentiableAt_id
              (fun (h : z = 0) ↦ by have h0 : 0 < z.re := hz.1.2; simp [h] at h0))
            ).differentiableWithinAt
      have hopen : IsOpen V_L :=
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt continuous_const Complex.continuous_re)).inter
          (hRQ_open.preimage (continuous_id.sub continuous_const))
      have hmem : (σ : ℂ) ∈ V_L := ⟨⟨by simpa using hlt2, by simpa using hσ⟩,
        ⟨by simp [σ₁]; linarith, by simp; linarith, by simp [hr_pos]⟩⟩
      exact (hleft_diff.analyticOnNhd hopen (σ : ℂ) hmem).congr
        (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun z hz ↦ by simp [F_ext, hz.1.1])
    · have hL_an := hL_diff_gt_b.analyticOnNhd
        (isOpen_lt continuous_const Complex.continuous_re) (σ : ℂ) (by simp; linarith)
      have hU_open : IsOpen {z : ℂ | 1 < z.re ∧ |z.im| < r} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
      refine hL_an.congr (Filter.eventuallyEq_of_mem
        (hU_open.mem_nhds ⟨by simp; linarith, by simp [hr_pos]⟩) fun z hz ↦ ?_)
      simp only [F_ext]
      split_ifs with hz2
      · dsimp only [L, w]
        rw [laplace_shifted_mertensThetaTail_eq hx₁ hb_pos (by linarith [hz.1]),
          hQ_ext_eq (z - (b : ℂ)) (by simp; linarith [hz.1]) (by simp; linarith)
            (by simpa using hz.2)]; ring
      · rfl
  have hL_hol : DifferentiableOn ℂ L {z : ℂ | 0 < z.re} :=
    differentiableOn_laplace_of_analyticAt_pos (by linarith : b < 1) hw_cont.measurable hw_nonneg
      hw_int hF_an fun z hz ↦ by simp only [F_ext, not_lt.mpr hz.le, ↓reduceIte, L]
  set K_tilde : ℂ → ℂ := fun s ↦
    (x₁ : ℂ) ^ (-s) * ((mertensThetaTail x₁ : ℂ) -
      s * (sgn : ℂ) * (L (s + (b : ℂ)) - ((C * x₁ ^ (-b) : ℝ) : ℂ) / (s + (b : ℂ))))
  have hKtilde_diff : DifferentiableOn ℂ K_tilde {s : ℂ | -b < s.re} := fun s hs ↦ by
    have hsb_re : 0 < (s + (b : ℂ)).re := by simp; linarith [hs.out]
    have hsb_ne : s + (b : ℂ) ≠ 0 := fun h ↦ by simp [h] at hsb_re
    have hcp : DifferentiableAt ℂ (fun u : ℂ ↦ (x₁ : ℂ) ^ (-u)) s := by
      rw [show (fun u : ℂ ↦ (x₁ : ℂ) ^ (-u)) = fun u : ℂ ↦ Complex.exp ((Real.log x₁ : ℂ) * (-u))
        from funext fun u ↦ by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx₁_pos.ne'),
            Complex.ofReal_log hx₁_pos.le]]
      fun_prop
    have hadd_at : DifferentiableAt ℂ (fun u : ℂ ↦ u + (b : ℂ)) s :=
      ((hasDerivAt_id s).add_const (b : ℂ)).differentiableAt
    have hL_at : DifferentiableAt ℂ (fun u : ℂ ↦ L (u + (b : ℂ))) s :=
      DifferentiableAt.comp (f := fun u : ℂ ↦ u + (b : ℂ)) (g := L) s
        (hL_hol.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsb_re)) hadd_at
    exact (hcp.fun_mul ((differentiableAt_const _).fun_sub
      ((differentiableAt_id.mul_const (sgn : ℂ)).fun_mul (hL_at.fun_sub
        ((differentiableAt_const _).fun_div hadd_at hsb_ne))))).differentiableWithinAt
  have hKtilde_eq : ∀ s : ℂ, 0 < s.re → K_tilde s = tailMellinK x₁ s := fun s hs ↦ by
    have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
    have hL_val := laplace_shifted_mertensThetaTail_eq (C := C) (sgn := sgn) hx₁ hb_pos
      (z := s + (b : ℂ)) (by simp; linarith)
    simp only [K_tilde, L, w, add_sub_cancel_right] at hL_val ⊢
    rw [hL_val, add_sub_cancel_right]
    have hcp_inv : (x₁ : ℂ) ^ (-s) * (x₁ : ℂ) ^ s = 1 := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx₁_pos.ne'),
        neg_add_cancel, Complex.cpow_zero]
    rw [show s * (sgn : ℂ) * ((sgn : ℂ) *
        ((mertensThetaTail x₁ : ℂ) - (x₁ : ℂ) ^ s * tailMellinK x₁ s) / s) =
      ((sgn : ℂ) * (sgn : ℂ)) * (s / s) *
        ((mertensThetaTail x₁ : ℂ) - (x₁ : ℂ) ^ s * tailMellinK x₁ s) by ring,
      hsgn_sq, div_self hs_ne, one_mul, one_mul, sub_sub_cancel, ← mul_assoc, hcp_inv, one_mul]
  set Q : Set ℂ := {w : ℂ | 1 - b < w.re ∧ 0 < w.im}
  have hQ_open : IsOpen Q := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hQ_conv : Convex ℝ Q := (convex_halfSpace_re_gt (1 - b)).inter (convex_halfSpace_im_gt 0)
  set R_hol : ℂ → ℂ := fun w ↦ -(1 / w) - psiCompactMellin x₁ w - psiSubThetaMellin x₁ w
  have hRhol_diff : DifferentiableOn ℂ R_hol Q := fun w hw ↦ by
    have hw_ne0 : w ≠ 0 := fun h ↦ by have h0 : 0 < w.im := hw.2; simp [h] at h0
    have hw_half : (1 / 2 : ℝ) < w.re := by linarith [hw.1]
    exact ((((differentiableAt_const (1 : ℂ)).fun_div differentiableAt_id hw_ne0).fun_neg.fun_sub
      (differentiable_psiCompactMellin hx₁ w)).fun_sub ((differentiableOn_psiSubThetaMellin
        hx₁).differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          hw_half))).differentiableWithinAt
  have hKtilde_d2_diff : DifferentiableOn ℂ (fun w : ℂ ↦ deriv (deriv K_tilde) (w - 1)) Q := by
    have hopen_b : IsOpen {s : ℂ | -b < s.re} := isOpen_lt continuous_const Complex.continuous_re
    exact fun w hw ↦ ((((hKtilde_diff.deriv hopen_b).deriv hopen_b).differentiableAt
      (hopen_b.mem_nhds (by simp; linarith [hw.1]))).comp w
      ((hasDerivAt_id w).sub_const 1).differentiableAt).differentiableWithinAt
  set E : ℂ → ℂ := fun w ↦ deriv (deriv K_tilde) (w - 1) + deriv R_hol w - R_hol w
  have hE_diff : DifferentiableOn ℂ E Q :=
    (hKtilde_d2_diff.add (hRhol_diff.deriv hQ_open)).sub hRhol_diff
  have hE_an : AnalyticOnNhd ℂ E Q := hE_diff.analyticOnNhd hQ_open
  set Φ : ℂ → ℂ := fun w ↦
    w * (deriv (deriv riemannZeta₁) w * riemannZeta₁ w - (deriv riemannZeta₁ w) ^ 2) -
      (w + 1) * deriv riemannZeta₁ w * riemannZeta₁ w - w ^ 2 * (riemannZeta₁ w) ^ 2 * E w
  have hΦ_an : AnalyticOnNhd ℂ Φ Q := DifferentiableOn.analyticOnNhd
    (((differentiableOn_id.mul ((differentiable_riemannZeta₁.deriv.deriv.differentiableOn.mul
      differentiable_riemannZeta₁.differentiableOn).sub
        (differentiable_riemannZeta₁.deriv.differentiableOn.pow 2))).sub
      (((differentiableOn_id.add (differentiableOn_const 1)).mul
        differentiable_riemannZeta₁.deriv.differentiableOn).mul
          differentiable_riemannZeta₁.differentiableOn)).sub
      (((differentiableOn_id.pow 2).mul
        (differentiable_riemannZeta₁.differentiableOn.pow 2)).mul hE_diff)) hQ_open
  set z₀ : ℂ := 2 + Complex.I
  have hz₀_Q : z₀ ∈ Q := ⟨by simp [z₀]; linarith, by simp [z₀]⟩
  have hΦ_ev : Φ =ᶠ[𝓝 z₀] 0 := by
    have hU_open : IsOpen (Q ∩ {w : ℂ | 1 < w.re}) :=
      hQ_open.inter (isOpen_lt continuous_const Complex.continuous_re)
    filter_upwards [hU_open.mem_nhds ⟨hz₀_Q, by simp [z₀]⟩] with w hw
    have hw_gt1 : 1 < w.re := hw.2
    have hw_ne0 : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw_gt1; linarith
    have hw_ne1 : w ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hw_gt1; exact lt_irrefl 1 hw_gt1
    have hζ₁_ne : riemannZeta₁ w ≠ 0 := by
      rw [ne_eq, RiemannZeta.riemannZeta₁_eq_zero_iff hw_ne1]
      exact riemannZeta_ne_zero_of_one_le_re hw_gt1.le
    have hopen_pos : IsOpen {s : ℂ | 0 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hwm1_pos : 0 < (w - 1).re := by simp; linarith
    have hKd1 : deriv K_tilde =ᶠ[𝓝 (w - 1)] tailMellinK₁ x₁ := by
      filter_upwards [hopen_pos.mem_nhds hwm1_pos] with s hs
      rw [(Filter.eventuallyEq_of_mem (hopen_pos.mem_nhds hs) hKtilde_eq).deriv_eq,
        (hasDerivAt_tailMellinK hx₁ hs).deriv]
    have hKd2 : deriv (deriv K_tilde) (w - 1) =
        -deriv (thetaMellinA x₁) w + thetaMellinA x₁ w := by
      rw [hKd1.deriv_eq, (hasDerivAt_tailMellinK₁ hx₁ hwm1_pos).deriv, add_sub_cancel]
    have hAM_ev : thetaMellinA x₁ =ᶠ[𝓝 w] thetaMellinM x₁ := Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw_gt1)
      fun _ hu ↦ thetaMellinA_eq_thetaMellinM hx₁ hu
    set J : ℂ → ℂ := fun u ↦ deriv riemannZeta₁ u / (u * riemannZeta₁ u)
    have hM_split : ∀ u : ℂ, thetaMellinM x₁ u = -J u + R_hol u := fun u ↦ by
      rw [thetaMellinM_def]; simp only [J, R_hol]; ring
    have hJ_deriv : HasDerivAt J
        ((w * (deriv (deriv riemannZeta₁) w * riemannZeta₁ w - (deriv riemannZeta₁ w) ^ 2) -
            deriv riemannZeta₁ w * riemannZeta₁ w) / (w ^ 2 * (riemannZeta₁ w) ^ 2)) w := by
      have hd_den : HasDerivAt (fun u : ℂ ↦ u * riemannZeta₁ u)
          (1 * riemannZeta₁ w + w * deriv riemannZeta₁ w) w :=
        (hasDerivAt_id w).fun_mul differentiable_riemannZeta₁.differentiableAt.hasDerivAt
      exact (differentiable_riemannZeta₁.deriv.differentiableAt.hasDerivAt.fun_div hd_den
        (mul_ne_zero hw_ne0 hζ₁_ne)).congr_deriv (by field_simp [hw_ne0, hζ₁_ne]; ring)
    have hdM : deriv (thetaMellinM x₁) w = -deriv J w + deriv R_hol w := by
      rw [show thetaMellinM x₁ = fun u ↦ -J u + R_hol u from funext hM_split]
      exact (hJ_deriv.neg.add (hRhol_diff.differentiableAt
        (hQ_open.mem_nhds hw.1)).hasDerivAt).deriv.trans (by rw [hJ_deriv.deriv])
    have hE_eq : E w = deriv J w - J w := by
      simp only [E]; rw [hKd2, hAM_ev.deriv_eq, hAM_ev.self_of_nhds, hdM, hM_split w]; ring
    simp only [Φ, Pi.zero_apply]
    rw [hE_eq, hJ_deriv.deriv]; simp only [J]; field_simp [hw_ne0, hζ₁_ne]; ring
  have hΦ_zero := hΦ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hQ_conv.isPreconnected hz₀_Q hΦ_ev
  have hρ₀_Q : ρ₀ ∈ Q := ⟨by linarith, hρ₀_im⟩
  exact pole_order_contradiction_at_zeta_zero
    (fun h ↦ by rw [h, Complex.zero_im] at hρ₀_im; exact lt_irrefl 0 hρ₀_im)
    (fun h ↦ by rw [h, Complex.one_re] at hρ₀_lt1; exact lt_irrefl 1 hρ₀_lt1)
    hρ₀_zero (hE_an ρ₀ hρ₀_Q)
    (Filter.eventually_of_mem (hQ_open.mem_nhds hρ₀_Q) fun w hw ↦ sub_eq_zero.mp (hΦ_zero hw))

/-- **Landau oscillation theorem for the Chebyshev tail integral
`PaperLib.EulerProduct.mertensThetaTail`**: if `¬ RiemannHypothesis`, then there exists
$b \in (0, 1/2)$ such that for every amplitude $M \in \mathbb{R}$ and every threshold
$X \in \mathbb{R}$, there exist $y > X$ with $H(y) > M y^{-b}$ and $z > X$ with
$H(z) < -M z^{-b}$. -/
theorem exists_mertensThetaTail_oscillation_of_not_rh (hnot : ¬ RiemannHypothesis) :
    ∃ b : ℝ, 0 < b ∧ b < 1 / 2 ∧
      ∀ M : ℝ, ∀ X : ℝ,
        (∃ y : ℝ, X < y ∧ M * y ^ (-b) < mertensThetaTail y) ∧
        (∃ z : ℝ, X < z ∧ mertensThetaTail z < -(M * z ^ (-b))) := by
  obtain ⟨ρ₀, _, hρ₀_lt1, hρ₀_im, hρ₀_zero⟩ := exists_zero_upper_right_strip_of_not_rh hnot
  set b : ℝ := ((1 - ρ₀.re) + 1 / 2) / 2
  have hb_lo : 1 - ρ₀.re < b := by dsimp only [b]; linarith
  have hb_hi : b < 1 / 2 := by dsimp only [b]; linarith
  have hside : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 → ∀ M X : ℝ,
      ∃ y : ℝ, X < y ∧ sgn * mertensThetaTail y < -(M * y ^ (-b)) := by
    intro sgn hsgn M X
    by_contra hno; push Not at hno
    refine not_one_sided_mertensThetaTail_of_zero (C := max M 0) (x₁ := max (X + 1) 2)
      hρ₀_lt1 hρ₀_im hρ₀_zero hb_lo hb_hi (le_max_right M 0) (le_max_right _ _) hsgn
      fun x hx ↦ ?_
    have hMC := mul_le_mul_of_nonneg_right (le_max_left M 0)
      (Real.rpow_nonneg (by linarith [le_max_right (X + 1) 2]) (-b))
    linarith [hno x (by linarith [le_max_left (X + 1) 2])]
  refine ⟨b, by linarith, hb_hi, fun M X ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, hlt⟩ := hside (-1) (Or.inr rfl) M X; exact ⟨y, hy, by linarith⟩
  · obtain ⟨z, hz, hlt⟩ := hside 1 (Or.inl rfl) M X; exact ⟨z, hz, by linarith⟩

end LandauTailOscillation

/-! ### Section 3: Nicolas's Oscillation Theorem for `modifiedMertensRem` -/

section NicolasOscillationTheorem

private lemma theta_const_right {z : ℝ} (hz : 0 ≤ z) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ t ∈ Set.Ico z (z + δ₁), Chebyshev.theta t = Chebyshev.theta z := by
  refine ⟨((⌊z⌋₊ : ℝ) + 1) - z, by linarith [Nat.lt_floor_add_one z], fun t ht ↦ ?_⟩
  have hfl : ⌊t⌋₊ = ⌊z⌋₊ := (Nat.floor_eq_iff (hz.trans ht.1)).mpr
    ⟨(Nat.floor_le hz).trans ht.1, by linarith [ht.2]⟩
  simp only [Chebyshev.theta, hfl]

private lemma theta_const_left {z a : ℝ} (ha : 2 ≤ a) (haz : a < z) :
    ∃ c_L : ℝ, ∃ δ₂ : ℝ, 0 < δ₂ ∧ a ≤ z - δ₂ ∧
      (∀ t ∈ Set.Ioo (z - δ₂) z, Chebyshev.theta t = c_L) ∧
      Chebyshev.theta z - c_L ≤ Real.log z := by
  have hz0 : 0 ≤ z := by linarith
  rcases (Nat.floor_le hz0).eq_or_lt with hfl_eq | hfl_lt
  · set n : ℕ := ⌊z⌋₊
    have hn2 : 2 ≤ n := Nat.le_floor (by push_cast; linarith)
    refine ⟨Chebyshev.theta ((n - 1 : ℕ) : ℝ), min (z - a) 1,
      lt_min (by linarith) zero_lt_one, by linarith [min_le_left (z - a) 1], ?_, ?_⟩
    · intro t ht
      have hsub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hfl_t : ⌊t⌋₊ = n - 1 :=
        (Nat.floor_eq_iff (by linarith [ht.1, min_le_left (z - a) 1])).mpr
          ⟨by linarith [ht.1, min_le_right (z - a) 1, hfl_eq, hsub_cast],
            by linarith [ht.2, hfl_eq, hsub_cast]⟩
      simp only [Chebyshev.theta, hfl_t, Nat.floor_natCast]
    · have hdiff : Chebyshev.theta z - Chebyshev.theta ((n - 1 : ℕ) : ℝ) =
          if n.Prime then Real.log (n : ℝ) else 0 := by
        rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
          show ⌊z⌋₊ = (n - 1) + 1 by omega, Finset.sum_filter, Finset.sum_filter,
          Finset.sum_Icc_succ_top (Nat.zero_le _)]
        simp [show n - 1 + 1 = n by omega]
      rw [hdiff, hfl_eq]; split_ifs
      · exact le_rfl
      · exact Real.log_nonneg (by linarith)
  · refine ⟨Chebyshev.theta z, min (z - a) (z - (⌊z⌋₊ : ℝ)),
      lt_min (by linarith) (by linarith), by linarith [min_le_left (z - a) (z - (⌊z⌋₊ : ℝ))],
      fun t ht ↦ ?_, by rw [sub_self]; exact Real.log_nonneg (by linarith)⟩
    have hm := min_le_right (z - a) (z - (⌊z⌋₊ : ℝ))
    simp only [Chebyshev.theta, (Nat.floor_eq_iff (by linarith [ht.1])).mpr
      ⟨by linarith [ht.1], ht.2.trans (Nat.lt_floor_add_one z)⟩]

/-- **Nicolas's oscillation theorem (1983)**: if `¬ RiemannHypothesis`, then there exist
$0 < b < 1/2$ and $\delta > 0$ such that for every $X \in \mathbb{R}$, there exist $X < z < y$
satisfying $Q(y) > \delta y^{-b}$ and $Q(z) < -\delta z^{-b}$. -/
theorem exists_modifiedMertensRem_oscillation_of_not_rh (hnot : ¬ RiemannHypothesis) :
    ∃ b : ℝ, 0 < b ∧ b < 1 / 2 ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ X : ℝ, ∃ y z : ℝ, X < z ∧ z < y ∧
        δ * y ^ (-b) < modifiedMertensRem y ∧ modifiedMertensRem z < -(δ * z ^ (-b)) := by
  obtain ⟨b, hb_pos, hb_lt, hosc⟩ := exists_mertensThetaTail_oscillation_of_not_rh hnot
  refine ⟨b, hb_pos, hb_lt, 1, zero_lt_one, fun X ↦ ?_⟩
  have hlim1 : Tendsto (fun t : ℝ ↦ 8 * Real.log t * t ^ (-b)) atTop (𝓝 0) :=
    (by simpa only [pow_one, mul_zero] using (tendsto_log_pow_mul_rpow_neg 1 hb_pos).const_mul 8 :
      Tendsto (fun t : ℝ ↦ 8 * (Real.log t * t ^ (-b))) atTop (𝓝 0)).congr fun _ ↦ by ring
  have hlim2 : Tendsto (fun t : ℝ ↦ 8 * Real.log 4 * t ^ (b - 1)) atTop (𝓝 0) :=
    (by simpa only [mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - b)).const_mul (8 * Real.log 4)) :
      Tendsto (fun t : ℝ ↦ 8 * Real.log 4 * t ^ (-(1 - b))) atTop (𝓝 0)).congr
      fun _ ↦ by congr 2; ring
  obtain ⟨X_thr, hX_thr⟩ := eventually_atTop.mp
    ((hlim1.eventually (gt_mem_nhds zero_lt_one)).and
      (hlim2.eventually (gt_mem_nhds zero_lt_one)))
  set X₁ : ℝ := max (max X 10) X_thr
  obtain ⟨a, ha_gt, hHa_lt⟩ := (hosc 1 X₁).2
  have ha_ge10 : 10 < a := lt_of_le_of_lt ((le_max_right X 10).trans (le_max_left _ _)) ha_gt
  have ha_pos : 0 < a := by linarith
  obtain ⟨x₀, hx₀_gt, hHx₀_gt⟩ := (hosc 2 a).1
  set f : ℝ → ℝ := fun t ↦ mertensThetaTail t - 2 * t ^ (-b)
  have hf_cont : ContinuousOn f (Set.Ici a) :=
    (continuousOn_mertensThetaTail.mono (Set.Ici_subset_Ici.mpr (by linarith))).sub
      (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦
        Or.inl (by dsimp only [id_eq]; linarith [Set.mem_Ici.mp ht])))
  have hf_x₀ : 0 < f x₀ := by dsimp only [f]; linarith
  have hf_lim : Tendsto f atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_mertensThetaTail_atTop.sub ((tendsto_rpow_neg_atTop hb_pos).const_mul 2)
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hf_lim.eventually (gt_mem_nhds hf_x₀))
  set B : ℝ := max x₀ B₀
  obtain ⟨z, hz_Icc, hz_max_Icc⟩ := isCompact_Icc.exists_isMaxOn
    (⟨x₀, hx₀_gt.le, le_max_left _ _⟩ : (Set.Icc a B).Nonempty) (hf_cont.mono fun _ ht ↦ ht.1)
  have hz_max : ∀ t : ℝ, a ≤ t → f t ≤ f z := fun t ht ↦ by
    rcases le_or_gt t B with hle | hgt
    · exact hz_max_Icc ⟨ht, hle⟩
    · exact (hB₀ t ((le_max_right x₀ B₀).trans hgt.le)).le.trans
        (hz_max_Icc ⟨hx₀_gt.le, le_max_left _ _⟩)
  have hf_z_pos : 0 < f z := hf_x₀.trans_le (hz_max x₀ hx₀_gt.le)
  have ha_lt_z : a < z := lt_of_le_of_ne hz_Icc.1 fun h ↦ by
    rw [← h] at hf_z_pos; dsimp only [f] at hf_z_pos
    have : 0 < a ^ (-b) := Real.rpow_pos_of_pos ha_pos (-b); linarith
  have hz10 : 10 < z := ha_ge10.trans ha_lt_z
  have hz3 : 3 ≤ z := by linarith
  have hz0 : 0 < z := by linarith
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hHz_gt : 2 * z ^ (-b) < mertensThetaTail z := by dsimp only [f] at hf_z_pos; linarith
  set φ : ℝ → ℝ := fun t ↦ (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
  have hφ_pos : 0 < φ z := by dsimp only [φ]; positivity
  have hpow_deriv : HasDerivAt (fun t : ℝ ↦ 2 * t ^ (-b)) (-(2 * b * z ^ (-b - 1))) z :=
    ((Real.hasDerivAt_rpow_const (p := -b) (Or.inl hz0.ne')).const_mul 2).congr_deriv (by ring)
  set ψ : ℝ → ℝ → ℝ := fun c u ↦ (c - u) * φ (max 2 u)
  have hψ_cont : ∀ c : ℝ, Continuous (ψ c) := fun c ↦ by
    have hm : Continuous (fun u : ℝ ↦ max (2 : ℝ) u) := continuous_const.max continuous_id
    have hlog_m : Continuous (fun u : ℝ ↦ Real.log (max (2 : ℝ) u)) :=
      hm.log fun u ↦ (lt_of_lt_of_le two_pos (le_max_left 2 u)).ne'
    exact (continuous_const.sub continuous_id).mul ((hlog_m.add continuous_const).div
      ((hm.pow 2).mul (hlog_m.pow 2)) fun u ↦ (mul_pos (sq_pos_of_pos
        (lt_of_lt_of_le two_pos (le_max_left 2 u))) (sq_pos_of_pos
          (Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_left 2 u))))).ne')
  have hψ_prim : ∀ c : ℝ,
      HasDerivAt (fun t : ℝ ↦ mertensThetaTail z - ∫ u in z..t, ψ c u) (-(c - z) * φ z) z :=
    fun c ↦ ((hasDerivAt_const z (mertensThetaTail z)).fun_sub
      (intervalIntegral.integral_hasDerivAt_right ((hψ_cont c).intervalIntegrable z z)
        ((hψ_cont c).stronglyMeasurableAtFilter volume (𝓝 z))
        (hψ_cont c).continuousAt)).congr_deriv
      (by simp only [ψ, max_eq_right (by linarith : (2 : ℝ) ≤ z)]; ring)
  obtain ⟨δ₁, hδ₁_pos, hθ_right⟩ := theta_const_right hz0.le
  have hf_rderiv : HasDerivWithinAt f
      (-(Chebyshev.theta z - z) * φ z + 2 * b * z ^ (-b - 1)) (Set.Ici z) z := by
    have hH_rderiv : HasDerivWithinAt mertensThetaTail (-(Chebyshev.theta z - z) * φ z)
        (Set.Ici z) z := by
      refine (hψ_prim (Chebyshev.theta z)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_
        self_mem_Ici
      filter_upwards [inter_mem_nhdsWithin (Set.Ici z) (Iio_mem_nhds (by linarith : z < z + δ₁))]
        with t ⟨htz, ht_lt⟩
      rw [mertensThetaTail_eq_sub_intervalIntegral (by linarith) htz]
      congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le htz] at hu
      simp only [ψ, φ, max_eq_right (by linarith [hu.1] : (2 : ℝ) ≤ u),
        hθ_right u ⟨hu.1, hu.2.trans_lt ht_lt⟩]
    simpa [sub_neg_eq_add] using hH_rderiv.fun_sub hpow_deriv.hasDerivWithinAt
  have hrderiv_le : -(Chebyshev.theta z - z) * φ z + 2 * b * z ^ (-b - 1) ≤ 0 := by
    refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hf_rderiv).mono_left
      (nhdsWithin_mono z (show Set.Ioi z ⊆ Set.Ici z \ {z} from fun _ ht ↦ ⟨ht.le, ht.ne'⟩))) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : z < t)
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hz_max t (ha_lt_z.le.trans ht.le)))
      (sub_nonneg.mpr ht.le)
  have hz_lt_θ : z < Chebyshev.theta z := by
    have hpos : 0 < 2 * b * z ^ (-b - 1) := by positivity
    linarith [(mul_pos_iff_of_pos_right hφ_pos).mp
      (by linarith : 0 < (Chebyshev.theta z - z) * φ z)]
  obtain ⟨c_L, δ₂, hδ₂_pos, hδ₂_ge, hθ_left, hθ_jump⟩ := theta_const_left (by linarith) ha_lt_z
  have hf_lderiv : HasDerivWithinAt f
      (-(c_L - z) * φ z + 2 * b * z ^ (-b - 1)) (Set.Iic z) z := by
    have hH_lderiv : HasDerivWithinAt mertensThetaTail (-(c_L - z) * φ z) (Set.Iic z) z := by
      refine (hψ_prim c_L).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ self_mem_Iic
      filter_upwards [inter_mem_nhdsWithin (Set.Iic z) (Ioi_mem_nhds (by linarith : z - δ₂ < z))]
        with t ⟨(htz' : t ≤ z), (ht_gt' : z - δ₂ < t)⟩
      have hsplit := mertensThetaTail_eq_sub_intervalIntegral (a := t) (x := z) (by linarith) htz'
      have hswap : ∫ u in t..z, (Chebyshev.theta u - u) * φ u = -(∫ u in z..t, ψ c_L u) := by
        rw [intervalIntegral.integral_symm t z, neg_neg, intervalIntegral.integral_of_le htz',
          intervalIntegral.integral_of_le htz', ← setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          simp only [ψ, φ, max_eq_right (by linarith [hu.1, ht_gt'] : (2 : ℝ) ≤ u),
            hθ_left u ⟨ht_gt'.trans hu.1, hu.2⟩]
      linarith
    simpa [sub_neg_eq_add] using hH_lderiv.fun_sub hpow_deriv.hasDerivWithinAt
  have hlderiv_ge : 0 ≤ -(c_L - z) * φ z + 2 * b * z ^ (-b - 1) := by
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hf_lderiv).mono_left
      (nhdsWithin_mono z (show Set.Iio z ⊆ Set.Iic z \ {z} from fun _ ht ↦ ⟨ht.le, ht.ne⟩))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ha_lt_z)]
      with t (ht : t < z) (hta : a < t)
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hz_max t hta.le)) (sub_nonpos.mpr ht.le)
  have hcL_le : c_L - z ≤ 2 * b * z ^ (1 - b) * Real.log z := by
    rcases le_or_gt (c_L - z) 0 with hle0 | hpos0
    · exact hle0.trans (by positivity)
    · have hφ_ge : (z ^ 2 * Real.log z)⁻¹ ≤ φ z := by
        dsimp only [φ]; rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hz0, hlz]
      have h1 : (c_L - z) / (z ^ 2 * Real.log z) ≤ (c_L - z) * φ z := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hφ_ge hpos0.le
      refine ((div_le_iff₀ (by positivity)).mp (by linarith :
        (c_L - z) / (z ^ 2 * Real.log z) ≤ 2 * b * z ^ (-b - 1))).trans_eq ?_
      have hrp : z ^ (-b - 1) * z ^ 2 = z ^ (1 - b) := by
        rw [← Real.rpow_natCast z 2, ← Real.rpow_add hz0]; congr 1; push_cast; ring
      rw [show 2 * b * z ^ (-b - 1) * (z ^ 2 * Real.log z) =
        2 * b * (z ^ (-b - 1) * z ^ 2) * Real.log z by ring, hrp]
  obtain ⟨hsmall1, _⟩ := hX_thr z ((le_max_right _ _).trans (ha_gt.trans ha_lt_z).le)
  have hθ_sub_le2 : Chebyshev.theta z - z ≤ 2 * z ^ (1 - b) * Real.log z := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : 2 * b ≤ 1)
      (mul_pos (Real.rpow_pos_of_pos hz0 (1 - b)) hlz).le
    have h2 := le_mul_of_one_le_left hlz.le
      (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ z) (by linarith : 0 ≤ 1 - b))
    linarith
  have hθ_le_2z : Chebyshev.theta z ≤ 2 * z := by
    have hrp : z ^ (1 - b) = z * z ^ (-b) := by
      rw [show (1 - b : ℝ) = 1 + -b by ring, Real.rpow_add hz0, Real.rpow_one]
    have : 2 * z ^ (1 - b) * Real.log z ≤ z := by rw [hrp]; nlinarith
    linarith
  have hlog_θ : Real.log (Chebyshev.theta z) + 1 ≤ 2 * Real.log z := by
    have h1 := Real.log_le_log (hz0.trans hz_lt_θ) hθ_le_2z
    have h2 := Real.log_mul two_ne_zero hz0.ne'
    have h3 : Real.log 2 + 1 ≤ Real.log z := by
      have hlt := Real.log_lt_log (by positivity)
        (by linarith [Real.exp_one_lt_d9] : 2 * Real.exp 1 < z)
      rw [Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp] at hlt; linarith
    linarith
  have hconc_lt :
      (Chebyshev.theta z - z) / (z * Real.log z) -
        (Real.log (Real.log (Chebyshev.theta z)) - Real.log (Real.log z)) < z ^ (-b) := by
    have hrp_sq : (z ^ (1 - b)) ^ 2 / z ^ 2 = z ^ (-b) * z ^ (-b) := by
      rw [← Real.rpow_natCast (z ^ (1 - b)) 2, ← Real.rpow_mul hz0.le,
        ← Real.rpow_natCast z 2, ← Real.rpow_sub hz0, ← Real.rpow_add hz0]
      congr 1; push_cast; ring
    calc (Chebyshev.theta z - z) / (z * Real.log z) -
            (Real.log (Real.log (Chebyshev.theta z)) - Real.log (Real.log z))
        ≤ (Chebyshev.theta z - z) ^ 2 * (Real.log (Chebyshev.theta z) + 1) /
            (z ^ 2 * (Real.log z) ^ 2) := concavity_error_le_of_le hz3 hz_lt_θ.le
      _ ≤ (2 * z ^ (1 - b) * Real.log z) ^ 2 * (2 * Real.log z) /
            (z ^ 2 * (Real.log z) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by linarith) hθ_sub_le2 2)
            hlog_θ (by linarith [Real.log_pos (hz_lt_θ.trans_le' (by linarith : (1 : ℝ) ≤ z))])
            (by positivity)) (by positivity)
      _ = (8 * Real.log z * z ^ (-b)) * z ^ (-b) := by
          rw [show (2 * z ^ (1 - b) * Real.log z) ^ 2 * (2 * Real.log z) /
            (z ^ 2 * (Real.log z) ^ 2) = 8 * Real.log z * ((z ^ (1 - b)) ^ 2 / z ^ 2) by
              field_simp [hz0.ne', hlz.ne']; ring, hrp_sq]; ring
      _ < 1 * z ^ (-b) := mul_lt_mul_of_pos_right hsmall1 (Real.rpow_pos_of_pos hz0 (-b))
      _ = z ^ (-b) := one_mul _
  have hQz_lt : modifiedMertensRem z < -(1 * z ^ (-b)) := by
    rw [modifiedMertensRem_eq_neg_mertensThetaTail_sub_add hz3, one_mul]
    linarith [tsum_primeLogDefect_gt_nonneg z]
  obtain ⟨y, hy_gt, hHy_lt⟩ := (hosc 2 z).2
  have hy0 : 0 < y := by linarith
  have hly_ge1 : 1 ≤ Real.log y := by
    simpa [Real.log_exp] using
      (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < y)).le
  obtain ⟨_, hsmall2⟩ :=
    hX_thr y ((le_max_right _ _).trans (ha_gt.trans (ha_lt_z.trans hy_gt)).le)
  have htail_y : (∑' p : ℕ, if y < (p : ℝ) then primeLogDefect p else 0) < y ^ (-b) := by
    refine (tsum_primeLogDefect_gt_le (by linarith [Real.exp_one_lt_d9])).trans_lt ?_
    rw [div_lt_iff₀ (mul_pos hy0 (by linarith))]
    have h1 : 8 * Real.log 4 < y ^ (1 - b) := by
      have := mul_lt_mul_of_pos_right hsmall2 (Real.rpow_pos_of_pos hy0 (1 - b))
      rwa [one_mul, mul_assoc, ← Real.rpow_add hy0, show b - 1 + (1 - b) = 0 by ring,
        Real.rpow_zero, mul_one] at this
    have h2 : y ^ (-b) * (y * Real.log y) = y ^ (1 - b) * Real.log y := by
      rw [show y ^ (-b) * (y * Real.log y) = (y ^ (-b) * y ^ (1 : ℝ)) * Real.log y by
        rw [Real.rpow_one]; ring, ← Real.rpow_add hy0, show -b + 1 = 1 - b by ring]
    rw [h2]; exact h1.trans_le (le_mul_of_one_le_right (Real.rpow_nonneg hy0.le _) hly_ge1)
  have hQy_gt : 1 * y ^ (-b) < modifiedMertensRem y := by
    rw [one_mul]; linarith [modifiedMertensRem_ge_neg_mertensThetaTail_sub (by linarith : 3 ≤ y)]
  exact ⟨y, z, ((le_max_left X 10).trans (le_max_left _ _)).trans_lt (ha_gt.trans ha_lt_z),
    hy_gt, hQy_gt, hQz_lt⟩

end NicolasOscillationTheorem

/-! ### Section 4: Conditional RH Bounds on `mertensLogRem` and `modifiedMertensRem` -/

section ConditionalRHBounds

private lemma abs_log_log_sub_le {x u : ℝ} (hx : 1 < x) (hu : 1 < u) :
    |Real.log (Real.log u) - Real.log (Real.log x)| ≤
      |u - x| / (min x u * Real.log (min x u)) := by
  rcases le_or_gt x u with hle | hgt
  · have hll := Real.log_le_log (Real.log_pos hx) (Real.log_le_log (zero_lt_one.trans hx) hle)
    rw [abs_of_nonneg (sub_nonneg.mpr hll), abs_of_nonneg (sub_nonneg.mpr hle), min_eq_left hle]
    exact log_log_sub_le_div_mul_log hx hu
  · have hll := Real.log_le_log (Real.log_pos hu) (Real.log_le_log (zero_lt_one.trans hu) hgt.le)
    rw [abs_of_nonpos (sub_nonpos.mpr hll), abs_of_neg (sub_neg.mpr hgt), min_eq_right hgt.le]
    simpa [neg_sub] using log_log_sub_le_div_mul_log hu hx

private lemma abs_mertensThetaTail_le_of_rh_bound {X₀ A : ℝ} (hX₀ : 3 ≤ X₀) (hA : 0 < A)
    (hbd : ∀ t : ℝ, X₀ < t → |Chebyshev.theta t - t| ≤ A * Real.sqrt t * (Real.log t) ^ 2)
    {x : ℝ} (hx : X₀ < x) :
    |mertensThetaTail x| ≤ A * (2 * Real.log x + 6) / Real.sqrt x := by
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  set F : ℝ → ℝ := fun t ↦ A * ((-2 * Real.log t - 6) * t ^ (-(1 / 2 : ℝ)))
  set dom : ℝ → ℝ := fun t ↦ A * (Real.log t + 1) * t ^ (-(3 / 2 : ℝ))
  have hd : ∀ t ∈ Set.Ici x, HasDerivAt F (dom t) t := fun t ht ↦ by
    have ht0 : 0 < t := hx0.trans_le ht
    have h1 : HasDerivAt (fun v : ℝ ↦ -2 * Real.log v - 6) (-2 * t⁻¹) t := by
      simpa using ((Real.hasDerivAt_log ht0.ne').const_mul (-2)).sub_const 6
    refine ((h1.mul (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht0.ne'))).const_mul
      A).congr_deriv ?_
    have hinv : t⁻¹ * t ^ (-(1 / 2 : ℝ)) = t ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0]; congr 1; norm_num
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; dsimp only [dom]
    linear_combination -2 * A * hinv
  have hint_dom : IntegrableOn dom (Set.Ioi x) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1) hx0).const_mul
      (5 * A)).mono' ((measurable_const.mul (Real.measurable_log.add measurable_const)).mul
        (measurable_id.pow_const _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
    have ht1 : 1 < t := hx1.trans ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [Real.norm_of_nonneg (by dsimp only [dom]; have := Real.log_pos ht1; positivity)]
    have hlog : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
      linarith [Real.log_le_rpow_div ht0.le (by norm_num : (0 : ℝ) < 1 / 4)]
    have hone : (1 : ℝ) ≤ t ^ (1 / 4 : ℝ) := Real.one_le_rpow ht1.le (by norm_num)
    calc A * (Real.log t + 1) * t ^ (-(3 / 2 : ℝ))
        ≤ A * (5 * t ^ (1 / 4 : ℝ)) * t ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hA.le) (by positivity)
      _ = 5 * A * t ^ (-(5 / 4 : ℝ)) := by
          rw [show A * (5 * t ^ (1 / 4 : ℝ)) * t ^ (-(3 / 2 : ℝ)) =
            5 * A * (t ^ (1 / 4 : ℝ) * t ^ (-(3 / 2 : ℝ))) by ring, ← Real.rpow_add ht0]
          congr 2; norm_num
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ ↦
        (-2 * A) * (Real.log t * t ^ (-(1 / 2 : ℝ))) - (6 * A) * t ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero, sub_zero, pow_one] using
        ((tendsto_log_pow_mul_rpow_neg 1 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (-2 * A)).sub
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (6 * A))
    exact hsub.congr fun t ↦ by dsimp only [F]; ring
  have hval : ∫ t in Set.Ioi x, dom t = A * (2 * Real.log x + 6) / Real.sqrt x := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_dom hlim]
    simp only [F, Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow]; ring
  rw [mertensThetaTail_def, ← Real.norm_eq_abs, ← hval]
  refine norm_integral_le_of_norm_le hint_dom ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
  have ht1 : 1 < t := hx1.trans ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlt : 0 < Real.log t := Real.log_pos ht1
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))]
  have hpow : Real.sqrt t / t ^ 2 = t ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]; congr 1; norm_num
  calc |Chebyshev.theta t - t| * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
      ≤ (A * Real.sqrt t * (Real.log t) ^ 2) * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) :=
        mul_le_mul_of_nonneg_right (hbd t (hx.trans ht)) (by positivity)
    _ = dom t := by dsimp only [dom]; rw [← hpow]; field_simp [ht0.ne', hlt.ne']

/-- Under `RiemannHypothesis`, for every $\varepsilon > 0$ there exists $X_0 > 0$ such that
$|R(x) - Q(x)| < (1 + \varepsilon) \log x / (8\pi\sqrt{x})$ for all $x > X_0$. -/
theorem exists_abs_mertensLogRem_sub_modifiedMertensRem_lt_of_rh (h : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
      |mertensLogRem x - modifiedMertensRem x| <
        (1 + ε) * Real.log x / (8 * Real.pi * Real.sqrt x) := by
  obtain ⟨X₁, _, hX₁⟩ :=
    PaperLib.Chebyshev.exists_abs_theta_sub_lt_sqrt_mul_log_sq_div_eight_pi_of_rh h
  set α : ℝ := min (1 / 2) (ε / (4 * (1 + ε)))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have h1mα_pos : 0 < 1 - α := by linarith [min_le_left (1 / 2 : ℝ) (ε / (4 * (1 + ε)))]
  have hα_sq : 1 < (1 + ε) * (1 - α) ^ 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + ε))).mp
      (min_le_right (1 / 2 : ℝ) (ε / (4 * (1 + ε))))
    nlinarith [sq_nonneg α]
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    (((tendsto_log_pow_mul_rpow_neg 2 (by norm_num : (0 : ℝ) < 1 / 2)).eventually
      (gt_mem_nhds (by positivity : 0 < 8 * Real.pi * α))).and
      ((Real.tendsto_log_atTop.const_mul_atTop hα_pos).eventually
        (eventually_ge_atTop (-Real.log (1 - α)))))
  refine ⟨max (max X₁ 4) X₂, by positivity, fun x hx ↦ ?_⟩
  have hx1 : X₁ < x := ((le_max_left X₁ 4).trans (le_max_left _ _)).trans_lt hx
  have hx4 : 4 < x := ((le_max_right X₁ 4).trans (le_max_left _ _)).trans_lt hx
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  obtain ⟨hsmall, hlog_ge⟩ := hX₂ x ((le_max_right _ _).trans hx.le)
  have hth := hX₁ x hx1
  have hαx : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) ≤ α * x := by
    rw [div_le_iff₀ (by positivity), show Real.sqrt x * (Real.log x) ^ 2 =
      x * ((Real.log x) ^ 2 * x ^ (-(1 / 2 : ℝ))) by
        rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow]
        field_simp [hsqx.ne']; nlinarith [Real.mul_self_sqrt hx0.le]]
    nlinarith [Real.pi_pos]
  have hmin_ge : (1 - α) * x ≤ min x (Chebyshev.theta x) :=
    le_min (by nlinarith) (by linarith [(abs_lt.mp hth).1])
  have hmin_gt1 : 1 < min x (Chebyshev.theta x) := by
    nlinarith [min_le_left (1 / 2 : ℝ) (ε / (4 * (1 + ε)))]
  have hlog_min : (1 - α) * Real.log x ≤ Real.log (min x (Chebyshev.theta x)) := by
    have h1 := Real.log_le_log (by positivity) hmin_ge
    rw [Real.log_mul h1mα_pos.ne' hx0.ne'] at h1; linarith
  have hden_ge : (1 - α) ^ 2 * (x * Real.log x) ≤
      min x (Chebyshev.theta x) * Real.log (min x (Chebyshev.theta x)) := by
    linarith [mul_le_mul hmin_ge hlog_min (by positivity) (by linarith)]
  rw [mertensLogRem_sub_modifiedMertensRem]
  have h1 := (abs_log_log_sub_le (by linarith)
    (PaperLib.Chebyshev.one_lt_theta_of_three_le (x := x) (by linarith))).trans_lt
      ((div_lt_div_of_pos_right hth
        (mul_pos (zero_lt_one.trans hmin_gt1) (Real.log_pos hmin_gt1))).trans_le
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge))
  have h2 : (Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) / ((1 - α) ^ 2 * (x * Real.log x)) =
      ((1 - α) ^ 2)⁻¹ * (Real.log x / (8 * Real.pi * Real.sqrt x)) := by
    field_simp [hsqx.ne', hlx.ne', Real.pi_pos.ne', h1mα_pos.ne']
    nlinarith [Real.mul_self_sqrt hx0.le]
  rw [h2] at h1
  have hα_inv : ((1 - α) ^ 2)⁻¹ < 1 + ε :=
    (inv_lt_iff_one_lt_mul₀ (sq_pos_of_pos h1mα_pos)).mpr (by linarith)
  exact h1.trans ((mul_lt_mul_of_pos_right hα_inv (by positivity)).trans_eq (by ring))

/-- Under `RiemannHypothesis`, there exists $X_0 > 0$ such that
$|Q(x)| < \log x / (3\pi\sqrt{x})$ for all $x > X_0$. -/
theorem exists_abs_modifiedMertensRem_lt_of_rh (h : RiemannHypothesis) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
      |modifiedMertensRem x| < Real.log x / (3 * Real.pi * Real.sqrt x) := by
  obtain ⟨X₁, _, hX₁⟩ :=
    PaperLib.Chebyshev.exists_abs_theta_sub_lt_sqrt_mul_log_sq_div_eight_pi_of_rh h
  set η : ℝ := min (4 * Real.pi) (2 * Real.pi / 9)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη2 : 0 < 1 / (288 * Real.pi * Real.log 4) := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num); positivity
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp
    ((((tendsto_log_pow_mul_rpow_neg 2 (by norm_num : (0 : ℝ) < 1 / 2)).eventually
      (gt_mem_nhds hη)).and ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually
      (gt_mem_nhds hη2))).and (Real.tendsto_log_atTop.eventually (eventually_gt_atTop (27 : ℝ))))
  refine ⟨max (max X₁ 10) X₂, by positivity, fun x hx ↦ ?_⟩
  have hx1 : X₁ < x := ((le_max_left X₁ 10).trans (le_max_left _ _)).trans_lt hx
  have hx10 : 10 < x := ((le_max_right X₁ 10).trans (le_max_left _ _)).trans_lt hx
  have hx3 : 3 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  obtain ⟨⟨hsq_lt, hhalf_lt⟩, hlog27⟩ := hX₂ x ((le_max_right _ _).trans hx.le)
  have hH_le : |mertensThetaTail x| ≤
      Real.log x / (4 * Real.pi * Real.sqrt x) + 3 / (4 * Real.pi * Real.sqrt x) :=
    (abs_mertensThetaTail_le_of_rh_bound (X₀ := max X₁ 3) (A := 1 / (8 * Real.pi))
      (le_max_right X₁ 3) (by positivity)
      (fun t ht ↦ (hX₁ t ((le_max_left X₁ 3).trans_lt ht)).le.trans_eq (by ring))
      (lt_of_le_of_lt ((max_le (le_max_left X₁ 10) (by norm_num)).trans (le_max_left _ _))
        hx)).trans_eq (by field_simp [Real.pi_pos.ne', hsqx.ne']; ring)
  have h1_lt : 3 / (4 * Real.pi * Real.sqrt x) < Real.log x / (36 * Real.pi * Real.sqrt x) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_lt_mul_of_pos_right hlog27 (by positivity : 0 < 4 * Real.pi * Real.sqrt x)]
  have hT_lt : (∑' p : ℕ, if x < (p : ℝ) then primeLogDefect p else 0) <
      Real.log x / (36 * Real.pi * Real.sqrt x) := by
    refine (tsum_primeLogDefect_gt_le (by linarith [Real.exp_one_lt_d9])).trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, inv_lt_comm₀ hsqx (by positivity),
      one_div, inv_inv] at hhalf_lt
    have hl2 : 1 ≤ (Real.log x) ^ 2 := by nlinarith
    calc 8 * Real.log 4 * (36 * Real.pi * Real.sqrt x)
        = (288 * Real.pi * Real.log 4) * Real.sqrt x := by ring
      _ < Real.sqrt x * Real.sqrt x := mul_lt_mul_of_pos_right hhalf_lt hsqx
      _ ≤ x * (Real.log x) ^ 2 := by rw [hsq_sq]; nlinarith
      _ = Real.log x * (x * Real.log x) := by ring
  have hth := hX₁ x hx1
  have hhalf_x : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) ≤ x / 2 := by
    rw [div_le_iff₀ (by positivity), show Real.sqrt x * (Real.log x) ^ 2 =
      x * ((Real.log x) ^ 2 * x ^ (-(1 / 2 : ℝ))) by
        rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow]; field_simp [hsqx.ne']; nlinarith]
    nlinarith [hsq_lt.trans_le (min_le_left _ _)]
  have hmin_ge : x / 2 ≤ min x (Chebyshev.theta x) :=
    le_min (by linarith) (by linarith [(abs_lt.mp hth).1])
  have hmax_le : max x (Chebyshev.theta x) ≤ 2 * x :=
    max_le (by linarith) (by linarith [(abs_lt.mp hth).2])
  have hlog_min : (1 / 2 : ℝ) * Real.log x ≤ Real.log (min x (Chebyshev.theta x)) := by
    have h1 := Real.log_le_log (by positivity) hmin_ge
    rw [Real.log_div hx0.ne' two_ne_zero] at h1; linarith [Real.log_two_lt_d9]
  have hlog_max : Real.log (max x (Chebyshev.theta x)) + 1 ≤ 2 * Real.log x := by
    have h1 := Real.log_le_log (by linarith [le_max_left x (Chebyshev.theta x)]) hmax_le
    rw [Real.log_mul two_ne_zero hx0.ne'] at h1; linarith [Real.log_two_lt_d9]
  have hE_lt :
      (Chebyshev.theta x - x) / (x * Real.log x) -
        (Real.log (Real.log (Chebyshev.theta x)) - Real.log (Real.log x)) <
      Real.log x / (36 * Real.pi * Real.sqrt x) := by
    have hsq_th : (Chebyshev.theta x - x) ^ 2 ≤
        (Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hth.le 2
    have hden_ge : (1 / 4 : ℝ) * x ^ 2 * (Real.log x) ^ 2 ≤
        (x * Real.log x) *
          (min x (Chebyshev.theta x) * Real.log (min x (Chebyshev.theta x))) := by
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul hmin_ge hlog_min (by positivity)
        (by linarith)) (by positivity : 0 ≤ x * Real.log x)]
    have hE1 : (Chebyshev.theta x - x) / (x * Real.log x) -
          (Real.log (Real.log (Chebyshev.theta x)) - Real.log (Real.log x)) ≤
        (Real.log x) ^ 3 / (8 * Real.pi ^ 2 * x) :=
      (concavity_error_le_general (by linarith)
        (PaperLib.Chebyshev.one_lt_theta_of_three_le hx3)).trans
        ((div_le_div₀ (by positivity) (mul_le_mul hsq_th hlog_max
          (by linarith [Real.log_pos (by linarith [le_max_left x (Chebyshev.theta x)] :
            1 < max x (Chebyshev.theta x))]) (by positivity)) (by positivity) hden_ge).trans_eq
          (by field_simp [hx0.ne', hlx.ne', Real.pi_pos.ne']; rw [Real.sq_sqrt hx0.le]; ring))
    refine hE1.trans_lt ?_
    have hlt2 := hsq_lt.trans_le (min_le_right (4 * Real.pi) (2 * Real.pi / 9))
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      div_lt_div_iff₀ hsqx (by norm_num)] at hlt2
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hlt2
      (by positivity : 0 < 4 * Real.pi * Real.log x * Real.sqrt x)
    rw [show 2 * Real.pi * Real.sqrt x * (4 * Real.pi * Real.log x * Real.sqrt x) =
      Real.log x * (8 * Real.pi ^ 2 * (Real.sqrt x * Real.sqrt x)) by ring, hsq_sq] at hmul
    linarith
  have hQ_abs : |modifiedMertensRem x| ≤ |mertensThetaTail x| +
      (∑' p : ℕ, if x < (p : ℝ) then primeLogDefect p else 0) +
      ((Chebyshev.theta x - x) / (x * Real.log x) -
        (Real.log (Real.log (Chebyshev.theta x)) - Real.log (Real.log x))) := by
    rw [modifiedMertensRem_eq_neg_mertensThetaTail_sub_add hx3, abs_le]
    have := tsum_primeLogDefect_gt_nonneg x; have := concavity_error_nonneg hx3
    exact ⟨by linarith [le_abs_self (mertensThetaTail x)],
      by linarith [neg_abs_le (mertensThetaTail x)]⟩
  linarith [show Real.log x / (4 * Real.pi * Real.sqrt x) +
      3 * (Real.log x / (36 * Real.pi * Real.sqrt x)) =
      Real.log x / (3 * Real.pi * Real.sqrt x) by ring]

/-- Under `RiemannHypothesis`, there exists $X_0 > 0$ such that
$|R(x)| < \log x / (2\pi\sqrt{x})$ for all $x > X_0$. -/
theorem exists_abs_mertensLogRem_lt_of_rh (h : RiemannHypothesis) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
      |mertensLogRem x| < Real.log x / (2 * Real.pi * Real.sqrt x) := by
  obtain ⟨X₁, _, hX₁⟩ :=
    exists_abs_mertensLogRem_sub_modifiedMertensRem_lt_of_rh h (ε := 1 / 3) (by norm_num)
  obtain ⟨X₂, _, hX₂⟩ := exists_abs_modifiedMertensRem_lt_of_rh h
  refine ⟨max X₁ X₂, by positivity, fun x hx ↦ ?_⟩
  have htri : |mertensLogRem x| ≤
      |mertensLogRem x - modifiedMertensRem x| + |modifiedMertensRem x| := by
    simpa [sub_add_cancel] using abs_add_le (mertensLogRem x - modifiedMertensRem x)
      (modifiedMertensRem x)
  linarith [hX₁ x ((le_max_left X₁ X₂).trans_lt hx), hX₂ x ((le_max_right X₁ X₂).trans_lt hx),
    show (1 + 1 / 3 : ℝ) * Real.log x / (8 * Real.pi * Real.sqrt x) +
      Real.log x / (3 * Real.pi * Real.sqrt x) = Real.log x / (2 * Real.pi * Real.sqrt x) by ring]

/-- Under `RiemannHypothesis`, for every $\varepsilon > 0$ there exists $C > 0$ such that
$|Q(x)| < C x^{-1/2 + \varepsilon}$ for all real $x \ge 3$. -/
theorem exists_abs_modifiedMertensRem_lt_rpow_of_rh (h : RiemannHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → |modifiedMertensRem x| < C * x ^ (-(1 / 2 : ℝ) + ε) := by
  obtain ⟨X₁, _, hX₁⟩ := exists_abs_modifiedMertensRem_lt_of_rh h
  set X₂ : ℝ := max X₁ 3
  set M_lo : ℝ := mertensLogSum X₂ + |Real.eulerMascheroniConstant| +
    |Real.log (Real.log (Chebyshev.theta 3))| + |Real.log (Real.log (Chebyshev.theta X₂))| + 1
  set m_pow : ℝ := min ((3 : ℝ) ^ (-(1 / 2 : ℝ) + ε)) (X₂ ^ (-(1 / 2 : ℝ) + ε))
  have hm_pow_pos : 0 < m_pow := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by linarith [le_max_right X₁ 3]) _)
  set C : ℝ := max (1 / (3 * Real.pi * ε)) (M_lo / m_pow)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  rcases le_or_gt x X₂ with hle | hgt
  · have hll_lo := Real.log_le_log (PaperLib.Chebyshev.log_theta_pos_of_three_le le_rfl)
      (Real.log_le_log
        (zero_lt_one.trans (PaperLib.Chebyshev.one_lt_theta_of_three_le le_rfl))
        (Chebyshev.theta_mono hx))
    have hll_hi := Real.log_le_log (PaperLib.Chebyshev.log_theta_pos_of_three_le hx)
      (Real.log_le_log (zero_lt_one.trans (PaperLib.Chebyshev.one_lt_theta_of_three_le hx))
        (Chebyshev.theta_mono hle))
    have hll_abs : |Real.log (Real.log (Chebyshev.theta x))| ≤
        |Real.log (Real.log (Chebyshev.theta 3))| +
          |Real.log (Real.log (Chebyshev.theta X₂))| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log (Real.log (Chebyshev.theta 3))),
          abs_nonneg (Real.log (Real.log (Chebyshev.theta X₂)))],
        by linarith [le_abs_self (Real.log (Real.log (Chebyshev.theta X₂))),
          abs_nonneg (Real.log (Real.log (Chebyshev.theta 3)))]⟩
    have hQ_lt : |modifiedMertensRem x| < M_lo := by
      rw [modifiedMertensRem_def]
      have hsum_bd : |mertensLogSum x| ≤ mertensLogSum X₂ := by
        rw [abs_of_nonneg (mertensLogSum_nonneg x)]; exact mertensLogSum_mono hle
      dsimp only [M_lo]
      linarith [abs_sub (mertensLogSum x - Real.log (Real.log (Chebyshev.theta x)))
        Real.eulerMascheroniConstant,
        abs_sub (mertensLogSum x) (Real.log (Real.log (Chebyshev.theta x)))]
    have hpow_ge : m_pow ≤ x ^ (-(1 / 2 : ℝ) + ε) := by
      rcases le_or_gt (0 : ℝ) (-(1 / 2 : ℝ) + ε) with hnn | hneg
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hx hnn)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hx0 hle hneg.le)
    have hm_eq : M_lo = (M_lo / m_pow) * m_pow := by field_simp [hm_pow_pos.ne']
    exact hQ_lt.trans_le
      (hm_eq.le.trans (mul_le_mul (le_max_right _ _) hpow_ge hm_pow_pos.le (by positivity)))
  · have hrp : x ^ ε / Real.sqrt x = x ^ (-(1 / 2 : ℝ) + ε) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx0]; congr 1; ring
    exact (hX₁ x ((le_max_left X₁ 3).trans_lt hgt)).trans_le
      ((div_le_div_of_nonneg_right (Real.log_le_rpow_div hx0.le hε) (by positivity)).trans
        ((by rw [← hrp]; ring :
          x ^ ε / ε / (3 * Real.pi * Real.sqrt x) =
            (1 / (3 * Real.pi * ε)) * x ^ (-(1 / 2 : ℝ) + ε)).le.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx0.le _))))

end ConditionalRHBounds

end PaperLib.EulerProduct
