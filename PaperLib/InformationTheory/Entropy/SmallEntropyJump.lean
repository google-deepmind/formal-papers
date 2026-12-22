module

public import PaperLib.InformationTheory.Entropy.CompactGroup
public import PaperLib.InformationTheory.Entropy.CompactGroupJump

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity

/-!
# Small Relative-Entropy Convolution Jumps on Compact Abelian Groups

This module establishes an unconditional linear-in-KL convolution entropy-jump inequality for pairs
of Borel probability measures with small Kullback–Leibler divergence against normalized Haar
measure on any compact second-countable additive abelian topological group, without requiring
connectedness.

## Main results

- `PaperLib.InformationTheory.hellinger_conv_klDiv_sub_le`: pointwise Hellinger–Young lower bound
  on the relative-entropy drop `D(P₁ ‖ μ_G) - D(P₁ ∗ P₂ ‖ μ_G)` for density-represented
  probability measures on a compact second-countable additive topological group `G`.
- `PaperLib.InformationTheory.haarDiffEntropy_conv_sub_avg_ge_of_small_kl`: whenever
  `D(P₁ ‖ μ_G) ≤ 3 / 10` and `D(P₂ ‖ μ_G) ≤ 3 / 10` on a compact second-countable additive abelian
  topological group `G`, the one-step Haar differential entropy jump satisfies
  `h_G(P₁ ∗ P₂) - (h_G(P₁) + h_G(P₂)) / 2 ≥ max (D(P₁ ‖ μ_G)) (D(P₂ ‖ μ_G)) / 240`.
- `PaperLib.InformationTheory.gavalakisJumpBound_le_of_small_kl`: immediate specialization showing
  that the quintic entropy-jump lower bound holds unconditionally in the
  small-relative-entropy regime `D(P₁ ‖ μ_G), D(P₂ ‖ μ_G) ≤ 3 / 10`.

## Implementation notes

The proof splits into two regimes according to whether at least half of the relative entropy
`D(P₁ ‖ μ_G)` concentrates on the spike set `{x | f x > exp 10}`:
1. In the non-spiky regime, the relative entropy is controlled by the squared Hellinger distance
   via `klFun u ≤ 12 * (√u - 1)^2` on `[0, exp 10]`, while `hellinger_conv_klDiv_sub_le` together
   with Pinsker's inequality yields a linear entropy drop proportional to `1 - 2 * D(P₂ ‖ μ_G)`.
2. In the spiky regime, decomposing `P₁` and `P₂` into bounded and spike components and applying
   convexity of relative entropy together with convolution monotonicity yields a linear entropy
   jump.

## References

- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  doi:10.1002/047174882x.
- T. Tao, *Sumset and inverse sumset theory for Shannon entropy*, Combin. Probab. Comput. **19**
  (2010), 603–639, doi:10.1017/s0963548309990642.
* Sharang M. Sriramu, Lampros Gavalakis, Ioannis Kontoyiannis, Aaron B. Wagner, *Polarization on
  Bounded Euclidean Spaces and More General Compact Groups*, arXiv:2610.32760 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

open _root_.InformationTheory (klDiv klFun klFun_apply klFun_nonneg klDiv_ne_top_iff
  klDiv_eq_integral_klFun integrable_klFun_rnDeriv_iff klDiv_conv_le_left klDiv_conv_le_right
  klDiv_smul_add_smul_le_add haarDiffEntropy toReal_haarDiffEntropy
  measurePreserving_addShear addShearMeasurableEquiv_symm_apply)

namespace PaperLib.InformationTheory

/-! ### Elementary scalar inequalities -/

section ScalarInequalities

private lemma sq_sqrt_sub_le_mul_log_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a * Real.log a - a * Real.log b - a + b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [Real.sq_sqrt hb.le]
  · set r : ℝ := Real.sqrt (a / b)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos ha_pos hb)
    have hr_sq : r ^ 2 = a / b := Real.sq_sqrt (div_pos ha_pos hb).le
    have ha_eq : a = b * r ^ 2 := by rw [hr_sq, mul_div_cancel₀ _ hb.ne']
    have hsqrt_a : Real.sqrt a = Real.sqrt b * r := by
      rw [ha_eq, Real.sqrt_mul hb.le, Real.sqrt_sq hr_pos.le]
    have hlog : Real.log a - Real.log b = 2 * Real.log r := by
      rw [← Real.log_div ha_pos.ne' hb.ne', ← hr_sq, Real.log_pow]; ring
    have hkl : 0 ≤ klFun r := klFun_nonneg hr_pos.le
    rw [klFun_apply] at hkl
    have hnonneg : 0 ≤ 2 * b * r * (r * Real.log r + 1 - r) := by positivity
    have hid :
        (a * Real.log a - a * Real.log b - a + b) - (Real.sqrt a - Real.sqrt b) ^ 2 =
          2 * b * r * (r * Real.log r + 1 - r) := by
      have h1 : a * Real.log a - a * Real.log b = a * (Real.log a - Real.log b) := by ring
      rw [h1, hlog, hsqrt_a, ha_eq]
      nlinarith [Real.sq_sqrt hb.le]
    linarith

private lemma klFun_le_twelve_mul_sq_sqrt_sub_one {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ Real.exp 10) :
    klFun u ≤ 12 * (Real.sqrt u - 1) ^ 2 := by
  rw [klFun_apply]
  rcases hu0.eq_or_lt with rfl | hu_pos
  · norm_num
  · set r : ℝ := Real.sqrt u
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
    have hr_sq : r ^ 2 = u := Real.sq_sqrt hu0
    have hr_le : r ≤ Real.exp 5 := by
      rw [← Real.sqrt_sq (Real.exp_pos 5).le]
      refine Real.sqrt_le_sqrt ?_
      have hexp : Real.exp 5 ^ 2 = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
      rwa [hexp]
    let h : ℝ → ℝ := fun x ↦ 12 * (x - 1) ^ 2 - (2 * x ^ 2 * Real.log x - x ^ 2 + 1)
    let h' : ℝ → ℝ := fun x ↦ 24 * (x - 1) - 4 * x * Real.log x
    have hh_deriv : ∀ x : ℝ, 0 < x → HasDerivAt h (h' x) x := fun x hx ↦ by
      have hd_sub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have hd1 : HasDerivAt (fun t : ℝ ↦ 12 * (t - 1) ^ 2) (24 * (x - 1)) x := by
        have hfun : (fun t : ℝ ↦ 12 * (t - 1) ^ 2) = fun t ↦ 12 * ((t - 1) * (t - 1)) := by
          ext t; ring
        rw [hfun]
        exact ((hd_sub.mul hd_sub).const_mul 12).congr_deriv (by ring)
      have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
        (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
      have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 * Real.log t)
          (4 * x * Real.log x + 2 * x) x := by
        have hp : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x :=
          (hd_sq.const_mul 2).congr_deriv (by ring)
        exact (hp.mul (Real.hasDerivAt_log hx.ne')).congr_deriv (by field_simp [hx.ne'])
      have hd23 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 * Real.log t - t ^ 2 + 1)
          (4 * x * Real.log x) x :=
        ((hd2.sub hd_sq).add_const 1).congr_deriv (by ring)
      exact hd1.sub hd23
    have hh'_deriv : ∀ x : ℝ, 0 < x → HasDerivAt h' (20 - 4 * Real.log x) x := fun x hx ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 24 * (t - 1)) 24 x :=
        (((hasDerivAt_id x).sub_const 1).const_mul 24).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ 4 * t * Real.log t) (4 * Real.log x + 4) x := by
        have hp : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x :=
          ((hasDerivAt_id x).const_mul 4).congr_deriv (by ring)
        exact (hp.mul (Real.hasDerivAt_log hx.ne')).congr_deriv (by field_simp [hx.ne'])
      exact (hd1.sub hd2).congr_deriv (by ring)
    have hh'_mono : MonotoneOn h' (Set.Ioc 0 (Real.exp 5)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
        (fun x hx ↦ (hh'_deriv x hx.1).continuousAt.continuousWithinAt) ?_ ?_
      · rw [interior_Ioc]
        exact fun x hx ↦ (hh'_deriv x hx.1).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc]
        intro x hx
        rw [(hh'_deriv x hx.1).deriv]
        have hlog_le : Real.log x ≤ 5 := by
          rw [← Real.log_exp 5]; exact Real.log_le_log hx.1 hx.2.le
        linarith
    have hh'_one : h' 1 = 0 := by simp [h']
    have hh_one : h 1 = 0 := by simp [h]
    have h1_mem : (1 : ℝ) ∈ Set.Ioc 0 (Real.exp 5) :=
      ⟨by norm_num, Real.one_le_exp (by norm_num)⟩
    have hh_nonneg : 0 ≤ h r := by
      rcases le_or_gt r 1 with hr1 | hr1
      · have hanti : AntitoneOn h (Set.Ioc 0 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
            (fun x hx ↦ (hh_deriv x hx.1).continuousAt.continuousWithinAt) ?_ ?_
          · rw [interior_Ioc]
            exact fun x hx ↦ (hh_deriv x hx.1).differentiableAt.differentiableWithinAt
          · rw [interior_Ioc]
            intro x hx
            rw [(hh_deriv x hx.1).deriv, ← hh'_one]
            exact hh'_mono ⟨hx.1, hx.2.le.trans h1_mem.2⟩ h1_mem hx.2.le
        rw [← hh_one]
        exact hanti ⟨hr_pos, hr1⟩ ⟨by norm_num, le_rfl⟩ hr1
      · have hmono : MonotoneOn h (Set.Icc 1 (Real.exp 5)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun x hx ↦
              (hh_deriv x (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt)
            ?_ ?_
          · rw [interior_Icc]
            exact fun x hx ↦
              (hh_deriv x (lt_trans zero_lt_one hx.1)).differentiableAt.differentiableWithinAt
          · rw [interior_Icc]
            intro x hx
            rw [(hh_deriv x (lt_trans zero_lt_one hx.1)).deriv, ← hh'_one]
            exact hh'_mono h1_mem ⟨lt_trans zero_lt_one hx.1, hx.2.le⟩ hx.1.le
        rw [← hh_one]
        exact hmono ⟨le_rfl, h1_mem.2⟩ ⟨hr1.le, hr_le⟩ hr1.le
    have hlog_u : u * Real.log u + 1 - u = 2 * r ^ 2 * Real.log r - r ^ 2 + 1 := by
      rw [← hr_sq, Real.log_pow]; ring
    dsimp only [h] at hh_nonneg
    linarith

private lemma three_mul_sq_sub_one_le_mul_klFun {u : ℝ} (hu : 0 ≤ u) :
    3 * (u - 1) ^ 2 ≤ (4 + 2 * u) * klFun u := by
  rw [klFun_apply]
  rcases hu.eq_or_lt with rfl | hu_pos
  · norm_num
  · let k : ℝ → ℝ := fun x ↦ (4 + 2 * x) * (x * Real.log x + 1 - x) - 3 * (x - 1) ^ 2
    let k' : ℝ → ℝ := fun x ↦ (4 * x + 4) * Real.log x - 8 * (x - 1)
    have hk_deriv : ∀ x : ℝ, 0 < x → HasDerivAt k (k' x) x := fun x hx ↦ by
      have hd_kl : HasDerivAt (fun t : ℝ ↦ t * Real.log t + 1 - t) (Real.log x) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
          (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
        exact ((h1.add_const 1).sub (hasDerivAt_id x)).congr_deriv (by field_simp [hx.ne']; ring)
      have hd_lin : HasDerivAt (fun t : ℝ ↦ 4 + 2 * t) 2 x :=
        (((hasDerivAt_id x).const_mul 2).const_add 4).congr_deriv (by ring)
      have hd_sq : HasDerivAt (fun t : ℝ ↦ 3 * (t - 1) ^ 2) (6 * (x - 1)) x := by
        have hd_sub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
        have hfun : (fun t : ℝ ↦ 3 * (t - 1) ^ 2) = fun t ↦ 3 * ((t - 1) * (t - 1)) := by
          ext t; ring
        rw [hfun]
        exact ((hd_sub.mul hd_sub).const_mul 3).congr_deriv (by ring)
      exact ((hd_lin.mul hd_kl).sub hd_sq).congr_deriv (by dsimp only [k']; ring)
    have hk'_deriv : ∀ x : ℝ, 0 < x → HasDerivAt k' (4 * (Real.log x + 1 / x - 1)) x :=
      fun x hx ↦ by
        have hd1 : HasDerivAt (fun t : ℝ ↦ 4 * t + 4) 4 x :=
          (((hasDerivAt_id x).const_mul 4).add_const 4).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun t : ℝ ↦ 8 * (t - 1)) 8 x :=
          (((hasDerivAt_id x).sub_const 1).const_mul 8).congr_deriv (by ring)
        exact ((hd1.mul (Real.hasDerivAt_log hx.ne')).sub hd2).congr_deriv
          (by field_simp [hx.ne']; ring)
    have hk'_mono : MonotoneOn k' (Set.Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun x hx ↦ (hk'_deriv x hx).continuousAt.continuousWithinAt) ?_ ?_
      · rw [interior_Ioi]
        exact fun x hx ↦ (hk'_deriv x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Ioi]
        intro x hx
        rw [(hk'_deriv x hx).deriv]
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
        rw [Real.log_inv, ← one_div] at hlog
        linarith
    have hk'_one : k' 1 = 0 := by simp [k']
    have hk_one : k 1 = 0 := by simp [k]
    have hk_nonneg : 0 ≤ k u := by
      rcases le_or_gt u 1 with hu1 | hu1
      · have hanti : AntitoneOn k (Set.Ioc 0 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
            (fun x hx ↦ (hk_deriv x hx.1).continuousAt.continuousWithinAt) ?_ ?_
          · rw [interior_Ioc]
            exact fun x hx ↦ (hk_deriv x hx.1).differentiableAt.differentiableWithinAt
          · rw [interior_Ioc]
            intro x hx
            rw [(hk_deriv x hx.1).deriv, ← hk'_one]
            exact hk'_mono hx.1 zero_lt_one hx.2.le
        rw [← hk_one]
        exact hanti ⟨hu_pos, hu1⟩ ⟨zero_lt_one, le_rfl⟩ hu1
      · have hmono : MonotoneOn k (Set.Ici 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
            (fun x hx ↦
              (hk_deriv x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt)
            ?_ ?_
          · rw [interior_Ici]
            exact fun x hx ↦
              (hk_deriv x (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt
          · rw [interior_Ici]
            intro x hx
            rw [(hk_deriv x (lt_trans zero_lt_one hx)).deriv, ← hk'_one]
            exact hk'_mono zero_lt_one (lt_trans zero_lt_one hx) hx.le
        rw [← hk_one]
        exact hmono le_rfl hu1.le hu1.le
    dsimp only [k] at hk_nonneg
    linarith

private lemma mul_log_inv_le_one_fifth {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 30) :
    r * Real.log (1 / r) ≤ 1 / 5 := by
  have hexp4 : (30 : ℝ) < Real.exp 4 := by
    have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have h2 : (5 / 4 : ℝ) ^ 16 ≤ Real.exp (1 / 4) ^ 16 := pow_le_pow_left₀ (by norm_num) h1 16
    have h3 : Real.exp (1 / 4) ^ 16 = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h3] at h2
    have h4 : (30 : ℝ) < (5 / 4 : ℝ) ^ 16 := by norm_num
    linarith
  have hlog30 : Real.log 30 ≤ 4 := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (by norm_num) hexp4.le
  have hlog_split : Real.log (1 / r) = Real.log 30 + Real.log (1 / (30 * r)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; field_simp [hr0.ne']
  have hlog_rem : Real.log (1 / (30 * r)) ≤ 1 / (30 * r) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hmul_rem : r * Real.log (1 / (30 * r)) ≤ 1 / 30 - r := by
    have h := mul_le_mul_of_nonneg_left hlog_rem hr0.le
    have hsimp : r * (1 / (30 * r) - 1) = 1 / 30 - r := by field_simp [hr0.ne']
    linarith
  have hmul30 : r * Real.log 30 ≤ (1 / 30) * 4 := by
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 30)]
  rw [hlog_split, mul_add]
  linarith

private lemma one_sub_mul_log_inv_le {p : ℝ} (hp1 : p < 1) :
    (1 - p) * Real.log (1 / (1 - p)) ≤ p := by
  have hpos : 0 < 1 - p := sub_pos.mpr hp1
  have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)) hpos.le
  have hsimp : (1 - p) * (1 / (1 - p) - 1) = p := by field_simp [hpos.ne']; ring
  linarith

end ScalarInequalities

/-! ### Density representation, Pinsker's inequality, and Hellinger–Young convolution bound -/

section BasicDensityHelpers

private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∫ x, f x ∂μ = 1) : Integrable f μ := by
  by_contra h
  rw [integral_undef h] at hf
  norm_num at hf

private lemma integrable_sqrt_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f μ) : Integrable (fun x ↦ Real.sqrt (f x)) μ := by
  refine Integrable.mono' (show Integrable (fun x ↦ 1 + f x) μ from (integrable_const 1).add hf_int)
    hf_meas.sqrt.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [sq_nonneg (Real.sqrt (f x) - 1), Real.sq_sqrt (hf_nn x)]

variable {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma isProbabilityMeasure_withDensity_ofReal {f : G → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : ∫ x, f x ∂(Measure.addHaarProbMeasure G) = 1) :
    IsProbabilityMeasure
      ((Measure.addHaarProbMeasure G).withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hf_int)
      (Filter.Eventually.of_forall hf_nn),
    hf_int, ENNReal.ofReal_one]

private lemma toReal_klDiv_withDensity_ofReal {f : G → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x ∂(Measure.addHaarProbMeasure G) = 1)
    (hf_kl : Integrable (fun x ↦ f x * Real.log (f x)) (Measure.addHaarProbMeasure G)) :
    let μ := Measure.addHaarProbMeasure G
    let P := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
    klDiv P μ ≠ ⊤ ∧
      (klDiv P μ).toReal = ∫ x, f x * Real.log (f x) ∂μ ∧
      (klDiv P μ).toReal = ∫ x, klFun (f x) ∂μ := by
  intro μ P
  have : IsProbabilityMeasure P := isProbabilityMeasure_withDensity_ofReal hf_nn hf_int
  have hint : Integrable f μ := integrable_of_integral_eq_one hf_int
  have hklFun_int : Integrable (fun x ↦ klFun (f x)) μ := by
    have heq : (fun x ↦ klFun (f x)) = fun x ↦ f x * Real.log (f x) + 1 - f x := by
      ext x; exact klFun_apply (f x)
    rw [heq]; exact (hf_kl.add (integrable_const 1)).sub hint
  have hac : P ≪ μ := withDensity_absolutelyContinuous μ _
  have hrn : ∀ᵐ x ∂μ, (P.rnDeriv μ x).toReal = f x := by
    filter_upwards [Measure.rnDeriv_withDensity μ hf_meas.ennreal_ofReal] with x hx
    rw [hx, ENNReal.toReal_ofReal (hf_nn x)]
  have hklFun_rn : Integrable (fun x ↦ klFun ((P.rnDeriv μ x).toReal)) μ :=
    hklFun_int.congr (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  have hllr : Integrable (llr P μ) P := (integrable_klFun_rnDeriv_iff hac).mp hklFun_rn
  have hne : klDiv P μ ≠ ⊤ := klDiv_ne_top_iff.mpr ⟨hac, hllr⟩
  have hkl_eq : (klDiv P μ).toReal = ∫ x, klFun (f x) ∂μ := by
    rw [klDiv_eq_integral_klFun]
    split_ifs with h
    · rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg)]
      exact integral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
    · exact absurd ⟨hac, hllr⟩ h
  have hkl_log : ∫ x, klFun (f x) ∂μ = ∫ x, f x * Real.log (f x) ∂μ := by
    have h1 : Integrable (fun x ↦ f x * Real.log (f x) + 1) μ := hf_kl.add (integrable_const 1)
    have heq : (fun x ↦ klFun (f x)) = fun x ↦ (f x * Real.log (f x) + 1) - f x := by
      ext x; exact klFun_apply (f x)
    rw [heq, integral_sub h1 hint, integral_add hf_kl (integrable_const 1), integral_const,
      probReal_univ, smul_eq_mul, one_mul, hf_int, add_sub_cancel_right]
  exact ⟨hne, hkl_eq.trans hkl_log, hkl_eq⟩

private lemma withDensity_smul_add_compl {f : G → ℝ} {S : Set G}
    (hS : MeasurableSet S) (hf_meas : Measurable f)
    {a b : ℝ≥0} (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) :
    let μ := Measure.addHaarProbMeasure G
    let Q₀ := μ.withDensity (fun x ↦ ENNReal.ofReal (Sᶜ.indicator (fun z ↦ (a : ℝ)⁻¹ * f z) x))
    let Q₁ := μ.withDensity (fun x ↦ ENNReal.ofReal (S.indicator (fun z ↦ (b : ℝ)⁻¹ * f z) x))
    a • Q₀ + b • Q₁ = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  intro μ Q₀ Q₁
  ext s hs
  rw [add_apply, smul_apply, smul_apply,
    withDensity_apply _ hs, withDensity_apply _ hs, withDensity_apply _ hs]
  have h1 : a • ∫⁻ x in s, ENNReal.ofReal (Sᶜ.indicator (fun z ↦ (a : ℝ)⁻¹ * f z) x) ∂μ =
      ∫⁻ x in s, ENNReal.ofReal (Sᶜ.indicator f x) ∂μ := by
    rw [ENNReal.smul_def, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul a.coe_nonneg]
    by_cases hx : x ∈ Sᶜ
    · simp only [Set.indicator_of_mem hx]; rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    · simp [Set.indicator_of_notMem hx]
  have h2 : b • ∫⁻ x in s, ENNReal.ofReal (S.indicator (fun z ↦ (b : ℝ)⁻¹ * f z) x) ∂μ =
      ∫⁻ x in s, ENNReal.ofReal (S.indicator f x) ∂μ := by
    rw [ENNReal.smul_def, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul b.coe_nonneg]
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]; rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
    · simp [Set.indicator_of_notMem hx]
  rw [h1, h2, ← lintegral_add_left (hf_meas.indicator hS.compl).ennreal_ofReal]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
  · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx)]

private lemma toReal_klDiv_smul_add_le {Q₀ Q₁ : Measure G}
    [IsFiniteMeasure Q₀] [IsFiniteMeasure Q₁] {a b : ℝ≥0} (hab : a + b = 1)
    (h₀ : klDiv Q₀ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (h₁ : klDiv Q₁ (Measure.addHaarProbMeasure G) ≠ ⊤) :
    (klDiv (a • Q₀ + b • Q₁) (Measure.addHaarProbMeasure G)).toReal ≤
      (a : ℝ) * (klDiv Q₀ (Measure.addHaarProbMeasure G)).toReal +
        (b : ℝ) * (klDiv Q₁ (Measure.addHaarProbMeasure G)).toReal := by
  set μ := Measure.addHaarProbMeasure G
  have hμ : a • μ + b • μ = μ := by rw [← add_smul, hab, one_smul]
  have hcvx : klDiv (a • Q₀ + b • Q₁) μ ≤ (a : ℝ≥0∞) * klDiv Q₀ μ + (b : ℝ≥0∞) * klDiv Q₁ μ := by
    conv_lhs => rw [← hμ]
    exact klDiv_smul_add_smul_le_add hab
  have hm := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top h₀,
      ENNReal.mul_ne_top ENNReal.coe_ne_top h₁⟩) hcvx
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top h₀)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top h₁),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at hm
  exact hm

private lemma klDiv_smul_add_ne_top {Q₀ Q₁ : Measure G}
    [IsFiniteMeasure Q₀] [IsFiniteMeasure Q₁] {a b : ℝ≥0} (hab : a + b = 1)
    (h₀ : klDiv Q₀ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (h₁ : klDiv Q₁ (Measure.addHaarProbMeasure G) ≠ ⊤) :
    klDiv (a • Q₀ + b • Q₁) (Measure.addHaarProbMeasure G) ≠ ⊤ := by
  set μ := Measure.addHaarProbMeasure G
  have hμ : a • μ + b • μ = μ := by rw [← add_smul, hab, one_smul]
  have hcvx : klDiv (a • Q₀ + b • Q₁) μ ≤ (a : ℝ≥0∞) * klDiv Q₀ μ + (b : ℝ≥0∞) * klDiv Q₁ μ := by
    conv_lhs => rw [← hμ]
    exact klDiv_smul_add_smul_le_add hab
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top h₀,
      ENNReal.mul_ne_top ENNReal.coe_ne_top h₁⟩) hcvx

private lemma pinsker_density {g : G → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : ∫ x, g x ∂(Measure.addHaarProbMeasure G) = 1)
    (hg_kl : Integrable (fun x ↦ klFun (g x)) (Measure.addHaarProbMeasure G)) :
    let μ := Measure.addHaarProbMeasure G
    (∫ x, |g x - 1| ∂μ) ^ 2 ≤ 2 * ∫ x, klFun (g x) ∂μ := by
  intro μ
  have hint_g : Integrable g μ := integrable_of_integral_eq_one hg_int
  have hint_abs : Integrable (fun x ↦ |g x - 1|) μ := (hint_g.sub (integrable_const 1)).abs
  set L : ℝ := ∫ x, |g x - 1| ∂μ
  set D : ℝ := ∫ x, klFun (g x) ∂μ
  have hL_nn : 0 ≤ L := integral_nonneg fun _ ↦ abs_nonneg _
  have hD_nn : 0 ≤ D := integral_nonneg fun x ↦ klFun_nonneg (hg_nn x)
  have hbound : ∀ t : ℝ, 0 < t → 2 * L ≤ 6 * t + D / (3 * t) := fun t ht ↦ by
    have hpt : ∀ x : G, 2 * |g x - 1| ≤
        t * (4 + 2 * g x) + (1 / (3 * t)) * klFun (g x) := fun x ↦ by
      have hc : 0 < 4 + 2 * g x := by linarith [hg_nn x]
      have ham : 2 * |g x - 1| ≤ t * (4 + 2 * g x) + (g x - 1) ^ 2 / (t * (4 + 2 * g x)) := by
        have hsq : 0 ≤ (t * (4 + 2 * g x) - |g x - 1|) ^ 2 / (t * (4 + 2 * g x)) :=
          div_nonneg (sq_nonneg _) (mul_pos ht hc).le
        have hne : t * (4 + 2 * g x) ≠ 0 := (mul_pos ht hc).ne'
        have hid :
            t * (4 + 2 * g x) + (g x - 1) ^ 2 / (t * (4 + 2 * g x)) - 2 * |g x - 1| =
              (t * (4 + 2 * g x) - |g x - 1|) ^ 2 / (t * (4 + 2 * g x)) := by
          rw [← sq_abs (g x - 1)]; field_simp [hne]; ring
        linarith
      have hdiv : (g x - 1) ^ 2 / (t * (4 + 2 * g x)) ≤ (1 / (3 * t)) * klFun (g x) := by
        rw [div_le_iff₀ (mul_pos ht hc)]
        have h3 := three_mul_sq_sub_one_le_mul_klFun (hg_nn x)
        have hsimp : (1 / (3 * t)) * klFun (g x) * (t * (4 + 2 * g x)) =
            ((4 + 2 * g x) * klFun (g x)) / 3 := by field_simp [ht.ne']
        linarith
      linarith
    have hint1 : Integrable (fun x ↦ t * (4 + 2 * g x)) μ :=
      ((integrable_const 4).add (hint_g.const_mul 2)).const_mul t
    have hint2 : Integrable (fun x ↦ (1 / (3 * t)) * klFun (g x)) μ := hg_kl.const_mul _
    have hm := integral_mono (hint_abs.const_mul 2) (hint1.add hint2) hpt
    simp only [Pi.add_apply] at hm
    rw [integral_const_mul, integral_add hint1 hint2, integral_const_mul,
      integral_add (integrable_const 4) (hint_g.const_mul 2), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul, hg_int, integral_const_mul] at hm
    have : 1 / (3 * t) * D = D / (3 * t) := by ring
    linarith
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · have hL0 : L ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have h := hbound (L / 6) (by linarith)
      rw [← hD0, zero_div, add_zero] at h
      linarith
    rw [le_antisymm hL0 hL_nn, ← hD0]; norm_num
  · set t : ℝ := Real.sqrt (D / 18)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have h := hbound t ht_pos
    have ht_sq : t ^ 2 = D / 18 := Real.sq_sqrt (by positivity)
    have h1 : 6 * t = Real.sqrt (2 * D) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 * t)]; congr 1; nlinarith [ht_sq]
    have h2 : D / (3 * t) = Real.sqrt (2 * D) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ D / (3 * t))]; congr 1
      rw [div_pow, mul_pow, ht_sq]; field_simp [hD_pos.ne']; ring
    have hL_le : L ≤ Real.sqrt (2 * D) := by linarith
    calc L ^ 2 ≤ (Real.sqrt (2 * D)) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * D)]) hL_le
      _ = 2 * D := Real.sq_sqrt (by positivity)

private lemma spike_klDiv_component_eq {f : G → ℝ} {S : Set G}
    (hS : MeasurableSet S) (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x ∂(Measure.addHaarProbMeasure G) = 1)
    (hf_kl : Integrable (fun x ↦ f x * Real.log (f x)) (Measure.addHaarProbMeasure G))
    (hp_pos : 0 < ∫ x in S, f x ∂(Measure.addHaarProbMeasure G)) :
    let μ := Measure.addHaarProbMeasure G
    let p := ∫ x in S, f x ∂μ
    let Q := μ.withDensity (fun x ↦ ENNReal.ofReal (S.indicator (fun z ↦ p⁻¹ * f z) x))
    IsProbabilityMeasure Q ∧
      klDiv Q μ ≠ ⊤ ∧
      p * (klDiv Q μ).toReal =
        (∫ x in S, f x * Real.log (f x) ∂μ) + p * Real.log (1 / p) := by
  intro μ p Q
  have hint_f : Integrable f μ := integrable_of_integral_eq_one hf_int
  let h : G → ℝ := S.indicator (fun z ↦ p⁻¹ * f z)
  have hh_meas : Measurable h := (hf_meas.const_mul p⁻¹).indicator hS
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ by
    by_cases hx : x ∈ S
    · simp only [h, Set.indicator_of_mem hx]; exact mul_nonneg (inv_nonneg.mpr hp_pos.le) (hf_nn x)
    · simp [h, Set.indicator_of_notMem hx]
  have hh_int : ∫ x, h x ∂μ = 1 := by
    rw [integral_indicator hS, integral_const_mul, inv_mul_cancel₀ hp_pos.ne']
  have hlog_eq : (fun x ↦ h x * Real.log (h x)) =
      S.indicator (fun z ↦ p⁻¹ * (f z * Real.log (f z)) + (p⁻¹ * Real.log p⁻¹) * f z) := by
    ext x
    by_cases hx : x ∈ S
    · simp only [h, Set.indicator_of_mem hx]
      rcases (hf_nn x).eq_or_lt with hf0 | hf_pos
      · simp [← hf0]
      · rw [Real.log_mul (inv_ne_zero hp_pos.ne') hf_pos.ne']; ring
    · simp [h, Set.indicator_of_notMem hx]
  have hh_kl : Integrable (fun x ↦ h x * Real.log (h x)) μ := by
    rw [hlog_eq]
    exact ((hf_kl.const_mul p⁻¹).add (hint_f.const_mul (p⁻¹ * Real.log p⁻¹))).indicator hS
  have hprob : IsProbabilityMeasure Q := isProbabilityMeasure_withDensity_ofReal hh_nn hh_int
  have hkl := toReal_klDiv_withDensity_ofReal hh_meas hh_nn hh_int hh_kl
  dsimp only at hkl
  refine ⟨hprob, hkl.1, ?_⟩
  rw [hkl.2.1, hlog_eq, integral_indicator hS,
    integral_add (hf_kl.integrableOn.const_mul p⁻¹)
      (hint_f.integrableOn.const_mul (p⁻¹ * Real.log p⁻¹)),
    integral_const_mul, integral_const_mul, mul_add]
  have hp_ne : p ≠ 0 := hp_pos.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ hp_ne, one_mul, one_div]
  ring

private lemma spike_stats {f : G → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f (Measure.addHaarProbMeasure G))
    (hf_klFun : Integrable (fun x ↦ klFun (f x)) (Measure.addHaarProbMeasure G))
    (hf_kl : Integrable (fun x ↦ f x * Real.log (f x)) (Measure.addHaarProbMeasure G))
    (ht : ∫ x, klFun (f x) ∂(Measure.addHaarProbMeasure G) ≤ 3 / 10) :
    let μ := Measure.addHaarProbMeasure G
    let S : Set G := {x | Real.exp 10 < f x}
    let p := ∫ x in S, f x ∂μ
    let A := ∫ x in S, f x * Real.log (f x) ∂μ
    0 ≤ p ∧ 10 * p ≤ A ∧ A ≤ (∫ x, klFun (f x) ∂μ) + p ∧ p ≤ 1 / 30 ∧
      ∫ x in S, klFun (f x) ∂μ = A - p + μ.real S ∧ μ.real S ≤ p := by
  intro μ S p A
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf_meas
  have hp_nn : 0 ≤ p := setIntegral_nonneg hS fun x _ ↦ hf_nn x
  have hA_ge : 10 * p ≤ A := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hf_int.integrableOn.const_mul 10) hf_kl.integrableOn hS
      fun x hx ↦ ?_
    have hlog : 10 ≤ Real.log (f x) := by
      rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos 10) (le_of_lt hx)
    nlinarith [hf_nn x]
  have hS_klFun : ∫ x in S, klFun (f x) ∂μ = A - p + μ.real S := by
    have hsub : IntegrableOn (fun x ↦ f x * Real.log (f x) - f x) S μ :=
      hf_kl.integrableOn.sub hf_int.integrableOn
    have heq : (fun x ↦ klFun (f x)) = fun x ↦ (f x * Real.log (f x) - f x) + 1 := by
      ext x; rw [klFun_apply]; ring
    rw [heq, integral_add hsub integrableOn_const,
      integral_sub hf_kl.integrableOn hf_int.integrableOn, setIntegral_const, smul_eq_mul, mul_one]
  have hS_le : ∫ x in S, klFun (f x) ∂μ ≤ ∫ x, klFun (f x) ∂μ :=
    setIntegral_le_integral hf_klFun (Filter.Eventually.of_forall fun x ↦ klFun_nonneg (hf_nn x))
  have hA_le : A ≤ (∫ x, klFun (f x) ∂μ) + p := by
    linarith [measureReal_nonneg (μ := μ) (s := S)]
  have hp_le : p ≤ 1 / 30 := by linarith
  have hmuS : μ.real S ≤ p := by
    rw [show μ.real S = ∫ _ in S, (1 : ℝ) ∂μ by rw [setIntegral_const, smul_eq_mul, mul_one]]
    exact setIntegral_mono_on integrableOn_const hf_int.integrableOn hS fun x hx ↦
      (Real.one_le_exp (by norm_num)).trans (le_of_lt hx)
  exact ⟨hp_nn, hA_ge, hA_le, hp_le, hS_klFun, hmuS⟩

private lemma density_data_of_klDiv_ne_top (P : Measure G) [IsProbabilityMeasure P]
    (hfin : klDiv P (Measure.addHaarProbMeasure G) ≠ ⊤) :
    let μ := Measure.addHaarProbMeasure G
    let f : G → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
    Measurable f ∧ (∀ x, 0 ≤ f x) ∧ P = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      Integrable f μ ∧ ∫ x, f x ∂μ = 1 ∧ Integrable (fun x ↦ klFun (f x)) μ ∧
      Integrable (fun x ↦ f x * Real.log (f x)) μ ∧
      (klDiv P μ).toReal = ∫ x, klFun (f x) ∂μ ∧
      (klDiv P μ).toReal = ∫ x, f x * Real.log (f x) ∂μ := by
  intro μ f
  have hac : P ≪ μ := (klDiv_ne_top_iff.mp hfin).1
  have hllr : Integrable (llr P μ) P := (klDiv_ne_top_iff.mp hfin).2
  have hf_meas : Measurable f := (Measure.measurable_rnDeriv P μ).ennreal_toReal
  have hf_nn : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  have hP_eq : P = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
    refine (Measure.withDensity_rnDeriv_eq P μ hac).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_lt_top P μ] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  have hf_int_able : Integrable f μ := Measure.integrable_toReal_rnDeriv
  have hf_int : ∫ x, f x ∂μ = 1 := by
    rw [integral_toReal (Measure.measurable_rnDeriv P μ).aemeasurable (Measure.rnDeriv_lt_top P μ),
      Measure.lintegral_rnDeriv hac, measure_univ, ENNReal.toReal_one]
  have hf_klFun : Integrable (fun x ↦ klFun (f x)) μ :=
    (integrable_klFun_rnDeriv_iff hac).mpr hllr
  have hf_kl : Integrable (fun x ↦ f x * Real.log (f x)) μ := by
    have heq : (fun x ↦ f x * Real.log (f x)) = fun x ↦ klFun (f x) + f x - 1 := by
      ext x; rw [klFun_apply]; ring
    rw [heq]; exact (hf_klFun.add hf_int_able).sub (integrable_const 1)
  have hkl := toReal_klDiv_withDensity_ofReal hf_meas hf_nn hf_int hf_kl
  dsimp only at hkl
  rw [← hP_eq] at hkl
  exact ⟨hf_meas, hf_nn, hP_eq, hf_int_able, hf_int, hf_klFun, hf_kl, hkl.2.2, hkl.2.1⟩

end BasicDensityHelpers

section DensityAndHellinger

variable {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private lemma withDensity_conv_withDensity {f g : G → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : ∫ x, f x ∂(Measure.addHaarProbMeasure G) = 1)
    (hg_int : ∫ x, g x ∂(Measure.addHaarProbMeasure G) = 1) :
    let μ := Measure.addHaarProbMeasure G
    let P₁ := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
    let P₂ := μ.withDensity (fun x ↦ ENNReal.ofReal (g x))
    P₁ ∗ P₂ = μ.withDensity
      (fun x ↦ ∫⁻ y, ENNReal.ofReal (f (x - y)) * ENNReal.ofReal (g y) ∂μ) := by
  intro μ P₁ P₂
  have : IsProbabilityMeasure P₁ := isProbabilityMeasure_withDensity_ofReal hf_nn hf_int
  have : IsProbabilityMeasure P₂ := isProbabilityMeasure_withDensity_ofReal hg_nn hg_int
  ext s hs
  rw [Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply_symm (hs.preimage measurable_add), withDensity_apply _ hs]
  have hslice : ∀ y : G,
      P₁ ((Prod.mk · y) ⁻¹' ((fun p : G × G ↦ p.1 + p.2) ⁻¹' s)) =
        ∫⁻ x in s, ENNReal.ofReal (f (x - y)) ∂μ := fun y ↦ by
    have hpre : (Prod.mk · y) ⁻¹' ((fun p : G × G ↦ p.1 + p.2) ⁻¹' s) = (· + y) ⁻¹' s := rfl
    rw [hpre, withDensity_apply _ (hs.preimage (measurable_add_const y)),
      ← lintegral_indicator (hs.preimage (measurable_add_const y))]
    have hcomp := (measurePreserving_add_right μ y).lintegral_comp
      (f := s.indicator (fun x ↦ ENNReal.ofReal (f (x - y))))
      ((hf_meas.comp (measurable_id.sub_const y)).ennreal_ofReal.indicator hs)
    have heq_fun : (fun z : G ↦ s.indicator (fun x ↦ ENNReal.ofReal (f (x - y))) (z + y)) =
        ((· + y) ⁻¹' s).indicator (fun z ↦ ENNReal.ofReal (f z)) := by
      ext z
      by_cases hz : z + y ∈ s
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ (· + y) ⁻¹' s from hz),
          add_sub_cancel_right]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ (· + y) ⁻¹' s from hz)]
    rw [← lintegral_indicator hs, ← hcomp, heq_fun]
  simp_rw [hslice]
  have hslice_meas : Measurable (fun y : G ↦ ∫⁻ x in s, ENNReal.ofReal (f (x - y)) ∂μ) :=
    (hf_meas.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul μ hg_meas.ennreal_ofReal hslice_meas]
  have h1 : ∀ y : G,
      ENNReal.ofReal (g y) * (∫⁻ x in s, ENNReal.ofReal (f (x - y)) ∂μ) =
        ∫⁻ x in s, ENNReal.ofReal (f (x - y)) * ENNReal.ofReal (g y) ∂μ := fun y ↦ by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ mul_comm _ _
  simp only [Pi.mul_apply]
  rw [lintegral_congr h1]
  have hmeas_prod : Measurable (fun p : G × G ↦
      ENNReal.ofReal (f (p.2 - p.1)) * ENNReal.ofReal (g p.1)) :=
    (hf_meas.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal.mul
      (hg_meas.comp measurable_fst).ennreal_ofReal
  exact lintegral_lintegral_swap hmeas_prod.aemeasurable

private lemma integrable_shear_mul {h₁ h₂ : G → ℝ}
    (h₁_int : Integrable h₁ (Measure.addHaarProbMeasure G))
    (h₂_int : Integrable h₂ (Measure.addHaarProbMeasure G)) :
    let μ := Measure.addHaarProbMeasure G
    Integrable (fun p : G × G ↦ h₁ (p.1 - p.2) * h₂ p.2) (μ.prod μ) := by
  intro μ
  have hcomp := (measurePreserving_addShear G).symm.integrable_comp_of_integrable
    (h₁_int.mul_prod h₂_int)
  simpa only [Function.comp_def, addShearMeasurableEquiv_symm_apply] using hcomp

private lemma integral_shear_mul {h₁ h₂ : G → ℝ}
    (h₁_int : Integrable h₁ (Measure.addHaarProbMeasure G))
    (h₂_int : Integrable h₂ (Measure.addHaarProbMeasure G)) :
    let μ := Measure.addHaarProbMeasure G
    ∫ x, (∫ y, h₁ (x - y) * h₂ y ∂μ) ∂μ = (∫ x, h₁ x ∂μ) * (∫ y, h₂ y ∂μ) := by
  intro μ
  rw [← integral_prod _ (integrable_shear_mul h₁_int h₂_int)]
  have hcomp := (measurePreserving_addShear G).symm.integral_comp'
    (g := fun p : G × G ↦ h₁ p.1 * h₂ p.2)
  simp only [addShearMeasurableEquiv_symm_apply] at hcomp
  rw [hcomp, integral_prod_mul]

/-- **Hellinger–Young convolution entropy-drop inequality**: for measurable nonnegative probability
densities `f, g` on a compact second-countable additive topological group `G` with `f log f`
integrable against normalized Haar measure `μ_G`, the drop in relative entropy under convolution
satisfies
`∫ (√f)^2 dμ_G - ∫ ((√f) ∗ g)^2 dμ_G ≤ D(P₁ ‖ μ_G) - D(P₁ ∗ P₂ ‖ μ_G)`. -/
theorem hellinger_conv_klDiv_sub_le
    {f g : G → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : ∫ x, f x ∂(Measure.addHaarProbMeasure G) = 1)
    (hg_int : ∫ x, g x ∂(Measure.addHaarProbMeasure G) = 1)
    (hf_kl : Integrable (fun x ↦ f x * Real.log (f x)) (Measure.addHaarProbMeasure G)) :
    let P₁ := (Measure.addHaarProbMeasure G).withDensity (fun x ↦ ENNReal.ofReal (f x))
    let P₂ := (Measure.addHaarProbMeasure G).withDensity (fun x ↦ ENNReal.ofReal (g x))
    (∫ x, (Real.sqrt (f x)) ^ 2 ∂(Measure.addHaarProbMeasure G)) -
      (∫ x, (∫ y, Real.sqrt (f (x - y)) * g y ∂(Measure.addHaarProbMeasure G)) ^ 2
        ∂(Measure.addHaarProbMeasure G)) ≤
      (klDiv P₁ (Measure.addHaarProbMeasure G)).toReal -
        (klDiv (P₁ ∗ P₂) (Measure.addHaarProbMeasure G)).toReal := by
  intro P₁ P₂
  set μ := Measure.addHaarProbMeasure G
  have : IsProbabilityMeasure P₁ := isProbabilityMeasure_withDensity_ofReal hf_nn hf_int
  have : IsProbabilityMeasure P₂ := isProbabilityMeasure_withDensity_ofReal hg_nn hg_int
  have hint_f : Integrable f μ := integrable_of_integral_eq_one hf_int
  have hint_g : Integrable g μ := integrable_of_integral_eq_one hg_int
  have hP₁_kl := toReal_klDiv_withDensity_ofReal hf_meas hf_nn hf_int hf_kl
  dsimp only at hP₁_kl
  let h_e : G → ℝ≥0∞ := fun x ↦ ∫⁻ y, ENNReal.ofReal (f (x - y)) * ENNReal.ofReal (g y) ∂μ
  have hconv_eq : P₁ ∗ P₂ = μ.withDensity h_e :=
    withDensity_conv_withDensity hf_meas hg_meas hf_nn hg_nn hf_int hg_int
  have hh_e_meas : Measurable h_e :=
    ((hf_meas.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal.mul
      (hg_meas.comp measurable_snd).ennreal_ofReal).lintegral_prod_right'
  have hh_e_lint : ∫⁻ x, h_e x ∂μ = 1 := by
    have h1 := measure_univ (μ := P₁ ∗ P₂)
    rwa [hconv_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hh_e_lt_top : ∀ᵐ x ∂μ, h_e x < ∞ :=
    ae_lt_top hh_e_meas (by rw [hh_e_lint]; exact ENNReal.one_ne_top)
  let conv : G → ℝ := fun x ↦ (h_e x).toReal
  have hconv_nn : ∀ x, 0 ≤ conv x := fun _ ↦ ENNReal.toReal_nonneg
  have hconv_int : Integrable conv μ :=
    integrable_toReal_of_lintegral_ne_top hh_e_meas.aemeasurable
      (by rw [hh_e_lint]; exact ENNReal.one_ne_top)
  have hconv_integral : ∫ x, conv x ∂μ = 1 := by
    rw [integral_toReal hh_e_meas.aemeasurable hh_e_lt_top, hh_e_lint, ENNReal.toReal_one]
  have hkl12_ne_top : klDiv (P₁ ∗ P₂) μ ≠ ⊤ :=
    ne_top_of_le_ne_top hP₁_kl.1 (klDiv_conv_le_left P₁ P₂)
  have hac12 : P₁ ∗ P₂ ≪ μ := hconv_eq ▸ withDensity_absolutelyContinuous μ h_e
  have hrn12 : ∀ᵐ x ∂μ, ((P₁ ∗ P₂).rnDeriv μ x).toReal = conv x := by
    filter_upwards [hconv_eq ▸ Measure.rnDeriv_withDensity μ hh_e_meas] with x hx; rw [hx]
  have hllr12 : Integrable (llr (P₁ ∗ P₂) μ) (P₁ ∗ P₂) := (klDiv_ne_top_iff.mp hkl12_ne_top).2
  have hklFun12_int : Integrable (fun x ↦ klFun (conv x)) μ :=
    ((integrable_klFun_rnDeriv_iff hac12).mpr hllr12).congr
      (hrn12.mono fun x hx ↦ by dsimp only; rw [hx])
  have hconv_log_int : Integrable (fun x ↦ conv x * Real.log (conv x)) μ := by
    have heq : (fun x ↦ conv x * Real.log (conv x)) = fun x ↦ klFun (conv x) + conv x - 1 := by
      ext x; rw [klFun_apply]; ring
    rw [heq]; exact (hklFun12_int.add hconv_int).sub (integrable_const 1)
  have hkl12_eq : (klDiv (P₁ ∗ P₂) μ).toReal = ∫ x, conv x * Real.log (conv x) ∂μ := by
    rw [klDiv_eq_integral_klFun]
    split_ifs with h
    · rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg)]
      have hcongr : ∫ x, klFun (((P₁ ∗ P₂).rnDeriv μ x).toReal) ∂μ = ∫ x, klFun (conv x) ∂μ :=
        integral_congr_ae (hrn12.mono fun x hx ↦ by dsimp only; rw [hx])
      have h1 : Integrable (fun x ↦ conv x * Real.log (conv x) + 1) μ :=
        hconv_log_int.add (integrable_const 1)
      have heq : (fun x ↦ klFun (conv x)) = fun x ↦ (conv x * Real.log (conv x) + 1) - conv x := by
        ext x; exact klFun_apply (conv x)
      rw [hcongr, heq, integral_sub h1 hconv_int, integral_add hconv_log_int (integrable_const 1),
        integral_const, probReal_univ, smul_eq_mul, one_mul, hconv_integral, add_sub_cancel_right]
    · exact absurd ⟨hac12, hllr12⟩ h
  have hfg_prod := integrable_shear_mul hint_f hint_g
  have hflog_prod := integrable_shear_mul hf_kl hint_g
  have hsqrt_int := integrable_sqrt_of_nonneg hf_meas hf_nn hint_f
  have hsqrt_prod := integrable_shear_mul hsqrt_int hint_g
  let w : G → ℝ := fun x ↦ ∫ y, Real.sqrt (f (x - y)) * g y ∂μ
  let J : G → ℝ := fun x ↦ ∫ y, f (x - y) * Real.log (f (x - y)) * g y ∂μ
  have hJ_int : Integrable J μ := hflog_prod.integral_prod_left
  have hJ_integral : ∫ x, J x ∂μ = ∫ x, f x * Real.log (f x) ∂μ := by
    rw [integral_shear_mul hf_kl hint_g, hg_int, mul_one]
  have hconv_ae : ∀ᵐ x ∂μ, conv x = ∫ y, f (x - y) * g y ∂μ := by
    filter_upwards [hh_e_lt_top, hfg_prod.prod_right_ae] with x _ hx_int
    have hof : (fun y ↦ ENNReal.ofReal (f (x - y)) * ENNReal.ofReal (g y)) =
        fun y ↦ ENNReal.ofReal (f (x - y) * g y) := by
      ext y; exact (ENNReal.ofReal_mul (hf_nn _)).symm
    dsimp only [conv, h_e]
    rw [hof, ← ofReal_integral_eq_lintegral_ofReal hx_int
      (Filter.Eventually.of_forall fun y ↦ mul_nonneg (hf_nn _) (hg_nn _)),
      ENNReal.toReal_ofReal (integral_nonneg fun y ↦ mul_nonneg (hf_nn _) (hg_nn _))]
  have hw_sq_le : ∀ᵐ x ∂μ, w x ^ 2 ≤ conv x := by
    filter_upwards [hconv_ae, hfg_prod.prod_right_ae, hsqrt_prod.prod_right_ae] with
      x hx_conv hx_fg hx_sqrt
    have hw_nn : 0 ≤ w x := integral_nonneg fun y ↦ mul_nonneg (Real.sqrt_nonneg _) (hg_nn y)
    have hcs : ∀ c : ℝ, 0 < c → 2 * c * w x ≤ c ^ 2 + conv x := fun c _ ↦ by
      have hpt : ∀ y : G, 2 * c * (Real.sqrt (f (x - y)) * g y) ≤
          c ^ 2 * g y + f (x - y) * g y := fun y ↦ by
        have hdiff : c ^ 2 * g y + f (x - y) * g y - 2 * c * (Real.sqrt (f (x - y)) * g y) =
            (c - Real.sqrt (f (x - y))) ^ 2 * g y := by
          rw [sub_sq, Real.sq_sqrt (hf_nn _)]; ring
        linarith [mul_nonneg (sq_nonneg (c - Real.sqrt (f (x - y)))) (hg_nn y)]
      have hm := integral_mono (hx_sqrt.const_mul (2 * c))
        ((hint_g.const_mul (c ^ 2)).add hx_fg) hpt
      simp only [Pi.add_apply] at hm
      rw [integral_const_mul, integral_add (hint_g.const_mul (c ^ 2)) hx_fg,
        integral_const_mul, hg_int, mul_one, ← hx_conv] at hm
      exact hm
    rcases (hconv_nn x).eq_or_lt with h0 | hpos
    · have hw0 : w x ≤ 0 := by
        by_contra hwp; push Not at hwp
        have h := hcs (w x) hwp; rw [← h0, add_zero] at h; nlinarith
      rw [le_antisymm hw0 hw_nn, ← h0]; norm_num
    · have h := hcs (Real.sqrt (conv x)) (Real.sqrt_pos.mpr hpos)
      rw [Real.sq_sqrt hpos.le] at h
      have hw_le : w x ≤ Real.sqrt (conv x) := by
        nlinarith [Real.sqrt_pos.mpr hpos, Real.sq_sqrt hpos.le]
      calc w x ^ 2 ≤ (Real.sqrt (conv x)) ^ 2 :=
            sq_le_sq' (by linarith [Real.sqrt_nonneg (conv x)]) hw_le
        _ = conv x := Real.sq_sqrt hpos.le
  have hw_meas : AEStronglyMeasurable w μ :=
    ((hf_meas.comp (measurable_fst.sub measurable_snd)).sqrt.mul
      (hg_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have hw_sq_int : Integrable (fun x ↦ w x ^ 2) μ := by
    refine Integrable.mono' hconv_int (hw_meas.pow 2) ?_
    filter_upwards [hw_sq_le] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx
  have hpt_ae : ∀ᵐ x ∂μ, conv x - w x ^ 2 ≤ J x - conv x * Real.log (conv x) := by
    filter_upwards [hconv_ae, hfg_prod.prod_right_ae, hsqrt_prod.prod_right_ae,
      hflog_prod.prod_right_ae] with x hx_conv hx_fg hx_sqrt hx_flog
    rcases (hconv_nn x).eq_or_lt with h0 | hb_pos
    · have hae0 : ∀ᵐ y ∂μ, f (x - y) * g y = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun y ↦ mul_nonneg (hf_nn _) (hg_nn y)) hx_fg).mp
          (hx_conv.symm.trans h0.symm)
      have hw0 : w x = 0 := integral_eq_zero_of_ae (hae0.mono fun y hy ↦ by
        rcases mul_eq_zero.mp hy with hf0 | hg0
        · simp [hf0]
        · simp [hg0])
      have hJ0 : J x = 0 := integral_eq_zero_of_ae (hae0.mono fun y hy ↦ by
        rcases mul_eq_zero.mp hy with hf0 | hg0
        · simp [hf0]
        · simp [hg0])
      rw [← h0, hw0, hJ0]; simp
    · set b := conv x
      have hpt : ∀ y : G,
          (f (x - y) * g y - 2 * Real.sqrt b * (Real.sqrt (f (x - y)) * g y) + b * g y) ≤
            (f (x - y) * Real.log (f (x - y)) * g y - Real.log b * (f (x - y) * g y) -
              f (x - y) * g y + b * g y) := fun y ↦ by
        have hmul := mul_le_mul_of_nonneg_right
          (sq_sqrt_sub_le_mul_log_sub (hf_nn (x - y)) hb_pos) (hg_nn y)
        have hL : (Real.sqrt (f (x - y)) - Real.sqrt b) ^ 2 * g y =
            f (x - y) * g y - 2 * Real.sqrt b * (Real.sqrt (f (x - y)) * g y) + b * g y := by
          rw [sub_sq, Real.sq_sqrt (hf_nn _), Real.sq_sqrt hb_pos.le]; ring
        have hR : (f (x - y) * Real.log (f (x - y)) - f (x - y) * Real.log b - f (x - y) + b) *
              g y =
            f (x - y) * Real.log (f (x - y)) * g y - Real.log b * (f (x - y) * g y) -
              f (x - y) * g y + b * g y := by ring
        linarith
      have hL1 : Integrable (fun y ↦
          f (x - y) * g y - 2 * Real.sqrt b * (Real.sqrt (f (x - y)) * g y)) μ :=
        hx_fg.sub (hx_sqrt.const_mul _)
      have hR1 : Integrable (fun y ↦
          f (x - y) * Real.log (f (x - y)) * g y - Real.log b * (f (x - y) * g y)) μ :=
        hx_flog.sub (hx_fg.const_mul _)
      have hR2 : Integrable (fun y ↦
          f (x - y) * Real.log (f (x - y)) * g y - Real.log b * (f (x - y) * g y) -
            f (x - y) * g y) μ := hR1.sub hx_fg
      have hm := integral_mono (hL1.add (hint_g.const_mul b)) (hR2.add (hint_g.const_mul b)) hpt
      simp only [Pi.add_apply] at hm
      rw [integral_add hL1 (hint_g.const_mul b), integral_sub hx_fg (hx_sqrt.const_mul _),
        integral_const_mul, integral_const_mul, ← hx_conv, hg_int, mul_one,
        integral_add hR2 (hint_g.const_mul b), integral_sub hR1 hx_fg,
        integral_sub hx_flog (hx_fg.const_mul _), integral_const_mul, integral_const_mul,
        ← hx_conv, hg_int, mul_one] at hm
      dsimp only [w, J] at hm ⊢
      nlinarith [hm, sq_nonneg (Real.sqrt b - w x), Real.sq_sqrt hb_pos.le]
  have hint_eq := integral_mono_ae (hconv_int.sub hw_sq_int) (hJ_int.sub hconv_log_int) hpt_ae
  simp only [Pi.sub_apply] at hint_eq
  rw [integral_sub hconv_int hw_sq_int, integral_sub hJ_int hconv_log_int,
    hconv_integral, hJ_integral, ← hP₁_kl.2.1, ← hkl12_eq] at hint_eq
  have hsqrt_sq : ∫ x, (Real.sqrt (f x)) ^ 2 ∂μ = 1 := by
    have : (fun x ↦ (Real.sqrt (f x)) ^ 2) = f := by ext x; exact Real.sq_sqrt (hf_nn x)
    rw [this, hf_int]
  rw [hsqrt_sq]
  exact hint_eq

private lemma klDiv_drop_ge_hellinger_young
    {f g : G → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : ∫ x, f x ∂(Measure.addHaarProbMeasure G) = 1)
    (hg_int : ∫ x, g x ∂(Measure.addHaarProbMeasure G) = 1)
    (hf_kl : Integrable (fun x ↦ f x * Real.log (f x)) (Measure.addHaarProbMeasure G))
    (hg_kl : Integrable (fun x ↦ g x * Real.log (g x)) (Measure.addHaarProbMeasure G)) :
    let μ := Measure.addHaarProbMeasure G
    let P₁ := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
    let P₂ := μ.withDensity (fun x ↦ ENNReal.ofReal (g x))
    let c := ∫ x, Real.sqrt (f x) ∂μ
    (1 - 2 * (klDiv P₂ μ).toReal) * (1 - c ^ 2) ≤
      (klDiv P₁ μ).toReal - (klDiv (P₁ ∗ P₂) μ).toReal := by
  intro μ P₁ P₂ c
  have hint_f : Integrable f μ := integrable_of_integral_eq_one hf_int
  have hint_g : Integrable g μ := integrable_of_integral_eq_one hg_int
  have hP₂_kl := toReal_klDiv_withDensity_ofReal hg_meas hg_nn hg_int hg_kl
  dsimp only at hP₂_kl
  have hg_klFun : Integrable (fun x ↦ klFun (g x)) μ := by
    have heq : (fun x ↦ klFun (g x)) = fun x ↦ g x * Real.log (g x) + 1 - g x := by
      ext x; exact klFun_apply (g x)
    rw [heq]; exact (hg_kl.add (integrable_const 1)).sub hint_g
  let u : G → ℝ := fun x ↦ Real.sqrt (f x)
  let v : G → ℝ := fun x ↦ u x - c
  let w : G → ℝ := fun x ↦ ∫ y, u (x - y) * g y ∂μ
  let vg : G → ℝ := fun x ↦ ∫ y, v (x - y) * g y ∂μ
  have hu_int : Integrable u μ := integrable_sqrt_of_nonneg hf_meas hf_nn hint_f
  have hv_int : Integrable v μ := hu_int.sub (integrable_const c)
  have hv_zero : ∫ x, v x ∂μ = 0 := by
    dsimp only [v, c]
    rw [integral_sub hu_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  have hv_sq_eq : (fun x ↦ v x ^ 2) = fun x ↦ f x - 2 * c * u x + c ^ 2 := by
    ext x; dsimp only [v]; nlinarith [Real.sq_sqrt (hf_nn x)]
  have hv_sq_sub : Integrable (fun x ↦ f x - 2 * c * u x) μ :=
    hint_f.sub (hu_int.const_mul (2 * c))
  have hv_sq_int : Integrable (fun x ↦ v x ^ 2) μ := by
    rw [hv_sq_eq]; exact hv_sq_sub.add (integrable_const _)
  have hv_sq_integral : ∫ x, v x ^ 2 ∂μ = 1 - c ^ 2 := by
    rw [hv_sq_eq, integral_add hv_sq_sub (integrable_const _),
      integral_sub hint_f (hu_int.const_mul _), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul, hf_int]
    change 1 - 2 * c * c + c ^ 2 = 1 - c ^ 2; ring
  have h1_sub_c2_nn : 0 ≤ 1 - c ^ 2 := by
    rw [← hv_sq_integral]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hv_prod := integrable_shear_mul hv_int hint_g
  have hvg_int : Integrable vg μ := hv_prod.integral_prod_left
  have hvg_integral : ∫ x, vg x ∂μ = 0 := by
    rw [integral_shear_mul hv_int hint_g, hv_zero, zero_mul]
  have hw_eq_vg : ∀ᵐ x ∂μ, w x = vg x + c := by
    filter_upwards [hv_prod.prod_right_ae] with x hx_v
    have heq : (fun y ↦ u (x - y) * g y) = fun y ↦ v (x - y) * g y + c * g y := by
      ext y; dsimp only [v]; ring
    dsimp only [w, vg]
    rw [heq, integral_add hx_v (hint_g.const_mul c), integral_const_mul, hg_int, mul_one]
  have hg_sub_int : Integrable (fun y ↦ |g y - 1|) μ := (hint_g.sub (integrable_const 1)).abs
  have hv_sq_abs_prod := integrable_shear_mul hv_sq_int hg_sub_int
  have hv_abs_prod := integrable_shear_mul hv_int.abs hg_sub_int
  let L : ℝ := ∫ y, |g y - 1| ∂μ
  let R : G → ℝ := fun x ↦ ∫ y, v (x - y) ^ 2 * |g y - 1| ∂μ
  have hL_nn : 0 ≤ L := integral_nonneg fun _ ↦ abs_nonneg _
  have hR_int : Integrable R μ := hv_sq_abs_prod.integral_prod_left
  have hR_integral : ∫ x, R x ∂μ = (1 - c ^ 2) * L := by
    rw [integral_shear_mul hv_sq_int hg_sub_int, hv_sq_integral]
  have hvg_sq_le : ∀ᵐ x ∂μ, vg x ^ 2 ≤ L * R x := by
    filter_upwards [hv_prod.prod_right_ae, hv_abs_prod.prod_right_ae,
      hv_sq_abs_prod.prod_right_ae] with x hx_v hx_abs hx_sq
    let e : G ≃ᵐ G := (MeasurableEquiv.neg G).trans (MeasurableEquiv.addLeft x)
    have hmp : MeasurePreserving e μ μ :=
      (measurePreserving_add_left μ x).comp (Measure.measurePreserving_neg μ)
    have he_apply : ∀ y : G, e y = x - y := fun y ↦ by simp [e, sub_eq_add_neg]
    have hv_shift_int : Integrable (fun y ↦ v (x - y)) μ := by
      simpa only [Function.comp_def, he_apply] using hmp.integrable_comp_of_integrable hv_int
    have hv_shift_zero : ∫ y, v (x - y) ∂μ = 0 := by
      have h := hmp.integral_comp' (g := v)
      simpa only [he_apply] using h.trans hv_zero
    have hvg_eq : vg x = ∫ y, v (x - y) * (g y - 1) ∂μ := by
      have heq : (fun y ↦ v (x - y) * (g y - 1)) = fun y ↦ v (x - y) * g y - v (x - y) := by
        ext y; ring
      rw [heq, integral_sub hx_v hv_shift_int, hv_shift_zero, sub_zero]
    have hvg_abs : |vg x| ≤ ∫ y, |v (x - y)| * |g y - 1| ∂μ := by
      rw [hvg_eq, ← Real.norm_eq_abs]
      calc ‖∫ y, v (x - y) * (g y - 1) ∂μ‖
          ≤ ∫ y, ‖v (x - y) * (g y - 1)‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ y, |v (x - y)| * |g y - 1| ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
            dsimp only; rw [Real.norm_eq_abs, abs_mul])
    have hR_nn : 0 ≤ R x := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)
    have hcs : ∀ t : ℝ, 0 < t → 2 * t * |vg x| ≤ t ^ 2 * L + R x := fun t ht ↦ by
      have hpt : ∀ y : G, 2 * t * (|v (x - y)| * |g y - 1|) ≤
          t ^ 2 * |g y - 1| + v (x - y) ^ 2 * |g y - 1| := fun y ↦ by
        have hdiff : t ^ 2 * |g y - 1| + |v (x - y)| ^ 2 * |g y - 1| -
            2 * t * (|v (x - y)| * |g y - 1|) = (t - |v (x - y)|) ^ 2 * |g y - 1| := by ring
        rw [sq_abs] at hdiff
        linarith [mul_nonneg (sq_nonneg (t - |v (x - y)|)) (abs_nonneg (g y - 1))]
      have hm := integral_mono (hx_abs.const_mul (2 * t))
        ((hg_sub_int.const_mul (t ^ 2)).add hx_sq) hpt
      simp only [Pi.add_apply] at hm
      rw [integral_const_mul, integral_add (hg_sub_int.const_mul (t ^ 2)) hx_sq,
        integral_const_mul] at hm
      exact (mul_le_mul_of_nonneg_left hvg_abs (by positivity)).trans hm
    rcases hL_nn.eq_or_lt with hL0 | hL_pos
    · have hae0 : ∀ᵐ y ∂μ, |g y - 1| = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hg_sub_int).mp hL0.symm
      have h0 : |vg x| ≤ 0 :=
        hvg_abs.trans_eq (integral_eq_zero_of_ae (hae0.mono fun y hy ↦ by simp [hy]))
      rw [abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)), ← hL0]; norm_num
    · rcases hR_nn.eq_or_lt with hR0 | hR_pos
      · have hv0 : |vg x| ≤ 0 := by
          by_contra hpos; push Not at hpos
          have h := hcs (|vg x| / L) (div_pos hpos hL_pos)
          rw [← hR0, add_zero] at h
          have : (|vg x| / L) ^ 2 * L = |vg x| ^ 2 / L := by field_simp [hL_pos.ne']
          have : 2 * (|vg x| / L) * |vg x| = 2 * (|vg x| ^ 2 / L) := by ring
          have : 0 < |vg x| ^ 2 / L := div_pos (sq_pos_of_pos hpos) hL_pos
          linarith
        rw [abs_eq_zero.mp (le_antisymm hv0 (abs_nonneg _)), ← hR0]; norm_num
      · set t : ℝ := Real.sqrt (R x / L)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hR_pos hL_pos)
        have h := hcs t ht_pos
        rw [Real.sq_sqrt (div_pos hR_pos hL_pos).le, div_mul_cancel₀ _ hL_pos.ne'] at h
        have h1 : t * Real.sqrt (L * R x) = R x := by
          rw [← Real.sqrt_mul (div_pos hR_pos hL_pos).le,
            show R x / L * (L * R x) = R x * R x by field_simp [hL_pos.ne'],
            Real.sqrt_mul_self hR_pos.le]
        have hvg_le : |vg x| ≤ Real.sqrt (L * R x) := by nlinarith [ht_pos, h1]
        calc vg x ^ 2 = |vg x| ^ 2 := (sq_abs _).symm
          _ ≤ (Real.sqrt (L * R x)) ^ 2 :=
            sq_le_sq' (by linarith [Real.sqrt_nonneg (L * R x), abs_nonneg (vg x)]) hvg_le
          _ = L * R x := Real.sq_sqrt (mul_pos hL_pos hR_pos).le
  have hvg_meas : AEStronglyMeasurable vg μ :=
    (((hf_meas.comp (measurable_fst.sub measurable_snd)).sqrt.sub measurable_const).mul
      (hg_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have hvg_sq_int : Integrable (fun x ↦ vg x ^ 2) μ := by
    refine Integrable.mono' (hR_int.const_mul L) (hvg_meas.pow 2) ?_
    filter_upwards [hvg_sq_le] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx
  have hvg_sq_bound : ∫ x, vg x ^ 2 ∂μ ≤ L ^ 2 * (1 - c ^ 2) := by
    have hm := integral_mono_ae hvg_sq_int (hR_int.const_mul L) hvg_sq_le
    rw [integral_const_mul, hR_integral] at hm; linarith
  have hpinsker : L ^ 2 ≤ 2 * (klDiv P₂ μ).toReal := by
    rw [hP₂_kl.2.2]; exact pinsker_density hg_nn hg_int hg_klFun
  have hw_sq_eq : ∫ x, w x ^ 2 ∂μ = (∫ x, vg x ^ 2 ∂μ) + c ^ 2 := by
    have hsum1 : Integrable (fun x ↦ vg x ^ 2 + 2 * c * vg x) μ :=
      hvg_sq_int.add (hvg_int.const_mul (2 * c))
    have hae : ∀ᵐ x ∂μ, w x ^ 2 = (vg x ^ 2 + 2 * c * vg x) + c ^ 2 := by
      filter_upwards [hw_eq_vg] with x hx; rw [hx]; ring
    rw [integral_congr_ae hae, integral_add hsum1 (integrable_const _),
      integral_add hvg_sq_int (hvg_int.const_mul _), integral_const_mul, hvg_integral,
      mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hhell := hellinger_conv_klDiv_sub_le hf_meas hg_meas hf_nn hg_nn hf_int hg_int hf_kl
  have hsqrt_sq : ∫ x, (Real.sqrt (f x)) ^ 2 ∂μ = 1 := by
    have : (fun x ↦ (Real.sqrt (f x)) ^ 2) = f := by ext x; exact Real.sq_sqrt (hf_nn x)
    rw [this, hf_int]
  dsimp only [w] at hw_sq_eq
  rw [hsqrt_sq, hw_sq_eq] at hhell
  linarith [mul_le_mul_of_nonneg_right hpinsker h1_sub_c2_nn]

end DensityAndHellinger

/-! ### Spike truncation and the unconditional small-KL entropy-jump theorem -/

section SmallKLJump

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private lemma small_kl_jump_case_b_arith {t₁ t₂ t₁₂ p q A B : ℝ}
    (ht₁_le : t₁ ≤ 3 / 10) (ht₂_le : t₂ ≤ 3 / 10)
    (hp_pos : 0 < p) (hp_le : p ≤ 1 / 30) (hq_pos : 0 < q) (hq_le : q ≤ 1 / 30)
    (hA_ge : 10 * p ≤ A) (hA_gt : t₁ / 2 < A) (hB_ge : 10 * q ≤ B)
    (hcomb : t₁₂ ≤ ((1 + q) / 2) * (t₁ - A + p) + ((1 + p) / 2) * (t₂ - B + q) + (p + q)) :
    t₁ / 240 ≤ (t₁ + t₂) / 2 - t₁₂ := by
  have hqA : 0 ≤ q * A := by nlinarith
  have hpB : 0 ≤ p * B := by nlinarith
  have hqt₁ : q * t₁ ≤ (3 / 10) * q := by nlinarith
  have hpt₂ : p * t₂ ≤ (3 / 10) * p := by nlinarith
  have hpq : p * q ≤ (1 / 30) * p := by nlinarith
  have hB_nn : 0 ≤ B := by linarith
  have hexpand :
      (t₁ + t₂) / 2 - (((1 + q) / 2) * (t₁ - A + p) + ((1 + p) / 2) * (t₂ - B + q) + (p + q)) =
        (A + B) / 2 + (q * A + p * B) / 2 - (q * t₁ + p * t₂) / 2 - (3 / 2) * (p + q) - p * q := by
    ring
  linarith

private lemma small_kl_jump_case_b_pos
    {P₁ P₂ P₁₀ P₁₁ P₂₀ P₂₁ : Measure G}
    [IsProbabilityMeasure P₁₀] [IsProbabilityMeasure P₁₁]
    [IsProbabilityMeasure P₂₀] [IsProbabilityMeasure P₂₁]
    {wp₀ wp₁ wq₀ wq₁ : ℝ≥0} {t₁ t₂ p q A B : ℝ}
    (ht₁_le : t₁ ≤ 3 / 10) (ht₂_le : t₂ ≤ 3 / 10)
    (hp_pos : 0 < p) (hp_le : p ≤ 1 / 30) (hq_pos : 0 < q) (hq_le : q ≤ 1 / 30)
    (hwp₀ : (wp₀ : ℝ) = 1 - p) (hwp₁ : (wp₁ : ℝ) = p)
    (hwq₀ : (wq₀ : ℝ) = 1 - q) (hwq₁ : (wq₁ : ℝ) = q)
    (hA_ge : 10 * p ≤ A) (hA_le : A ≤ t₁ + p) (hA_gt : t₁ / 2 < A)
    (hB_ge : 10 * q ≤ B) (hB_le : B ≤ t₂ + q)
    (hP₁₀_fin : klDiv P₁₀ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (hP₁₁_fin : klDiv P₁₁ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (hP₂₀_fin : klDiv P₂₀ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (hP₂₁_fin : klDiv P₂₁ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (hP₁₀_kl : (1 - p) * (klDiv P₁₀ (Measure.addHaarProbMeasure G)).toReal ≤ t₁ - A + p)
    (hP₁₁_kl : p * (klDiv P₁₁ (Measure.addHaarProbMeasure G)).toReal = A + p * Real.log (1 / p))
    (hP₂₀_kl : (1 - q) * (klDiv P₂₀ (Measure.addHaarProbMeasure G)).toReal ≤ t₂ - B + q)
    (hP₂₁_kl : q * (klDiv P₂₁ (Measure.addHaarProbMeasure G)).toReal = B + q * Real.log (1 / q))
    (hP₁_decomp : wp₀ • P₁₀ + wp₁ • P₁₁ = P₁)
    (hP₂_decomp : wq₀ • P₂₀ + wq₁ • P₂₁ = P₂) :
    t₁ / 240 ≤ (t₁ + t₂) / 2 - (klDiv (P₁ ∗ P₂) (Measure.addHaarProbMeasure G)).toReal := by
  set μ := Measure.addHaarProbMeasure G
  have hwp_sum : wp₀ + wp₁ = 1 := NNReal.eq (by change (wp₀ : ℝ) + wp₁ = 1; linarith)
  have hwq_sum : wq₀ + wq₁ = 1 := NNReal.eq (by change (wq₀ : ℝ) + wq₁ = 1; linarith)
  let M₀ : Measure G := wq₀ • (P₁₀ ∗ P₂₀) + wq₁ • (P₁₀ ∗ P₂₁)
  let M₁ : Measure G := wq₀ • (P₁₁ ∗ P₂₀) + wq₁ • (P₁₁ ∗ P₂₁)
  have hconv_decomp : P₁ ∗ P₂ = wp₀ • M₀ + wp₁ • M₁ := by
    have hsmulL (c : ℝ≥0) (Q R : Measure G) [SFinite R] : (c • Q) ∗ R = c • (Q ∗ R) := by
      rw [← Measure.coe_nnreal_smul, Measure.conv_smul_left, Measure.coe_nnreal_smul]
    have hsmulR (c : ℝ≥0) (Q R : Measure G) [SFinite R] : Q ∗ (c • R) = c • (Q ∗ R) := by
      rw [← Measure.coe_nnreal_smul, Measure.conv_smul_right, Measure.coe_nnreal_smul]
    dsimp only [M₀, M₁]
    rw [← hP₁_decomp, ← hP₂_decomp, Measure.add_conv, hsmulL, hsmulL,
      Measure.conv_add, Measure.conv_add, hsmulR, hsmulR, hsmulR, hsmulR]
  have hf00 : klDiv (P₁₀ ∗ P₂₀) μ ≠ ⊤ := ne_top_of_le_ne_top hP₁₀_fin (klDiv_conv_le_left P₁₀ P₂₀)
  have hf01 : klDiv (P₁₀ ∗ P₂₁) μ ≠ ⊤ := ne_top_of_le_ne_top hP₁₀_fin (klDiv_conv_le_left P₁₀ P₂₁)
  have hf10 : klDiv (P₁₁ ∗ P₂₀) μ ≠ ⊤ := ne_top_of_le_ne_top hP₂₀_fin (klDiv_conv_le_right P₁₁ P₂₀)
  have hf11 : klDiv (P₁₁ ∗ P₂₁) μ ≠ ⊤ := ne_top_of_le_ne_top hP₁₁_fin (klDiv_conv_le_left P₁₁ P₂₁)
  have hM₀_fin : klDiv M₀ μ ≠ ⊤ := klDiv_smul_add_ne_top hwq_sum hf00 hf01
  have hM₁_fin : klDiv M₁ μ ≠ ⊤ := klDiv_smul_add_ne_top hwq_sum hf10 hf11
  have houter : (klDiv (P₁ ∗ P₂) μ).toReal ≤
      (1 - p) * (klDiv M₀ μ).toReal + p * (klDiv M₁ μ).toReal := by
    rw [hconv_decomp, ← hwp₀, ← hwp₁]
    exact toReal_klDiv_smul_add_le hwp_sum hM₀_fin hM₁_fin
  have hinner₀ : (klDiv M₀ μ).toReal ≤
      (1 - q) * (klDiv (P₁₀ ∗ P₂₀) μ).toReal + q * (klDiv (P₁₀ ∗ P₂₁) μ).toReal := by
    rw [← hwq₀, ← hwq₁]
    exact toReal_klDiv_smul_add_le hwq_sum hf00 hf01
  have hinner₁ : (klDiv M₁ μ).toReal ≤
      (1 - q) * (klDiv (P₁₁ ∗ P₂₀) μ).toReal + q * (klDiv (P₁₁ ∗ P₂₁) μ).toReal := by
    rw [← hwq₀, ← hwq₁]
    exact toReal_klDiv_smul_add_le hwq_sum hf10 hf11
  set D₁₀ := (klDiv P₁₀ μ).toReal
  set D₂₀ := (klDiv P₂₀ μ).toReal
  set D₁₁₂₁ := (klDiv (P₁₁ ∗ P₂₁) μ).toReal
  have h00_le₁ : (klDiv (P₁₀ ∗ P₂₀) μ).toReal ≤ D₁₀ :=
    ENNReal.toReal_mono hP₁₀_fin (klDiv_conv_le_left P₁₀ P₂₀)
  have h00_le₂ : (klDiv (P₁₀ ∗ P₂₀) μ).toReal ≤ D₂₀ :=
    ENNReal.toReal_mono hP₂₀_fin (klDiv_conv_le_right P₁₀ P₂₀)
  have h01_le : (klDiv (P₁₀ ∗ P₂₁) μ).toReal ≤ D₁₀ :=
    ENNReal.toReal_mono hP₁₀_fin (klDiv_conv_le_left P₁₀ P₂₁)
  have h10_le : (klDiv (P₁₁ ∗ P₂₀) μ).toReal ≤ D₂₀ :=
    ENNReal.toReal_mono hP₂₀_fin (klDiv_conv_le_right P₁₁ P₂₀)
  have h11_bound : p * q * D₁₁₂₁ ≤ p + q := by
    rcases le_or_gt p q with hpq | hqp
    · have hle : D₁₁₂₁ ≤ (klDiv P₂₁ μ).toReal :=
        ENNReal.toReal_mono hP₂₁_fin (klDiv_conv_le_right P₁₁ P₂₁)
      have hqD : q * (klDiv P₂₁ μ).toReal ≤ 1 := by
        linarith [mul_log_inv_le_one_fifth hq_pos hq_le]
      have hmul : p * (q * D₁₁₂₁) ≤ p * (q * (klDiv P₂₁ μ).toReal) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hq_pos.le) hp_pos.le
      nlinarith
    · have hle : D₁₁₂₁ ≤ (klDiv P₁₁ μ).toReal :=
        ENNReal.toReal_mono hP₁₁_fin (klDiv_conv_le_left P₁₁ P₂₁)
      have hpD : p * (klDiv P₁₁ μ).toReal ≤ 1 := by
        linarith [mul_log_inv_le_one_fifth hp_pos hp_le]
      have hmul : q * (p * D₁₁₂₁) ≤ q * (p * (klDiv P₁₁ μ).toReal) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hp_pos.le) hq_pos.le
      nlinarith
  have hM₀_ub : (klDiv M₀ μ).toReal ≤ (1 - q) * ((D₁₀ + D₂₀) / 2) + q * D₁₀ := by
    have h00_avg : (klDiv (P₁₀ ∗ P₂₀) μ).toReal ≤ (D₁₀ + D₂₀) / 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left h00_avg (by linarith : 0 ≤ 1 - q)
    have h2 := mul_le_mul_of_nonneg_left h01_le hq_pos.le
    linarith
  have hM₁_ub : (klDiv M₁ μ).toReal ≤ (1 - q) * D₂₀ + q * D₁₁₂₁ := by
    have h1 := mul_le_mul_of_nonneg_left h10_le (by linarith : 0 ≤ 1 - q)
    linarith
  have hcomb1 : (klDiv (P₁ ∗ P₂) μ).toReal ≤
      ((1 + q) / 2) * ((1 - p) * D₁₀) + ((1 + p) / 2) * ((1 - q) * D₂₀) + p * q * D₁₁₂₁ := by
    have h1 := mul_le_mul_of_nonneg_left hM₀_ub (by linarith : 0 ≤ 1 - p)
    have h2 := mul_le_mul_of_nonneg_left hM₁_ub hp_pos.le
    have hid : (1 - p) * ((1 - q) * ((D₁₀ + D₂₀) / 2) + q * D₁₀) +
        p * ((1 - q) * D₂₀ + q * D₁₁₂₁) =
        ((1 + q) / 2) * ((1 - p) * D₁₀) + ((1 + p) / 2) * ((1 - q) * D₂₀) + p * q * D₁₁₂₁ := by
      ring
    linarith
  have hstep2 := mul_le_mul_of_nonneg_left hP₁₀_kl (by linarith : 0 ≤ (1 + q) / 2)
  have hstep3 := mul_le_mul_of_nonneg_left hP₂₀_kl (by linarith : 0 ≤ (1 + p) / 2)
  have hcomb2 : (klDiv (P₁ ∗ P₂) μ).toReal ≤
      ((1 + q) / 2) * (t₁ - A + p) + ((1 + p) / 2) * (t₂ - B + q) + (p + q) := by linarith
  exact small_kl_jump_case_b_arith ht₁_le ht₂_le hp_pos hp_le hq_pos hq_le
    hA_ge hA_gt hB_ge hcomb2

private lemma small_kl_jump_of_le
    (P₁ P₂ : Measure G) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁_fin : klDiv P₁ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (h₂_fin : klDiv P₂ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (h₁_le : (klDiv P₁ (Measure.addHaarProbMeasure G)).toReal ≤ 3 / 10)
    (h₂_le₁ : (klDiv P₂ (Measure.addHaarProbMeasure G)).toReal ≤
      (klDiv P₁ (Measure.addHaarProbMeasure G)).toReal) :
    (klDiv P₁ (Measure.addHaarProbMeasure G)).toReal / 240 ≤
      ((klDiv P₁ (Measure.addHaarProbMeasure G)).toReal +
        (klDiv P₂ (Measure.addHaarProbMeasure G)).toReal) / 2 -
        (klDiv (P₁ ∗ P₂) (Measure.addHaarProbMeasure G)).toReal := by
  set μ := Measure.addHaarProbMeasure G
  set t₁ := (klDiv P₁ μ).toReal
  set t₂ := (klDiv P₂ μ).toReal
  set t₁₂ := (klDiv (P₁ ∗ P₂) μ).toReal
  have ht₁_nn : 0 ≤ t₁ := ENNReal.toReal_nonneg
  have ht₂_le : t₂ ≤ 3 / 10 := h₂_le₁.trans h₁_le
  have ht₁₂_le₁ : t₁₂ ≤ t₁ := ENNReal.toReal_mono h₁_fin (klDiv_conv_le_left P₁ P₂)
  have ht₁₂_le₂ : t₁₂ ≤ t₂ := ENNReal.toReal_mono h₂_fin (klDiv_conv_le_right P₁ P₂)
  rcases ht₁_nn.eq_or_lt with ht₁_zero | ht₁_pos
  · linarith
  obtain ⟨hf_meas, hf_nn, hP₁_eq, hf_int_able, hf_int, hf_klFun, hf_kl, ht₁_klFun, ht₁_log⟩ :=
    density_data_of_klDiv_ne_top P₁ h₁_fin
  obtain ⟨hg_meas, hg_nn, hP₂_eq, hg_int_able, hg_int, hg_klFun, hg_kl, ht₂_klFun, ht₂_log⟩ :=
    density_data_of_klDiv_ne_top P₂ h₂_fin
  set f : G → ℝ := fun x ↦ (P₁.rnDeriv μ x).toReal
  set g : G → ℝ := fun x ↦ (P₂.rnDeriv μ x).toReal
  let S : Set G := {x | Real.exp 10 < f x}
  let T : Set G := {y | Real.exp 10 < g y}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hf_meas
  have hT_meas : MeasurableSet T := measurableSet_lt measurable_const hg_meas
  by_cases hcase : ∫ x in S, klFun (f x) ∂μ ≤ t₁ / 2
  · -- Case A: non-spiky regime via Hellinger–Young + Pinsker
    set c : ℝ := ∫ x, Real.sqrt (f x) ∂μ
    have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
    have hu_int := integrable_sqrt_of_nonneg hf_meas hf_nn hf_int_able
    have hhell_eq : (fun x ↦ 12 * (Real.sqrt (f x) - 1) ^ 2) =
        fun x ↦ (12 * f x - 24 * Real.sqrt (f x)) + 12 := by
      ext x; nlinarith [Real.sq_sqrt (hf_nn x)]
    have hhell_sub : Integrable (fun x ↦ 12 * f x - 24 * Real.sqrt (f x)) μ :=
      (hf_int_able.const_mul 12).sub (hu_int.const_mul 24)
    have hhell_int : Integrable (fun x ↦ 12 * (Real.sqrt (f x) - 1) ^ 2) μ := by
      rw [hhell_eq]; exact hhell_sub.add (integrable_const 12)
    have hSc_lb : t₁ / 2 ≤ ∫ x in Sᶜ, klFun (f x) ∂μ := by
      linarith [integral_add_compl hS_meas hf_klFun]
    have hSc_ub : ∫ x in Sᶜ, klFun (f x) ∂μ ≤ 24 * (1 - c) := by
      have h1 : ∫ x in Sᶜ, klFun (f x) ∂μ ≤ ∫ x in Sᶜ, 12 * (Real.sqrt (f x) - 1) ^ 2 ∂μ :=
        setIntegral_mono_on hf_klFun.integrableOn hhell_int.integrableOn hS_meas.compl
          fun x hx ↦ klFun_le_twelve_mul_sq_sqrt_sub_one (hf_nn x) (not_lt.mp hx)
      have h2 := setIntegral_le_integral (s := Sᶜ) hhell_int
        (Filter.Eventually.of_forall fun _ ↦ by positivity)
      have h3 : ∫ x, 12 * (Real.sqrt (f x) - 1) ^ 2 ∂μ = 24 * (1 - c) := by
        rw [hhell_eq, integral_add hhell_sub (integrable_const 12),
          integral_sub (hf_int_able.const_mul 12) (hu_int.const_mul 24),
          integral_const_mul, integral_const_mul, integral_const, probReal_univ,
          smul_eq_mul, one_mul, hf_int]
        change 12 * 1 - 24 * c + 12 = 24 * (1 - c); ring
      linarith
    have h1_sub_c : t₁ / 48 ≤ 1 - c := by linarith
    have hdrop := klDiv_drop_ge_hellinger_young hf_meas hg_meas hf_nn hg_nn hf_int hg_int
      hf_kl hg_kl
    dsimp only at hdrop
    rw [← hP₁_eq, ← hP₂_eq] at hdrop
    have h1_sub_c2 : 1 - c ≤ 1 - c ^ 2 := by nlinarith
    have hdrop_lb : t₁ / 120 ≤ t₁ - t₁₂ := by
      calc t₁ / 120 = (2 / 5) * (t₁ / 48) := by ring
        _ ≤ (1 - 2 * t₂) * (1 - c) := by nlinarith
        _ ≤ (1 - 2 * t₂) * (1 - c ^ 2) := mul_le_mul_of_nonneg_left h1_sub_c2 (by linarith)
        _ ≤ t₁ - t₁₂ := hdrop
    linarith
  · -- Case B: spiky regime via bounded/spike convex decomposition
    push Not at hcase
    obtain ⟨hp_nn, hA_ge, hA_le, hp_le, hS_klFun, hmuS⟩ :=
      spike_stats hf_meas hf_nn hf_int_able hf_klFun hf_kl (by linarith)
    obtain ⟨hq_nn, hB_ge, hB_le, hq_le, _, _⟩ :=
      spike_stats hg_meas hg_nn hg_int_able hg_klFun hg_kl (by linarith)
    set p : ℝ := ∫ x in S, f x ∂μ
    set q : ℝ := ∫ y in T, g y ∂μ
    set A : ℝ := ∫ x in S, f x * Real.log (f x) ∂μ
    set B : ℝ := ∫ y in T, g y * Real.log (g y) ∂μ
    have hA_gt : t₁ / 2 < A := by linarith
    have hp_pos : 0 < p := by
      rcases hp_nn.eq_or_lt with hp0 | hpos
      · have hae0 : ∀ᵐ x ∂(μ.restrict S), f x = 0 :=
          (integral_eq_zero_iff_of_nonneg hf_nn hf_int_able.integrableOn).mp hp0.symm
        have hA0 : A = 0 := integral_eq_zero_of_ae (hae0.mono fun x hx ↦ by simp [hx])
        linarith
      · exact hpos
    have hSc_int : ∫ x in Sᶜ, f x ∂μ = 1 - p := by linarith [integral_add_compl hS_meas hf_int_able]
    have hSc_log : ∫ x in Sᶜ, f x * Real.log (f x) ∂μ = t₁ - A := by
      linarith [integral_add_compl hS_meas hf_kl]
    have h1_sub_p_pos : 0 < 1 - p := by linarith
    have hP₁₀ := spike_klDiv_component_eq hS_meas.compl hf_meas hf_nn hf_int hf_kl
      (by rwa [hSc_int])
    have hP₁₁ := spike_klDiv_component_eq hS_meas hf_meas hf_nn hf_int hf_kl hp_pos
    dsimp only at hP₁₀ hP₁₁
    rw [hSc_int] at hP₁₀
    set P₁₀ : Measure G :=
      μ.withDensity (fun x ↦ ENNReal.ofReal (Sᶜ.indicator (fun z ↦ (1 - p)⁻¹ * f z) x))
    set P₁₁ : Measure G :=
      μ.withDensity (fun x ↦ ENNReal.ofReal (S.indicator (fun z ↦ p⁻¹ * f z) x))
    have : IsProbabilityMeasure P₁₀ := hP₁₀.1
    have : IsProbabilityMeasure P₁₁ := hP₁₁.1
    have hP₁₀_fin : klDiv P₁₀ μ ≠ ⊤ := hP₁₀.2.1
    have hP₁₁_fin : klDiv P₁₁ μ ≠ ⊤ := hP₁₁.2.1
    have hP₁₀_kl : (1 - p) * (klDiv P₁₀ μ).toReal ≤ t₁ - A + p := by
      have h := hP₁₀.2.2; rw [hSc_log] at h
      linarith [one_sub_mul_log_inv_le (by linarith : p < 1)]
    have hP₁₁_kl : p * (klDiv P₁₁ μ).toReal = A + p * Real.log (1 / p) := hP₁₁.2.2
    let wp₀ : ℝ≥0 := ⟨1 - p, h1_sub_p_pos.le⟩
    let wp₁ : ℝ≥0 := ⟨p, hp_pos.le⟩
    have hwp_sum : wp₀ + wp₁ = 1 := NNReal.eq (by change (1 - p) + p = 1; ring)
    have hP₁_decomp : wp₀ • P₁₀ + wp₁ • P₁₁ = P₁ := by
      rw [hP₁_eq]
      exact withDensity_smul_add_compl hS_meas hf_meas (a := wp₀) (b := wp₁) h1_sub_p_pos hp_pos
    rcases hq_nn.eq_or_lt with _ | hq_pos
    · have hconv_decomp : P₁ ∗ P₂ = wp₀ • (P₁₀ ∗ P₂) + wp₁ • (P₁₁ ∗ P₂) := by
        rw [← hP₁_decomp, Measure.add_conv, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
          Measure.conv_smul_left, Measure.conv_smul_left,
          Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
      have h10_fin : klDiv (P₁₀ ∗ P₂) μ ≠ ⊤ :=
        ne_top_of_le_ne_top h₂_fin (klDiv_conv_le_right P₁₀ P₂)
      have h11_fin : klDiv (P₁₁ ∗ P₂) μ ≠ ⊤ :=
        ne_top_of_le_ne_top h₂_fin (klDiv_conv_le_right P₁₁ P₂)
      have hcvx_real : t₁₂ ≤ (1 - p) * (klDiv (P₁₀ ∗ P₂) μ).toReal +
          p * (klDiv (P₁₁ ∗ P₂) μ).toReal := by
        dsimp only [t₁₂]; rw [hconv_decomp]
        exact toReal_klDiv_smul_add_le hwp_sum h10_fin h11_fin
      have h10_le₁ := ENNReal.toReal_mono hP₁₀_fin (klDiv_conv_le_left P₁₀ P₂)
      have h10_le₂ := ENNReal.toReal_mono h₂_fin (klDiv_conv_le_right P₁₀ P₂)
      have h11_le₂ := ENNReal.toReal_mono h₂_fin (klDiv_conv_le_right P₁₁ P₂)
      have h10_avg : (klDiv (P₁₀ ∗ P₂) μ).toReal ≤ ((klDiv P₁₀ μ).toReal + t₂) / 2 := by linarith
      nlinarith
    · have hTc_int : ∫ y in Tᶜ, g y ∂μ = 1 - q := by
        linarith [integral_add_compl hT_meas hg_int_able]
      have hTc_log : ∫ y in Tᶜ, g y * Real.log (g y) ∂μ = t₂ - B := by
        linarith [integral_add_compl hT_meas hg_kl]
      have h1_sub_q_pos : 0 < 1 - q := by linarith
      have hP₂₀ := spike_klDiv_component_eq hT_meas.compl hg_meas hg_nn hg_int hg_kl
        (by rwa [hTc_int])
      have hP₂₁ := spike_klDiv_component_eq hT_meas hg_meas hg_nn hg_int hg_kl hq_pos
      dsimp only at hP₂₀ hP₂₁
      rw [hTc_int] at hP₂₀
      set P₂₀ : Measure G :=
        μ.withDensity (fun y ↦ ENNReal.ofReal (Tᶜ.indicator (fun z ↦ (1 - q)⁻¹ * g z) y))
      set P₂₁ : Measure G :=
        μ.withDensity (fun y ↦ ENNReal.ofReal (T.indicator (fun z ↦ q⁻¹ * g z) y))
      have : IsProbabilityMeasure P₂₀ := hP₂₀.1
      have : IsProbabilityMeasure P₂₁ := hP₂₁.1
      have hP₂₀_fin : klDiv P₂₀ μ ≠ ⊤ := hP₂₀.2.1
      have hP₂₁_fin : klDiv P₂₁ μ ≠ ⊤ := hP₂₁.2.1
      have hP₂₀_kl : (1 - q) * (klDiv P₂₀ μ).toReal ≤ t₂ - B + q := by
        have h := hP₂₀.2.2; rw [hTc_log] at h
        linarith [one_sub_mul_log_inv_le (by linarith : q < 1)]
      have hP₂₁_kl : q * (klDiv P₂₁ μ).toReal = B + q * Real.log (1 / q) := hP₂₁.2.2
      let wq₀ : ℝ≥0 := ⟨1 - q, h1_sub_q_pos.le⟩
      let wq₁ : ℝ≥0 := ⟨q, hq_pos.le⟩
      have hP₂_decomp : wq₀ • P₂₀ + wq₁ • P₂₁ = P₂ := by
        rw [hP₂_eq]
        exact withDensity_smul_add_compl hT_meas hg_meas (a := wq₀) (b := wq₁) h1_sub_q_pos hq_pos
      exact small_kl_jump_case_b_pos h₁_le ht₂_le hp_pos hp_le hq_pos hq_le
        rfl rfl rfl rfl hA_ge (by linarith) hA_gt hB_ge (by linarith)
        hP₁₀_fin hP₁₁_fin hP₂₀_fin hP₂₁_fin hP₁₀_kl hP₁₁_kl hP₂₀_kl hP₂₁_kl
        hP₁_decomp hP₂_decomp

/-- **Unconditional small-KL convolution entropy-jump inequality**: on any compact
second-countable additive abelian topological group `G` (without requiring connectedness), for any
two Borel probability measures `P₁, P₂` with `D(P₁ ‖ μ_G) ≤ 3 / 10` and `D(P₂ ‖ μ_G) ≤ 3 / 10`,
the normalized Haar differential entropy increases under convolution by at least
`max (D(P₁ ‖ μ_G)) (D(P₂ ‖ μ_G)) / 240`. -/
theorem haarDiffEntropy_conv_sub_avg_ge_of_small_kl
    (P₁ P₂ : Measure G) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁_fin : klDiv P₁ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (h₂_fin : klDiv P₂ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (h₁_le : (klDiv P₁ (Measure.addHaarProbMeasure G)).toReal ≤ 3 / 10)
    (h₂_le : (klDiv P₂ (Measure.addHaarProbMeasure G)).toReal ≤ 3 / 10) :
    max ((klDiv P₁ (Measure.addHaarProbMeasure G)).toReal)
        ((klDiv P₂ (Measure.addHaarProbMeasure G)).toReal) / 240 ≤
      (haarDiffEntropy G (P₁ ∗ P₂)).toReal -
        ((haarDiffEntropy G P₁).toReal + (haarDiffEntropy G P₂).toReal) / 2 := by
  rw [toReal_haarDiffEntropy, toReal_haarDiffEntropy, toReal_haarDiffEntropy]
  rcases le_or_gt (klDiv P₂ (Measure.addHaarProbMeasure G)).toReal
      (klDiv P₁ (Measure.addHaarProbMeasure G)).toReal with hle | hlt
  · rw [max_eq_left hle]
    linarith [small_kl_jump_of_le P₁ P₂ h₁_fin h₂_fin h₁_le hle]
  · rw [max_eq_right hlt.le, Measure.conv_comm]
    linarith [small_kl_jump_of_le P₂ P₁ h₂_fin h₁_fin h₂_le hlt.le]

private lemma gavalakisJumpBound_neg_le_div_240 {t : ℝ} (ht : 0 ≤ t) :
    gavalakisJumpBound (-t) ≤ t / 240 := by
  rcases le_or_gt t (1 / 8) with ht8 | ht8
  · rw [gavalakisJumpBound_def]
    split_ifs with h1 h2
    · linarith
    · have hden : 0 < 16 + 8 * (-t) ^ 4 := by positivity
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 240)]
      have ht4 : t ^ 4 ≤ (1 / 8 : ℝ) ^ 4 := pow_le_pow_left₀ ht ht8 4
      have ht5 : t ^ 5 ≤ t * (1 / 8 : ℝ) ^ 4 := by
        calc t ^ 5 = t * t ^ 4 := by ring
          _ ≤ t * (1 / 8 : ℝ) ^ 4 := mul_le_mul_of_nonneg_left ht4 ht
      have ht6 : 0 ≤ t ^ 6 := pow_nonneg ht 6
      have hneg5 : -(-t) ^ 5 = t ^ 5 := by ring
      have hneg6 : (-t) ^ 6 = t ^ 6 := by ring
      have hneg4 : (-t) ^ 4 = t ^ 4 := by ring
      rw [hneg5, hneg6, hneg4]
      nlinarith
    · linarith
  · rw [gavalakisJumpBound_of_le_neg_one_div_eight (by linarith)]
    linarith

/-- **Unconditional small-KL quintic entropy-jump bound**: whenever
`D(P₁ ‖ μ_G) ≤ 3 / 10` and `D(P₂ ‖ μ_G) ≤ 3 / 10` on a compact second-countable additive abelian
topological group `G`, the quintic entropy-jump lower bound
`max (ψ(h_G(P₁))) (ψ(h_G(P₂))) ≤ h_G(P₁ ∗ P₂) - (h_G(P₁) + h_G(P₂)) / 2` holds unconditionally. -/
theorem gavalakisJumpBound_le_of_small_kl
    (P₁ P₂ : Measure G) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁_fin : klDiv P₁ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (h₂_fin : klDiv P₂ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (h₁_le : (klDiv P₁ (Measure.addHaarProbMeasure G)).toReal ≤ 3 / 10)
    (h₂_le : (klDiv P₂ (Measure.addHaarProbMeasure G)).toReal ≤ 3 / 10) :
    max (gavalakisJumpBound (haarDiffEntropy G P₁).toReal)
        (gavalakisJumpBound (haarDiffEntropy G P₂).toReal) ≤
      (haarDiffEntropy G (P₁ ∗ P₂)).toReal -
        ((haarDiffEntropy G P₁).toReal + (haarDiffEntropy G P₂).toReal) / 2 := by
  have hmain := haarDiffEntropy_conv_sub_avg_ge_of_small_kl P₁ P₂ h₁_fin h₂_fin h₁_le h₂_le
  have h1 : gavalakisJumpBound (haarDiffEntropy G P₁).toReal ≤
      (klDiv P₁ (Measure.addHaarProbMeasure G)).toReal / 240 := by
    rw [toReal_haarDiffEntropy]
    exact gavalakisJumpBound_neg_le_div_240 ENNReal.toReal_nonneg
  have h2 : gavalakisJumpBound (haarDiffEntropy G P₂).toReal ≤
      (klDiv P₂ (Measure.addHaarProbMeasure G)).toReal / 240 := by
    rw [toReal_haarDiffEntropy]
    exact gavalakisJumpBound_neg_le_div_240 ENNReal.toReal_nonneg
  have hmax : max (gavalakisJumpBound (haarDiffEntropy G P₁).toReal)
      (gavalakisJumpBound (haarDiffEntropy G P₂).toReal) ≤
      max ((klDiv P₁ (Measure.addHaarProbMeasure G)).toReal)
        ((klDiv P₂ (Measure.addHaarProbMeasure G)).toReal) / 240 :=
    max_le (h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)))
      (h2.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)))
  exact hmax.trans hmain

end SmallKLJump

end PaperLib.InformationTheory
