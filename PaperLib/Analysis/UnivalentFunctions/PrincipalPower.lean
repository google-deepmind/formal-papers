module

public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import PaperLib.Analysis.UnivalentFunctions.Convexity
public import PaperLib.Analysis.UnivalentFunctions.Nunokawa
public import PaperLib.Analysis.UnivalentFunctions.Starlike
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.UnivalentFunctions.DifferentialSubordinationExt
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Holomorphic Disc Logarithms, Marx–Strohhäcker Slit-Plane Theory, and Principal Powers

This module develops three foundational complex-analytic tools for normalized analytic and
univalent functions on concentric discs `Metric.ball (0 : ℂ) R`:

1. **Holomorphic logarithms on discs** (`Complex.holomorphicLogBall`): the radial logarithmic
   derivative integral $\int_0^1 z g'(tz)/g(tz)\,dt$ for zero-free holomorphic functions with
   $g(0) = 1$, establishing holomorphy, derivative $g'/g$, exponential inversion $\exp L = g$,
   uniqueness on `Metric.ball 0 R`, and agreement with the principal branch `Complex.log` along
   `Complex.slitPlane`-valued radial segments.
2. **Marx–Strohhäcker theorem, Kaplan inclusion, and slit-plane range**: the classical chain
   $\mathcal{K} \subseteq \mathcal{S}^*(1/2) \subseteq \mathcal{S}^* \subseteq \mathcal{C}$
   (Marx 1932, *Math. Ann.* 107, 40–67; Strohhäcker 1933, *Math. Z.* 37, 356–380; Kaplan 1952,
   *Michigan Math. J.* 1, 169–185; Pommerenke 1975, *Univalent Functions*) together with the
   Herglotz logarithmic bound $|\mathrm{Im}\,L_{g(z)/z}(z)| < \pi$ and the slit-plane inclusion
   $g(z)/z \in \mathbb{C} \setminus (-\infty, 0]$ for $g \in \mathcal{S}^*$.
3. **Principal complex power monodromy dichotomy** (`Complex.cpow_dichotomy_of_continuousOn`):
   for $R > 0$, $\vartheta > 0$, and holomorphic $g$ on `Metric.ball 0 R` with $g(0) = 1$,
   continuity of $(1 - \gamma) g(z)^\vartheta + \gamma (g(z) + \lambda z g'(z)) g(z)^{\vartheta-1}$
   forces either $\vartheta \in \mathbb{N}_{\ge 1}$ or $g(\mathbb{D}_R) \subseteq
   \mathbb{C} \setminus (-\infty, 0]$, yielding holomorphy of $z \mapsto g(z)^\vartheta$ and the
   logarithmic-derivative power identity under standard Lean axioms.

## Main declarations

- Holomorphic disc logarithm: `Complex.holomorphicLogBall`, `Complex.holomorphicLogBall_def`,
  `Complex.holomorphicLogBall_apply`, `Complex.holomorphicLogBall_zero`,
  `Complex.hasDerivAt_holomorphicLogBall`, `Complex.differentiableOn_holomorphicLogBall`,
  `Complex.deriv_holomorphicLogBall`, `Complex.exp_holomorphicLogBall`,
  `Complex.eqOn_holomorphicLogBall`, `Complex.holomorphicLogBall_eq_log_of_slitPlane`,
  `Complex.holomorphicLogBall_eq_log_of_mapsTo_slitPlane`.
- Marx–Strohhäcker theorem and starlike slit-plane range:
  `Complex.IsConvexAnalytic.isStarlikeOfOrder_half`,
  `Complex.IsConvexAnalytic.isStarlikeOfOrder_of_le_half`,
  `Complex.isStarlikeOfOrder_zero_of_isConvexAnalytic`,
  `Complex.IsStarlikeOfOrder.isCloseToConvex`,
  `Complex.IsStarlikeOfOrder.abs_im_holomorphicLogBall_dslope_lt_pi`,
  `Complex.IsStarlikeOfOrder.dslope_mem_slitPlane`,
  `Complex.IsStarlikeOfOrder.holomorphicLogBall_dslope_eq_log`.
- Principal complex power monodromy dichotomy and sharpness:
  `Complex.cpow_dichotomy_of_continuousOn`, `Complex.cpow_dichotomy_of_continuousOn_cpow`,
  `Complex.hasDerivAt_cpow_of_dichotomy`, `Complex.differentiableOn_cpow_of_dichotomy`,
  `Complex.bazilevicExpr_eq_add_mul_deriv`,
  `Complex.not_continuousAt_cpow_half_one_sub_two_mul`,
  `Complex.not_continuousOn_cpow_half_one_sub_two_mul`.

## References

* Om Ahuja, Asena Çetinkaya, Naveen Kumar Jain, *Mittag-Leffler Operator Connected with Certain
  Subclasses of Bazilevič functions*, arXiv:2109.13509 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Complex

/-! ### 1. Holomorphic logarithm on concentric discs -/

section HolomorphicLogBall

/-- Radial holomorphic logarithm on a disc centered at `0`:
$\int_0^1 z g'(tz) / g(tz)\,dt$. -/
noncomputable def holomorphicLogBall (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, z * deriv g ((t : ℂ) * z) / g ((t : ℂ) * z)

/-- Function-level unfolding of `Complex.holomorphicLogBall`. -/
theorem holomorphicLogBall_def (g : ℂ → ℂ) :
    holomorphicLogBall g =
      fun z ↦ ∫ t in (0 : ℝ)..1, z * deriv g ((t : ℂ) * z) / g ((t : ℂ) * z) := by
  funext z; rw [holomorphicLogBall]

/-- Pointwise evaluation of `Complex.holomorphicLogBall`. -/
@[simp, grind =] theorem holomorphicLogBall_apply (g : ℂ → ℂ) (z : ℂ) :
    holomorphicLogBall g z =
      ∫ t in (0 : ℝ)..1, z * deriv g ((t : ℂ) * z) / g ((t : ℂ) * z) := by
  rw [holomorphicLogBall]

/-- Normalization `holomorphicLogBall g 0 = 0`. -/
theorem holomorphicLogBall_zero (g : ℂ → ℂ) : holomorphicLogBall g 0 = 0 := by simp

private lemma mem_ball_ofReal_mul {R : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) R := by
  have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hzR

/-- For a zero-free holomorphic function `g` on `Metric.ball 0 R`, `holomorphicLogBall g` has
complex derivative `deriv g z / g z` at every `z ∈ Metric.ball 0 R`. -/
theorem hasDerivAt_holomorphicLogBall {R : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) R, g z ≠ 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    HasDerivAt (holomorphicLogBall g) (deriv g z / g z) z := by
  let d : ℂ → ℂ := fun w ↦ deriv g w / g w
  have hd : DifferentiableOn ℂ d (Metric.ball 0 R) := (hg.deriv isOpen_ball).div hg hne
  obtain ⟨H, hH⟩ := hd.isExactOn_ball
  have heq : ∀ w ∈ Metric.ball (0 : ℂ) R, holomorphicLogBall g w = H w - H 0 := fun w hw ↦ by
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ H ((s : ℂ) * w))
          (w * deriv g ((t : ℂ) * w) / g ((t : ℂ) * w)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have htw : (t : ℂ) * w ∈ Metric.ball (0 : ℂ) R := mem_ball_ofReal_mul hw ht
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const w)
      exact ((hH _ htw).scomp t hlin).congr_deriv (by simp [d, smul_eq_mul, mul_div_assoc])
    have hcont : ContinuousOn (fun t : ℝ ↦ w * deriv g ((t : ℂ) * w) / g ((t : ℂ) * w))
        (Set.uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      have hc : ContinuousOn (fun t : ℝ ↦ d ((t : ℂ) * w)) (Set.Icc (0 : ℝ) 1) :=
        hd.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
          fun t ht ↦ mem_ball_ofReal_mul hw ht
      exact (continuousOn_const.mul hc).congr fun t _ ↦ by
        simp only [Pi.mul_apply, d]; rw [mul_div_assoc]
    rw [holomorphicLogBall_apply,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hseg hcont.intervalIntegrable]
    simp
  exact ((hH z hz).sub_const (H 0)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq)

/-- Holomorphy of `holomorphicLogBall g` on `Metric.ball 0 R` for zero-free holomorphic `g`. -/
theorem differentiableOn_holomorphicLogBall {R : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) R, g z ≠ 0) :
    DifferentiableOn ℂ (holomorphicLogBall g) (Metric.ball 0 R) :=
  fun _ hz ↦ (hasDerivAt_holomorphicLogBall hg hne hz).differentiableAt.differentiableWithinAt

/-- Pointwise derivative formula `deriv (holomorphicLogBall g) z = deriv g z / g z` on
`Metric.ball 0 R`. -/
theorem deriv_holomorphicLogBall {R : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) R, g z ≠ 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    deriv (holomorphicLogBall g) z = deriv g z / g z :=
  (hasDerivAt_holomorphicLogBall hg hne hz).deriv

/-- Exponential identity `exp (holomorphicLogBall g z) = g z` for zero-free holomorphic `g` on
`Metric.ball 0 R` normalized by `g 0 = 1`. -/
theorem exp_holomorphicLogBall {R : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg0 : g 0 = 1)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) R, g z ≠ 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    Complex.exp (holomorphicLogBall g z) = g z := by
  have hR : 0 < R := (norm_nonneg z).trans_lt (mem_ball_zero_iff.mp hz)
  let k : ℂ → ℂ := fun w ↦ g w * Complex.exp (-holomorphicLogBall g w)
  have hk : ∀ w ∈ Metric.ball (0 : ℂ) R, HasDerivAt k 0 w := fun w hw ↦
    (((hg.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).mul
      (hasDerivAt_holomorphicLogBall hg hne hw).neg.cexp).congr_deriv
      (by have hw0 := hne w hw; field_simp [hw0]; ring)
  have hkz : k z = k 0 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 R).isPreconnected
    (fun w hw ↦ (hk w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hk w hw).deriv) hz (mem_ball_self hR)
  have hk0 : k 0 = 1 := by simp [k, hg0]
  have hmul : g z * Complex.exp (-holomorphicLogBall g z) = 1 := hkz.trans hk0
  rw [← one_mul (Complex.exp (holomorphicLogBall g z)), ← hmul, mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, mul_one]

/-- Uniqueness of the normalized holomorphic logarithm on `Metric.ball 0 R`. -/
theorem eqOn_holomorphicLogBall {R : ℝ} {g L : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hL : DifferentiableOn ℂ L (Metric.ball 0 R))
    (hL0 : L 0 = 0) (hexp : ∀ z ∈ Metric.ball (0 : ℂ) R, Complex.exp (L z) = g z) :
    Set.EqOn L (holomorphicLogBall g) (Metric.ball 0 R) := by
  intro z hz
  have hR : 0 < R := (norm_nonneg z).trans_lt (mem_ball_zero_iff.mp hz)
  have hne : ∀ w ∈ Metric.ball (0 : ℂ) R, g w ≠ 0 :=
    fun w hw ↦ hexp w hw ▸ Complex.exp_ne_zero (L w)
  have hd : ∀ w ∈ Metric.ball (0 : ℂ) R, HasDerivAt (fun u ↦ L u - holomorphicLogBall g u) 0 w := by
    intro w hw
    have hLw : HasDerivAt L (deriv L w) w :=
      (hL.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hgw : HasDerivAt g (deriv g w) w :=
      (hg.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hexp_d : HasDerivAt g (Complex.exp (L w) * deriv L w) w :=
      (hLw.cexp).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw)
        fun u hu ↦ (hexp u hu).symm)
    have hderiv_eq : deriv L w = deriv g w / g w := by
      have h1 : g w * deriv L w = deriv g w := by rw [← hexp w hw, hexp_d.unique hgw]
      have hw0 := hne w hw
      exact eq_div_of_mul_eq hw0 (by simpa [mul_comm] using h1)
    exact (hLw.sub (hasDerivAt_holomorphicLogBall hg hne hw)).congr_deriv
      (by rw [hderiv_eq, sub_self])
  have hdiff_zero : L z - holomorphicLogBall g z = L 0 - holomorphicLogBall g 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 R).isPreconnected
      (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hd w hw).deriv) hz (mem_ball_self hR)
  rw [hL0, holomorphicLogBall_zero, sub_self] at hdiff_zero
  exact sub_eq_zero.mp hdiff_zero

/-- If the radial segment `t ↦ g (t * z)` (`t ∈ [0, 1]`) stays in `Complex.slitPlane`, then
`holomorphicLogBall g z = Complex.log (g z)`. -/
theorem holomorphicLogBall_eq_log_of_slitPlane {R : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg0 : g 0 = 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) R)
    (hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, g ((t : ℂ) * z) ∈ Complex.slitPlane) :
    holomorphicLogBall g z = Complex.log (g z) := by
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.log (g ((s : ℂ) * z)))
        (z * deriv g ((t : ℂ) * z) / g ((t : ℂ) * z)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) R := mem_ball_ofReal_mul hz ht
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const z)
    have hgt : HasDerivAt g (deriv g ((t : ℂ) * z)) ((t : ℂ) * z) :=
      (hg.differentiableAt (isOpen_ball.mem_nhds htz)).hasDerivAt
    refine ((hgt.clog (hslit t ht)).scomp t hlin).congr_deriv ?_
    rw [smul_eq_mul, mul_div_assoc]
  have hcont : ContinuousOn (fun t : ℝ ↦ z * deriv g ((t : ℂ) * z) / g ((t : ℂ) * z))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hc1 : ContinuousOn (fun t : ℝ ↦ z * deriv g ((t : ℂ) * z)) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.mul ((hg.deriv isOpen_ball).continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ mem_ball_ofReal_mul hz ht)
    have hc2 : ContinuousOn (fun t : ℝ ↦ g ((t : ℂ) * z)) (Set.Icc (0 : ℝ) 1) :=
      hg.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ mem_ball_ofReal_mul hz ht
    exact hc1.div hc2 fun t ht ↦ slitPlane_ne_zero (hslit t ht)
  rw [holomorphicLogBall_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hseg hcont.intervalIntegrable]
  simp [hg0]

/-- Specialization of `holomorphicLogBall_eq_log_of_slitPlane` when `g` maps `Metric.ball 0 R`
into `Complex.slitPlane`. -/
theorem holomorphicLogBall_eq_log_of_mapsTo_slitPlane {R : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg0 : g 0 = 1)
    (hslit : ∀ w ∈ Metric.ball (0 : ℂ) R, g w ∈ Complex.slitPlane) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) R) :
    holomorphicLogBall g z = Complex.log (g z) :=
  holomorphicLogBall_eq_log_of_slitPlane hg hg0 hz fun _ ht ↦ hslit _ (mem_ball_ofReal_mul hz ht)

end HolomorphicLogBall

/-! ### 2. Marx–Strohhäcker theorem, univalent inclusions, and slit-plane range -/

section MarxStrohhackerAndSlitPlane

private lemma logDerivNormalized_ne_zero_and_second_order {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hderiv : deriv f z ≠ 0) :
    logDerivNormalized f z ≠ 0 ∧
      1 + z * deriv (deriv f) z / deriv f z =
        logDerivNormalized f z + z * deriv (logDerivNormalized f) z / logDerivNormalized f z := by
  let p : ℂ → ℂ := logDerivNormalized f
  have hd_ne : dslope f 0 z ≠ 0 := hf.dslope_ne_zero hz
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hf.isNormalizedAnalytic.differentiableOn fun _ hw ↦ hf.dslope_ne_zero hw
  have hp_mul : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv f w = p w * dslope f 0 w := fun w hw ↦ by
    have h1 := hf.logDerivNormalized_eq_deriv_div_dslope hw
    dsimp only [p]
    rw [h1, div_mul_cancel₀ _ (hf.dslope_ne_zero hw)]
  have hpz_ne : p z ≠ 0 := by
    intro h0
    apply hderiv
    rw [hp_mul z hz, h0, zero_mul]
  have hp_at : HasDerivAt p (deriv p z) z :=
    (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hd_at : HasDerivAt (dslope f 0) (deriv (dslope f 0) z) z :=
    (hf.isNormalizedAnalytic.differentiableOn_dslope.differentiableAt
      (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hdf_at : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
    ((hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hprod : HasDerivAt (deriv f) (deriv p z * dslope f 0 z + p z * deriv (dslope f 0) z) z :=
    (hp_at.fun_mul hd_at).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hp_mul w hw)
  have hdd : deriv (deriv f) z = deriv p z * dslope f 0 z + p z * deriv (dslope f 0) z :=
    hdf_at.unique hprod
  refine ⟨hpz_ne, ?_⟩
  rw [hdd, hp_mul z hz]
  calc
    1 + z * (deriv p z * dslope f 0 z + p z * deriv (dslope f 0) z) / (p z * dslope f 0 z)
        = (1 + z * deriv (dslope f 0) z / dslope f 0 z) + z * deriv p z / p z := by
      field_simp [hpz_ne, hd_ne]; ring
    _ = p z + z * deriv p z / p z := by rw [← logDerivNormalized_def]

private lemma re_inv_one_add_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) (h1w : 1 + w ≠ 0) :
    ((1 + w)⁻¹).re = 1 / 2 ∧ (w / (1 + w)).re = 1 / 2 := by
  have hnsq_w : normSq w = 1 := by rw [normSq_eq_norm_sq, hw, one_pow]
  have hnsq_add : normSq (1 + w) = 2 * (1 + w.re) := by
    rw [normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add]
    have hw_sq : w.re * w.re + w.im * w.im = 1 := by simpa [normSq_apply] using hnsq_w
    linarith
  have hpos : 0 < normSq (1 + w) := normSq_pos.mpr h1w
  have hre_ne : 1 + w.re ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hnsq_add; exact hpos.ne' hnsq_add
  have hinv_re : ((1 + w)⁻¹).re = 1 / 2 := by
    rw [inv_re, add_re, one_re, hnsq_add]
    field_simp [hre_ne]
  have hsplit : w / (1 + w) = 1 - (1 + w)⁻¹ := by field_simp [h1w]; ring
  refine ⟨hinv_re, ?_⟩
  rw [hsplit, sub_re, one_re, hinv_re]
  norm_num

/-- **Marx–Strohhäcker theorem** ($\mathcal{K} \subseteq \mathcal{S}^*(1/2)$): every normalized
analytic convex function `f ∈ Complex.IsConvexAnalytic` is starlike of order `1 / 2`. -/
private theorem IsConvexAnalytic.isStarlikeOfOrder_half {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    IsStarlikeOfOrder (1 / 2) f := by
  have hsch : IsSchlicht f := hf.isSchlicht
  have hnh : IsNormalizedHolomorphicOn (Metric.ball 0 1) f :=
    isNormalizedHolomorphicOn_ball_iff.mpr hf.isNormalizedAnalytic
  refine isStarlikeOfOrder_iff.mpr ⟨hnh, fun _ hz ↦ hsch.dslope_ne_zero hz, fun z₁ hz₁ ↦ ?_⟩
  let p : ℂ → ℂ := logDerivNormalized f
  have hp_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z ≠ 0 :=
    fun z hz ↦ (logDerivNormalized_ne_zero_and_second_order hsch hz (hf.deriv_ne_zero hz)).1
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hf.isNormalizedAnalytic.differentiableOn fun _ hw ↦ hsch.dslope_ne_zero hw
  let ω : ℂ → ℂ := fun z ↦ (p z)⁻¹ - 1
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    (hp_diff.inv hp_ne).sub (differentiableOn_const 1)
  have hω0 : ω 0 = 0 := by simp [ω, p, logDerivNormalized_zero]
  by_contra! hle
  have hnorm_ge : 1 ≤ ‖ω z₁‖ := by
    by_contra! hlt
    exact (hle.trans_lt (re_gt_half_iff_norm_inv_sub_one_lt_one.mpr ⟨hp_ne z₁ hz₁, hlt⟩)).false
  let K : Set ℂ := Metric.closedBall (0 : ℂ) ‖z₁‖ ∩ (fun z ↦ ‖ω z‖) ⁻¹' Set.Ici (1 : ℝ)
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
  have hcb_ball : Metric.closedBall (0 : ℂ) ‖z₁‖ ⊆ Metric.ball (0 : ℂ) 1 :=
    closedBall_subset_ball hz₁_lt
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) ‖z₁‖).of_isClosed_subset
    ((hω_diff.continuousOn.mono hcb_ball).norm.preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_Ici) inter_subset_left
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hK_comp.exists_isMinOn
    ⟨z₁, mem_closedBall_zero_iff.mpr le_rfl, hnorm_ge⟩ continuous_norm.continuousOn
  let r : ℝ := ‖z₀‖
  have hr_pos : 0 < r := norm_pos_iff.mpr fun h0 ↦ by
    have h0K : (0 : ℂ) ∈ K := h0 ▸ hz₀_mem
    have h1 : (1 : ℝ) ≤ ‖ω 0‖ := h0K.2
    rw [hω0, norm_zero] at h1
    norm_num at h1
  have hr_lt : r < 1 := mem_ball_zero_iff.mp (hcb_ball hz₀_mem.1)
  have hcl_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    (closedBall_subset_closedBall (mem_closedBall_zero_iff.mp hz₀_mem.1)).trans hcb_ball
  have hball_le : Metric.ball (0 : ℂ) r ⊆
      Metric.closedBall (0 : ℂ) r ∩ (fun z ↦ ‖ω z‖) ⁻¹' Set.Iic (1 : ℝ) := fun z hz ↦ by
    refine ⟨ball_subset_closedBall hz, ?_⟩
    change ‖ω z‖ ≤ 1
    by_contra! hgt
    have hzK : z ∈ K := ⟨mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp hz).le.trans (mem_closedBall_zero_iff.mp hz₀_mem.1)), hgt.le⟩
    linarith [mem_ball_zero_iff.mp hz, show r ≤ ‖z‖ from hz₀_min hzK]
  have hs_closed : IsClosed
      (Metric.closedBall (0 : ℂ) r ∩ (fun z ↦ ‖ω z‖) ⁻¹' Set.Iic (1 : ℝ)) :=
    (hω_diff.continuousOn.mono hcl_sub).norm.preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_Iic
  have hcb_sub_s : Metric.closedBall (0 : ℂ) r ⊆
      Metric.closedBall (0 : ℂ) r ∩ (fun z ↦ ‖ω z‖) ⁻¹' Set.Iic (1 : ℝ) := by
    nth_rw 1 [← closure_ball (0 : ℂ) hr_pos.ne']
    exact closure_minimal hball_le hs_closed
  have hω_norm_eq : ‖ω z₀‖ = 1 :=
    le_antisymm (by simpa using (hcb_sub_s (mem_closedBall_zero_iff.mpr le_rfl)).2) hz₀_mem.2
  have hmax : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 r) z₀ :=
    fun z hz ↦ (by simpa using (hcb_sub_s hz).2 : ‖ω z‖ ≤ 1).trans hω_norm_eq.symm.le
  have hω_ne : ω z₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hω_norm_eq; norm_num at hω_norm_eq
  obtain ⟨k, hk_ge, hk_eq⟩ := jacks_lemma_of_order hr_pos hr_lt le_rfl hω_diff
    (fun m hm ↦ by obtain rfl : m = 0 := Nat.lt_one_iff.mp hm; simpa using hω0)
    rfl hmax hω_ne
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := hcb_ball hz₀_mem.1
  have hp_z₀_ne : p z₀ ≠ 0 := hp_ne z₀ hz₀_ball
  have h1ω_ne : 1 + ω z₀ ≠ 0 := by
    have h1 : 1 + ω z₀ = (p z₀)⁻¹ := by simp [ω]
    rw [h1]
    exact inv_ne_zero hp_z₀_ne
  have hp_at : HasDerivAt p (deriv p z₀) z₀ :=
    (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt
  have hω_at : HasDerivAt ω (-deriv p z₀ / p z₀ ^ 2) z₀ := by
    simpa [ω] using (hp_at.inv hp_z₀_ne).sub_const 1
  have hderiv_ω : deriv ω z₀ = -deriv p z₀ / p z₀ ^ 2 := hω_at.deriv
  have hp_inv : p z₀ = (1 + ω z₀)⁻¹ := by
    have h1 : 1 + ω z₀ = (p z₀)⁻¹ := by simp [ω]
    rw [h1, inv_inv]
  have hmul_deriv : z₀ * deriv p z₀ / p z₀ = -(k : ℂ) * (ω z₀ / (1 + ω z₀)) := by
    have h1 : z₀ * deriv ω z₀ = (k : ℂ) * ω z₀ := (div_eq_iff hω_ne).mp hk_eq
    rw [hderiv_ω] at h1
    have h2 : z₀ * deriv p z₀ / p z₀ = -(z₀ * (-deriv p z₀ / p z₀ ^ 2)) * p z₀ := by
      field_simp [hp_z₀_ne]
    rw [h2, h1, hp_inv]
    ring
  obtain ⟨hre₁, hre₂⟩ := re_inv_one_add_of_norm_eq_one hω_norm_eq h1ω_ne
  have hsecond := (logDerivNormalized_ne_zero_and_second_order hsch hz₀_ball
    (hf.deriv_ne_zero hz₀_ball)).2
  have hpos := hf.re_one_add_mul_deriv_div_pos hz₀_ball
  rw [hsecond] at hpos
  change 0 < (p z₀ + z₀ * deriv p z₀ / p z₀).re at hpos
  rw [hmul_deriv, hp_inv] at hpos
  simp only [add_re, neg_mul, neg_re, re_ofReal_mul, hre₁, hre₂] at hpos
  simp only [Nat.cast_one] at hk_ge
  linarith

/-- Every normalized analytic convex function is starlike of every order `α ≤ 1 / 2`. -/
theorem IsConvexAnalytic.isStarlikeOfOrder_of_le_half {α : ℝ} (hα : α ≤ 1 / 2) {f : ℂ → ℂ}
    (hf : IsConvexAnalytic f) : IsStarlikeOfOrder α f :=
  let hhalf := hf.isStarlikeOfOrder_half
  ⟨hhalf.1, hhalf.2.1, fun z hz ↦ hα.trans_lt (hhalf.2.2 z hz)⟩

/-- Every normalized analytic convex function is starlike of order `0`. -/
theorem isStarlikeOfOrder_zero_of_isConvexAnalytic {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    IsStarlikeOfOrder 0 f :=
  hf.isStarlikeOfOrder_of_le_half (by norm_num)

/-- **Kaplan–Alexander inclusion** ($\mathcal{S}^*(\alpha) \subseteq \mathcal{C}$ for
$\alpha \ge 0$): every starlike function of nonnegative order is close-to-convex. -/
theorem IsStarlikeOfOrder.isCloseToConvex {α : ℝ} (hα : 0 ≤ α) {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder α f) : IsCloseToConvex f := by
  have hf0 : IsStarlikeOfOrder 0 f := ⟨hf.1, hf.2.1, fun z hz ↦ hα.trans_lt (hf.2.2 z hz)⟩
  have hfA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf0.1
  let g : ℂ → ℂ := bernardiOp 0 f
  have hgA : IsNormalizedAnalytic g := hfA.bernardiOp (by norm_num)
  have hmul : ∀ z ∈ Metric.ball (0 : ℂ) 1, z * deriv g z = f z := fun z hz ↦ by
    have h := mul_deriv_bernardiOp_eq (σ := 0) (by norm_num) hfA.differentiableOn hfA.map_zero hz
    simpa [g] using h
  have hg_conv : IsConvexAnalytic g := isConvexAnalytic_iff_isStarlikeOfOrder_zero.mpr
    ⟨hgA, hf0.congr (fun z hz ↦ (hmul z hz).symm)⟩
  refine isCloseToConvex_iff.mpr ⟨hfA, g, hg_conv, fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0
    rw [hfA.deriv_zero, hgA.deriv_zero, div_one, one_re]
    exact one_pos
  · have hgz_ne : deriv g z ≠ 0 := hg_conv.deriv_ne_zero hz
    have hfz_ne : f z ≠ 0 := by rw [← hmul z hz]; exact mul_ne_zero hz0 hgz_ne
    have hlog_eq : deriv f z / deriv g z = logDerivNormalized f z := by
      rw [logDerivNormalized_eq_mul_deriv_div
        (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hfA.map_zero hz0 hfz_ne,
        ← hmul z hz]
      field_simp [hz0, hgz_ne]
    rw [hlog_eq]
    exact hα.trans_lt (hf.2.2 z hz)

/-- **Starlike slit-plane logarithmic bound.** For `f ∈ IsStarlikeOfOrder α` (`0 ≤ α`) and
`z ∈ Metric.ball 0 1`, `|(holomorphicLogBall (dslope f 0) z).im| < Real.pi`. -/
theorem IsStarlikeOfOrder.abs_im_holomorphicLogBall_dslope_lt_pi {α : ℝ} (hα : 0 ≤ α)
    {f : ℂ → ℂ} (hf : IsStarlikeOfOrder α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    |(holomorphicLogBall (dslope f 0) z).im| < Real.pi := by
  have hf0 : IsStarlikeOfOrder 0 f := ⟨hf.1, hf.2.1, fun w hw ↦ hα.trans_lt (hf.2.2 w hw)⟩
  have hfA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf0.1
  have hp_car : IsNormalizedCaratheodory (logDerivNormalized f) := by
    simpa using hf0.isNormalizedCaratheodory
  obtain ⟨μ, hμ_prob, hrep⟩ := exists_isProbabilityMeasure_herglotzTransform_eq hp_car
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden_ne : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → ∀ (ζ : Circle),
      1 - w * starRingEnd ℂ (ζ : ℂ) ≠ 0 := fun {w} hw ζ h0 ↦ by
    have hnorm : ‖w * starRingEnd ℂ (ζ : ℂ)‖ < 1 := by
      rw [norm_mul, RingHomIsometric.norm_map, Circle.norm_coe, mul_one]
      exact mem_ball_zero_iff.mp hw
    have heq1 : w * starRingEnd ℂ (ζ : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    rw [heq1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hp_sub : ∀ {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1), logDerivNormalized f w - 1 =
      ∫ ζ : Circle, (2 * w * starRingEnd ℂ (ζ : ℂ)) /
        (1 - w * starRingEnd ℂ (ζ : ℂ)) ∂μ := fun {w} hw ↦ by
    have hcont : Continuous (fun ζ : Circle ↦
        (1 + w * starRingEnd ℂ (ζ : ℂ)) / (1 - w * starRingEnd ℂ (ζ : ℂ))) :=
      (by fun_prop : Continuous fun ζ : Circle ↦ 1 + w * starRingEnd ℂ (ζ : ℂ)).div
        (by fun_prop) (hden_ne hw)
    have h1 : (∫ _ : Circle, (1 : ℂ) ∂μ) = 1 := by simp
    have hcont_int : Integrable (fun ζ : Circle ↦
        (1 + w * starRingEnd ℂ (ζ : ℂ)) / (1 - w * starRingEnd ℂ (ζ : ℂ))) μ :=
      integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact isCompact_univ)
    calc
      logDerivNormalized f w - 1
          = (∫ ζ : Circle, (1 + w * starRingEnd ℂ (ζ : ℂ)) /
              (1 - w * starRingEnd ℂ (ζ : ℂ)) ∂μ) - ∫ _ : Circle, (1 : ℂ) ∂μ := by
            rw [hrep w hw, herglotzTransform_eq_integral_conj μ w, h1]
      _ = ∫ ζ : Circle, ((1 + w * starRingEnd ℂ (ζ : ℂ)) /
              (1 - w * starRingEnd ℂ (ζ : ℂ)) - 1) ∂μ :=
            (integral_sub hcont_int (integrable_const _)).symm
      _ = ∫ ζ : Circle, (2 * w * starRingEnd ℂ (ζ : ℂ)) /
              (1 - w * starRingEnd ℂ (ζ : ℂ)) ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
            have hd := hden_ne hw ζ
            field_simp [hd]
            ring
  let F : ℝ → Circle → ℂ := fun t ζ ↦
    (2 * z * starRingEnd ℂ (ζ : ℂ)) / (1 - (t : ℂ) * z * starRingEnd ℂ (ζ : ℂ))
  have hF_den : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (ζ : Circle),
      1 - (t : ℂ) * z * starRingEnd ℂ (ζ : ℂ) ≠ 0 := fun t ht ζ ↦ by
    simpa only [mul_assoc] using hden_ne (mem_ball_ofReal_mul hz ht) ζ
  have hlog_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      z * deriv (dslope f 0) ((t : ℂ) * z) / dslope f 0 ((t : ℂ) * z) =
        ∫ ζ : Circle, F t ζ ∂μ := fun t ht ↦ by
    have htw : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_ofReal_mul hz (Ioc_subset_Icc_self ht)
    have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    have h1 := hp_sub htw
    rw [logDerivNormalized_def] at h1
    have h2 : ((t : ℂ) * z) * deriv (dslope f 0) ((t : ℂ) * z) / dslope f 0 ((t : ℂ) * z) =
        (t : ℂ) * (z * deriv (dslope f 0) ((t : ℂ) * z) / dslope f 0 ((t : ℂ) * z)) := by ring
    have h3 : (∫ ζ : Circle, (2 * ((t : ℂ) * z) * starRingEnd ℂ (ζ : ℂ)) /
          (1 - ((t : ℂ) * z) * starRingEnd ℂ (ζ : ℂ)) ∂μ) =
        (t : ℂ) * ∫ ζ : Circle, F t ζ ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
      simp only [F]; ring
    rw [add_sub_cancel_left, h2, h3] at h1
    exact mul_left_cancel₀ ht_ne h1
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    have hc1 : Continuous (fun p : ℝ × Circle ↦ 2 * z * starRingEnd ℂ (p.2 : ℂ)) := by fun_prop
    have hc2 : Continuous (fun p : ℝ × Circle ↦
        1 - (p.1 : ℂ) * z * starRingEnd ℂ (p.2 : ℂ)) := by fun_prop
    exact hc1.continuousOn.div hc2.continuousOn fun p hp ↦ hF_den p.1 hp.1 p.2
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod μ) := by
    have hint : IntegrableOn (Function.uncurry F) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)
        (volume.prod μ) :=
      hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
    have hint' : IntegrableOn (Function.uncurry F) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ)
        (volume.prod μ) := hint.mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hint'
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hinner : ∀ ζ : Circle, (∫ t in Set.Ioc (0 : ℝ) 1, F t ζ) =
      -2 * Complex.log (1 - z * starRingEnd ℂ (ζ : ℂ)) := fun ζ ↦ by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    let w : ℂ := z * starRingEnd ℂ (ζ : ℂ)
    have hw_norm : ‖w‖ < 1 := by
      simpa [w, Circle.norm_coe] using hz_lt
    have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - (t : ℂ) * w ∈ Complex.slitPlane := fun t ht ↦ by
      rw [Complex.mem_slitPlane_iff]; left
      have htw_norm : ‖(t : ℂ) * w‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt hw_norm
      have hre_le : ((t : ℂ) * w).re ≤ ‖(t : ℂ) * w‖ := Complex.re_le_norm _
      simp only [sub_re, one_re]; linarith
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -2 * Complex.log (1 - (s : ℂ) * w)) (F t ζ) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ) * w) (-w) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const w).const_sub 1
      have hd := (hlin.clog_real (hslit t ht)).const_mul (-2 : ℂ)
      refine hd.congr_deriv ?_
      dsimp only [F, w]
      have hdne := hF_den t ht ζ
      have heq : 1 - (t : ℂ) * (z * starRingEnd ℂ (ζ : ℂ)) =
          1 - (t : ℂ) * z * starRingEnd ℂ (ζ : ℂ) := by ring
      rw [← heq] at hdne
      field_simp [hdne]
    have hcont_t : ContinuousOn (fun t : ℝ ↦ F t ζ) (Set.uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, trivial⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hseg hcont_t.intervalIntegrable]
    simp [w]
  have hlog_int : holomorphicLogBall (dslope f 0) z =
      ∫ ζ : Circle, (-2 * Complex.log (1 - z * starRingEnd ℂ (ζ : ℂ))) ∂μ := by
    rw [holomorphicLogBall_apply, intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∫ t in Set.Ioc (0 : ℝ) 1,
        z * deriv (dslope f 0) ((t : ℂ) * z) / dslope f 0 ((t : ℂ) * z) =
        ∫ t in Set.Ioc (0 : ℝ) 1, ∫ ζ : Circle, F t ζ ∂μ :=
      setIntegral_congr_fun measurableSet_Ioc hlog_eq
    rw [hcongr, hswap]
    exact integral_congr_ae (Filter.Eventually.of_forall hinner)
  let ψ : Circle → ℝ := fun ζ ↦ (-2 * Complex.log (1 - z * starRingEnd ℂ (ζ : ℂ))).im
  have hclog : Continuous (fun ζ : Circle ↦
      -2 * Complex.log (1 - z * starRingEnd ℂ (ζ : ℂ))) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun ζ ↦
      (continuousAt_clog (by
        rw [Complex.mem_slitPlane_iff]; left
        have hnorm : ‖z * starRingEnd ℂ (ζ : ℂ)‖ < 1 := by
          simpa [Circle.norm_coe] using hz_lt
        linarith [Complex.re_le_norm (z * starRingEnd ℂ (ζ : ℂ)),
          show (1 - z * starRingEnd ℂ (ζ : ℂ)).re =
            1 - (z * starRingEnd ℂ (ζ : ℂ)).re by simp])).comp (by fun_prop))
  have hψ_cont : Continuous ψ := Complex.continuous_im.comp hclog
  have hψ_lt : ∀ ζ : Circle, |ψ ζ| < Real.pi := fun ζ ↦ by
    have hnorm : ‖z * starRingEnd ℂ (ζ : ℂ)‖ < 1 := by
      simpa [Circle.norm_coe] using hz_lt
    have hre_pos : 0 < (1 - z * starRingEnd ℂ (ζ : ℂ)).re := by
      have hre_le : (z * starRingEnd ℂ (ζ : ℂ)).re ≤ ‖z * starRingEnd ℂ (ζ : ℂ)‖ :=
        Complex.re_le_norm _
      simp only [sub_re, one_re]; linarith
    have harg : |(1 - z * starRingEnd ℂ (ζ : ℂ)).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
    have him : ψ ζ = -2 * (1 - z * starRingEnd ℂ (ζ : ℂ)).arg := by
      simp [ψ, Complex.log_im]
    rw [him, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    linarith
  obtain ⟨ζ₀, -, hζ₀_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hψ_cont.abs.continuousOn
  have him_eq : (holomorphicLogBall (dslope f 0) z).im = ∫ ζ : Circle, ψ ζ ∂μ := by
    rw [hlog_int]
    have hint_clog : Integrable (fun ζ : Circle ↦
        -2 * Complex.log (1 - z * starRingEnd ℂ (ζ : ℂ))) μ :=
      integrableOn_univ.mp (hclog.continuousOn.integrableOn_compact isCompact_univ)
    simpa [ψ] using (Complex.imCLM.integral_comp_comm hint_clog).symm
  rw [him_eq]
  have h1 : |∫ ζ : Circle, ψ ζ ∂μ| ≤ ∫ ζ : Circle, |ψ ζ| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm ψ
  have hint_abs : Integrable (fun ζ : Circle ↦ |ψ ζ|) μ :=
    integrableOn_univ.mp (hψ_cont.abs.continuousOn.integrableOn_compact isCompact_univ)
  have h2 : (∫ ζ : Circle, |ψ ζ| ∂μ) ≤ ∫ _ : Circle, |ψ ζ₀| ∂μ :=
    integral_mono hint_abs (integrable_const _) fun ζ ↦ hζ₀_max (Set.mem_univ ζ)
  have h3 : (∫ _ : Circle, |ψ ζ₀| ∂μ) = |ψ ζ₀| := by simp
  exact (h1.trans (h2.trans_eq h3)).trans_lt (hψ_lt ζ₀)

/-- For `f ∈ IsStarlikeOfOrder α` (`0 ≤ α`), `dslope f 0` maps `Metric.ball 0 1` into
`Complex.slitPlane`. -/
theorem IsStarlikeOfOrder.dslope_mem_slitPlane {α : ℝ} (hα : 0 ≤ α) {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 z ∈ Complex.slitPlane := by
  have hfA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  have hexp : Complex.exp (holomorphicLogBall (dslope f 0) z) = dslope f 0 z :=
    exp_holomorphicLogBall hfA.differentiableOn_dslope (by simp [dslope_same, hfA.deriv_zero])
      hf.2.1 hz
  rw [← hexp]
  exact exp_mem_slitPlane_of_abs_im_lt (hf.abs_im_holomorphicLogBall_dslope_lt_pi hα hz)

/-- For `f ∈ IsStarlikeOfOrder α` (`0 ≤ α`), `holomorphicLogBall (dslope f 0)` agrees with the
principal logarithm `Complex.log (dslope f 0 z)` throughout `Metric.ball 0 1`. -/
theorem IsStarlikeOfOrder.holomorphicLogBall_dslope_eq_log {α : ℝ} (hα : 0 ≤ α) {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    holomorphicLogBall (dslope f 0) z = Complex.log (dslope f 0 z) := by
  have hfA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  exact holomorphicLogBall_eq_log_of_mapsTo_slitPlane hfA.differentiableOn_dslope
    (by simp [dslope_same, hfA.deriv_zero]) (fun _ hw ↦ hf.dslope_mem_slitPlane hα hw) hz

end MarxStrohhackerAndSlitPlane

/-! ### 3. Principal complex power monodromy dichotomy and sharpness -/

section CpowDichotomy

private lemma tendsto_cpow_neg_add_sub_mul_I {a : ℝ} (ha : 0 < a) (s : ℂ) {δ : ℕ → ℝ}
    (hδ_pos : ∀ n, 0 < δ n) (hδ_lim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ (-(a : ℂ) + (δ n : ℂ) * I) ^ s) atTop
        (𝓝 ((a : ℂ) ^ s * Complex.exp ((Real.pi : ℂ) * I * s))) ∧
      Tendsto (fun n ↦ (-(a : ℂ) - (δ n : ℂ) * I) ^ s) atTop
        (𝓝 ((a : ℂ) ^ s * Complex.exp (-(Real.pi : ℂ) * I * s))) := by
  have ha_slit : (a : ℂ) ∈ Complex.slitPlane := ofReal_mem_slitPlane.mpr ha
  have ha_ne : (a : ℂ) ≠ 0 := slitPlane_ne_zero ha_slit
  let x : ℕ → ℂ := fun n ↦ (a : ℂ) - (δ n : ℂ) * I
  let y : ℕ → ℂ := fun n ↦ (a : ℂ) + (δ n : ℂ) * I
  have hx_lim : Tendsto x atTop (𝓝 (a : ℂ)) := by
    simpa [x] using tendsto_const_nhds.sub
      ((Complex.continuous_ofReal.tendsto 0).comp hδ_lim |>.mul_const I)
  have hy_lim : Tendsto y atTop (𝓝 (a : ℂ)) := by
    simpa [y] using tendsto_const_nhds.add
      ((Complex.continuous_ofReal.tendsto 0).comp hδ_lim |>.mul_const I)
  have hlog_x : Tendsto (fun n ↦ Complex.log (x n)) atTop (𝓝 (Complex.log (a : ℂ))) :=
    (continuousAt_clog ha_slit).tendsto.comp hx_lim
  have hlog_y : Tendsto (fun n ↦ Complex.log (y n)) atTop (𝓝 (Complex.log (a : ℂ))) :=
    (continuousAt_clog ha_slit).tendsto.comp hy_lim
  have hlog_neg_x : ∀ n, Complex.log (-x n) = Complex.log (x n) + (Real.pi : ℂ) * I := fun n ↦ by
    have him : (x n).im < 0 := by
      dsimp only [x]
      rw [sub_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      linarith [hδ_pos n]
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg him]
  have hlog_neg_y : ∀ n, Complex.log (-y n) = Complex.log (y n) - (Real.pi : ℂ) * I := fun n ↦ by
    have him : 0 < (y n).im := by
      dsimp only [y]
      rw [add_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      linarith [hδ_pos n]
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
  have hcpow_pos : (fun n ↦ (-(a : ℂ) + (δ n : ℂ) * I) ^ s) =
      fun n ↦ Complex.exp ((Complex.log (x n) + (Real.pi : ℂ) * I) * s) := funext fun n ↦ by
    have hne : -x n ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      dsimp only [x] at him
      rw [neg_im, sub_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, zero_im] at him
      linarith [hδ_pos n]
    have heq : -(a : ℂ) + (δ n : ℂ) * I = -x n := by simp [x]; ring
    rw [heq, Complex.cpow_def_of_ne_zero hne, hlog_neg_x n]
  have hcpow_neg : (fun n ↦ (-(a : ℂ) - (δ n : ℂ) * I) ^ s) =
      fun n ↦ Complex.exp ((Complex.log (y n) - (Real.pi : ℂ) * I) * s) := funext fun n ↦ by
    have hne : -y n ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      dsimp only [y] at him
      rw [neg_im, add_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, zero_im] at him
      linarith [hδ_pos n]
    have heq : -(a : ℂ) - (δ n : ℂ) * I = -y n := by simp [y]; ring
    rw [heq, Complex.cpow_def_of_ne_zero hne, hlog_neg_y n]
  have hlim_pos_eq : Complex.exp ((Complex.log (a : ℂ) + (Real.pi : ℂ) * I) * s) =
      (a : ℂ) ^ s * Complex.exp ((Real.pi : ℂ) * I * s) := by
    rw [add_mul, Complex.exp_add, Complex.cpow_def_of_ne_zero ha_ne]
  have hlim_neg_eq : Complex.exp ((Complex.log (a : ℂ) - (Real.pi : ℂ) * I) * s) =
      (a : ℂ) ^ s * Complex.exp (-(Real.pi : ℂ) * I * s) := by
    rw [sub_mul, sub_eq_add_neg, Complex.exp_add, Complex.cpow_def_of_ne_zero ha_ne]
    ring_nf
  refine ⟨?_, ?_⟩
  · rw [hcpow_pos, ← hlim_pos_eq]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((hlog_x.add tendsto_const_nhds).mul_const s)
  · rw [hcpow_neg, ← hlim_neg_eq]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((hlog_y.sub tendsto_const_nhds).mul_const s)

private lemma bazilevic_factor_of_ne_zero {ϑ : ℝ} {lam γ g z dz : ℂ} (hg : g ≠ 0) :
    (1 - γ) * g ^ (ϑ : ℂ) + γ * (g + lam * z * dz) * g ^ ((ϑ - 1 : ℝ) : ℂ) =
      (g + lam * γ * z * dz) * g ^ ((ϑ - 1 : ℝ) : ℂ) := by
  have hpow : g * g ^ ((ϑ - 1 : ℝ) : ℂ) = g ^ (ϑ : ℂ) := by
    conv_lhs => arg 1; rw [← Complex.cpow_one g]
    rw [← Complex.cpow_add _ _ hg]
    congr 1
    push_cast
    ring
  calc
    (1 - γ) * g ^ (ϑ : ℂ) + γ * (g + lam * z * dz) * g ^ ((ϑ - 1 : ℝ) : ℂ)
        = (1 - γ) * (g * g ^ ((ϑ - 1 : ℝ) : ℂ)) +
            γ * (g + lam * z * dz) * g ^ ((ϑ - 1 : ℝ) : ℂ) := by rw [hpow]
    _ = ((1 - γ) * g + γ * (g + lam * z * dz)) * g ^ ((ϑ - 1 : ℝ) : ℂ) := by ring
    _ = (g + lam * γ * z * dz) * g ^ ((ϑ - 1 : ℝ) : ℂ) := by ring

/-- **Principal complex power monodromy dichotomy.** For `0 < R`, `0 < ϑ`, and holomorphic `g`
on `Metric.ball 0 R` normalized by `g 0 = 1`, continuity of
`(1 - γ) * g z ^ (ϑ : ℂ) + γ * (g z + lam * z * deriv g z) * g z ^ ((ϑ - 1 : ℝ) : ℂ)` on
`Metric.ball 0 R` forces either `ϑ ∈ ℕ≥₁` or `g` maps `Metric.ball 0 R` into
`Complex.slitPlane`. -/
theorem cpow_dichotomy_of_continuousOn {R ϑ : ℝ} (hR : 0 < R) (hϑ : 0 < ϑ) {lam γ : ℂ}
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg0 : g 0 = 1)
    (hcont : ContinuousOn (fun z ↦ (1 - γ) * g z ^ (ϑ : ℂ) +
        γ * (g z + lam * z * deriv g z) * g z ^ ((ϑ - 1 : ℝ) : ℂ)) (Metric.ball 0 R)) :
    (∃ n : ℕ, 1 ≤ n ∧ ϑ = (n : ℝ)) ∨
      ∀ z ∈ Metric.ball (0 : ℂ) R, g z ∈ Complex.slitPlane := by
  by_contra! hnot
  rcases hnot with ⟨hnot_int, ⟨z₀, hz₀, hz₀_slit⟩⟩
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 R) := hg.analyticOnNhd isOpen_ball
  have hg_open : ∀ s ⊆ Metric.ball (0 : ℂ) R, IsOpen s → IsOpen (g '' s) := by
    refine (hg_an.is_constant_or_isOpen (convex_ball (0 : ℂ) R).isPreconnected).resolve_left ?_
    rintro ⟨w, hw⟩
    have hw1 : w = 1 := by rw [← hw 0 (mem_ball_self hR), hg0]
    exact hz₀_slit (by rw [hw z₀ hz₀, hw1]; exact Complex.one_mem_slitPlane)
  have h0_mem : g z₀ ∈ g '' Metric.ball (0 : ℂ) R := ⟨z₀, hz₀, rfl⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ :=
    Metric.isOpen_iff.mp (hg_open _ Subset.rfl isOpen_ball) (g z₀) h0_mem
  have hz₀_le_im : (g z₀).re ≤ 0 ∧ (g z₀).im = 0 := by
    simpa [Complex.mem_slitPlane_iff, not_or] using hz₀_slit
  let w₀ : ℂ := g z₀ - ((δ₀ / 2 : ℝ) : ℂ)
  have hw₀_mem : w₀ ∈ g '' Metric.ball (0 : ℂ) R := hδ₀_ball (by
    rw [mem_ball_iff_norm, show w₀ - g z₀ = -((δ₀ / 2 : ℝ) : ℂ) by dsimp [w₀]; ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ₀_pos).le]
    exact half_lt_self hδ₀_pos)
  obtain ⟨z_star, hz_star, hgz_star⟩ := hw₀_mem
  let h : ℂ → ℂ := fun z ↦ g z + lam * γ * z * deriv g z
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 R) :=
    hg.add (((differentiableOn_const _).mul differentiableOn_id).mul (hg.deriv isOpen_ball))
  have hh_an : AnalyticOnNhd ℂ h (Metric.ball 0 R) := hh_diff.analyticOnNhd isOpen_ball
  have hh0 : h 0 = 1 := by simp [h, hg0]
  have hh_not_ev0 : ¬ ∀ᶠ z in 𝓝 z_star, h z = 0 := fun hev ↦ by
    have hzero := hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R).isPreconnected hz_star hev
    exact one_ne_zero (hh0.symm.trans (hzero (mem_ball_self hR)))
  have hh_ev_ne : ∀ᶠ z in 𝓝[≠] z_star, h z ≠ 0 :=
    ((hh_an z_star hz_star).eventually_eq_or_eventually_ne analyticAt_const).resolve_left hh_not_ev0
  obtain ⟨ρ, hρ_pos, hρ_ball, hρ_ne⟩ :
      ∃ ρ > 0, Metric.ball z_star ρ ⊆ Metric.ball (0 : ℂ) R ∧
        ∀ z ∈ Metric.ball z_star ρ, z ≠ z_star → h z ≠ 0 := by
    have hev : ∀ᶠ z in 𝓝 z_star, z ∈ Metric.ball (0 : ℂ) R ∧ (z ≠ z_star → h z ≠ 0) :=
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz_star) fun _ h ↦ h).and
        (eventually_nhdsWithin_iff.mp hh_ev_ne)
    obtain ⟨ρ, hρ, hspec⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev
    exact ⟨ρ, hρ, fun z hz ↦ (hspec hz).1, fun z hz hne ↦ (hspec hz).2 hne⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.isOpen_iff.mp
    (hg_open _ hρ_ball isOpen_ball) (g z_star) ⟨z_star, mem_ball_self hρ_pos, rfl⟩
  let w₁ : ℂ := w₀ - ((ε₀ / 2 : ℝ) : ℂ)
  have hw₁_ne : w₁ ≠ w₀ := fun heq ↦ by
    dsimp only [w₁] at heq
    exact ofReal_ne_zero.mpr (half_pos hε₀_pos).ne' (sub_eq_self.mp heq)
  have hw₁_ball : w₁ ∈ Metric.ball (g z_star) ε₀ := by
    rw [hgz_star, mem_ball_iff_norm,
      show w₁ - w₀ = -((ε₀ / 2 : ℝ) : ℂ) by dsimp [w₁]; ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (half_pos hε₀_pos).le]
    exact half_lt_self hε₀_pos
  obtain ⟨z₁, hz₁_ρ, hgz₁⟩ := hε₀_ball hw₁_ball
  have hz₁_ball : z₁ ∈ Metric.ball (0 : ℂ) R := hρ_ball hz₁_ρ
  have hhz₁_ne : h z₁ ≠ 0 := hρ_ne z₁ hz₁_ρ fun heq ↦ hw₁_ne (by rw [← hgz₁, heq, hgz_star])
  let a : ℝ := -w₁.re
  have ha_pos : 0 < a := by
    dsimp only [a, w₁, w₀]
    simp only [sub_re, ofReal_re]
    linarith [hz₀_le_im.1]
  have hgz₁_eq : g z₁ = -(a : ℂ) := by
    rw [hgz₁]
    apply Complex.ext
    · simp [a]
    · simp [w₁, w₀, hz₀_le_im.2]
  have hU_open : ∀ n : ℕ, IsOpen (Metric.ball z₁ (1 / ((n : ℝ) + 1)) ∩ Metric.ball (0 : ℂ) R) :=
    fun _ ↦ isOpen_ball.inter isOpen_ball
  have hU_mem : ∀ n : ℕ, z₁ ∈ Metric.ball z₁ (1 / ((n : ℝ) + 1)) ∩ Metric.ball (0 : ℂ) R :=
    fun n ↦ ⟨mem_ball_self (by positivity), hz₁_ball⟩
  have heps : ∀ n : ℕ, ∃ ε > 0, Metric.ball (-(a : ℂ)) ε ⊆
      g '' (Metric.ball z₁ (1 / ((n : ℝ) + 1)) ∩ Metric.ball (0 : ℂ) R) := fun n ↦
    Metric.isOpen_iff.mp (hg_open _ inter_subset_right (hU_open n)) (-(a : ℂ))
      ⟨z₁, hU_mem n, hgz₁_eq⟩
  choose ε hε_pos hε_ball using heps
  let δ : ℕ → ℝ := fun n ↦ min (ε n / 2) (1 / ((n : ℝ) + 1))
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ lt_min (half_pos (hε_pos n)) (by positivity)
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun n ↦ (hδ_pos n).le)
      (fun n ↦ min_le_right _ _)
  have hmem_pos : ∀ n : ℕ, -(a : ℂ) + (δ n : ℂ) * I ∈ Metric.ball (-(a : ℂ)) (ε n) := fun n ↦ by
    rw [mem_ball_iff_norm]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (hδ_pos n).le]
    exact (min_le_left _ _).trans_lt (half_lt_self (hε_pos n))
  have hmem_neg : ∀ n : ℕ, -(a : ℂ) - (δ n : ℂ) * I ∈ Metric.ball (-(a : ℂ)) (ε n) := fun n ↦ by
    rw [mem_ball_iff_norm, show -(a : ℂ) - (δ n : ℂ) * I - -(a : ℂ) = -((δ n : ℂ) * I) by ring,
      norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (hδ_pos n).le]
    exact (min_le_left _ _).trans_lt (half_lt_self (hε_pos n))
  choose z_pos hz_pos_U hz_pos_eq using fun n ↦ hε_ball n (hmem_pos n)
  choose z_neg hz_neg_U hz_neg_eq using fun n ↦ hε_ball n (hmem_neg n)
  have hz_pos_lim : Tendsto z_pos atTop (𝓝 z₁) :=
    Metric.tendsto_atTop.mpr fun r hr ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      refine ⟨N, fun n hn ↦ (mem_ball.mp (hz_pos_U n).1).trans_le ?_⟩
      exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        ).trans hN.le
  have hz_neg_lim : Tendsto z_neg atTop (𝓝 z₁) :=
    Metric.tendsto_atTop.mpr fun r hr ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      refine ⟨N, fun n hn ↦ (mem_ball.mp (hz_neg_U n).1).trans_le ?_⟩
      exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        ).trans hN.le
  let F : ℂ → ℂ := fun z ↦ (1 - γ) * g z ^ (ϑ : ℂ) +
    γ * (g z + lam * z * deriv g z) * g z ^ ((ϑ - 1 : ℝ) : ℂ)
  have hF_lim_pos : Tendsto (fun n ↦ F (z_pos n)) atTop (𝓝 (F z₁)) :=
    (hcont.continuousAt (isOpen_ball.mem_nhds hz₁_ball)).tendsto.comp hz_pos_lim
  have hF_lim_neg : Tendsto (fun n ↦ F (z_neg n)) atTop (𝓝 (F z₁)) :=
    (hcont.continuousAt (isOpen_ball.mem_nhds hz₁_ball)).tendsto.comp hz_neg_lim
  obtain ⟨hcpow_pos, hcpow_neg⟩ :=
    tendsto_cpow_neg_add_sub_mul_I ha_pos ((ϑ - 1 : ℝ) : ℂ) hδ_pos hδ_lim
  have hh_pos_lim : Tendsto (fun n ↦ h (z_pos n)) atTop (𝓝 (h z₁)) :=
    (hh_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₁_ball)).tendsto.comp hz_pos_lim
  have hh_neg_lim : Tendsto (fun n ↦ h (z_neg n)) atTop (𝓝 (h z₁)) :=
    (hh_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₁_ball)).tendsto.comp hz_neg_lim
  have hF_pos_eq : ∀ n, F (z_pos n) =
      h (z_pos n) * (-(a : ℂ) + (δ n : ℂ) * I) ^ ((ϑ - 1 : ℝ) : ℂ) := fun n ↦ by
    have hne : g (z_pos n) ≠ 0 := fun h0 ↦ by
      have him : (g (z_pos n)).im = δ n := by rw [hz_pos_eq n]; simp
      linarith [hδ_pos n, show (g (z_pos n)).im = 0 by rw [h0, zero_im]]
    dsimp only [F, h]
    rw [bazilevic_factor_of_ne_zero hne, hz_pos_eq n]
  have hF_neg_eq : ∀ n, F (z_neg n) =
      h (z_neg n) * (-(a : ℂ) - (δ n : ℂ) * I) ^ ((ϑ - 1 : ℝ) : ℂ) := fun n ↦ by
    have hne : g (z_neg n) ≠ 0 := fun h0 ↦ by
      have him : (g (z_neg n)).im = -δ n := by rw [hz_neg_eq n]; simp
      linarith [hδ_pos n, show (g (z_neg n)).im = 0 by rw [h0, zero_im]]
    dsimp only [F, h]
    rw [bazilevic_factor_of_ne_zero hne, hz_neg_eq n]
  have hlim₁ : Tendsto (fun n ↦ F (z_pos n)) atTop
      (𝓝 (h z₁ * ((a : ℂ) ^ ((ϑ - 1 : ℝ) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * I * ((ϑ - 1 : ℝ) : ℂ))))) := by
    simpa only [hF_pos_eq] using hh_pos_lim.mul hcpow_pos
  have hlim₂ : Tendsto (fun n ↦ F (z_neg n)) atTop
      (𝓝 (h z₁ * ((a : ℂ) ^ ((ϑ - 1 : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * I * ((ϑ - 1 : ℝ) : ℂ))))) := by
    simpa only [hF_neg_eq] using hh_neg_lim.mul hcpow_neg
  have heq_lim : h z₁ * ((a : ℂ) ^ ((ϑ - 1 : ℝ) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * I * ((ϑ - 1 : ℝ) : ℂ))) =
      h z₁ * ((a : ℂ) ^ ((ϑ - 1 : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * I * ((ϑ - 1 : ℝ) : ℂ))) :=
    (tendsto_nhds_unique hlim₁ hF_lim_pos).trans (tendsto_nhds_unique hlim₂ hF_lim_neg).symm
  have ha_pow_ne : (a : ℂ) ^ ((ϑ - 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr ha_pos.ne'))
  have hexp_eq : Complex.exp ((Real.pi : ℂ) * I * ((ϑ - 1 : ℝ) : ℂ)) =
      Complex.exp (-(Real.pi : ℂ) * I * ((ϑ - 1 : ℝ) : ℂ)) :=
    mul_left_cancel₀ ha_pow_ne (mul_left_cancel₀ hhz₁_ne heq_lim)
  have hexp_one : Complex.exp (2 * (Real.pi : ℂ) * I * ((ϑ - 1 : ℝ) : ℂ)) = 1 := by
    have h1 := congrArg (· * Complex.exp ((Real.pi : ℂ) * I * ((ϑ - 1 : ℝ) : ℂ))) hexp_eq
    rw [← Complex.exp_add, ← Complex.exp_add] at h1
    have hL : (Real.pi : ℂ) * I * ((ϑ - 1 : ℝ) : ℂ) +
        (Real.pi : ℂ) * I * ((ϑ - 1 : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * I * ((ϑ - 1 : ℝ) : ℂ) := by ring
    have hR : -(Real.pi : ℂ) * I * ((ϑ - 1 : ℝ) : ℂ) +
        (Real.pi : ℂ) * I * ((ϑ - 1 : ℝ) : ℂ) = 0 := by ring
    rw [hL, hR, Complex.exp_zero] at h1
    exact h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_one
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hk_eq : ((ϑ - 1 : ℝ) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2piI
    rw [hk]
    ring
  have hϑ_int : ϑ = ((k + 1 : ℤ) : ℝ) := by
    have hre := congrArg Complex.re hk_eq
    simp only [ofReal_re, intCast_re] at hre
    push_cast
    linarith
  have hk_pos : 0 < k + 1 := by
    rw [hϑ_int] at hϑ
    exact_mod_cast hϑ
  exact hnot_int (k + 1).toNat (by omega) (by rw [hϑ_int]; congr 1; omega)

/-- **Principal complex power monodromy dichotomy (pure power form).** If `z ↦ g z ^ (ϑ : ℂ)`
is continuous on `Metric.ball 0 R` (`0 < R`, `0 < ϑ`, `g` holomorphic with `g 0 = 1`), then
either `ϑ ∈ ℕ≥₁` or `g` maps `Metric.ball 0 R` into `Complex.slitPlane`. -/
theorem cpow_dichotomy_of_continuousOn_cpow {R ϑ : ℝ} (hR : 0 < R) (hϑ : 0 < ϑ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hg0 : g 0 = 1)
    (hcont : ContinuousOn (fun z ↦ g z ^ (ϑ : ℂ)) (Metric.ball 0 R)) :
    (∃ n : ℕ, 1 ≤ n ∧ ϑ = (n : ℝ)) ∨
      ∀ z ∈ Metric.ball (0 : ℂ) R, g z ∈ Complex.slitPlane :=
  cpow_dichotomy_of_continuousOn hR hϑ (lam := (0 : ℂ)) (γ := (0 : ℂ)) hg hg0 (by
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using hcont)

/-- Under the monodromy dichotomy `ϑ ∈ ℕ≥₁` or `g(ball 0 R) ⊆ slitPlane`, `z ↦ g z ^ (ϑ : ℂ)`
is complex differentiable at every `z ∈ Metric.ball 0 R` with derivative
`ϑ * deriv g z * g z ^ ((ϑ - 1 : ℝ) : ℂ)`. -/
theorem hasDerivAt_cpow_of_dichotomy {R ϑ : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hdich : (∃ n : ℕ, 1 ≤ n ∧ ϑ = (n : ℝ)) ∨
      ∀ w ∈ Metric.ball (0 : ℂ) R, g w ∈ Complex.slitPlane)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    HasDerivAt (fun w ↦ g w ^ (ϑ : ℂ))
      ((ϑ : ℂ) * deriv g z * g z ^ ((ϑ - 1 : ℝ) : ℂ)) z := by
  have hgz_at : HasDerivAt g (deriv g z) z :=
    (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  rcases hdich with ⟨n, hn, rfl⟩ | hslit
  · have hpow : HasDerivAt (fun w ↦ g w ^ n) ((n : ℂ) * g z ^ (n - 1) * deriv g z) z :=
      hgz_at.fun_pow n
    have hfun : (fun w ↦ g w ^ ((n : ℝ) : ℂ)) = fun w ↦ g w ^ n := funext fun w ↦ by
      rw [Complex.ofReal_natCast, Complex.cpow_natCast]
    have hderiv : ((n : ℝ) : ℂ) * deriv g z * g z ^ (((n : ℝ) - 1 : ℝ) : ℂ) =
        (n : ℂ) * g z ^ (n - 1) * deriv g z := by
      have hcast : (((n : ℝ) - 1 : ℝ) : ℂ) = ((n - 1 : ℕ) : ℂ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub hn, Complex.ofReal_natCast]
      rw [Complex.ofReal_natCast, hcast, Complex.cpow_natCast]
      ring
    rw [hfun, hderiv]
    exact hpow
  · refine (hgz_at.cpow_const (hslit z hz)).congr_deriv ?_
    push_cast
    ring

/-- Holomorphy of `z ↦ g z ^ (ϑ : ℂ)` on `Metric.ball 0 R` under the monodromy dichotomy. -/
theorem differentiableOn_cpow_of_dichotomy {R ϑ : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hdich : (∃ n : ℕ, 1 ≤ n ∧ ϑ = (n : ℝ)) ∨
      ∀ w ∈ Metric.ball (0 : ℂ) R, g w ∈ Complex.slitPlane) :
    DifferentiableOn ℂ (fun w ↦ g w ^ (ϑ : ℂ)) (Metric.ball 0 R) :=
  fun _ hz ↦ (hasDerivAt_cpow_of_dichotomy hg hdich hz).differentiableAt.differentiableWithinAt

/-- Logarithmic-derivative power identity on `Metric.ball 0 R` under the monodromy dichotomy:
`(1 - γ) g(z)^ϑ + γ (g(z) + λ z g'(z)) g(z)^{ϑ-1} = q(z) + (λ γ / ϑ) z q'(z)` for
`q(z) = g(z)^ϑ`. -/
theorem bazilevicExpr_eq_add_mul_deriv {R ϑ : ℝ} (hϑ : 0 < ϑ) {lam γ : ℂ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hdich : (∃ n : ℕ, 1 ≤ n ∧ ϑ = (n : ℝ)) ∨
      ∀ w ∈ Metric.ball (0 : ℂ) R, g w ∈ Complex.slitPlane)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    (1 - γ) * g z ^ (ϑ : ℂ) + γ * (g z + lam * z * deriv g z) * g z ^ ((ϑ - 1 : ℝ) : ℂ) =
      g z ^ (ϑ : ℂ) + (lam * γ / (ϑ : ℂ)) * (z * deriv (fun w ↦ g w ^ (ϑ : ℂ)) z) := by
  have hq_deriv : deriv (fun w ↦ g w ^ (ϑ : ℂ)) z =
      (ϑ : ℂ) * deriv g z * g z ^ ((ϑ - 1 : ℝ) : ℂ) :=
    (hasDerivAt_cpow_of_dichotomy hg hdich hz).deriv
  have hϑ_ne : (ϑ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hϑ.ne'
  rw [hq_deriv]
  by_cases hgz : g z = 0
  · rcases hdich with ⟨n, hn, rfl⟩ | hslit
    · rcases eq_or_lt_of_le hn with rfl | hn2
      · simp [hgz]
        ring
      · have hsub : (((n : ℝ) - 1 : ℝ) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one]
          exact sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
        rw [hgz, Complex.ofReal_natCast, Complex.cpow_natCast, zero_pow (by omega),
          Complex.zero_cpow hsub]
        ring
    · exact False.elim (slitPlane_ne_zero (hslit z hz) hgz)
  · rw [bazilevic_factor_of_ne_zero hgz]
    have hpow : g z * g z ^ ((ϑ - 1 : ℝ) : ℂ) = g z ^ (ϑ : ℂ) := by
      conv_lhs => arg 1; rw [← Complex.cpow_one (g z)]
      rw [← Complex.cpow_add _ _ hgz]
      congr 1
      push_cast
      ring
    rw [← hpow]
    field_simp [hϑ_ne]

/-- Sharpness of the monodromy dichotomy: `z ↦ (1 - 2 * z) ^ ((1 / 2 : ℝ) : ℂ)` fails to be
continuous at `3 / 4 ∈ Metric.ball 0 1`. -/
theorem not_continuousAt_cpow_half_one_sub_two_mul :
    ¬ ContinuousAt (fun z : ℂ ↦ (1 - 2 * z) ^ ((1 / 2 : ℝ) : ℂ)) (3 / 4 : ℂ) := by
  intro hcont
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hδ_half : Tendsto (fun n ↦ δ n / 2) atTop (𝓝 0) := by
    simpa using hδ_lim.div_const 2
  let z_pos : ℕ → ℂ := fun n ↦ (3 / 4 : ℂ) - ((δ n / 2 : ℝ) : ℂ) * I
  let z_neg : ℕ → ℂ := fun n ↦ (3 / 4 : ℂ) + ((δ n / 2 : ℝ) : ℂ) * I
  have hz_pos_lim : Tendsto z_pos atTop (𝓝 (3 / 4 : ℂ)) := by
    simpa [z_pos] using tendsto_const_nhds.sub
      (((Complex.continuous_ofReal.tendsto 0).comp hδ_half).mul_const I)
  have hz_neg_lim : Tendsto z_neg atTop (𝓝 (3 / 4 : ℂ)) := by
    simpa [z_neg] using tendsto_const_nhds.add
      (((Complex.continuous_ofReal.tendsto 0).comp hδ_half).mul_const I)
  have hpos_val : (fun n ↦ (1 - 2 * z_pos n) ^ ((1 / 2 : ℝ) : ℂ)) =
      fun n ↦ (-((1 / 2 : ℝ) : ℂ) + (δ n : ℂ) * I) ^ ((1 / 2 : ℝ) : ℂ) := funext fun n ↦ by
    congr 1; simp only [z_pos]; push_cast; ring
  have hneg_val : (fun n ↦ (1 - 2 * z_neg n) ^ ((1 / 2 : ℝ) : ℂ)) =
      fun n ↦ (-((1 / 2 : ℝ) : ℂ) - (δ n : ℂ) * I) ^ ((1 / 2 : ℝ) : ℂ) := funext fun n ↦ by
    congr 1; simp only [z_neg]; push_cast; ring
  obtain ⟨hlim₁, hlim₂⟩ := tendsto_cpow_neg_add_sub_mul_I (a := 1 / 2) (by norm_num)
    ((1 / 2 : ℝ) : ℂ) hδ_pos hδ_lim
  rw [← hpos_val] at hlim₁
  rw [← hneg_val] at hlim₂
  have heq := (tendsto_nhds_unique hlim₁ (hcont.tendsto.comp hz_pos_lim)).trans
    (tendsto_nhds_unique hlim₂ (hcont.tendsto.comp hz_neg_lim)).symm
  have hne : ((1 / 2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hexp_eq := mul_left_cancel₀ hne heq
  have hexp_pos : Complex.exp ((Real.pi : ℂ) * I * ((1 / 2 : ℝ) : ℂ)) = I := by
    rw [show (Real.pi : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hexp_neg : Complex.exp (-(Real.pi : ℂ) * I * ((1 / 2 : ℝ) : ℂ)) = -I := by
    rw [show -(Real.pi : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = -(Real.pi : ℂ) / 2 * I by
      push_cast; ring, Complex.exp_neg_pi_div_two_mul_I]
  rw [hexp_pos, hexp_neg] at hexp_eq
  have him := congrArg Complex.im hexp_eq
  norm_num at him

/-- Sharpness of the monodromy dichotomy on the unit disc:
`z ↦ (1 - 2 * z) ^ ((1 / 2 : ℝ) : ℂ)` is not continuous on `Metric.ball 0 1`. -/
theorem not_continuousOn_cpow_half_one_sub_two_mul :
    ¬ ContinuousOn (fun z : ℂ ↦ (1 - 2 * z) ^ ((1 / 2 : ℝ) : ℂ)) (Metric.ball 0 1) := by
  intro hcont
  apply not_continuousAt_cpow_half_one_sub_two_mul
  exact hcont.continuousAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; norm_num))

end CpowDichotomy

end Complex
