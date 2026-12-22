module

public import PaperLib.Analysis.Complex.StarlikeRadius.StarlikeClass

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Deriv.InjOn

/-!
# Transcendental Ma–Minda Starlike Kernels and Disk Containment Criteria

Analytic regularity, univalence on the open unit disc `Metric.ball (0 : ℂ) 1`, positive real part,
exact conformal image characterizations, and Euclidean disk containment criteria for the five
transcendental Ma–Minda starlike kernels defined in
`PaperLib.Analysis.Complex.StarlikeRadius.StarlikeClass`:
the parabolic kernel (`PaperLib.Complex.parabolicKernel` and `PaperLib.Complex.artanhDivSqrt`),
the exponential kernel (`PaperLib.Complex.exponentialKernel`), the sine kernel
(`PaperLib.Complex.sineKernel`), the strongly starlike kernel of order `0 < γ ≤ 1`
(`PaperLib.Complex.stronglyStarlikeKernel γ`), and the sigmoid kernel
(`PaperLib.Complex.sigmoidKernel`).

## Main declarations

- Parabolic kernel (`PaperLib.Complex.artanhDivSqrt`, `PaperLib.Complex.parabolicKernel`):
  `PaperLib.Complex.differentiableOn_artanhDivSqrt`,
  `PaperLib.Complex.differentiableOn_parabolicKernel`,
  `PaperLib.Complex.mul_artanhDivSqrt_sq_eq`, `PaperLib.Complex.parabolicKernel_sq_eq`,
  `PaperLib.Complex.image_parabolicKernel_ball`, `PaperLib.Complex.injOn_parabolicKernel`,
  `PaperLib.Complex.re_pos_parabolicKernel`,
  `PaperLib.Complex.mem_image_parabolicKernel_of_norm_sub_lt`,
  `PaperLib.Complex.isMaMindaStarlikeOnBall_parabolicKernel_of_forall`.
- Exponential kernel (`PaperLib.Complex.exponentialKernel`):
  `PaperLib.Complex.differentiableOn_exponentialKernel`,
  `PaperLib.Complex.injOn_exponentialKernel`, `PaperLib.Complex.re_pos_exponentialKernel`,
  `PaperLib.Complex.image_exponentialKernel_ball`,
  `PaperLib.Complex.mem_image_exponentialKernel_of_norm_sub_lt`,
  `PaperLib.Complex.isMaMindaStarlikeOnBall_exponentialKernel_of_forall`.
- Sine kernel (`PaperLib.Complex.sineKernel`):
  `PaperLib.Complex.differentiableOn_sineKernel`, `PaperLib.Complex.injOn_sineKernel`,
  `PaperLib.Complex.re_pos_sineKernel`, `PaperLib.Complex.sin_one_le_norm_sineKernel_sub_one`,
  `PaperLib.Complex.ball_one_sin_one_subset_image_sineKernel`,
  `PaperLib.Complex.mem_image_sineKernel_of_norm_sub_lt`,
  `PaperLib.Complex.isMaMindaStarlikeOnBall_sineKernel_of_forall`.
- Strongly starlike kernel (`PaperLib.Complex.stronglyStarlikeKernel`):
  `PaperLib.Complex.differentiableOn_stronglyStarlikeKernel`,
  `PaperLib.Complex.injOn_stronglyStarlikeKernel`,
  `PaperLib.Complex.image_stronglyStarlikeKernel_ball`,
  `PaperLib.Complex.re_pos_stronglyStarlikeKernel`,
  `PaperLib.Complex.mem_image_stronglyStarlikeKernel_of_norm_sub_lt`,
  `PaperLib.Complex.isMaMindaStarlikeOnBall_stronglyStarlikeKernel_of_forall`.
- Sigmoid kernel (`PaperLib.Complex.sigmoidKernel`):
  `PaperLib.Complex.differentiableOn_sigmoidKernel`, `PaperLib.Complex.injOn_sigmoidKernel`,
  `PaperLib.Complex.image_sigmoidKernel_ball`, `PaperLib.Complex.re_pos_sigmoidKernel`,
  `PaperLib.Complex.mem_image_sigmoidKernel_of_norm_sub_lt`,
  `PaperLib.Complex.isMaMindaStarlikeOnBall_sigmoidKernel_of_forall`.
- Normalized Carathéodory membership and boundary witnesses:
  `PaperLib.Complex.isNormalizedCaratheodory_parabolicKernel`,
  `PaperLib.Complex.isNormalizedCaratheodory_exponentialKernel`,
  `PaperLib.Complex.isNormalizedCaratheodory_sineKernel`,
  `PaperLib.Complex.isNormalizedCaratheodory_stronglyStarlikeKernel`,
  `PaperLib.Complex.isNormalizedCaratheodory_sigmoidKernel`, and concrete non-membership witnesses.

## References

* L. Brickman, T. H. MacGregor, and D. R. Wilken, *Convex Hulls of Some Classical Families of
  Univalent Functions*, Transactions of the American Mathematical Society 156(0) (1971), 91–107,
  `doi:10.1090/s0002-9947-1971-0274734-2`.
* Herb Silverman, *Univalent Functions with Negative Coefficients*, Proceedings of the American
  Mathematical Society 51(1) (1975), 109–116, `doi:10.1090/s0002-9939-1975-0369678-0`.
* Olli Lehto, *Univalent Functions and Teichmüller Spaces*, Springer New York (1987),
  `doi:10.1007/978-1-4613-8652-0`, ISBN 9781461386520.
* A. W. Goodman, *On uniformly starlike functions*, Journal of Mathematical Analysis and
  Applications 155(2) (1991), 364–370, `doi:10.1016/0022-247x(91)90006-l`.
* Christian Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer Berlin Heidelberg
  (1992), `doi:10.1007/978-3-662-02770-7`, ISBN 9783642081293.
* Frode Rønning, *Uniformly convex functions and a corresponding class of starlike functions*,
  Proceedings of the American Mathematical Society 118(1) (1993), 189–196,
  `doi:10.1090/s0002-9939-1993-1128729-7`.
* Rajni Mendiratta, Sumit Nagpal, and V. Ravichandran, *On a Subclass of Strongly Starlike
  Functions Associated with Exponential Function*, Bulletin of the Malaysian Mathematical Sciences
  Society 38(1) (2015), 365–386, `doi:10.1007/s40840-014-0026-8`.
* N. E. Cho, V. Kumar, S. S. Kumar, and V. Ravichandran, *Radius Problems for Starlike Functions
  Associated with the Sine Function*, Bulletin of the Iranian Mathematical Society 45(1) (2018),
  213–232, `doi:10.1007/s41980-018-0127-5`.
* Priyanka Goel and S. Sivaprasad Kumar, *Certain Class of Starlike Functions Associated with
  Modified Sigmoid Function*, Bulletin of the Malaysian Mathematical Sciences Society 43(1) (2019),
  957–991, `doi:10.1007/s40840-019-00784-y`.
* Swati Anand, Naveen Kumar Jain, Sushil Kumar, *Generalized radius problems for quotient
  functions having fixed second coefficient*, arXiv:2203.08683 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open _root_.Complex Filter Metric Set Topology
open scoped ENNReal

namespace PaperLib.Complex

/-! ### Private Cayley, norm, and real-analytic helpers -/

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))

private lemma re_pos_of_norm_lt_one_one_add {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 + s).re := by
  have h := (abs_lt.mp ((abs_re_le_norm s).trans_lt (mem_ball_zero_iff.mp hs))).1
  rw [add_re, one_re]
  linarith

private lemma re_pos_of_norm_lt_one_one_sub {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 - s).re := by
  have h := (abs_lt.mp ((abs_re_le_norm s).trans_lt (mem_ball_zero_iff.mp hs))).2
  rw [sub_re, one_re]
  linarith

private lemma mem_slitPlane_of_re_pos {u : ℂ} (hu : 0 < u.re) : u ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl hu)

private lemma abs_arg_lt_pi_div_two_of_re_pos {u : ℂ} (hu : 0 < u.re) : |u.arg| < Real.pi / 2 :=
  abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu)

private lemma sub_re_le_norm_sub (a : ℝ) (w : ℂ) : a - w.re ≤ ‖w - (a : ℂ)‖ := by
  have h1 : a - w.re ≤ |w.re - a| := by
    rw [← neg_sub w.re a]
    exact neg_le_abs _
  have h2 : |w.re - a| ≤ ‖w - (a : ℂ)‖ := by
    simpa [sub_re, ofReal_re] using abs_re_le_norm (w - (a : ℂ))
  exact h1.trans h2

private lemma norm_sub_ofReal_sq (a : ℝ) (w : ℂ) :
    ‖w - (a : ℂ)‖ ^ 2 = ‖w‖ ^ 2 - 2 * a * w.re + a ^ 2 := by
  rw [_root_.Complex.sq_norm, _root_.Complex.normSq_apply, sub_re, ofReal_re, sub_im, ofReal_im,
    sub_zero, _root_.Complex.sq_norm, _root_.Complex.normSq_apply]
  ring

private lemma cayley_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < ((1 + z) / (1 - z)).re := by
  rw [← cayleyCaratheodoryKernel_apply]
  exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz

private lemma cayley_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + z) / (1 - z) ∈ slitPlane :=
  mem_slitPlane_of_re_pos (cayley_re_pos hz)

private lemma cayley_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + z) / (1 - z) ≠ 0 :=
  ne_zero_of_re_pos (cayley_re_pos hz)

private lemma differentiableOn_cayley :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 + z) / (1 - z)) (Metric.ball 0 1) :=
  (isCaratheodoryOnDisc_iff.mp isCaratheodoryOnDisc_cayleyCaratheodoryKernel).1.congr
    fun z _ ↦ (cayleyCaratheodoryKernel_apply z).symm

private lemma inv_cayley_mem_ball {u : ℂ} (hu : 0 < u.re) :
    (u - 1) / (u + 1) ∈ Metric.ball (0 : ℂ) 1 := by
  have hu1 : u + 1 ≠ 0 := ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hu1)]
  have hsq : ‖u - 1‖ ^ 2 < ‖u + 1‖ ^ 2 := by
    simp only [_root_.Complex.sq_norm, normSq_apply, sub_re, add_re, one_re, sub_im, add_im, one_im,
      sub_zero, add_zero]
    linarith
  nlinarith [norm_nonneg (u - 1), norm_nonneg (u + 1)]

private lemma cayley_inv_cayley {u : ℂ} (hu : 0 < u.re) :
    (1 + (u - 1) / (u + 1)) / (1 - (u - 1) / (u + 1)) = u := by
  have hu1 : u + 1 ≠ 0 := ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
  have hden : 1 - (u - 1) / (u + 1) ≠ 0 := by
    rw [one_sub_div hu1]
    exact div_ne_zero (by ring_nf; exact two_ne_zero) hu1
  field_simp [hu1, hden]
  ring

private lemma cayley_injOn :
    Set.InjOn (fun z : ℂ ↦ (1 + z) / (1 - z)) (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ h
  have h1 : 1 - z₁ ≠ 0 := ne_zero_of_re_pos (re_pos_of_norm_lt_one_one_sub hz₁)
  have h2 : 1 - z₂ ≠ 0 := ne_zero_of_re_pos (re_pos_of_norm_lt_one_one_sub hz₂)
  rw [div_eq_div_iff h1 h2] at h
  linear_combination (2⁻¹ : ℂ) * h

private lemma log_cayley_eq {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) 1) :
    _root_.Complex.log ((1 + s) / (1 - s)) =
      _root_.Complex.log (1 + s) - _root_.Complex.log (1 - s) := by
  have hre1 : 0 < (1 + s).re := re_pos_of_norm_lt_one_one_add hs
  have hre2 : 0 < (1 - s).re := re_pos_of_norm_lt_one_one_sub hs
  have hne1 : 1 + s ≠ 0 := ne_zero_of_re_pos hre1
  have hne2 : 1 - s ≠ 0 := ne_zero_of_re_pos hre2
  have harg1 : |(1 + s).arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos hre1
  have harg2 : |(1 - s).arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos hre2
  have hne_pi : (1 - s).arg ≠ Real.pi := fun hpi ↦ by
    rw [hpi, abs_of_pos Real.pi_pos] at harg2
    linarith [Real.pi_pos]
  have hsum_mem : (1 + s).arg + ((1 - s)⁻¹).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [arg_inv, ite_eq_right hne_pi]
    have h1 := abs_lt.mp harg1
    have h2 := abs_lt.mp harg2
    exact ⟨by linarith, by linarith⟩
  rw [div_eq_mul_inv, log_mul hne1 (inv_ne_zero hne2) hsum_mem, log_inv _ hne_pi, ← sub_eq_add_neg]

private lemma exists_sq_eq_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∃ s ∈ Metric.ball (0 : ℂ) 1, s ^ 2 = z := by
  by_cases hz0 : z = 0
  · subst hz0; exact ⟨0, mem_ball_self one_pos, by ring⟩
  · refine ⟨_root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log z), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_exp]
      have hre : ((1 / 2 : ℂ) * _root_.Complex.log z).re = (1 / 2 : ℝ) * Real.log ‖z‖ := by
        rw [mul_re, log_re]; norm_num
      rw [hre, Real.exp_lt_one_iff]
      exact mul_neg_of_pos_of_neg (by norm_num)
        (Real.log_neg (norm_pos_iff.mpr hz0) (mem_ball_zero_iff.mp hz))
    · rw [← exp_natCast_mul]
      simpa using _root_.Complex.exp_log hz0

/-! ### Parabolic kernel (`artanhDivSqrt` and `parabolicKernel`) -/

section ParabolicKernel

private lemma hasFPowerSeriesOnBall_artanhDivSqrt :
    HasFPowerSeriesOnBall artanhDivSqrt
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℂ)⁻¹) 0 1 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ ((2 * n + 1 : ℕ) : ℂ)⁻¹
  have hp_rad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound (r := 1) 1 fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one, norm_inv,
      _root_.Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by norm_cast; omega)
  have h1pos : (0 : ℝ≥0∞) < 1 := zero_lt_one
  have hsum_ball : HasFPowerSeriesOnBall p.sum p 0 1 :=
    (p.hasFPowerSeriesOnBall (h1pos.trans_le hp_rad)).mono h1pos hp_rad
  refine hsum_ball.congr fun z hz ↦ ?_
  rw [eball_zero_one_eq_ball] at hz
  rw [show p.sum z = ∑' n : ℕ, p n fun _ ↦ z from rfl, artanhDivSqrt_apply]
  refine tsum_congr fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_eq_inv_mul]

/-- The power-series kernel `PaperLib.Complex.artanhDivSqrt` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_artanhDivSqrt :
    DifferentiableOn ℂ artanhDivSqrt (Metric.ball 0 1) := by
  rw [← eball_zero_one_eq_ball]
  exact hasFPowerSeriesOnBall_artanhDivSqrt.differentiableOn

/-- The parabolic starlike kernel `PaperLib.Complex.parabolicKernel` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_parabolicKernel :
    DifferentiableOn ℂ parabolicKernel (Metric.ball 0 1) :=
  (((differentiableOn_const 1).add (((differentiableOn_const _).mul differentiableOn_id).mul
    (differentiableOn_artanhDivSqrt.pow 2))) :
      DifferentiableOn ℂ (fun z ↦ 1 + (8 / ((Real.pi : ℂ) ^ 2)) * z * (artanhDivSqrt z) ^ 2)
        (Metric.ball 0 1)).congr fun z _ ↦ parabolicKernel_apply z

/-- On `Metric.ball (0 : ℂ) 1`, `s * artanhDivSqrt (s ^ 2)` equals
`(1 / 2) * Complex.log ((1 + s) / (1 - s))`. -/
theorem mul_artanhDivSqrt_sq_eq {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) 1) :
    s * artanhDivSqrt (s ^ 2) = (1 / 2 : ℂ) * _root_.Complex.log ((1 + s) / (1 - s)) := by
  have hs1 : ‖s‖ < 1 := mem_ball_zero_iff.mp hs
  have h1 := hasSum_taylorSeries_log hs1
  have h2 : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (-s) ^ n / n)
      (_root_.Complex.log (1 - s)) := by
    simpa [sub_eq_add_neg] using hasSum_taylorSeries_log (z := -s)
      (by simpa only [norm_neg] using hs1)
  let g : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (n + 1) * s ^ n / n - (-1 : ℂ) ^ (n + 1) * (-s) ^ n / n
  have hf_inj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := by
    intro a b h
    dsimp only at h
    omega
  have hzero : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1), g n = 0 := by
    intro n hn
    have heven : n = 2 * (n / 2) := by
      by_contra hne
      exact hn ⟨n / 2, by dsimp only; omega⟩
    rw [heven]
    dsimp [g]
    rw [pow_mul (-s), neg_sq, ← pow_mul]
    ring
  have hodd : HasSum (fun k : ℕ ↦ 2 * s * ((s ^ 2) ^ k / ((2 * k + 1 : ℕ) : ℂ)))
      (_root_.Complex.log (1 + s) - _root_.Complex.log (1 - s)) := by
    refine ((hf_inj.hasSum_iff hzero).mpr (h1.sub h2)).congr_fun fun k ↦ ?_
    dsimp [g]
    have hsign : (-1 : ℂ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
    have hspow : (-s) ^ (2 * k + 1) = -(s ^ (2 * k + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    have hpow2 : (s ^ 2) ^ k * s = s ^ (2 * k + 1) := by
      rw [← pow_mul, ← pow_succ]
    rw [hsign, hspow, ← hpow2]
    push_cast
    ring
  have htsum := hodd.tsum_eq
  rw [tsum_mul_left, ← artanhDivSqrt_apply (s ^ 2), ← log_cayley_eq hs] at htsum
  linear_combination (2⁻¹ : ℂ) * htsum

/-- Exact logarithmic evaluation of `PaperLib.Complex.parabolicKernel (s ^ 2)` on
`Metric.ball (0 : ℂ) 1`. -/
theorem parabolicKernel_sq_eq {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) 1) :
    parabolicKernel (s ^ 2) =
      1 + (2 / (Real.pi : ℂ) ^ 2) * (_root_.Complex.log ((1 + s) / (1 - s))) ^ 2 := by
  rw [parabolicKernel_apply,
    show (8 / (Real.pi : ℂ) ^ 2) * s ^ 2 * (artanhDivSqrt (s ^ 2)) ^ 2 =
      (8 / (Real.pi : ℂ) ^ 2) * (s * artanhDivSqrt (s ^ 2)) ^ 2 by ring,
    mul_artanhDivSqrt_sq_eq hs]
  ring

private lemma re_sub_norm_sub_one_parabolic_sq (ζ : ℂ) :
    (1 + (2 / (Real.pi : ℂ) ^ 2) * ζ ^ 2).re - ‖(1 + (2 / (Real.pi : ℂ) ^ 2) * ζ ^ 2) - 1‖ =
      1 - (2 * ζ.im / Real.pi) ^ 2 := by
  let w : ℂ := 1 + (2 / (Real.pi : ℂ) ^ 2) * ζ ^ 2
  have hcoeff : (2 / (Real.pi : ℂ) ^ 2) = ((2 / Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hnorm : ‖w - 1‖ = (2 / Real.pi ^ 2) * (ζ.re ^ 2 + ζ.im ^ 2) := by
    rw [show w - 1 = ((2 / Real.pi ^ 2 : ℝ) : ℂ) * ζ ^ 2 by dsimp [w]; push_cast; ring,
      norm_mul, norm_pow, _root_.Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.pi ^ 2),
      _root_.Complex.sq_norm, _root_.Complex.normSq_apply]
    ring
  have hre : w.re = 1 + (2 / Real.pi ^ 2) * (ζ.re ^ 2 - ζ.im ^ 2) := by
    have hw_eq : w = 1 + ((2 / Real.pi ^ 2 : ℝ) : ℂ) * ζ ^ 2 := by dsimp [w]; rw [hcoeff]
    rw [hw_eq, add_re, one_re, re_ofReal_mul, sq ζ, mul_re]
    ring
  rw [hre, hnorm]
  field_simp [Real.pi_ne_zero]
  ring

/-- The image of `Metric.ball (0 : ℂ) 1` under `PaperLib.Complex.parabolicKernel` is the
parabolic region `{w : ℂ | ‖w - 1‖ < w.re}`. -/
theorem image_parabolicKernel_ball :
    parabolicKernel '' Metric.ball 0 1 = {w : ℂ | ‖w - 1‖ < w.re} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, hs, rfl⟩ := exists_sq_eq_mem_ball hz
    rw [parabolicKernel_sq_eq hs]
    let ζ : ℂ := _root_.Complex.log ((1 + s) / (1 - s))
    have him : |ζ.im| < Real.pi / 2 := by
      rw [show ζ.im = ((1 + s) / (1 - s)).arg from _root_.Complex.log_im _]
      exact abs_arg_lt_pi_div_two_of_re_pos (cayley_re_pos hs)
    have hquot : |2 * ζ.im / Real.pi| < 1 := by
      rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos, div_lt_one Real.pi_pos]
      linarith
    have hsq : (2 * ζ.im / Real.pi) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr hquot
    have hdiff := re_sub_norm_sub_one_parabolic_sq ζ
    rw [Set.mem_ofPred_eq]
    change ‖(1 + (2 / (Real.pi : ℂ) ^ 2) * ζ ^ 2) - 1‖ < (1 + (2 / (Real.pi : ℂ) ^ 2) * ζ ^ 2).re
    linarith
  · intro hw
    rw [Set.mem_ofPred_eq] at hw
    let u : ℂ := ((Real.pi ^ 2 / 2 : ℝ) : ℂ) * (w - 1)
    let ζ : ℂ := if u = 0 then 0 else _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log u)
    have hζ_sq : ζ ^ 2 = u := by
      by_cases hu : u = 0
      · simp [ζ, hu]
      · simp only [ζ, hu, ↓reduceIte, ← exp_natCast_mul]; simpa using _root_.Complex.exp_log hu
    have hw_eq : 1 + (2 / (Real.pi : ℂ) ^ 2) * ζ ^ 2 = w := by
      rw [hζ_sq]
      dsimp [u]
      push_cast
      field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
      ring
    have him : |ζ.im| < Real.pi / 2 := by
      by_cases hu : u = 0
      · simp [ζ, hu, Real.pi_pos]
      · simp only [ζ, hu, ↓reduceIte]
        have hre_half : ((1 / 2 : ℂ) * _root_.Complex.log u).re =
            (1 / 2 : ℝ) * Real.log ‖u‖ := by
          rw [mul_re, log_re]; norm_num
        have him_half : ((1 / 2 : ℂ) * _root_.Complex.log u).im = u.arg / 2 := by
          rw [mul_im, log_im, log_re]; norm_num; ring
        have hsq : (_root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log u)).im ^ 2 =
            (‖u‖ - u.re) / 2 := by
          rw [exp_im, hre_half, him_half, mul_pow, ← Real.exp_natCast_mul,
            show (2 : ℕ) * ((1 / 2 : ℝ) * Real.log ‖u‖) = Real.log ‖u‖ by norm_num; ring,
            Real.exp_log (norm_pos_iff.mpr hu), Real.sin_sq_eq_half_sub,
            show 2 * (u.arg / 2) = u.arg by ring]
          nlinarith [norm_mul_cos_arg u]
        have hdiff_u : ‖u‖ - u.re < Real.pi ^ 2 / 2 := by
          dsimp [u]
          rw [norm_mul, _root_.Complex.norm_real,
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 2),
            re_ofReal_mul, sub_re, one_re]
          nlinarith [show (0 : ℝ) < Real.pi ^ 2 / 2 by positivity]
        have hsq_lt : (_root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log u)).im ^ 2 <
            (Real.pi / 2) ^ 2 := by
          rw [hsq]; nlinarith [Real.pi_pos]
        exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq_lt (div_pos Real.pi_pos two_pos).le)
    let v : ℂ := _root_.Complex.exp ζ
    have hv_re : 0 < v.re := by
      dsimp [v]; rw [exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp him))
    let s : ℂ := (v - 1) / (v + 1)
    have hs : s ∈ Metric.ball (0 : ℂ) 1 := inv_cayley_mem_ball hv_re
    have hlog : _root_.Complex.log ((1 + s) / (1 - s)) = ζ := by
      dsimp [s]
      rw [cayley_inv_cayley hv_re]
      have h1 := abs_lt.mp him
      exact _root_.Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    refine ⟨s ^ 2, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg s) (mem_ball_zero_iff.mp hs) (by decide)
    · rw [parabolicKernel_sq_eq hs, hlog, hw_eq]

/-- `PaperLib.Complex.parabolicKernel` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_parabolicKernel : Set.InjOn parabolicKernel (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ h
  obtain ⟨s₁, hs₁, rfl⟩ := exists_sq_eq_mem_ball hz₁
  obtain ⟨s₂, hs₂, rfl⟩ := exists_sq_eq_mem_ball hz₂
  rw [parabolicKernel_sq_eq hs₁, parabolicKernel_sq_eq hs₂] at h
  have hcoeff : (2 / (Real.pi : ℂ) ^ 2) ≠ 0 :=
    div_ne_zero two_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hsq : (_root_.Complex.log ((1 + s₁) / (1 - s₁))) ^ 2 =
      (_root_.Complex.log ((1 + s₂) / (1 - s₂))) ^ 2 :=
    mul_left_cancel₀ hcoeff (by linear_combination h)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · have hexp := congrArg _root_.Complex.exp hpos
    rw [_root_.Complex.exp_log (cayley_ne_zero hs₁),
      _root_.Complex.exp_log (cayley_ne_zero hs₂)] at hexp
    rw [cayley_injOn hs₁ hs₂ hexp]
  · have hneg' : _root_.Complex.log ((1 + s₁) / (1 - s₁)) =
        _root_.Complex.log ((1 + (-s₂)) / (1 - (-s₂))) := by
      have hne_pi : ((1 + s₂) / (1 - s₂)).arg ≠ Real.pi := fun hpi ↦ by
        have hlt := abs_arg_lt_pi_div_two_of_re_pos (cayley_re_pos hs₂)
        rw [hpi, abs_of_pos Real.pi_pos] at hlt
        linarith [Real.pi_pos]
      rw [hneg, ← _root_.Complex.log_inv _ hne_pi]
      congr 1
      have h1 : 1 + s₂ ≠ 0 := ne_zero_of_re_pos (re_pos_of_norm_lt_one_one_add hs₂)
      have h2 : 1 - s₂ ≠ 0 := ne_zero_of_re_pos (re_pos_of_norm_lt_one_one_sub hs₂)
      field_simp [h1, h2]
      ring
    have hexp := congrArg _root_.Complex.exp hneg'
    have hns₂ : -s₂ ∈ Metric.ball (0 : ℂ) 1 := by simpa using hs₂
    rw [_root_.Complex.exp_log (cayley_ne_zero hs₁),
      _root_.Complex.exp_log (cayley_ne_zero hns₂)] at hexp
    rw [cayley_injOn hs₁ hns₂ hexp]
    ring

/-- `PaperLib.Complex.parabolicKernel` has strictly positive real part throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem re_pos_parabolicKernel {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (parabolicKernel z).re := by
  have hmem : parabolicKernel z ∈ parabolicKernel '' Metric.ball 0 1 := mem_image_of_mem _ hz
  rw [image_parabolicKernel_ball, Set.mem_ofPred_eq] at hmem
  exact (norm_nonneg _).trans_lt hmem

/-- **Parabolic disk criterion.** For `1 / 2 < a ≤ 3 / 2` and `R ≤ a - 1 / 2`, the open Euclidean
disk `Metric.ball (a : ℂ) R` lies inside `PaperLib.Complex.parabolicKernel '' Metric.ball 0 1`. -/
theorem mem_image_parabolicKernel_of_norm_sub_lt {a R : ℝ} {w : ℂ}
    (ha0 : 1 / 2 < a) (ha1 : a ≤ 3 / 2) (hR : R ≤ a - 1 / 2) (hw : ‖w - (a : ℂ)‖ < R) :
    w ∈ parabolicKernel '' Metric.ball 0 1 := by
  rw [image_parabolicKernel_ball, Set.mem_ofPred_eq]
  have hwa : ‖w - (a : ℂ)‖ < a - 1 / 2 := hw.trans_le hR
  have ha_pos : 0 < a - 1 / 2 := sub_pos.mpr ha0
  have hsq : (w.re - a) ^ 2 + w.im ^ 2 < (a - 1 / 2) ^ 2 := by
    have hlt := sq_lt_sq' (by linarith [norm_nonneg (w - (a : ℂ))]) hwa
    rwa [_root_.Complex.sq_norm, _root_.Complex.normSq_apply, sub_re, ofReal_re, sub_im, ofReal_im,
      sub_zero, ← sq, ← sq] at hlt
  have hw_re : 1 / 2 < w.re := by
    have hre_abs : |w.re - a| < a - 1 / 2 :=
      (sq_lt_sq.mp (by nlinarith [sq_nonneg w.im])).trans_eq (abs_of_pos ha_pos)
    linarith [(abs_lt.mp hre_abs).1]
  have hpar : 0 < 2 * w.re - 1 - w.im ^ 2 := by
    have hprod : 0 ≤ (w.re - 1 / 2) * (3 - 2 * a) :=
      mul_nonneg (sub_nonneg.mpr hw_re.le) (by linarith)
    linarith [sq_nonneg (w.re - 1 / 2)]
  have hnorm_sq : ‖w - 1‖ ^ 2 < w.re ^ 2 := by
    rw [_root_.Complex.sq_norm, _root_.Complex.normSq_apply, sub_re, one_re, sub_im, one_im,
      sub_zero, ← sq, ← sq]
    linarith
  have hlt := sq_lt_sq.mp hnorm_sq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos (by linarith)] at hlt

/-- Disk criterion for parabolic starlikeness on `Metric.ball (0 : ℂ) r`. -/
theorem isMaMindaStarlikeOnBall_parabolicKernel_of_forall {r a R : ℝ} {f : ℂ → ℂ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, dslope f 0 z ≠ 0)
    (ha0 : 1 / 2 < a) (ha1 : a ≤ 3 / 2) (hR : R ≤ a - 1 / 2)
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖logDerivNormalized f z - (a : ℂ)‖ < R) :
    IsMaMindaStarlikeOnBall parabolicKernel r f :=
  (isMaMindaStarlikeOnBall_iff_mapsTo differentiableOn_parabolicKernel injOn_parabolicKernel
    parabolicKernel_zero).mpr ⟨hr0, hr1, hf, hne, fun z hz ↦
      mem_image_parabolicKernel_of_norm_sub_lt ha0 ha1 hR (hbound z hz)⟩

end ParabolicKernel

/-! ### Exponential kernel (`exponentialKernel`) -/

section ExponentialKernel

/-- The exponential starlike kernel `PaperLib.Complex.exponentialKernel` is complex differentiable
on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_exponentialKernel :
    DifferentiableOn ℂ exponentialKernel (Metric.ball 0 1) :=
  differentiable_exp.differentiableOn.congr fun z _ ↦ exponentialKernel_apply z

/-- `PaperLib.Complex.exponentialKernel` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_exponentialKernel : Set.InjOn exponentialKernel (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ h
  simp only [exponentialKernel_apply] at h
  have him1 : |z₁.im| < Real.pi :=
    (abs_im_le_norm z₁).trans_lt ((mem_ball_zero_iff.mp hz₁).trans (by linarith [Real.pi_gt_three]))
  have him2 : |z₂.im| < Real.pi :=
    (abs_im_le_norm z₂).trans_lt ((mem_ball_zero_iff.mp hz₂).trans (by linarith [Real.pi_gt_three]))
  exact exp_inj_of_neg_pi_lt_of_le_pi (abs_lt.mp him1).1 (abs_lt.mp him1).2.le
    (abs_lt.mp him2).1 (abs_lt.mp him2).2.le h

/-- `PaperLib.Complex.exponentialKernel` has strictly positive real part throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem re_pos_exponentialKernel {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (exponentialKernel z).re := by
  rw [exponentialKernel_apply, exp_re]
  have him : |z.im| < Real.pi / 2 :=
    (abs_im_le_norm z).trans_lt ((mem_ball_zero_iff.mp hz).trans (by linarith [Real.pi_gt_three]))
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp him))

/-- The image of `Metric.ball (0 : ℂ) 1` under `PaperLib.Complex.exponentialKernel` is
`{w : ℂ | w ≠ 0 ∧ ‖Complex.log w‖ < 1}`. -/
theorem image_exponentialKernel_ball :
    exponentialKernel '' Metric.ball 0 1 = {w : ℂ | w ≠ 0 ∧ ‖_root_.Complex.log w‖ < 1} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [exponentialKernel_apply, Set.mem_ofPred_eq]
    have him : |z.im| < Real.pi :=
      (abs_im_le_norm z).trans_lt ((mem_ball_zero_iff.mp hz).trans (by linarith [Real.pi_gt_three]))
    refine ⟨exp_ne_zero z, ?_⟩
    rw [_root_.Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le]
    exact mem_ball_zero_iff.mp hz
  · rintro ⟨hw0, hw1⟩
    exact ⟨_root_.Complex.log w, mem_ball_zero_iff.mpr hw1, by
      rw [exponentialKernel_apply, _root_.Complex.exp_log hw0]⟩

private lemma real_sin_ge_two_sqrt_two_div_pi_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 4) :
    2 * Real.sqrt 2 / Real.pi * x ≤ Real.sin x := by
  let u : ℝ := 4 * x / Real.pi
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num) hx0) Real.pi_pos.le
  have hu1 : u ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith)
  have hconc := _root_.strictConcaveOn_sin_Icc.concaveOn.2
    (x := (0 : ℝ)) ⟨le_rfl, Real.pi_pos.le⟩
    (y := Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
    (sub_nonneg.mpr hu1) hu0 (by ring)
  have hux : (1 - u) * 0 + u * (Real.pi / 4) = x := by
    dsimp [u]; rw [mul_zero, zero_add]; field_simp [Real.pi_ne_zero]
  simp only [Real.sin_zero, Real.sin_pi_div_four] at hconc
  change (1 - u) * 0 + u * (Real.sqrt 2 / 2) ≤ Real.sin ((1 - u) * 0 + u * (Real.pi / 4)) at hconc
  rw [hux, mul_zero, zero_add] at hconc
  calc 2 * Real.sqrt 2 / Real.pi * x = u * (Real.sqrt 2 / 2) := by
        dsimp [u]; field_simp [Real.pi_ne_zero]; ring
    _ ≤ Real.sin x := hconc

private lemma real_cosh_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.cosh 1 - Real.cosh t ≤ Real.sinh 1 / 2 * (1 - t ^ 2) := by
  have hconv_sinh : ConvexOn ℝ (Set.Ici 0) Real.sinh := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) Real.continuous_sinh.continuousOn
      (fun x _ ↦ Real.differentiableAt_sinh.differentiableWithinAt) (fun x hx y hy hxy ↦ ?_)
    rw [Real.deriv_sinh]
    exact Real.cosh_le_cosh.mpr
      (by rwa [abs_of_nonneg (interior_subset hx), abs_of_nonneg (interior_subset hy)])
  have hsinh_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.sinh x ≤ x * Real.sinh 1 := fun x hx ↦ by
    have h := hconv_sinh.2 (by simp : (0 : ℝ) ∈ Set.Ici 0) (by simp : (1 : ℝ) ∈ Set.Ici 0)
      (sub_nonneg.mpr hx.2) hx.1
    simpa [smul_eq_mul, Real.sinh_zero] using h
  let F : ℝ → ℝ := fun x ↦ Real.cosh x - Real.sinh 1 / 2 * x ^ 2
  have hF_anti : AntitoneOn F (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (Real.continuous_cosh.sub (continuous_const.mul (continuous_pow 2))).continuousOn
      (fun x _ ↦ (Real.differentiableAt_cosh.sub
        ((differentiableAt_pow 2).const_mul (Real.sinh 1 / 2))).differentiableWithinAt)
      (fun x hx ↦ ?_)
    have hpow : HasDerivAt (fun y : ℝ ↦ Real.sinh 1 / 2 * y ^ 2) (Real.sinh 1 * x) x :=
      ((hasDerivAt_pow 2 x).const_mul (Real.sinh 1 / 2)).congr_deriv (by ring)
    have hFd : HasDerivAt F (Real.sinh x - Real.sinh 1 * x) x :=
      (Real.hasDerivAt_cosh x).sub hpow
    rw [hFd.deriv]
    linarith [hsinh_le x (interior_subset hx)]
  have h1t : F 1 ≤ F t := hF_anti ⟨ht0, ht1⟩ ⟨zero_le_one, le_rfl⟩ ht1
  dsimp [F] at h1t
  linarith

private lemma pi_sq_mul_sinh_one_le :
    Real.pi ^ 2 * Real.sinh 1 ≤ 8 * Real.cosh 1 := by
  have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have _hsinh_pos : 0 < Real.sinh 1 := by
    rw [Real.sinh_eq]; linarith [Real.exp_one_gt_d9, Real.exp_neg_one_lt_d9]
  have hsinh_lt : Real.sinh 1 < (2.7182818286 - 0.36787944116) / 2 := by
    rw [Real.sinh_eq]; linarith [Real.exp_one_lt_d9, Real.exp_neg_one_gt_d9]
  have hcosh_gt : (2.7182818283 + 0.36787944116) / 2 < Real.cosh 1 := by
    rw [Real.cosh_eq]; linarith [Real.exp_one_gt_d9, Real.exp_neg_one_gt_d9]
  nlinarith

/-- **Exponential disk criterion.** For `Real.exp (-1) < a ≤ (Real.exp 1 + Real.exp (-1)) / 2` and
`R ≤ a - Real.exp (-1)`, the open Euclidean disk `Metric.ball (a : ℂ) R` lies inside
`PaperLib.Complex.exponentialKernel '' Metric.ball 0 1`. -/
theorem mem_image_exponentialKernel_of_norm_sub_lt {a R : ℝ} {w : ℂ}
    (ha0 : Real.exp (-1) < a) (ha1 : a ≤ (Real.exp 1 + Real.exp (-1)) / 2)
    (hR : R ≤ a - Real.exp (-1)) (hw : ‖w - (a : ℂ)‖ < R) :
    w ∈ exponentialKernel '' Metric.ball 0 1 := by
  rw [image_exponentialKernel_ball, Set.mem_ofPred_eq]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  let c : ℝ := (Real.exp 1 + Real.exp (-1)) / 2
  let R₀ : ℝ := (Real.exp 1 - Real.exp (-1)) / 2
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [ha0, ha1]
  have _hwa : ‖w - (a : ℂ)‖ < a - Real.exp (-1) := hw.trans_le hR
  have hw_c : ‖w - (c : ℂ)‖ < R₀ := by
    have htri : ‖w - (c : ℂ)‖ ≤ ‖w - (a : ℂ)‖ + ‖(a : ℂ) - (c : ℂ)‖ := by
      simpa [sub_eq_add_neg, add_assoc] using norm_add_le (w - (a : ℂ)) ((a : ℂ) - (c : ℂ))
    have hac : ‖(a : ℂ) - (c : ℂ)‖ = c - a := by
      rw [show (a : ℂ) - (c : ℂ) = ((a - c : ℝ) : ℂ) by push_cast; rfl, _root_.Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ha1), neg_sub]
    linarith [show a - Real.exp (-1) + (c - a) = R₀ by dsimp [c, R₀]; ring]
  have hw_re : Real.exp (-1) < w.re := by linarith [sub_re_le_norm_sub a w]
  have hw0 : w ≠ 0 := ne_zero_of_re_pos (lt_trans (Real.exp_pos (-1)) hw_re)
  have harg : |w.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos
    (lt_trans (Real.exp_pos (-1)) hw_re)
  have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hr_gt : Real.exp (-1) < ‖w‖ := hw_re.trans_le (re_le_norm w)
  have hr_lt : ‖w‖ < Real.exp 1 := by
    have hle : ‖w‖ - c ≤ ‖w - (c : ℂ)‖ := by
      have h := norm_sub_norm_le w (c : ℂ)
      rwa [_root_.Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ c)] at h
    linarith [show c + R₀ = Real.exp 1 by dsimp [c, R₀]; ring]
  have hlog_lt : |Real.log ‖w‖| < 1 := abs_lt.mpr
    ⟨by rw [← Real.log_exp (-1)]; exact Real.log_lt_log (Real.exp_pos (-1)) hr_gt,
     by rw [← Real.log_exp 1]; exact Real.log_lt_log hr_pos hr_lt⟩
  have hquad : ‖w‖ ^ 2 - (Real.exp 1 + Real.exp (-1)) * ‖w‖ * Real.cos w.arg + 1 < 0 := by
    have hsq : ‖w - (c : ℂ)‖ ^ 2 < R₀ ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (w - (c : ℂ))]) hw_c
    rw [norm_sub_ofReal_sq c w, ← norm_mul_cos_arg w] at hsq
    have hc_R : c ^ 2 - R₀ ^ 2 = 1 := by
      dsimp [c, R₀]; rw [Real.exp_neg 1]; field_simp [he_pos.ne']; ring
    have hprod : 2 * c * (‖w‖ * Real.cos w.arg) =
        (Real.exp 1 + Real.exp (-1)) * ‖w‖ * Real.cos w.arg := by
      dsimp [c]; ring
    linarith
  let t : ℝ := |Real.log ‖w‖|
  let θ : ℝ := |w.arg|
  have hcosh_t : 2 * Real.cosh t = ‖w‖ + ‖w‖⁻¹ := by
    dsimp [t]
    rw [Real.cosh_abs, Real.cosh_eq, Real.exp_log hr_pos, Real.exp_neg, Real.exp_log hr_pos]
    ring
  have hcosh1 : 2 * Real.cosh 1 = Real.exp 1 + Real.exp (-1) := by rw [Real.cosh_eq]; ring
  have hcos_lt : 2 * (1 - Real.cos θ) < 2 * (Real.cosh 1 - Real.cosh t) / Real.cosh 1 := by
    have hcos_eq : Real.cos θ = Real.cos w.arg := Real.cos_abs w.arg
    have hdiv : ‖w‖ + ‖w‖⁻¹ - (Real.exp 1 + Real.exp (-1)) * Real.cos w.arg < 0 := by
      have hmul : ‖w‖ * (‖w‖ + ‖w‖⁻¹ - (Real.exp 1 + Real.exp (-1)) * Real.cos w.arg) =
          ‖w‖ ^ 2 - (Real.exp 1 + Real.exp (-1)) * ‖w‖ * Real.cos w.arg + 1 := by
        field_simp [hr_pos.ne']; ring
      by_contra! hge
      have := mul_nonneg hr_pos.le hge
      linarith
    rw [hcos_eq, lt_div_iff₀ (Real.cosh_pos 1)]
    have hprod_eq : 2 * Real.cosh 1 * Real.cos w.arg =
        (Real.exp 1 + Real.exp (-1)) * Real.cos w.arg := by
      rw [hcosh1]
    linarith [hprod_eq, hcosh_t, hdiv]
  have hsin_lower : 8 / Real.pi ^ 2 * θ ^ 2 ≤ 4 * Real.sin (θ / 2) ^ 2 := by
    have hsin := real_sin_ge_two_sqrt_two_div_pi_mul (x := θ / 2)
      (div_nonneg (abs_nonneg _) two_pos.le) (by linarith)
    have hsq := pow_le_pow_left₀ (by positivity) hsin 2
    have hcoef : 4 * (2 * Real.sqrt 2 / Real.pi * (θ / 2)) ^ 2 = 8 / Real.pi ^ 2 * θ ^ 2 := by
      have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [Real.pi_ne_zero]; nlinarith [hsqrt]
    linarith [hsq, hcoef]
  have h4sin_eq : 4 * Real.sin (θ / 2) ^ 2 = 2 * (1 - Real.cos θ) := by
    rw [Real.sin_sq_eq_half_sub, show 2 * (θ / 2) = θ by ring]; ring
  have hθ_lt : θ ^ 2 < Real.pi ^ 2 / 4 / Real.cosh 1 * (Real.cosh 1 - Real.cosh t) := by
    have hlt1 := hsin_lower.trans_lt (h4sin_eq ▸ hcos_lt)
    have hmul : θ ^ 2 < (Real.pi ^ 2 / 8) * (2 * (Real.cosh 1 - Real.cosh t) / Real.cosh 1) := by
      calc θ ^ 2 = (Real.pi ^ 2 / 8) * (8 / Real.pi ^ 2 * θ ^ 2) := by
            field_simp [Real.pi_ne_zero]
        _ < (Real.pi ^ 2 / 8) * (2 * (Real.cosh 1 - Real.cosh t) / Real.cosh 1) :=
            mul_lt_mul_of_pos_left hlt1 (by positivity)
    refine hmul.trans_eq (by ring)
  have hθ_lt_t : θ ^ 2 < 1 - t ^ 2 := by
    have hconst : Real.pi ^ 2 / 4 / Real.cosh 1 * (Real.sinh 1 / 2) ≤ 1 := by
      rw [show Real.pi ^ 2 / 4 / Real.cosh 1 * (Real.sinh 1 / 2) =
        Real.pi ^ 2 * Real.sinh 1 / (8 * Real.cosh 1) by ring]
      exact (div_le_one (by positivity [Real.cosh_pos 1])).mpr pi_sq_mul_sinh_one_le
    have h1 : Real.pi ^ 2 / 4 / Real.cosh 1 * (Real.cosh 1 - Real.cosh t) ≤
        Real.pi ^ 2 / 4 / Real.cosh 1 * (Real.sinh 1 / 2 * (1 - t ^ 2)) :=
      mul_le_mul_of_nonneg_left (real_cosh_one_sub_le (abs_nonneg _) hlog_lt.le)
        (by positivity [Real.cosh_pos 1])
    have h1t_pos : 0 ≤ 1 - t ^ 2 := by
      have : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one t).mpr (by simpa [t] using hlog_lt)
      linarith
    have h2 := mul_le_mul_of_nonneg_right hconst h1t_pos
    rw [mul_assoc, one_mul] at h2
    linarith
  have hnorm_log_sq : ‖_root_.Complex.log w‖ ^ 2 < 1 := by
    rw [_root_.Complex.sq_norm, _root_.Complex.normSq_apply, log_re, log_im]
    have ht_sq : t ^ 2 = Real.log ‖w‖ ^ 2 := sq_abs _
    have hθ_sq : θ ^ 2 = w.arg ^ 2 := sq_abs _
    simpa [← sq] using show Real.log ‖w‖ ^ 2 + w.arg ^ 2 < 1 by linarith
  exact ⟨hw0, (sq_lt_one_iff₀ (norm_nonneg _)).mp hnorm_log_sq⟩

/-- Disk criterion for exponential starlikeness on `Metric.ball (0 : ℂ) r`. -/
theorem isMaMindaStarlikeOnBall_exponentialKernel_of_forall {r a R : ℝ} {f : ℂ → ℂ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, dslope f 0 z ≠ 0)
    (ha0 : Real.exp (-1) < a) (ha1 : a ≤ (Real.exp 1 + Real.exp (-1)) / 2)
    (hR : R ≤ a - Real.exp (-1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖logDerivNormalized f z - (a : ℂ)‖ < R) :
    IsMaMindaStarlikeOnBall exponentialKernel r f :=
  (isMaMindaStarlikeOnBall_iff_mapsTo differentiableOn_exponentialKernel injOn_exponentialKernel
    exponentialKernel_zero).mpr ⟨hr0, hr1, hf, hne, fun z hz ↦
      mem_image_exponentialKernel_of_norm_sub_lt ha0 ha1 hR (hbound z hz)⟩

end ExponentialKernel

/-! ### Sine kernel (`sineKernel`) -/

section SineKernel

private lemma sin_complex_re_im (z : ℂ) :
    (_root_.Complex.sin z).re = Real.sin z.re * Real.cosh z.im ∧
      (_root_.Complex.sin z).im = Real.cos z.re * Real.sinh z.im := by
  rw [sin_eq, ← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh]
  simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  constructor <;> ring

/-- The sine starlike kernel `PaperLib.Complex.sineKernel` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_sineKernel :
    DifferentiableOn ℂ sineKernel (Metric.ball 0 1) :=
  ((differentiable_const 1).add differentiable_sin).differentiableOn.congr
    fun z _ ↦ sineKernel_apply z

/-- `PaperLib.Complex.sineKernel` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_sineKernel : Set.InjOn sineKernel (Metric.ball 0 1) := by
  refine (convex_ball (0 : ℂ) 1).injOn_of_re_mul_deriv_pos (1 : ℂ) fun z hz ↦ ?_
  have hd : HasDerivAt sineKernel (_root_.Complex.cos z) z :=
    (((hasDerivAt_const z (1 : ℂ)).add (hasDerivAt_sin z)).congr_deriv
      (zero_add _)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ sineKernel_apply w)
  rw [one_mul, hd.deriv]
  change 0 < (_root_.Complex.cos z).re
  rw [cos_eq, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin, ← ofReal_sinh]
  simp only [sub_re, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  have hre : |z.re| < Real.pi / 2 :=
    (abs_re_le_norm z).trans_lt ((mem_ball_zero_iff.mp hz).trans (by linarith [Real.pi_gt_three]))
  exact lt_of_lt_of_eq (mul_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp hre)) (Real.cosh_pos z.im))
    (by ring)

private lemma real_cosh_le_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) :
    Real.cosh y ≤ 1 + y ^ 2 / 2 + y ^ 4 * (5 / 96) := by
  have h1 := Real.exp_bound (x := y) hy (n := 4) (by norm_num)
  have h2 := Real.exp_bound (x := -y) (by simpa using hy) (n := 4) (by norm_num)
  have hsum1 : ∑ m ∈ Finset.range 4, y ^ m / m.factorial = 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hsum2 : ∑ m ∈ Finset.range 4, (-y) ^ m / m.factorial =
      1 - y + y ^ 2 / 2 - y ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hsum1] at h1
  rw [hsum2, abs_neg] at h2
  have hb1 := (abs_sub_le_iff.mp h1).1
  have hb2 := (abs_sub_le_iff.mp h2).1
  have hcoef : ((4 : ℕ).succ : ℝ) / ((4 : ℕ).factorial * (4 : ℕ) : ℝ) = 5 / 96 := by
    norm_num [Nat.factorial]
  have hpow : |y| ^ 4 = y ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [hcoef, hpow] at hb1 hb2
  rw [Real.cosh_eq]
  linarith

/-- `PaperLib.Complex.sineKernel` has strictly positive real part throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem re_pos_sineKernel {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (sineKernel z).re := by
  rw [sineKernel_apply, add_re, one_re, (sin_complex_re_im z).1]
  have hz1 : z.re ^ 2 + z.im ^ 2 < 1 := by
    have hsq := (sq_lt_one_iff₀ (norm_nonneg z)).mpr (mem_ball_zero_iff.mp hz)
    rwa [_root_.Complex.sq_norm, _root_.Complex.normSq_apply, ← sq, ← sq] at hsq
  let u : ℝ := |z.re|
  have hu_lt : u < 1 := (abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  have hv_lt : |z.im| < 1 := (abs_im_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  have hcosh_le : Real.cosh z.im ≤ (1 + (1 - u ^ 2) / 4) ^ 2 := by
    have h1 := real_cosh_le_of_abs_le_one hv_lt.le
    have hv2 : z.im ^ 2 ≤ 1 - u ^ 2 := by dsimp [u]; rw [sq_abs]; linarith
    have hv4 : z.im ^ 4 ≤ (1 - u ^ 2) ^ 2 := by
      have hsq : (z.im ^ 2) ^ 2 ≤ (1 - u ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hv2 2
      linarith [show z.im ^ 4 = (z.im ^ 2) ^ 2 by ring]
    have h596 : z.im ^ 4 * (5 / 96) ≤ (1 - u ^ 2) ^ 2 / 16 := by nlinarith [sq_nonneg (1 - u ^ 2)]
    linarith [show (1 + (1 - u ^ 2) / 4) ^ 2 = 1 + (1 - u ^ 2) / 2 + (1 - u ^ 2) ^ 2 / 16 by ring]
  have hprod_lt : u * (1 + (1 - u ^ 2) / 4) ^ 2 < 1 := by
    have hpoly : 16 - 16 * (u * (1 + (1 - u ^ 2) / 4) ^ 2) =
        (1 - u) ^ 2 * (16 + 7 * u - 2 * u ^ 2 - u ^ 3) := by ring
    have hu0 : 0 ≤ u := abs_nonneg _
    have hpos : 0 < 16 - 16 * (u * (1 + (1 - u ^ 2) / 4) ^ 2) :=
      hpoly ▸ mul_pos (sq_pos_of_pos (sub_pos.mpr hu_lt)) (by nlinarith)
    linarith
  have habs_lt : |Real.sin z.re * Real.cosh z.im| < 1 := by
    rw [abs_mul, abs_of_pos (Real.cosh_pos z.im)]
    exact (mul_le_mul Real.abs_sin_le_abs hcosh_le (Real.cosh_pos _).le (abs_nonneg _)).trans_lt
      hprod_lt
  linarith [(abs_lt.mp habs_lt).1]

private lemma real_id_le_sinh {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  let g : ℝ → ℝ := fun x ↦ Real.sinh x - x
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun x _ ↦ (Real.differentiableAt_sinh.sub differentiableAt_id).differentiableWithinAt)
      (fun x _ ↦ ?_)
    have hgd : HasDerivAt g (Real.cosh x - 1) x := (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    rw [hgd.deriv]
    exact sub_nonneg.mpr (Real.one_le_cosh x)
  have h0 := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hu hu
  simp only [g, Real.sinh_zero, sub_zero] at h0
  linarith

/-- On the unit circle `Metric.sphere (0 : ℂ) 1`, `‖sineKernel z - 1‖ ≥ Real.sin 1`. -/
theorem sin_one_le_norm_sineKernel_sub_one {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    Real.sin 1 ≤ ‖sineKernel z - 1‖ := by
  rw [sineKernel_apply, add_sub_cancel_left]
  have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h : ‖z‖ ^ 2 = 1 := by rw [hz_norm, one_pow]
    rwa [_root_.Complex.sq_norm, _root_.Complex.normSq_apply, ← sq, ← sq] at h
  have hsin_sq : ‖_root_.Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
    rw [_root_.Complex.sq_norm, _root_.Complex.normSq_apply,
      (sin_complex_re_im z).1, (sin_complex_re_im z).2]
    have h1 := Real.cosh_sq' z.im
    have h2 := Real.sin_sq_add_cos_sq z.re
    nlinarith
  let θ : ℝ := Real.arccos |z.re|
  have hre_le : |z.re| ≤ 1 := (abs_re_le_norm z).trans_eq hz_norm
  have hcosθ : Real.cos θ = |z.re| := Real.cos_arccos (by linarith [abs_nonneg z.re]) hre_le
  have hsinθ : Real.sin θ = |z.im| := by
    dsimp [θ]
    rw [Real.sin_arccos, sq_abs, show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  let φ : ℝ → ℝ := fun t ↦ Real.sin (Real.cos t) ^ 2 + Real.sinh (Real.sin t) ^ 2
  have hmono : MonotoneOn φ (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (((Real.continuous_sin.comp Real.continuous_cos).pow 2).add
        ((Real.continuous_sinh.comp Real.continuous_sin).pow 2)).continuousOn
      (fun t _ ↦ (((Real.differentiableAt_sin.comp t Real.differentiableAt_cos).pow 2).add
        ((Real.differentiableAt_sinh.comp t Real.differentiableAt_sin).pow
          2)).differentiableWithinAt)
      (fun t ht ↦ ?_)
    have ht_mem := interior_subset ht
    have h1 : HasDerivAt (fun s ↦ Real.sin (Real.cos s) ^ 2)
        (-(Real.sin t * Real.sin (2 * Real.cos t))) t :=
      (((Real.hasDerivAt_sin (Real.cos t)).comp t (Real.hasDerivAt_cos t)).pow 2).congr_deriv
        (by simp only [Function.comp_apply, Real.sin_two_mul]; ring)
    have h2 : HasDerivAt (fun s ↦ Real.sinh (Real.sin s) ^ 2)
        (Real.cos t * Real.sinh (2 * Real.sin t)) t :=
      (((Real.hasDerivAt_sinh (Real.sin t)).comp t (Real.hasDerivAt_sin t)).pow 2).congr_deriv
        (by simp only [Function.comp_apply, Real.sinh_two_mul]; ring)
    have hsum : HasDerivAt φ
        (-(Real.sin t * Real.sin (2 * Real.cos t)) + Real.cos t * Real.sinh (2 * Real.sin t)) t :=
      h1.add h2
    rw [hsum.deriv]
    have hst : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_mem_Icc ⟨ht_mem.1, ht_mem.2.trans (by linarith [Real.pi_pos])⟩
    have hct : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht_mem.1], ht_mem.2⟩
    nlinarith [real_id_le_sinh (by positivity : 0 ≤ 2 * Real.sin t),
      Real.sin_le (by positivity : 0 ≤ 2 * Real.cos t)]
  have hφ0 := hmono (a := 0) (b := θ) ⟨le_rfl, (div_pos Real.pi_pos two_pos).le⟩
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (abs_nonneg _)⟩ (Real.arccos_nonneg _)
  have hφ0_eq : φ 0 = Real.sin 1 ^ 2 := by simp [φ]
  have hφθ_eq : φ θ = ‖_root_.Complex.sin z‖ ^ 2 := by
    dsimp [φ]
    rw [hcosθ, hsinθ, hsin_sq]
    have hs1 : Real.sin |z.re| ^ 2 = Real.sin z.re ^ 2 := by
      rcases le_total 0 z.re with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.sin_neg, neg_sq]
    have hs2 : Real.sinh |z.im| ^ 2 = Real.sinh z.im ^ 2 := by
      rcases le_total 0 z.im with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.sinh_neg, neg_sq]
    rw [hs1, hs2]
  have hsin1_pos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_le_one zero_lt_one le_rfl
  have hsq_le : Real.sin 1 ^ 2 ≤ ‖_root_.Complex.sin z‖ ^ 2 := by linarith
  have hle := sq_le_sq.mp hsq_le
  rwa [abs_of_pos hsin1_pos, abs_of_nonneg (norm_nonneg _)] at hle

/-- The open disc `Metric.ball (1 : ℂ) (Real.sin 1)` is contained in
`PaperLib.Complex.sineKernel '' Metric.ball 0 1`. -/
theorem ball_one_sin_one_subset_image_sineKernel :
    Metric.ball (1 : ℂ) (Real.sin 1) ⊆ sineKernel '' Metric.ball 0 1 := by
  let B : Set ℂ := Metric.ball (1 : ℂ) (Real.sin 1)
  let U : Set ℂ := sineKernel '' Metric.ball 0 1
  let K : Set ℂ := sineKernel '' Metric.closedBall 0 1
  have hsin1_pos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_le_one zero_lt_one le_rfl
  have hU_open : IsOpen U := by
    have hana : AnalyticOnNhd ℂ sineKernel (Metric.ball 0 1) := by
      rw [show sineKernel = fun z ↦ 1 + _root_.Complex.sin z from funext sineKernel_apply]
      exact fun z _ ↦ analyticAt_const.add analyticAt_sin
    rcases hana.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with hconst | hopen
    · obtain ⟨w₀, hw₀⟩ := hconst
      have hinj := injOn_sineKernel (mem_ball_self one_pos)
        (by rw [mem_ball_zero_iff]; norm_num : (1 / 2 : ℂ) ∈ Metric.ball 0 1)
        ((hw₀ 0 (mem_ball_self one_pos)).trans
          (hw₀ (1 / 2) (by rw [mem_ball_zero_iff]; norm_num)).symm)
      norm_num at hinj
    · exact hopen _ Subset.rfl isOpen_ball
  have hK_closed : IsClosed K := by
    have hcont : Continuous sineKernel := by
      rw [show sineKernel = fun z ↦ 1 + _root_.Complex.sin z from funext sineKernel_apply]
      exact continuous_const.add continuous_sin
    exact ((isCompact_closedBall (0 : ℂ) 1).image hcont).isClosed
  have hUK : U ⊆ K := image_mono ball_subset_closedBall
  have hsub : B ⊆ U ∪ Kᶜ := fun w hw ↦ by
    by_cases hwK : w ∈ K
    · left
      obtain ⟨z, hz_cl, rfl⟩ := hwK
      have hz_lt : ‖z‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz_cl) fun h1 ↦
        absurd (mem_ball_iff_norm.mp hw)
          (sin_one_le_norm_sineKernel_sub_one (mem_sphere_zero_iff_norm.mpr h1)).not_gt
      exact ⟨z, mem_ball_zero_iff.mpr hz_lt, rfl⟩
    · exact Or.inr hwK
  exact (convex_ball (1 : ℂ) (Real.sin 1)).isPreconnected.subset_left_of_subset_union hU_open
    hK_closed.isOpen_compl (Set.disjoint_left.mpr fun _ hxU hxKc ↦ hxKc (hUK hxU)) hsub
    ⟨1, mem_ball_self hsin1_pos, 0, mem_ball_self one_pos, sineKernel_zero⟩

/-- **Sine disk criterion.** For `R ≤ Real.sin 1 - |a - 1|`, the open Euclidean disk
`Metric.ball (a : ℂ) R` lies inside `PaperLib.Complex.sineKernel '' Metric.ball 0 1`. -/
theorem mem_image_sineKernel_of_norm_sub_lt {a R : ℝ} {w : ℂ}
    (hR : R ≤ Real.sin 1 - |a - 1|) (hw : ‖w - (a : ℂ)‖ < R) :
    w ∈ sineKernel '' Metric.ball 0 1 := by
  have hw1 : ‖w - 1‖ < Real.sin 1 := by
    have htri : ‖w - 1‖ ≤ ‖w - (a : ℂ)‖ + ‖(a : ℂ) - 1‖ := by
      simpa [sub_eq_add_neg, add_assoc] using norm_add_le (w - (a : ℂ)) ((a : ℂ) - 1)
    have ha1 : ‖(a : ℂ) - 1‖ = |a - 1| := by
      rw [← ofReal_one, ← ofReal_sub, _root_.Complex.norm_real, Real.norm_eq_abs]
    linarith
  exact ball_one_sin_one_subset_image_sineKernel (mem_ball_iff_norm.mpr hw1)

/-- Disk criterion for sine starlikeness on `Metric.ball (0 : ℂ) r`. -/
theorem isMaMindaStarlikeOnBall_sineKernel_of_forall {r a R : ℝ} {f : ℂ → ℂ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, dslope f 0 z ≠ 0)
    (hR : R ≤ Real.sin 1 - |a - 1|)
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖logDerivNormalized f z - (a : ℂ)‖ < R) :
    IsMaMindaStarlikeOnBall sineKernel r f :=
  (isMaMindaStarlikeOnBall_iff_mapsTo differentiableOn_sineKernel injOn_sineKernel
    sineKernel_zero).mpr ⟨hr0, hr1, hf, hne, fun z hz ↦
      mem_image_sineKernel_of_norm_sub_lt hR (hbound z hz)⟩

end SineKernel

/-! ### Strongly starlike kernel (`stronglyStarlikeKernel`) -/

section StronglyStarlikeKernel

/-- For every `γ : ℝ`, `PaperLib.Complex.stronglyStarlikeKernel γ` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_stronglyStarlikeKernel (γ : ℝ) :
    DifferentiableOn ℂ (stronglyStarlikeKernel γ) (Metric.ball 0 1) := by
  have hlog : DifferentiableOn ℂ (fun z : ℂ ↦ _root_.Complex.log ((1 + z) / (1 - z)))
      (Metric.ball 0 1) :=
    differentiableOn_cayley.clog fun _ hz ↦ cayley_mem_slitPlane hz
  exact ((differentiableOn_const (γ : ℂ)).mul hlog).cexp.congr
    fun z _ ↦ stronglyStarlikeKernel_apply γ z

/-- For `0 < γ ≤ 1`, `PaperLib.Complex.stronglyStarlikeKernel γ` is injective on
`Metric.ball (0 : ℂ) 1`. -/
theorem injOn_stronglyStarlikeKernel {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    Set.InjOn (stronglyStarlikeKernel γ) (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ h
  simp only [stronglyStarlikeKernel_apply] at h
  have him : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |((γ : ℂ) * _root_.Complex.log ((1 + z) / (1 - z))).im| < Real.pi := fun z hz ↦ by
    rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, log_im, abs_mul, abs_of_pos hγ0]
    nlinarith [abs_arg_lt_pi_div_two_of_re_pos (cayley_re_pos hz), Real.pi_pos]
  have him1 := abs_lt.mp (him z₁ hz₁)
  have him2 := abs_lt.mp (him z₂ hz₂)
  have hlin := exp_inj_of_neg_pi_lt_of_le_pi him1.1 him1.2.le him2.1 him2.2.le h
  have hexp := congrArg _root_.Complex.exp
    (mul_left_cancel₀ (ofReal_ne_zero.mpr hγ0.ne') hlin)
  rw [_root_.Complex.exp_log (cayley_ne_zero hz₁),
    _root_.Complex.exp_log (cayley_ne_zero hz₂)] at hexp
  exact cayley_injOn hz₁ hz₂ hexp

/-- For `0 < γ ≤ 1`, the image of `Metric.ball (0 : ℂ) 1` under
`PaperLib.Complex.stronglyStarlikeKernel γ` is the open sector
`{w : ℂ | w ≠ 0 ∧ |w.arg| < γ * Real.pi / 2}`. -/
theorem image_stronglyStarlikeKernel_ball {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    stronglyStarlikeKernel γ '' Metric.ball 0 1 =
      {w : ℂ | w ≠ 0 ∧ |w.arg| < γ * Real.pi / 2} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [stronglyStarlikeKernel_apply, Set.mem_ofPred_eq]
    have him : ((γ : ℂ) * _root_.Complex.log ((1 + z) / (1 - z))).im =
        γ * ((1 + z) / (1 - z)).arg := by
      rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, log_im]
    have him_abs :
        |((γ : ℂ) * _root_.Complex.log ((1 + z) / (1 - z))).im| < γ * Real.pi / 2 := by
      rw [him, abs_mul, abs_of_pos hγ0]
      nlinarith [abs_arg_lt_pi_div_two_of_re_pos (cayley_re_pos hz)]
    have him_pi : |((γ : ℂ) * _root_.Complex.log ((1 + z) / (1 - z))).im| < Real.pi := by
      nlinarith [Real.pi_pos]
    refine ⟨exp_ne_zero _, ?_⟩
    rw [← log_im, _root_.Complex.log_exp (abs_lt.mp him_pi).1 (abs_lt.mp him_pi).2.le]
    exact him_abs
  · rintro ⟨hw0, hwarg⟩
    let ζ : ℂ := (γ : ℂ)⁻¹ * _root_.Complex.log w
    have hζ_im : |ζ.im| < Real.pi / 2 := by
      have him : ζ.im = γ⁻¹ * w.arg := by
        dsimp [ζ]; rw [← ofReal_inv, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, log_im]
      rw [him, abs_mul, abs_of_pos (inv_pos.mpr hγ0), inv_mul_lt_iff₀ hγ0]
      linarith
    let u : ℂ := _root_.Complex.exp ζ
    have hu_re : 0 < u.re := by
      dsimp [u]; rw [exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hζ_im))
    refine ⟨(u - 1) / (u + 1), inv_cayley_mem_ball hu_re, ?_⟩
    rw [stronglyStarlikeKernel_apply, cayley_inv_cayley hu_re]
    have h1 := abs_lt.mp hζ_im
    dsimp [u]
    rw [_root_.Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    dsimp [ζ]
    rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr hγ0.ne'), one_mul,
      _root_.Complex.exp_log hw0]

/-- For `0 < γ ≤ 1`, `PaperLib.Complex.stronglyStarlikeKernel γ` has strictly positive real part
throughout `Metric.ball (0 : ℂ) 1`. -/
theorem re_pos_stronglyStarlikeKernel {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (stronglyStarlikeKernel γ z).re := by
  have hmem : stronglyStarlikeKernel γ z ∈ stronglyStarlikeKernel γ '' Metric.ball 0 1 :=
    mem_image_of_mem _ hz
  rw [image_stronglyStarlikeKernel_ball hγ0 hγ1, Set.mem_ofPred_eq] at hmem
  have harg : |(stronglyStarlikeKernel γ z).arg| < Real.pi / 2 := by nlinarith [hmem.2, Real.pi_pos]
  exact (abs_arg_lt_pi_div_two_iff.mp harg).resolve_right hmem.1

/-- **Strongly starlike disk criterion.** For `0 < γ ≤ 1`, `0 < a`, and
`R ≤ a * Real.sin (Real.pi * γ / 2)`, the open Euclidean disk `Metric.ball (a : ℂ) R` lies inside
`PaperLib.Complex.stronglyStarlikeKernel γ '' Metric.ball 0 1`. -/
theorem mem_image_stronglyStarlikeKernel_of_norm_sub_lt {γ a R : ℝ} {w : ℂ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (ha : 0 < a) (hR : R ≤ a * Real.sin (Real.pi * γ / 2))
    (hw : ‖w - (a : ℂ)‖ < R) :
    w ∈ stronglyStarlikeKernel γ '' Metric.ball 0 1 := by
  rw [image_stronglyStarlikeKernel_ball hγ0 hγ1, Set.mem_ofPred_eq]
  have hsin_pos : 0 < Real.sin (Real.pi * γ / 2) :=
    Real.sin_pos_of_mem_Ioo ⟨by positivity [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hw_lt : ‖w - (a : ℂ)‖ < a * Real.sin (Real.pi * γ / 2) := hw.trans_le hR
  have hw_lt_a : ‖w - (a : ℂ)‖ < a :=
    hw_lt.trans_le (mul_le_of_le_one_right ha.le (Real.sin_le_one _))
  have hw_re : 0 < w.re := by linarith [sub_re_le_norm_sub a w]
  have harg_lt : |w.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_of_re_pos hw_re
  have hsq_eq : ‖w - (a : ℂ)‖ ^ 2 =
      (‖w‖ - a * Real.cos w.arg) ^ 2 + a ^ 2 * Real.sin w.arg ^ 2 := by
    rw [norm_sub_ofReal_sq a w, ← norm_mul_cos_arg w]
    nlinarith [Real.sin_sq_add_cos_sq w.arg]
  have hsq_lt : ‖w - (a : ℂ)‖ ^ 2 < (a * Real.sin (Real.pi * γ / 2)) ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (w - (a : ℂ))]) hw_lt
  have hsin_sq : Real.sin w.arg ^ 2 < Real.sin (Real.pi * γ / 2) ^ 2 := by
    have h1 : a ^ 2 * Real.sin w.arg ^ 2 ≤ ‖w - (a : ℂ)‖ ^ 2 := by
      linarith [sq_nonneg (‖w‖ - a * Real.cos w.arg), hsq_eq]
    have h2 : a ^ 2 * Real.sin w.arg ^ 2 < a ^ 2 * Real.sin (Real.pi * γ / 2) ^ 2 := by
      linarith [h1, hsq_lt, show (a * Real.sin (Real.pi * γ / 2)) ^ 2 =
        a ^ 2 * Real.sin (Real.pi * γ / 2) ^ 2 by ring]
    exact lt_of_mul_lt_mul_left h2 (sq_nonneg a)
  have hsin_abs_sq : Real.sin |w.arg| ^ 2 < Real.sin (Real.pi * γ / 2) ^ 2 := by
    rcases le_total 0 w.arg with h | h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h, Real.sin_neg, neg_sq]
  have hsin_abs_lt : Real.sin |w.arg| < Real.sin (Real.pi * γ / 2) :=
    lt_of_pow_lt_pow_left₀ 2 hsin_pos.le hsin_abs_sq
  have harg_fin : |w.arg| < Real.pi * γ / 2 := by
    by_contra! hge
    have hpi_γ : 0 ≤ Real.pi * γ / 2 := by positivity
    have hmono := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by linarith [abs_nonneg w.arg, Real.pi_pos], harg_lt.le⟩ hge
    linarith
  exact ⟨ne_zero_of_re_pos hw_re, by linarith⟩

/-- Disk criterion for strong starlikeness of order `γ ∈ (0, 1]` on `Metric.ball (0 : ℂ) r`. -/
theorem isMaMindaStarlikeOnBall_stronglyStarlikeKernel_of_forall {γ r a R : ℝ} {f : ℂ → ℂ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, dslope f 0 z ≠ 0)
    (ha : 0 < a) (hR : R ≤ a * Real.sin (Real.pi * γ / 2))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖logDerivNormalized f z - (a : ℂ)‖ < R) :
    IsMaMindaStarlikeOnBall (stronglyStarlikeKernel γ) r f :=
  (isMaMindaStarlikeOnBall_iff_mapsTo (differentiableOn_stronglyStarlikeKernel γ)
    (injOn_stronglyStarlikeKernel hγ0 hγ1) (stronglyStarlikeKernel_zero γ)).mpr
      ⟨hr0, hr1, hf, hne, fun z hz ↦
        mem_image_stronglyStarlikeKernel_of_norm_sub_lt hγ0 hγ1 ha hR (hbound z hz)⟩

end StronglyStarlikeKernel

/-! ### Sigmoid kernel (`sigmoidKernel`) -/

section SigmoidKernel

private lemma one_add_exp_neg_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 + _root_.Complex.exp (-z)).re := by
  have hre : 0 < (_root_.Complex.exp (-z)).re := by
    rw [← exponentialKernel_apply]
    exact re_pos_exponentialKernel (by simpa using hz)
  rw [add_re, one_re]
  linarith

/-- The sigmoid starlike kernel `PaperLib.Complex.sigmoidKernel` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_sigmoidKernel :
    DifferentiableOn ℂ sigmoidKernel (Metric.ball 0 1) := by
  have hden : DifferentiableOn ℂ (fun z : ℂ ↦ 1 + _root_.Complex.exp (-z)) (Metric.ball 0 1) :=
    ((differentiable_const 1).add (differentiable_exp.comp differentiable_neg)).differentiableOn
  exact ((differentiableOn_const (2 : ℂ)).div hden
    fun z hz ↦ ne_zero_of_re_pos (one_add_exp_neg_re_pos hz)).congr
      fun z _ ↦ sigmoidKernel_apply z

/-- `PaperLib.Complex.sigmoidKernel` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_sigmoidKernel : Set.InjOn sigmoidKernel (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ h
  simp only [sigmoidKernel_apply] at h
  have h1 : 1 + _root_.Complex.exp (-z₁) ≠ 0 := ne_zero_of_re_pos (one_add_exp_neg_re_pos hz₁)
  have h2 : 1 + _root_.Complex.exp (-z₂) ≠ 0 := ne_zero_of_re_pos (one_add_exp_neg_re_pos hz₂)
  rw [div_eq_div_iff h1 h2] at h
  have hexp : _root_.Complex.exp (-z₁) = _root_.Complex.exp (-z₂) := by
    linear_combination -(2⁻¹ : ℂ) * h
  have hneg := injOn_exponentialKernel (by simpa using hz₁ : -z₁ ∈ Metric.ball (0 : ℂ) 1)
    (by simpa using hz₂ : -z₂ ∈ Metric.ball (0 : ℂ) 1)
    (by simpa [exponentialKernel_apply] using hexp)
  exact neg_inj.mp hneg

/-- The image of `Metric.ball (0 : ℂ) 1` under `PaperLib.Complex.sigmoidKernel` is
`{w : ℂ | w ≠ 0 ∧ w ≠ 2 ∧ ‖Complex.log (w / (2 - w))‖ < 1}`. -/
theorem image_sigmoidKernel_ball :
    sigmoidKernel '' Metric.ball 0 1 =
      {w : ℂ | w ≠ 0 ∧ w ≠ 2 ∧ ‖_root_.Complex.log (w / (2 - w))‖ < 1} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [sigmoidKernel_apply, Set.mem_ofPred_eq]
    have hden : 1 + _root_.Complex.exp (-z) ≠ 0 :=
      ne_zero_of_re_pos (one_add_exp_neg_re_pos hz)
    have hre_exp : 0 < (_root_.Complex.exp z).re := by
      rw [← exponentialKernel_apply]; exact re_pos_exponentialKernel hz
    have h1exp : 1 + _root_.Complex.exp z ≠ 0 :=
      ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
    have hexp_ne : _root_.Complex.exp z ≠ 0 := exp_ne_zero z
    have h1_neg : 1 + _root_.Complex.exp (-z) = (1 + _root_.Complex.exp z) / _root_.Complex.exp z :=
      by rw [exp_neg]; field_simp [hexp_ne]; ring
    have hw0 : 2 / (1 + _root_.Complex.exp (-z)) ≠ 0 := div_ne_zero two_ne_zero hden
    have hw2_eq : 2 - 2 / (1 + _root_.Complex.exp (-z)) = 2 / (1 + _root_.Complex.exp z) := by
      rw [h1_neg]; field_simp [h1exp, hexp_ne]; ring
    have hw2 : 2 / (1 + _root_.Complex.exp (-z)) ≠ 2 := fun heq ↦
      div_ne_zero two_ne_zero h1exp (by rw [← hw2_eq, heq, sub_self])
    have hquot :
        (2 / (1 + _root_.Complex.exp (-z))) / (2 - 2 / (1 + _root_.Complex.exp (-z))) =
          _root_.Complex.exp z := by
      rw [hw2_eq, h1_neg]; field_simp [h1exp, hexp_ne]
    have hmem_exp : _root_.Complex.exp z ∈ exponentialKernel '' Metric.ball 0 1 :=
      ⟨z, hz, exponentialKernel_apply z⟩
    rw [image_exponentialKernel_ball, Set.mem_ofPred_eq] at hmem_exp
    exact ⟨hw0, hw2, hquot ▸ hmem_exp.2⟩
  · rintro ⟨hw0, hw2, hlog⟩
    have h2w : 2 - w ≠ 0 := sub_ne_zero.mpr hw2.symm
    have hmem_exp : w / (2 - w) ∈ exponentialKernel '' Metric.ball 0 1 := by
      rw [image_exponentialKernel_ball, Set.mem_ofPred_eq]; exact ⟨div_ne_zero hw0 h2w, hlog⟩
    obtain ⟨z, hz, hzeq⟩ := hmem_exp
    rw [exponentialKernel_apply] at hzeq
    refine ⟨z, hz, ?_⟩
    rw [sigmoidKernel_apply, exp_neg, hzeq]
    field_simp [hw0, h2w]; ring

/-- `PaperLib.Complex.sigmoidKernel` has strictly positive real part throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem re_pos_sigmoidKernel {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (sigmoidKernel z).re := by
  rw [sigmoidKernel_apply]
  have hre : 0 < (1 + _root_.Complex.exp (-z)).re := one_add_exp_neg_re_pos hz
  have hne : 1 + _root_.Complex.exp (-z) ≠ 0 := ne_zero_of_re_pos hre
  rw [div_eq_mul_inv, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul, inv_re]
  exact mul_pos two_pos (div_pos hre (normSq_pos.mpr hne))

/-- **Sigmoid disk criterion.** For `1 ≤ a < 2 * Real.exp 1 / (1 + Real.exp 1)` and
`R ≤ 2 * Real.exp 1 / (1 + Real.exp 1) - a`, the open Euclidean disk `Metric.ball (a : ℂ) R` lies
inside `PaperLib.Complex.sigmoidKernel '' Metric.ball 0 1`. -/
theorem mem_image_sigmoidKernel_of_norm_sub_lt {a R : ℝ} {w : ℂ}
    (ha0 : 1 ≤ a) (ha1 : a < 2 * Real.exp 1 / (1 + Real.exp 1))
    (hR : R ≤ 2 * Real.exp 1 / (1 + Real.exp 1) - a) (hw : ‖w - (a : ℂ)‖ < R) :
    w ∈ sigmoidKernel '' Metric.ball 0 1 := by
  rw [image_sigmoidKernel_ball, Set.mem_ofPred_eq]
  let e : ℝ := Real.exp 1
  have he_pos : 0 < e := Real.exp_pos 1
  have he1 : 1 < e := by
    have hlt : 1 < 2 * e / (1 + e) := lt_of_le_of_lt ha0 ha1
    rw [lt_div_iff₀ (by positivity)] at hlt
    linarith
  have he_eq : Real.exp (-1) = e⁻¹ := Real.exp_neg 1
  let r₀ : ℝ := (e - 1) / (e + 1)
  have hr₀_lt : r₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let u : ℂ := w - 1
  have hu_lt : ‖u‖ < r₀ := by
    have htri : ‖w - 1‖ ≤ ‖w - (a : ℂ)‖ + ‖(a : ℂ) - 1‖ := by
      simpa [sub_eq_add_neg, add_assoc] using norm_add_le (w - (a : ℂ)) ((a : ℂ) - 1)
    have ha_norm : ‖(a : ℂ) - 1‖ = a - 1 := by
      rw [← ofReal_one, ← ofReal_sub, _root_.Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr ha0)]
    have hr₀_eq : 2 * e / (1 + e) - 1 = r₀ := by
      dsimp [r₀]; field_simp [(by linarith : 1 + e ≠ 0)]; ring
    linarith [hw.trans_le hR]
  have hu1 : ‖u‖ < 1 := hu_lt.trans hr₀_lt
  have hw_re_abs := abs_lt.mp ((abs_re_le_norm (w - 1)).trans_lt hu1)
  rw [sub_re, one_re] at hw_re_abs
  have hw0 : w ≠ 0 := ne_zero_of_re_pos (by linarith)
  have h2w0 : 2 - w ≠ 0 :=
    ne_zero_of_re_pos (by rw [sub_re, show (2 : ℂ).re = 2 by norm_num]; linarith)
  have hw2 : w ≠ 2 := fun h ↦ h2w0 (by rw [h, sub_self])
  have h1u0 : 1 - u ≠ 0 := by rwa [show 1 - u = 2 - w by dsimp [u]; ring]
  let c : ℝ := (e + Real.exp (-1)) / 2
  let R₀ : ℝ := (e - Real.exp (-1)) / 2
  have hR₀_pos : 0 < R₀ := by
    dsimp [R₀]; rw [he_eq]
    have heinv : e⁻¹ < 1 := inv_lt_one_of_one_lt₀ he1
    linarith
  have hcR : c ^ 2 - R₀ ^ 2 = 1 := by
    dsimp [c, R₀]; rw [he_eq]; field_simp [he_pos.ne']; ring
  have hcr : (c - 1) / (c + 1) = r₀ ^ 2 := by
    dsimp [c, r₀]; rw [he_eq]; field_simp [he_pos.ne', (by linarith : e + 1 ≠ 0)]; ring
  let ζ : ℂ := w / (2 - w)
  have hζ_eq : ζ = (1 + u) / (1 - u) := by dsimp [ζ, u]; congr 1 <;> ring
  have hdiff_id : R₀ ^ 2 * ‖1 - u‖ ^ 2 - ‖(1 + u) - (c : ℂ) * (1 - u)‖ ^ 2 =
      2 * (c - 1) - 2 * (c + 1) * ‖u‖ ^ 2 := by
    have hnorm1 : ‖1 - u‖ ^ 2 = 1 - 2 * u.re + ‖u‖ ^ 2 := by
      rw [_root_.Complex.sq_norm, _root_.Complex.normSq_apply, sub_re, one_re, sub_im, one_im,
        zero_sub, _root_.Complex.sq_norm, _root_.Complex.normSq_apply]; ring
    have hnorm2 : ‖(1 + u) - (c : ℂ) * (1 - u)‖ ^ 2 =
        (1 - c) ^ 2 + 2 * (1 - c ^ 2) * u.re + (1 + c) ^ 2 * ‖u‖ ^ 2 := by
      have hre : ((1 + u) - (c : ℂ) * (1 - u)).re = (1 - c) + (1 + c) * u.re := by
        simp only [sub_re, add_re, one_re, mul_re, ofReal_re, ofReal_im, sub_im, one_im,
          zero_sub, zero_mul, sub_zero]; ring
      have him : ((1 + u) - (c : ℂ) * (1 - u)).im = (1 + c) * u.im := by
        simp only [sub_im, add_im, one_im, zero_add, mul_im, ofReal_re, ofReal_im, sub_re,
          one_re, zero_sub, zero_mul, add_zero]; ring
      rw [_root_.Complex.sq_norm, _root_.Complex.normSq_apply, hre, him, _root_.Complex.sq_norm,
        _root_.Complex.normSq_apply]
      ring
    rw [hnorm1, hnorm2]
    linear_combination -(1 - 2 * u.re + ‖u‖ ^ 2) * hcR
  have hnum_pos : 0 < R₀ ^ 2 * ‖1 - u‖ ^ 2 - ‖(1 + u) - (c : ℂ) * (1 - u)‖ ^ 2 := by
    rw [hdiff_id]
    have hu_sq : ‖u‖ ^ 2 < (c - 1) / (c + 1) := by
      rw [hcr]; exact pow_lt_pow_left₀ hu_lt (norm_nonneg u) (by decide)
    have hc1 : 0 < c + 1 := by dsimp [c]; positivity [Real.exp_pos (-1)]
    rw [lt_div_iff₀ hc1] at hu_sq
    linarith
  have hζ_ball : ‖ζ - (c : ℂ)‖ < R₀ := by
    have hdiv : ‖(1 + u) - (c : ℂ) * (1 - u)‖ ^ 2 / ‖1 - u‖ ^ 2 < R₀ ^ 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h1u0))]; linarith
    have hsq_lt : ‖ζ - (c : ℂ)‖ ^ 2 < R₀ ^ 2 := by
      rw [show ζ - (c : ℂ) = ((1 + u) - (c : ℂ) * (1 - u)) / (1 - u) by
        rw [hζ_eq]; field_simp [h1u0], norm_div, div_pow]
      exact hdiv
    have hlt := sq_lt_sq.mp hsq_lt
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hR₀_pos] at hlt
  have hmem_exp : ζ ∈ exponentialKernel '' Metric.ball 0 1 := by
    refine mem_image_exponentialKernel_of_norm_sub_lt (a := c) (R := R₀) ?_ le_rfl ?_ hζ_ball
    · dsimp [c, R₀] at *; linarith [hR₀_pos]
    · dsimp [c, R₀]; linarith
  rw [image_exponentialKernel_ball, Set.mem_ofPred_eq] at hmem_exp
  exact ⟨hw0, hw2, hmem_exp.2⟩

/-- Disk criterion for sigmoid starlikeness on `Metric.ball (0 : ℂ) r`. -/
theorem isMaMindaStarlikeOnBall_sigmoidKernel_of_forall {r a R : ℝ} {f : ℂ → ℂ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, dslope f 0 z ≠ 0)
    (ha0 : 1 ≤ a) (ha1 : a < 2 * Real.exp 1 / (1 + Real.exp 1))
    (hR : R ≤ 2 * Real.exp 1 / (1 + Real.exp 1) - a)
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖logDerivNormalized f z - (a : ℂ)‖ < R) :
    IsMaMindaStarlikeOnBall sigmoidKernel r f :=
  (isMaMindaStarlikeOnBall_iff_mapsTo differentiableOn_sigmoidKernel injOn_sigmoidKernel
    sigmoidKernel_zero).mpr ⟨hr0, hr1, hf, hne, fun z hz ↦
      mem_image_sigmoidKernel_of_norm_sub_lt ha0 ha1 hR (hbound z hz)⟩

end SigmoidKernel

/-! ### Normalized Carathéodory membership and boundary witnesses -/

section Witnesses

/-- `PaperLib.Complex.parabolicKernel` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_parabolicKernel : IsNormalizedCaratheodory parabolicKernel :=
  isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_parabolicKernel, fun _ hz ↦ (re_pos_parabolicKernel hz).le⟩,
    parabolicKernel_zero⟩

/-- `PaperLib.Complex.exponentialKernel` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_exponentialKernel : IsNormalizedCaratheodory exponentialKernel :=
  isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_exponentialKernel, fun _ hz ↦ (re_pos_exponentialKernel hz).le⟩,
    exponentialKernel_zero⟩

/-- `PaperLib.Complex.sineKernel` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_sineKernel : IsNormalizedCaratheodory sineKernel :=
  isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_sineKernel, fun _ hz ↦ (re_pos_sineKernel hz).le⟩,
    sineKernel_zero⟩

/-- For `0 < γ ≤ 1`, `PaperLib.Complex.stronglyStarlikeKernel γ` belongs to
`Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_stronglyStarlikeKernel {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    IsNormalizedCaratheodory (stronglyStarlikeKernel γ) :=
  isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_stronglyStarlikeKernel γ,
      fun _ hz ↦ (re_pos_stronglyStarlikeKernel hγ0 hγ1 hz).le⟩,
    stronglyStarlikeKernel_zero γ⟩

/-- `PaperLib.Complex.sigmoidKernel` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_sigmoidKernel : IsNormalizedCaratheodory sigmoidKernel :=
  isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_sigmoidKernel, fun _ hz ↦ (re_pos_sigmoidKernel hz).le⟩,
    sigmoidKernel_zero⟩

/-- Boundary witness: `1 / 2 ∉ parabolicKernel '' Metric.ball 0 1`. -/
theorem half_not_mem_image_parabolicKernel :
    (1 / 2 : ℂ) ∉ parabolicKernel '' Metric.ball 0 1 := by
  rw [image_parabolicKernel_ball, Set.mem_ofPred_eq]
  norm_num

/-- Boundary witness: `0 ∉ exponentialKernel '' Metric.ball 0 1`. -/
theorem zero_not_mem_image_exponentialKernel :
    (0 : ℂ) ∉ exponentialKernel '' Metric.ball 0 1 := by
  rw [image_exponentialKernel_ball, Set.mem_ofPred_eq]
  simp

/-- Boundary witness: `0 ∉ sineKernel '' Metric.ball 0 1`. -/
theorem zero_not_mem_image_sineKernel :
    (0 : ℂ) ∉ sineKernel '' Metric.ball 0 1 := by
  rintro ⟨z, hz, heq⟩
  have hpos := re_pos_sineKernel hz
  rw [heq, zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Boundary witness: for `0 < γ ≤ 1`, `-1 ∉ stronglyStarlikeKernel γ '' Metric.ball 0 1`. -/
theorem neg_one_not_mem_image_stronglyStarlikeKernel {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (-1 : ℂ) ∉ stronglyStarlikeKernel γ '' Metric.ball 0 1 := by
  rw [image_stronglyStarlikeKernel_ball hγ0 hγ1, Set.mem_ofPred_eq, arg_neg_one,
    abs_of_pos Real.pi_pos]
  rintro ⟨-, h⟩
  nlinarith [Real.pi_pos]

/-- Boundary witness: `2 ∉ sigmoidKernel '' Metric.ball 0 1`. -/
theorem two_not_mem_image_sigmoidKernel :
    (2 : ℂ) ∉ sigmoidKernel '' Metric.ball 0 1 := by
  rw [image_sigmoidKernel_ball, Set.mem_ofPred_eq]
  simp

end Witnesses

end PaperLib.Complex
