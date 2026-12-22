module

public import PaperLib.Analysis.Complex.StarlikeRadius.StarlikeClass

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Algebraic and Radical Ma–Minda Starlike Kernels

Analytic univalence, positivity of the real part, explicit image characterizations, and sharp
real-centered disc containment criteria on `Metric.ball (0 : ℂ) 1` for the seven algebraic and
radical Ma–Minda starlike kernels:

1. `PaperLib.Complex.starlikeOrderKernel α` (`α < 1`, order-`α` starlike $\mathcal{S}^*(\alpha)$);
2. `PaperLib.Complex.lemniscateKernel` (lemniscate of Bernoulli $\mathcal{S}^*_L$);
3. `PaperLib.Complex.cardioidKernel` (cardioid $\mathcal{S}^*_c$);
4. `PaperLib.Complex.luneKernel` (lune $\mathcal{S}^*_{\leftmoon}$);
5. `PaperLib.Complex.rationalStarKernel` (rational $\mathcal{S}^*_R$);
6. `PaperLib.Complex.leftLemniscateKernel` (left lemniscate $\mathcal{S}^*_{RL}$);
7. `PaperLib.Complex.nephroidKernel` (nephroid $\mathcal{S}^*_{N_e}$).

## Main declarations

- Holomorphy, univalence, and real-part positivity: `PaperLib.Complex.differentiableOn_*`,
  `PaperLib.Complex.injOn_*`, `PaperLib.Complex.lt_re_starlikeOrderKernel`, and
  `PaperLib.Complex.re_pos_*` for `starlikeOrderKernel α`, `lemniscateKernel`, `cardioidKernel`,
  `luneKernel`, `rationalStarKernel`, `leftLemniscateKernel`, and `nephroidKernel`.
- Explicit image characterizations: `PaperLib.Complex.image_starlikeOrderKernel_ball`,
  `PaperLib.Complex.image_lemniscateKernel_ball`, `PaperLib.Complex.image_luneKernel_ball`,
  `PaperLib.Complex.image_leftLemniscateKernel_ball`.
- Disc containment and subdisc starlikeness criteria:
  `PaperLib.Complex.mem_image_*_of_norm_sub_lt`, `PaperLib.Complex.ball_subset_image_*`,
  `PaperLib.Complex.isMaMindaStarlikeOnBall_*_of_forall`,
  `PaperLib.Complex.isStarlikeOfOrder_scale_of_norm_sub_lt`,
  `PaperLib.Complex.mem_image_lemniscateKernel_of_norm_sub_one_lt`,
  `PaperLib.Complex.mem_image_nephroidKernel_of_norm_sub_one_lt`.

## References

* Malcolm I. S. Robertson, *On the Theory of Univalent Functions*, The Annals of Mathematics
  37(2) (1936), 374, `doi:10.2307/1968451`.
* James A. Jenkins, *Univalent Functions and Conformal Mapping*, Springer Berlin Heidelberg
  (1958), `doi:10.1007/978-3-642-88563-1`, ISBN 9783642885631.
* I. S. Jack, *Functions Starlike and Convex of Order $\alpha$*, Journal of the London
  Mathematical Society s2-3(3) (1971), 469–474, `doi:10.1112/jlms/s2-3.3.469`.
* Mourad E. H. Ismail, Edward Merkes, and David Styer, *A generalization of starlike functions*,
  Complex Variables, Theory and Application: An International Journal 14(1–4) (1990), 77–84,
  `doi:10.1080/17476939008814407`.
* Christian Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer Berlin Heidelberg
  (1992), `doi:10.1007/978-3-662-02770-7`, ISBN 9783642081293.
* Rosihan M. Ali, Naveen K. Jain, and V. Ravichandran, *Radii of starlikeness associated with the
  lemniscate of Bernoulli and the left-half plane*, Applied Mathematics and Computation 218(11)
  (2011), 6557–6565, `doi:10.1016/j.amc.2011.12.033`.
* S. Sivaprasad Kumar, Virendra Kumar, V. Ravichandran, and Nak Eun Cho, *Sufficient conditions
  for starlike functions associated with the lemniscate of Bernoulli*, Journal of Inequalities and
  Applications 2013(1) (2013), `doi:10.1186/1029-242x-2013-176`.
* Huo Tang, Guan-Tie Deng, and Shu-Hai Li, *Coefficient estimates for new subclasses of Ma-Minda
  bi-univalent functions*, Journal of Inequalities and Applications 2013(1) (2013),
  `doi:10.1186/1029-242x-2013-317`.
* Rajni Mendiratta, Sumit Nagpal, and V. Ravichandran, *A subclass of starlike functions associated
  with left-half of the lemniscate of Bernoulli*, International Journal of Mathematics 25(09)
  (2014), 1450090, `doi:10.1142/s0129167x14500906`.
* Kanika Sharma, Naveen Kumar Jain, and V. Ravichandran, *Starlike functions associated with a
  cardioid*, Afrika Matematika 27(5–6) (2015), 923–939, `doi:10.1007/s13370-015-0387-7`.
* Rahim Kargar, Ali Ebadian, and Janusz Sokół, *On Booth lemniscate and starlike functions*,
  Analysis and Mathematical Physics 9(1) (2017), 143–154, `doi:10.1007/s13324-017-0187-3`.
* Derek K. Thomas, Nikola Tuneski, and Allu Vasudevarao, *Univalent Functions*, De Gruyter
  (2018), `doi:10.1515/9783110560961`, ISBN 9783110560961.
* Swati Anand, Naveen Kumar Jain, Sushil Kumar, *Generalized radius problems for quotient
  functions having fixed second coefficient*, arXiv:2203.08683 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open _root_.Complex Filter Metric Set Topology

namespace PaperLib.Complex

/-! ### Private square-root branch and disc helpers -/

private lemma re_pos_of_one_add_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 + z).re :=
  TauCeti.re_pos_of_norm_sub_one_lt_one (by simpa using mem_ball_zero_iff.mp hz)

private lemma mem_slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ _root_.Complex.slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl hz)

private lemma sq_exp_half_log {u : ℂ} (hu : u ≠ 0) :
    (_root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log u)) ^ 2 = u := by
  rw [← exp_natCast_mul]
  have h2 : ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * _root_.Complex.log u) = _root_.Complex.log u := by
    push_cast; ring
  rw [h2, _root_.Complex.exp_log hu]

private lemma re_pos_exp_half_log {u : ℂ} (hu : 0 < u.re) :
    0 < (_root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log u)).re := by
  have harg : |u.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu)
  have him : ((1 / 2 : ℂ) * _root_.Complex.log u).im = u.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, im_ofReal_mul, log_im]; ring
  rw [exp_re, him]
  exact mul_pos (Real.exp_pos _)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp harg, Real.pi_pos],
      by linarith [abs_lt.mp harg, Real.pi_pos]⟩)

private lemma exp_half_log_eq_of_sq_eq_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hsq : v ^ 2 = u)
    (hv : 0 < v.re) : _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log u) = v := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, zero_re] at hu; exact lt_irrefl 0 hu
  set s : ℂ := _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log u)
  have hfac : (s - v) * (s + v) = 0 := by
    linear_combination (sq_exp_half_log hu0).trans hsq.symm
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hs_re := re_pos_exp_half_log hu
    have hre := congrArg re hadd
    rw [add_re, zero_re] at hre
    linarith

private lemma isMaMindaStarlikeOnBall_of_forall_mem_image {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : Set.InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1) {r : ℝ} {f : ℂ → ℂ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsNormalizedAnalytic f)
    (hne : ∀ w ∈ Metric.ball (0 : ℂ) r, dslope f 0 w ≠ 0)
    (hmaps : ∀ w ∈ Metric.ball (0 : ℂ) r, logDerivNormalized f w ∈ φ '' Metric.ball 0 1) :
    IsMaMindaStarlikeOnBall φ r f :=
  (isMaMindaStarlikeOnBall_iff_mapsTo hφ_diff hφ_inj hφ0).mpr ⟨hr0, hr1, hf, hne, hmaps⟩

private lemma div_re_pos_of_mul_conj_pos {a b : ℂ} (hb : b ≠ 0)
    (h : 0 < (a * starRingEnd ℂ b).re) : 0 < (a / b).re := by
  rw [div_eq_mul_inv, inv_def, show a * (starRingEnd ℂ b * ((normSq b)⁻¹ : ℝ)) =
    (a * starRingEnd ℂ b) / ((normSq b : ℝ) : ℂ) by rw [div_eq_mul_inv, ofReal_inv]; ring,
    div_ofReal_re]
  exact div_pos h (normSq_pos.mpr hb)

private lemma ball_re_sq_add_im_sq_lt_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z.re ^ 2 + z.im ^ 2 < 1 := by
  have h := sq_lt_one_iff₀ (norm_nonneg z) |>.mpr (mem_ball_zero_iff.mp hz)
  rw [← normSq_eq_norm_sq, normSq_apply] at h
  linarith

private lemma norm_sub_one_of_one_le {a : ℝ} (ha : 1 ≤ a) : ‖(a : ℂ) - 1‖ = a - 1 := by
  rw [show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; ring, norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ha)]

private lemma sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma one_lt_sqrt_two : 1 < Real.sqrt 2 := by
  simpa using Real.sqrt_lt_sqrt zero_le_one one_lt_two

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### 1. Starlike-of-order-`α` kernel `starlikeOrderKernel` -/

section StarlikeOrderKernel

/-- `PaperLib.Complex.starlikeOrderKernel α` is complex differentiable on `Metric.ball (0 : ℂ) 1`
for every `α : ℝ`. -/
theorem differentiableOn_starlikeOrderKernel (α : ℝ) :
    DifferentiableOn ℂ (starlikeOrderKernel α) (Metric.ball 0 1) := by
  rw [starlikeOrderKernel_def]
  refine ((differentiableOn_const 1).add
    ((differentiableOn_const _).mul differentiableOn_id)).div
    ((differentiableOn_const 1).sub differentiableOn_id) fun z hz ↦ ?_
  exact (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero

/-- For `α < 1`, `PaperLib.Complex.starlikeOrderKernel α` is injective on `Metric.ball (0 : ℂ) 1`.
-/
theorem injOn_starlikeOrderKernel {α : ℝ} (hα : α < 1) :
    Set.InjOn (starlikeOrderKernel α) (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have h1 : 1 - z₁ ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz₁)).ne_zero
  have h2 : 1 - z₂ ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz₂)).ne_zero
  rw [starlikeOrderKernel_apply, starlikeOrderKernel_apply, div_eq_div_iff h1 h2] at heq
  have hfac : ((2 * (1 - α) : ℝ) : ℂ) * (z₁ - z₂) = 0 := by
    push_cast at heq ⊢
    linear_combination heq
  have hcoef : ((2 * (1 - α) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (sub_pos.mpr hα).ne')
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcoef)

/-- For `α < 1`, `PaperLib.Complex.starlikeOrderKernel α` maps `Metric.ball (0 : ℂ) 1` into
`{w : ℂ | α < w.re}`. -/
theorem lt_re_starlikeOrderKernel {α : ℝ} (hα : α < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    α < (starlikeOrderKernel α z).re := by
  have h1z : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hrel : starlikeOrderKernel α z =
      (α : ℂ) + ((1 - α : ℝ) : ℂ) * cayleyCaratheodoryKernel z := by
    rw [starlikeOrderKernel_apply, cayleyCaratheodoryKernel_apply]
    push_cast
    field_simp [h1z]
    ring
  have hcar := isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz
  rw [hrel, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  nlinarith [sub_pos.mpr hα]

/-- For `0 ≤ α < 1`, `PaperLib.Complex.starlikeOrderKernel α` has strictly positive real part on
`Metric.ball (0 : ℂ) 1`. -/
theorem re_pos_starlikeOrderKernel {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (starlikeOrderKernel α z).re :=
  hα0.trans_lt (lt_re_starlikeOrderKernel hα1 hz)

/-- For `α < 1`, the image of `Metric.ball (0 : ℂ) 1` under
`PaperLib.Complex.starlikeOrderKernel α` is the open right half-plane `{w : ℂ | α < w.re}`. -/
theorem image_starlikeOrderKernel_ball {α : ℝ} (hα : α < 1) :
    starlikeOrderKernel α '' Metric.ball 0 1 = {w : ℂ | α < w.re} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact lt_re_starlikeOrderKernel hα hz
  · intro hw
    have hw' : α < w.re := hw
    let d : ℂ := w + ((1 - 2 * α : ℝ) : ℂ)
    have hd_re : 0 < d.re := by
      simp only [d, add_re, ofReal_re]
      linarith
    have hd_ne : d ≠ 0 := fun h ↦ by rw [h, zero_re] at hd_re; exact lt_irrefl 0 hd_re
    let z : ℂ := (w - 1) / d
    have hdiff_sq : ‖d‖ ^ 2 - ‖w - 1‖ ^ 2 = 4 * (1 - α) * (w.re - α) := by
      simp only [d, ← normSq_eq_norm_sq, normSq_apply, add_re, sub_re, one_re, ofReal_re,
        add_im, sub_im, one_im, ofReal_im]
      ring
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hd_ne)]
      have _hpos : 0 < 4 * (1 - α) * (w.re - α) := by nlinarith
      nlinarith [norm_nonneg d, norm_nonneg (w - 1)]
    refine ⟨z, hz_ball, ?_⟩
    have h1z : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz_ball)).ne_zero
    rw [starlikeOrderKernel_apply, div_eq_iff h1z]
    dsimp only [z, d] at hd_ne ⊢
    field_simp [hd_ne]
    ring

/-- **Disc containment criterion for `PaperLib.Complex.starlikeOrderKernel α`.** If `α < 1`,
`R ≤ a - α`, and `‖w - (a : ℂ)‖ < R`, then `w ∈ starlikeOrderKernel α '' Metric.ball 0 1`. -/
theorem mem_image_starlikeOrderKernel_of_norm_sub_lt {α a R : ℝ} (hα : α < 1) (hR : R ≤ a - α)
    {w : ℂ} (hw : ‖w - (a : ℂ)‖ < R) : w ∈ starlikeOrderKernel α '' Metric.ball 0 1 := by
  rw [image_starlikeOrderKernel_ball hα]
  have hre : (a : ℝ) - w.re ≤ ‖w - (a : ℂ)‖ := by
    simpa [norm_sub_rev] using _root_.Complex.re_le_norm ((a : ℂ) - w)
  change α < w.re
  linarith

/-- Open disc containment `Metric.ball (a : ℂ) R ⊆ starlikeOrderKernel α '' Metric.ball 0 1` for
`α < 1` and `R ≤ a - α`. -/
theorem ball_subset_image_starlikeOrderKernel {α a R : ℝ} (hα : α < 1) (hR : R ≤ a - α) :
    Metric.ball (a : ℂ) R ⊆ starlikeOrderKernel α '' Metric.ball 0 1 :=
  fun _ hw ↦ mem_image_starlikeOrderKernel_of_norm_sub_lt hα hR (mem_ball_iff_norm.mp hw)

/-- Subdisc `PaperLib.Complex.IsMaMindaStarlikeOnBall (starlikeOrderKernel α)` sufficiency from a
real-disc bound on `Complex.logDerivNormalized f`. -/
theorem isMaMindaStarlikeOnBall_starlikeOrderKernel_of_forall {α a R r : ℝ} {f : ℂ → ℂ}
    (hα : α < 1) (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsNormalizedAnalytic f)
    (hne : ∀ w ∈ Metric.ball (0 : ℂ) r, dslope f 0 w ≠ 0) (hR : R ≤ a - α)
    (hbound : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖logDerivNormalized f w - (a : ℂ)‖ < R) :
    IsMaMindaStarlikeOnBall (starlikeOrderKernel α) r f :=
  isMaMindaStarlikeOnBall_of_forall_mem_image (differentiableOn_starlikeOrderKernel α)
    (injOn_starlikeOrderKernel hα) (starlikeOrderKernel_zero α) hr0 hr1 hf hne
    fun w hw ↦ mem_image_starlikeOrderKernel_of_norm_sub_lt hα hR (hbound w hw)

/-- Subdisc `Complex.IsStarlikeOfOrder α` criterion for the normalized rescaling
`z ↦ r⁻¹ * f (r * z)` from a real-disc bound on `Complex.logDerivNormalized f`. -/
theorem isStarlikeOfOrder_scale_of_norm_sub_lt {α a R r : ℝ} {f : ℂ → ℂ} (hα : α < 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsNormalizedAnalytic f)
    (hne : ∀ w ∈ Metric.ball (0 : ℂ) r, dslope f 0 w ≠ 0) (hR : R ≤ a - α)
    (hbound : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖logDerivNormalized f w - (a : ℂ)‖ < R) :
    IsStarlikeOfOrder α (fun z ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * z)) :=
  (isMaMindaStarlike_starlikeOrderKernel_iff hα).mp
    (isMaMindaStarlikeOnBall_starlikeOrderKernel_of_forall
      hα hr0 hr1 hf hne hR hbound).isMaMindaStarlike

end StarlikeOrderKernel

/-! ### 2. Lemniscate of Bernoulli kernel `lemniscateKernel` -/

section LemniscateKernel

/-- `PaperLib.Complex.lemniscateKernel` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_lemniscateKernel :
    DifferentiableOn ℂ lemniscateKernel (Metric.ball 0 1) := by
  rw [lemniscateKernel_def]
  exact (((((differentiableOn_const 1).add differentiableOn_id).clog fun _ hz ↦
    mem_slitPlane_of_re_pos (re_pos_of_one_add_ball hz))).const_mul _).cexp

/-- `PaperLib.Complex.lemniscateKernel` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_lemniscateKernel : Set.InjOn lemniscateKernel (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have h1 : 1 + z₁ ≠ 0 := fun h ↦ by
    have hre := re_pos_of_one_add_ball hz₁; rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  have h2 : 1 + z₂ ≠ 0 := fun h ↦ by
    have hre := re_pos_of_one_add_ball hz₂; rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  have hsq := congrArg (· ^ 2) heq
  rw [lemniscateKernel_apply, lemniscateKernel_apply, sq_exp_half_log h1, sq_exp_half_log h2] at hsq
  exact add_left_cancel hsq

/-- `PaperLib.Complex.lemniscateKernel` has strictly positive real part on `Metric.ball (0 : ℂ) 1`.
-/
theorem re_pos_lemniscateKernel {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (lemniscateKernel z).re := by
  rw [lemniscateKernel_apply]
  exact re_pos_exp_half_log (re_pos_of_one_add_ball hz)

/-- The image of `Metric.ball (0 : ℂ) 1` under `PaperLib.Complex.lemniscateKernel` is
`{w : ℂ | ‖w ^ 2 - 1‖ < 1 ∧ 0 < w.re}`. -/
theorem image_lemniscateKernel_ball :
    lemniscateKernel '' Metric.ball 0 1 = {w : ℂ | ‖w ^ 2 - 1‖ < 1 ∧ 0 < w.re} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1z : 1 + z ≠ 0 := fun h ↦ by
      have hre := re_pos_of_one_add_ball hz; rw [h, zero_re] at hre; exact lt_irrefl 0 hre
    refine ⟨?_, re_pos_lemniscateKernel hz⟩
    rw [lemniscateKernel_apply, sq_exp_half_log h1z, add_sub_cancel_left]
    exact mem_ball_zero_iff.mp hz
  · rintro ⟨hw_norm, hw_re⟩
    have hz_ball : w ^ 2 - 1 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_norm
    refine ⟨w ^ 2 - 1, hz_ball, ?_⟩
    rw [lemniscateKernel_apply, add_sub_cancel]
    exact exp_half_log_eq_of_sq_eq_of_re_pos
      (by simpa using re_pos_of_one_add_ball hz_ball) rfl hw_re

/-- Centered-at-`1` disc containment for `PaperLib.Complex.lemniscateKernel`: if
`‖w - 1‖ < Real.sqrt 2 - 1`, then `w ∈ lemniscateKernel '' Metric.ball 0 1`. -/
theorem mem_image_lemniscateKernel_of_norm_sub_one_lt {w : ℂ} (hw : ‖w - 1‖ < Real.sqrt 2 - 1) :
    w ∈ lemniscateKernel '' Metric.ball 0 1 := by
  rw [image_lemniscateKernel_ball]
  have hre : 0 < w.re :=
    TauCeti.re_pos_of_norm_sub_one_lt_one (hw.trans (by linarith [sqrt_two_lt_two]))
  have hw_add : ‖w + 1‖ < Real.sqrt 2 + 1 := by
    calc ‖w + 1‖ = ‖(w - 1) + 2‖ := by ring_nf
      _ ≤ ‖w - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ < (Real.sqrt 2 - 1) + 2 := by rw [_root_.Complex.norm_ofNat]; linarith
      _ = Real.sqrt 2 + 1 := by ring
  have hsq2 : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hprod : ‖w ^ 2 - 1‖ < 1 := by
    rw [show w ^ 2 - 1 = (w - 1) * (w + 1) by ring, norm_mul, ← hsq2]
    exact mul_lt_mul' hw.le hw_add (norm_nonneg _) (by linarith [one_lt_sqrt_two])
  exact ⟨hprod, hre⟩

/-- **Disc containment criterion for `PaperLib.Complex.lemniscateKernel`.** If `1 ≤ a`,
`R ≤ Real.sqrt 2 - a`, and `‖w - (a : ℂ)‖ < R`, then `w ∈ lemniscateKernel '' Metric.ball 0 1`.
-/
theorem mem_image_lemniscateKernel_of_norm_sub_lt {a R : ℝ} (ha : 1 ≤ a) (hR : R ≤ Real.sqrt 2 - a)
    {w : ℂ} (hw : ‖w - (a : ℂ)‖ < R) : w ∈ lemniscateKernel '' Metric.ball 0 1 := by
  have hw1 : ‖w - 1‖ < Real.sqrt 2 - 1 := by
    calc ‖w - 1‖ ≤ ‖w - (a : ℂ)‖ + ‖(a : ℂ) - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < R + (a - 1) := by rw [norm_sub_one_of_one_le ha]; linarith
      _ ≤ Real.sqrt 2 - 1 := by linarith
  exact mem_image_lemniscateKernel_of_norm_sub_one_lt hw1

/-- Open disc containment `Metric.ball (a : ℂ) R ⊆ lemniscateKernel '' Metric.ball 0 1` for
`1 ≤ a` and `R ≤ Real.sqrt 2 - a`. -/
theorem ball_subset_image_lemniscateKernel {a R : ℝ} (ha : 1 ≤ a) (hR : R ≤ Real.sqrt 2 - a) :
    Metric.ball (a : ℂ) R ⊆ lemniscateKernel '' Metric.ball 0 1 :=
  fun _ hw ↦ mem_image_lemniscateKernel_of_norm_sub_lt ha hR (mem_ball_iff_norm.mp hw)

/-- Subdisc `PaperLib.Complex.IsMaMindaStarlikeOnBall lemniscateKernel` sufficiency from a real-disc
bound on `Complex.logDerivNormalized f`. -/
theorem isMaMindaStarlikeOnBall_lemniscateKernel_of_forall {a R r : ℝ} {f : ℂ → ℂ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hf : IsNormalizedAnalytic f)
    (hne : ∀ w ∈ Metric.ball (0 : ℂ) r, dslope f 0 w ≠ 0) (ha : 1 ≤ a) (hR : R ≤ Real.sqrt 2 - a)
    (hbound : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖logDerivNormalized f w - (a : ℂ)‖ < R) :
    IsMaMindaStarlikeOnBall lemniscateKernel r f :=
  isMaMindaStarlikeOnBall_of_forall_mem_image differentiableOn_lemniscateKernel
    injOn_lemniscateKernel lemniscateKernel_zero hr0 hr1 hf hne
    fun w hw ↦ mem_image_lemniscateKernel_of_norm_sub_lt ha hR (hbound w hw)

end LemniscateKernel

/-! ### 3. Cardioid kernel `cardioidKernel` -/

section CardioidKernel

/-- `PaperLib.Complex.cardioidKernel` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_cardioidKernel : DifferentiableOn ℂ cardioidKernel (Metric.ball 0 1) := by
  rw [cardioidKernel_def]
  exact ((differentiableOn_const 1).add ((differentiableOn_const _).mul differentiableOn_id)).add
    ((differentiableOn_const _).mul (differentiableOn_id.pow 2))

/-- `PaperLib.Complex.cardioidKernel` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_cardioidKernel : Set.InjOn cardioidKernel (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [cardioidKernel_apply, cardioidKernel_apply] at heq
  have hfac : (2 / 3 : ℂ) * (z₁ - z₂) * (2 + z₁ + z₂) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have h23 : (2 / 3 : ℂ) ≠ 0 := by norm_num
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h23)
  · exfalso
    have hsum : (2 : ℂ) = -(z₁ + z₂) := eq_neg_of_add_eq_zero_left (by linear_combination h2)
    have hnorm : (2 : ℝ) < 2 := calc
      (2 : ℝ) = ‖(2 : ℂ)‖ := by rw [_root_.Complex.norm_ofNat]
      _ = ‖z₁ + z₂‖ := by rw [hsum, norm_neg]
      _ ≤ ‖z₁‖ + ‖z₂‖ := norm_add_le _ _
      _ < 1 + 1 := add_lt_add (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)
      _ = 2 := by norm_num
    exact lt_irrefl 2 hnorm

/-- `PaperLib.Complex.cardioidKernel` has strictly positive real part on `Metric.ball (0 : ℂ) 1`.
-/
theorem re_pos_cardioidKernel {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (cardioidKernel z).re := by
  have hz1 : z.re ^ 2 + z.im ^ 2 < 1 := ball_re_sq_add_im_sq_lt_one hz
  rw [cardioidKernel_apply, add_re, add_re, one_re]
  have hm1 : ((4 / 3 : ℂ) * z).re = 4 / 3 * z.re := by
    rw [show (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) by norm_num, re_ofReal_mul]
  have hm2 : ((2 / 3 : ℂ) * z ^ 2).re = 2 / 3 * (z.re ^ 2 - z.im ^ 2) := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by norm_num, re_ofReal_mul, sq, mul_re, ← sq, ← sq]
  rw [hm1, hm2]
  nlinarith [sq_nonneg (2 * z.re + 1)]

/-- **Disc containment criterion for `PaperLib.Complex.cardioidKernel`.** If `a ≤ 5 / 3`,
`R ≤ a - 1 / 3`, and `‖w - (a : ℂ)‖ < R`, then `w ∈ cardioidKernel '' Metric.ball 0 1`. -/
theorem mem_image_cardioidKernel_of_norm_sub_lt {a R : ℝ} (ha : a ≤ 5 / 3) (hR : R ≤ a - 1 / 3)
    {w : ℂ} (hw : ‖w - (a : ℂ)‖ < R) : w ∈ cardioidKernel '' Metric.ball 0 1 := by
  let ζ : ℂ := (3 * w - 1) / 2
  let M : ℝ := (3 * a - 1) / 2
  have hζM_eq : ζ - (M : ℂ) = ((3 / 2 : ℝ) : ℂ) * (w - (a : ℂ)) := by
    dsimp only [ζ, M]; push_cast; ring
  have hζM : ‖ζ - (M : ℂ)‖ < M := by
    rw [hζM_eq, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
    dsimp only [M]
    linarith
  have hM_pos : 0 < M := (norm_nonneg _).trans_lt hζM
  have hM_le : M ≤ 2 := by dsimp only [M]; linarith
  have hζM_sq : ‖ζ - (M : ℂ)‖ ^ 2 < M ^ 2 := by nlinarith [norm_nonneg (ζ - (M : ℂ))]
  have hζ_norm_sq : ‖ζ - (M : ℂ)‖ ^ 2 = ‖ζ‖ ^ 2 - 2 * M * ζ.re + M ^ 2 := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    ring
  have _hζ_lt_M : ‖ζ‖ ^ 2 < 2 * M * ζ.re := by linarith
  have hζ_re_pos : 0 < ζ.re := by nlinarith [norm_nonneg ζ]
  have hζ_le_norm : ζ.re ≤ ‖ζ‖ := re_le_norm ζ
  have hζ_lt_sum : ‖ζ‖ ^ 2 < 2 * (‖ζ‖ + ζ.re) := by nlinarith
  let u : ℂ := _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log ζ)
  have hζ_ne : ζ ≠ 0 := fun h ↦ by rw [h, zero_re] at hζ_re_pos; exact lt_irrefl 0 hζ_re_pos
  have hu_sq : u ^ 2 = ζ := sq_exp_half_log hζ_ne
  have hu_re : 0 < u.re := re_pos_exp_half_log hζ_re_pos
  have hu_norm_sq : ‖u‖ ^ 2 = ‖ζ‖ := by rw [← norm_pow, hu_sq]
  have hu_sq_re : u.re ^ 2 - u.im ^ 2 = ζ.re := by
    have h := congrArg re hu_sq
    rwa [sq, mul_re, ← sq, ← sq] at h
  have hu_norm_parts : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, sq, sq]
  have _h2u_re_sq : (2 * u.re) ^ 2 = 2 * (‖ζ‖ + ζ.re) := by linarith
  have hζ_lt_2u : ‖ζ‖ < 2 * u.re := by nlinarith [norm_nonneg ζ]
  have hz_norm_sq : ‖u - 1‖ ^ 2 = ‖u‖ ^ 2 - 2 * u.re + 1 := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero]
    ring
  have hz_ball : u - 1 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg (u - 1)]
  refine ⟨u - 1, hz_ball, ?_⟩
  rw [cardioidKernel_apply]
  have hcw : 1 + (4 / 3 : ℂ) * (u - 1) + (2 / 3 : ℂ) * (u - 1) ^ 2 = (1 + 2 * u ^ 2) / 3 := by
    ring
  rw [hcw, hu_sq]
  dsimp only [ζ]
  ring

/-- Open disc containment `Metric.ball (a : ℂ) R ⊆ cardioidKernel '' Metric.ball 0 1` for
`a ≤ 5 / 3` and `R ≤ a - 1 / 3`. -/
theorem ball_subset_image_cardioidKernel {a R : ℝ} (ha : a ≤ 5 / 3) (hR : R ≤ a - 1 / 3) :
    Metric.ball (a : ℂ) R ⊆ cardioidKernel '' Metric.ball 0 1 :=
  fun _ hw ↦ mem_image_cardioidKernel_of_norm_sub_lt ha hR (mem_ball_iff_norm.mp hw)

/-- Subdisc `PaperLib.Complex.IsMaMindaStarlikeOnBall cardioidKernel` sufficiency from a real-disc
bound on `Complex.logDerivNormalized f`. -/
theorem isMaMindaStarlikeOnBall_cardioidKernel_of_forall {a R r : ℝ} {f : ℂ → ℂ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hf : IsNormalizedAnalytic f)
    (hne : ∀ w ∈ Metric.ball (0 : ℂ) r, dslope f 0 w ≠ 0) (ha : a ≤ 5 / 3) (hR : R ≤ a - 1 / 3)
    (hbound : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖logDerivNormalized f w - (a : ℂ)‖ < R) :
    IsMaMindaStarlikeOnBall cardioidKernel r f :=
  isMaMindaStarlikeOnBall_of_forall_mem_image differentiableOn_cardioidKernel
    injOn_cardioidKernel cardioidKernel_zero hr0 hr1 hf hne
    fun w hw ↦ mem_image_cardioidKernel_of_norm_sub_lt ha hR (hbound w hw)

end CardioidKernel

/-! ### 4. Lune kernel `luneKernel` -/

section LuneKernel

private lemma re_pos_one_add_sq_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 + z ^ 2).re := by
  have hz2 : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
  exact re_pos_of_one_add_ball hz2

private lemma luneKernel_sq_sub_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    luneKernel z ^ 2 - 1 = 2 * z * luneKernel z := by
  have h1z2 : 1 + z ^ 2 ≠ 0 := fun h ↦ by
    have hre := re_pos_one_add_sq_of_mem_ball hz; rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  rw [luneKernel_apply]
  set s := _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log (1 + z ^ 2))
  have hs : s ^ 2 = 1 + z ^ 2 := sq_exp_half_log h1z2
  linear_combination hs

private lemma luneKernel_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    luneKernel z ≠ 0 := by
  intro hw0
  have h := luneKernel_sq_sub_one hz
  rw [hw0] at h
  norm_num at h

private lemma norm_sq_sub_one_sub_four_norm_sq (w : ℂ) :
    ‖w ^ 2 - 1‖ ^ 2 - 4 * ‖w‖ ^ 2 = (‖w‖ ^ 2 - 1) ^ 2 - 4 * w.re ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, ← normSq_eq_norm_sq, normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im, sub_zero, sq, mul_re, mul_im]
  ring

private lemma norm_sq_sub_one_sub_four_norm_sq_eq_mul (w : ℂ) :
    ‖w ^ 2 - 1‖ ^ 2 - 4 * ‖w‖ ^ 2 = (‖w - 1‖ ^ 2 - 2) * (‖w + 1‖ ^ 2 - 2) := by
  rw [norm_sq_sub_one_sub_four_norm_sq]
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, sub_re, add_im, sub_im, one_re, one_im,
    add_zero, sub_zero]
  ring

/-- `PaperLib.Complex.luneKernel` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_luneKernel : DifferentiableOn ℂ luneKernel (Metric.ball 0 1) := by
  rw [luneKernel_def]
  exact differentiableOn_id.add
    ((((((differentiableOn_const 1).add (differentiableOn_id.pow 2)).clog fun _ hz ↦
      mem_slitPlane_of_re_pos (re_pos_one_add_sq_of_mem_ball hz))).const_mul _).cexp)

/-- `PaperLib.Complex.luneKernel` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_luneKernel : Set.InjOn luneKernel (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have h1 := luneKernel_sq_sub_one hz₁
  have h2 := luneKernel_sq_sub_one hz₂
  have hw1 := luneKernel_ne_zero hz₁
  rw [heq] at h1
  have hmul : 2 * z₁ * luneKernel z₂ = 2 * z₂ * luneKernel z₂ := h1.symm.trans h2
  have h2z : 2 * z₁ = 2 * z₂ := mul_right_cancel₀ (luneKernel_ne_zero hz₂) hmul
  exact mul_left_cancel₀ two_ne_zero h2z

private lemma luneKernel_re_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (luneKernel z).re ≠ 0 := by
  set w := luneKernel z
  have hw0 : w ≠ 0 := luneKernel_ne_zero hz
  have hnorm : ‖w ^ 2 - 1‖ < 2 * ‖w‖ := by
    rw [luneKernel_sq_sub_one hz, norm_mul, norm_mul, _root_.Complex.norm_ofNat]
    have hlt := mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hz) (norm_pos_iff.mpr hw0)
    linarith
  have hsq : ‖w ^ 2 - 1‖ ^ 2 < 4 * ‖w‖ ^ 2 := by
    nlinarith [norm_nonneg (w ^ 2 - 1), norm_nonneg w]
  have hid := norm_sq_sub_one_sub_four_norm_sq w
  intro hre0
  rw [hre0] at hid
  nlinarith [sq_nonneg (‖w‖ ^ 2 - 1)]

/-- `PaperLib.Complex.luneKernel` has strictly positive real part on `Metric.ball (0 : ℂ) 1`. -/
theorem re_pos_luneKernel {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (luneKernel z).re := by
  let g : ℝ → ℝ := fun t ↦ (luneKernel ((t : ℂ) * z)).re
  have hball : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    have hlin : Continuous (fun t : ℝ ↦ (t : ℂ) * z) :=
      _root_.Complex.continuous_ofReal.mul continuous_const
    exact _root_.Complex.continuous_re.comp_continuousOn
      (differentiableOn_luneKernel.continuousOn.comp hlin.continuousOn fun t ht ↦ hball t ht)
  by_contra! hle
  have hg0 : g 0 = 1 := by simp [g]
  have hg1 : g 1 = (luneKernel z).re := by simp [g]
  obtain ⟨t, ht, hgt⟩ :=
    intermediate_value_Icc' zero_le_one hcont (show (0 : ℝ) ∈ Set.Icc (g 1) (g 0) from
      ⟨by linarith, by linarith⟩)
  exact luneKernel_re_ne_zero (hball t ht) hgt

/-- The image of `Metric.ball (0 : ℂ) 1` under `PaperLib.Complex.luneKernel` is
`{w : ℂ | ‖w ^ 2 - 1‖ < 2 * ‖w‖ ∧ 0 < w.re}`. -/
theorem image_luneKernel_ball :
    luneKernel '' Metric.ball 0 1 = {w : ℂ | ‖w ^ 2 - 1‖ < 2 * ‖w‖ ∧ 0 < w.re} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, re_pos_luneKernel hz⟩
    rw [luneKernel_sq_sub_one hz, norm_mul, norm_mul, _root_.Complex.norm_ofNat]
    have hlt := mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hz)
      (norm_pos_iff.mpr (luneKernel_ne_zero hz))
    linarith
  · rintro ⟨hw_norm, hw_re⟩
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_re] at hw_re; exact lt_irrefl 0 hw_re
    let z : ℂ := (w ^ 2 - 1) / (2 * w)
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      dsimp only [z]
      rw [norm_div, norm_mul, _root_.Complex.norm_ofNat, div_lt_one (by positivity)]
      exact hw_norm
    refine ⟨z, hz_ball, ?_⟩
    have hsub : w - z = (w + w⁻¹) / 2 := by
      dsimp only [z]
      field_simp [hw0]
      ring
    have hsq : (w - z) ^ 2 = 1 + z ^ 2 := by
      dsimp only [z]
      field_simp [hw0]
      ring
    have hinv_re : 0 < (w⁻¹).re := by
      rw [inv_re]
      exact div_pos hw_re (normSq_pos.mpr hw0)
    have hsub_re : 0 < (w - z).re := by
      rw [hsub, show (w + w⁻¹) / 2 = ((1 / 2 : ℝ) : ℂ) * (w + w⁻¹) by push_cast; ring,
        re_ofReal_mul, add_re]
      linarith
    have hexp := exp_half_log_eq_of_sq_eq_of_re_pos
      (re_pos_one_add_sq_of_mem_ball hz_ball) hsq hsub_re
    rw [luneKernel_apply, hexp]
    ring

/-- **Disc containment criterion for `PaperLib.Complex.luneKernel`.** If `1 ≤ a`,
`a ≤ Real.sqrt 2`, `R ≤ 1 - Real.sqrt 2 + a`, and `‖w - (a : ℂ)‖ < R`, then
`w ∈ luneKernel '' Metric.ball 0 1`. -/
theorem mem_image_luneKernel_of_norm_sub_lt {a R : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ Real.sqrt 2)
    (hR : R ≤ 1 - Real.sqrt 2 + a) {w : ℂ} (hw : ‖w - (a : ℂ)‖ < R) :
    w ∈ luneKernel '' Metric.ball 0 1 := by
  rw [image_luneKernel_ball]
  have ha_add : ‖(a : ℂ) + 1‖ = a + 1 := by
    rw [show (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hw_sub : ‖w - 1‖ < Real.sqrt 2 := by
    calc ‖w - 1‖ ≤ ‖w - (a : ℂ)‖ + ‖(a : ℂ) - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < R + (a - 1) := by rw [norm_sub_one_of_one_le ha1]; linarith
      _ ≤ 2 * a - Real.sqrt 2 := by linarith
      _ ≤ Real.sqrt 2 := by linarith
  have hw_add : Real.sqrt 2 < ‖w + 1‖ := by
    have htri : ‖(a : ℂ) + 1‖ ≤ ‖w + 1‖ + ‖(a : ℂ) - w‖ := by
      calc ‖(a : ℂ) + 1‖ = ‖(w + 1) + ((a : ℂ) - w)‖ := by ring_nf
        _ ≤ ‖w + 1‖ + ‖(a : ℂ) - w‖ := norm_add_le _ _
    rw [ha_add, norm_sub_rev] at htri
    linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul_neg : (‖w - 1‖ ^ 2 - 2) * (‖w + 1‖ ^ 2 - 2) < 0 := by
    have h1 : ‖w - 1‖ ^ 2 - 2 < 0 := by nlinarith [norm_nonneg (w - 1)]
    have h2 : 0 < ‖w + 1‖ ^ 2 - 2 := by nlinarith [norm_nonneg (w + 1), one_lt_sqrt_two]
    exact mul_neg_of_neg_of_pos h1 h2
  rw [← norm_sq_sub_one_sub_four_norm_sq_eq_mul] at hmul_neg
  have hnorm : ‖w ^ 2 - 1‖ < 2 * ‖w‖ := by
    nlinarith [norm_nonneg (w ^ 2 - 1), norm_nonneg w]
  have hre : 0 < w.re := by
    have hle : (a : ℝ) - w.re ≤ ‖w - (a : ℂ)‖ := by
      simpa [norm_sub_rev] using _root_.Complex.re_le_norm ((a : ℂ) - w)
    linarith [one_lt_sqrt_two]
  exact ⟨hnorm, hre⟩

/-- Open disc containment `Metric.ball (a : ℂ) R ⊆ luneKernel '' Metric.ball 0 1` for `1 ≤ a`,
`a ≤ Real.sqrt 2`, and `R ≤ 1 - Real.sqrt 2 + a`. -/
theorem ball_subset_image_luneKernel {a R : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ Real.sqrt 2)
    (hR : R ≤ 1 - Real.sqrt 2 + a) : Metric.ball (a : ℂ) R ⊆ luneKernel '' Metric.ball 0 1 :=
  fun _ hw ↦ mem_image_luneKernel_of_norm_sub_lt ha1 ha2 hR (mem_ball_iff_norm.mp hw)

/-- Subdisc `PaperLib.Complex.IsMaMindaStarlikeOnBall luneKernel` sufficiency from a real-disc bound
on `Complex.logDerivNormalized f`. -/
theorem isMaMindaStarlikeOnBall_luneKernel_of_forall {a R r : ℝ} {f : ℂ → ℂ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hf : IsNormalizedAnalytic f)
    (hne : ∀ w ∈ Metric.ball (0 : ℂ) r, dslope f 0 w ≠ 0) (ha1 : 1 ≤ a) (ha2 : a ≤ Real.sqrt 2)
    (hR : R ≤ 1 - Real.sqrt 2 + a)
    (hbound : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖logDerivNormalized f w - (a : ℂ)‖ < R) :
    IsMaMindaStarlikeOnBall luneKernel r f :=
  isMaMindaStarlikeOnBall_of_forall_mem_image differentiableOn_luneKernel injOn_luneKernel
    luneKernel_zero hr0 hr1 hf hne
    fun w hw ↦ mem_image_luneKernel_of_norm_sub_lt ha1 ha2 hR (hbound w hw)

end LuneKernel

/-! ### 5. Rational starlike kernel `rationalStarKernel` -/

section RationalStarKernel

private noncomputable def rationalK : ℝ := Real.sqrt 2 + 1

private lemma rationalK_gt_two : 2 < rationalK := by
  dsimp only [rationalK]; linarith [one_lt_sqrt_two]

private lemma rationalK_sq : rationalK ^ 2 = 2 * rationalK + 1 := by
  dsimp only [rationalK]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma rationalK_sub_ne_zero {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (rationalK : ℂ) - z ≠ 0 := by
  intro h0
  have heq : (rationalK : ℂ) = z := sub_eq_zero.mp h0
  have hnorm : rationalK ≤ 1 := by
    have h := mem_closedBall_zero_iff.mp hz
    rw [← heq, norm_real, Real.norm_of_nonneg (by linarith [rationalK_gt_two])] at h
    exact h
  linarith [rationalK_gt_two]

private lemma rationalStarKernel_eq_div {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    rationalStarKernel z =
      ((rationalK : ℂ) ^ 2 + z ^ 2) / ((rationalK : ℂ) * ((rationalK : ℂ) - z)) := by
  have hk0 : (rationalK : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [rationalK_gt_two])
  have hkz : (rationalK : ℂ) - z ≠ 0 := rationalK_sub_ne_zero hz
  rw [rationalStarKernel_apply]
  change 1 + z * ((rationalK : ℂ) + z) / ((rationalK : ℂ) * ((rationalK : ℂ) - z)) = _
  field_simp [hk0, hkz]
  ring

/-- `PaperLib.Complex.rationalStarKernel` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_rationalStarKernel :
    DifferentiableOn ℂ rationalStarKernel (Metric.ball 0 1) := by
  rw [rationalStarKernel_def]
  have hk0 : ((Real.sqrt 2 + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  refine (differentiableOn_const 1).add
    ((differentiableOn_id.mul ((differentiableOn_const _).add differentiableOn_id)).div
      ((differentiableOn_const _).mul ((differentiableOn_const _).sub differentiableOn_id))
      fun z hz ↦ mul_ne_zero hk0 (rationalK_sub_ne_zero (ball_subset_closedBall hz)))

/-- `PaperLib.Complex.rationalStarKernel` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_rationalStarKernel : Set.InjOn rationalStarKernel (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hk0 : (rationalK : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [rationalK_gt_two])
  have h1 : (rationalK : ℂ) - z₁ ≠ 0 := rationalK_sub_ne_zero (ball_subset_closedBall hz₁)
  have h2 : (rationalK : ℂ) - z₂ ≠ 0 := rationalK_sub_ne_zero (ball_subset_closedBall hz₂)
  rw [rationalStarKernel_eq_div (ball_subset_closedBall hz₁),
    rationalStarKernel_eq_div (ball_subset_closedBall hz₂),
    div_eq_div_iff (mul_ne_zero hk0 h1) (mul_ne_zero hk0 h2)] at heq
  have hfac : (rationalK : ℂ) * (z₁ - z₂) *
      ((rationalK : ℂ) ^ 2 + (rationalK : ℂ) * (z₁ + z₂) - z₁ * z₂) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hfac with h12 | hquad
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left hk0)
  · exfalso
    have hnorm_k : ‖(rationalK : ℂ) ^ 2‖ = rationalK ^ 2 := by
      rw [norm_pow, norm_real, Real.norm_of_nonneg (by linarith [rationalK_gt_two])]
    have heq_k : (rationalK : ℂ) ^ 2 = -((rationalK : ℂ) * (z₁ + z₂) - z₁ * z₂) :=
      eq_neg_of_add_eq_zero_left (by linear_combination hquad)
    have hlt : rationalK ^ 2 < rationalK ^ 2 := calc
      rationalK ^ 2 = ‖(rationalK : ℂ) ^ 2‖ := hnorm_k.symm
      _ = ‖(rationalK : ℂ) * (z₁ + z₂) - z₁ * z₂‖ := by rw [heq_k, norm_neg]
      _ ≤ ‖(rationalK : ℂ) * (z₁ + z₂)‖ + ‖z₁ * z₂‖ := norm_sub_le _ _
      _ = rationalK * ‖z₁ + z₂‖ + ‖z₁‖ * ‖z₂‖ := by
          rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by linarith [rationalK_gt_two])]
      _ ≤ rationalK * (‖z₁‖ + ‖z₂‖) + ‖z₁‖ * ‖z₂‖ := by
          gcongr
          · linarith [rationalK_gt_two]
          · exact norm_add_le _ _
      _ < rationalK * (1 + 1) + 1 * 1 := by
          have hz1 : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
          have hz2 : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
          nlinarith [rationalK_gt_two, norm_nonneg z₁, norm_nonneg z₂]
      _ = rationalK ^ 2 := by rw [rationalK_sq]; ring
    exact lt_irrefl _ hlt

/-- `PaperLib.Complex.rationalStarKernel` has strictly positive real part on
`Metric.ball (0 : ℂ) 1`. -/
theorem re_pos_rationalStarKernel {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (rationalStarKernel z).re := by
  rw [rationalStarKernel_eq_div (ball_subset_closedBall hz)]
  have hkz : (rationalK : ℂ) * ((rationalK : ℂ) - z) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr (by linarith [rationalK_gt_two]))
      (rationalK_sub_ne_zero (ball_subset_closedBall hz))
  refine div_re_pos_of_mul_conj_pos hkz ?_
  have hk_gt : 2 < rationalK := rationalK_gt_two
  have hk_sq : rationalK ^ 2 = 2 * rationalK + 1 := rationalK_sq
  have hz_sq : z.re ^ 2 + z.im ^ 2 < 1 := ball_re_sq_add_im_sq_lt_one hz
  have hconj : (((rationalK : ℂ) ^ 2 + z ^ 2) *
      starRingEnd ℂ ((rationalK : ℂ) * ((rationalK : ℂ) - z))).re =
      rationalK * ((rationalK ^ 2 + z.re ^ 2 - z.im ^ 2) * (rationalK - z.re) -
        2 * z.re * z.im ^ 2) := by
    simp only [map_mul, map_sub, conj_ofReal, mul_re, add_re, sub_re, add_im, sub_im, ofReal_re,
      ofReal_im, conj_re, conj_im, sq, mul_im]
    ring
  rw [hconj]
  refine mul_pos (by linarith) ?_
  have hz_lt : -1 < z.re := by nlinarith [sq_nonneg z.im]
  have hkx : 0 < rationalK + z.re := by linarith
  have _hlow : (rationalK ^ 2 + z.re ^ 2 - z.im ^ 2) * (rationalK - z.re) -
      2 * z.re * z.im ^ 2 =
      (rationalK ^ 2 + z.re ^ 2) * (rationalK - z.re) - (rationalK + z.re) * z.im ^ 2 := by
    ring
  have hbound : (rationalK ^ 2 + z.re ^ 2) * (rationalK - z.re) - (rationalK + z.re) * z.im ^ 2 >
      2 * rationalK * ((z.re - 1 / 2) ^ 2 + 7 / 4) + 2 * (1 - z.re) := by
    have h1 : (rationalK + z.re) * z.im ^ 2 < (rationalK + z.re) * (1 - z.re ^ 2) :=
      mul_lt_mul_of_pos_left (by linarith) hkx
    have h2 : (rationalK ^ 2 + z.re ^ 2) * (rationalK - z.re) -
        (rationalK + z.re) * (1 - z.re ^ 2) =
        2 * rationalK * ((z.re - 1 / 2) ^ 2 + 7 / 4) + 2 * (1 - z.re) := by
      linear_combination (2 + rationalK - z.re) * hk_sq
    linarith
  have hz1 : z.re < 1 := by nlinarith [sq_nonneg z.im]
  nlinarith [sq_nonneg (z.re - 1 / 2)]

private lemma rationalStarKernel_sphere_dist_ge {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    2 - Real.sqrt 2 ≤ ‖rationalStarKernel z - (Real.sqrt 2 : ℂ)‖ := by
  have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  have hk_gt : 2 < rationalK := rationalK_gt_two
  have hk_pos : 0 < rationalK := by linarith
  have hkz : (rationalK : ℂ) * ((rationalK : ℂ) - z) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr hk_pos.ne') (rationalK_sub_ne_zero hz_cb)
  have hsqrt2_real : Real.sqrt 2 * rationalK = rationalK + 1 := by
    dsimp only [rationalK]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt2 : (Real.sqrt 2 : ℂ) * (rationalK : ℂ) = (rationalK : ℂ) + 1 := by
    exact_mod_cast hsqrt2_real
  have hdiff_eq : rationalStarKernel z - (Real.sqrt 2 : ℂ) =
      (z ^ 2 + ((rationalK + 1 : ℝ) : ℂ) * z - (rationalK : ℂ)) /
        ((rationalK : ℂ) * ((rationalK : ℂ) - z)) := by
    rw [rationalStarKernel_eq_div hz_cb, div_sub' hkz]
    congr 1
    push_cast
    linear_combination -((rationalK : ℂ) - z) * hsqrt2
  have hz_norm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp hz
    have hsq : ‖z‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [← normSq_eq_norm_sq, normSq_apply] at hsq
    linarith
  have hnum_sq :
      ‖z ^ 2 + ((rationalK + 1 : ℝ) : ℂ) * z - (rationalK : ℂ)‖ ^ 2 -
        2 * ‖(rationalK : ℂ) - z‖ ^ 2 = 4 * rationalK * z.im ^ 2 := by
    have hsq_re : ∀ a : ℂ, normSq a = a.re ^ 2 + a.im ^ 2 := fun a ↦ by
      rw [normSq_apply, sq, sq]
    have h1 : (z ^ 2 + ((rationalK + 1 : ℝ) : ℂ) * z - (rationalK : ℂ)).re =
        2 * z.re ^ 2 + (rationalK + 1) * z.re - (rationalK + 1) := by
      simp only [sub_re, add_re, ofReal_re, ofReal_im, sq, mul_re]
      linarith [hz_norm]
    have h2 : (z ^ 2 + ((rationalK + 1 : ℝ) : ℂ) * z - (rationalK : ℂ)).im =
        z.im * (2 * z.re + rationalK + 1) := by
      simp only [sub_im, add_im, ofReal_re, ofReal_im, sq, mul_im]
      ring
    have h3 : ‖(rationalK : ℂ) - z‖ ^ 2 = 2 * rationalK + 2 - 2 * rationalK * z.re := by
      rw [← normSq_eq_norm_sq, hsq_re]
      simp only [sub_re, sub_im, ofReal_re, ofReal_im]
      linear_combination hz_norm + rationalK_sq
    have h4 : (rationalK + 1) ^ 2 = 4 * rationalK + 2 := by
      linear_combination rationalK_sq
    have h5 : ‖z ^ 2 + ((rationalK + 1 : ℝ) : ℂ) * z - (rationalK : ℂ)‖ ^ 2 =
        (2 * z.re ^ 2 + (rationalK + 1) * z.re - (rationalK + 1)) ^ 2 +
          (1 - z.re ^ 2) * (2 * z.re + rationalK + 1) ^ 2 := by
      rw [← normSq_eq_norm_sq, hsq_re, h1, h2, mul_pow, show z.im ^ 2 = 1 - z.re ^ 2 by linarith]
    rw [h3, h5, show z.im ^ 2 = 1 - z.re ^ 2 by linarith]
    linear_combination 2 * (1 - z.re) * h4
  have h2_eq : (2 - Real.sqrt 2) ^ 2 * rationalK ^ 2 = 2 := by
    have h : (2 - Real.sqrt 2) * rationalK = Real.sqrt 2 := by
      dsimp only [rationalK]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc (2 - Real.sqrt 2) ^ 2 * rationalK ^ 2 = ((2 - Real.sqrt 2) * rationalK) ^ 2 := by ring
      _ = Real.sqrt 2 ^ 2 := by rw [h]
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hle_sq : (2 - Real.sqrt 2) ^ 2 * ‖(rationalK : ℂ) * ((rationalK : ℂ) - z)‖ ^ 2 ≤
      ‖z ^ 2 + ((rationalK + 1 : ℝ) : ℂ) * z - (rationalK : ℂ)‖ ^ 2 := by
    rw [norm_mul, mul_pow, norm_real, Real.norm_of_nonneg hk_pos.le, ← mul_assoc, h2_eq]
    nlinarith [sq_nonneg z.im]
  have hnorm_den : 0 < ‖(rationalK : ℂ) * ((rationalK : ℂ) - z)‖ := norm_pos_iff.mpr hkz
  have hsq_div : (2 - Real.sqrt 2) ^ 2 ≤ ‖rationalStarKernel z - (Real.sqrt 2 : ℂ)‖ ^ 2 := by
    rw [hdiff_eq, norm_div, div_pow, le_div_iff₀ (sq_pos_of_pos hnorm_den)]
    exact hle_sq
  nlinarith [norm_nonneg (rationalStarKernel z - (Real.sqrt 2 : ℂ)), sqrt_two_lt_two]

/-- **Disc containment criterion for `PaperLib.Complex.rationalStarKernel`.** If `a ≤ Real.sqrt 2`,
`R ≤ a + 2 - 2 * Real.sqrt 2`, and `‖w - (a : ℂ)‖ < R`, then
`w ∈ rationalStarKernel '' Metric.ball 0 1`. -/
theorem mem_image_rationalStarKernel_of_norm_sub_lt {a R : ℝ} (ha : a ≤ Real.sqrt 2)
    (hR : R ≤ a + 2 - 2 * Real.sqrt 2) {w : ℂ} (hw : ‖w - (a : ℂ)‖ < R) :
    w ∈ rationalStarKernel '' Metric.ball 0 1 := by
  have ha_norm : ‖(a : ℂ) - (Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 - a := by
    rw [show (a : ℂ) - (Real.sqrt 2 : ℂ) = ((a - Real.sqrt 2 : ℝ) : ℂ) by push_cast; ring,
      norm_real, Real.norm_of_nonpos (sub_nonpos.mpr ha)]
    ring
  have hw_ball : w ∈ Metric.ball (Real.sqrt 2 : ℂ) (2 - Real.sqrt 2) := by
    rw [mem_ball_iff_norm]
    calc ‖w - (Real.sqrt 2 : ℂ)‖ ≤ ‖w - (a : ℂ)‖ + ‖(a : ℂ) - (Real.sqrt 2 : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < R + (Real.sqrt 2 - a) := by rw [ha_norm]; linarith
      _ ≤ 2 - Real.sqrt 2 := by linarith
  have h1_ball : (1 : ℂ) ∈ Metric.ball (Real.sqrt 2 : ℂ) (2 - Real.sqrt 2) := by
    rw [mem_ball_iff_norm, show (1 : ℂ) - (Real.sqrt 2 : ℂ) = ((1 - Real.sqrt 2 : ℝ) : ℂ) by
      push_cast; ring, norm_real, Real.norm_of_nonpos (sub_nonpos.mpr one_lt_sqrt_two.le)]
    have hlt : 2 * Real.sqrt 2 < 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_lt_sqrt_two]
    linarith
  have hopen_img : IsOpen (rationalStarKernel '' Metric.ball 0 1) := by
    have hana := differentiableOn_rationalStarKernel.analyticOnNhd isOpen_ball
    rcases hana.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with
      ⟨w₀, hw₀⟩ | hopen
    · exfalso
      have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]; norm_num
      have heq := injOn_rationalStarKernel h0 hhalf ((hw₀ 0 h0).trans (hw₀ (1 / 2) hhalf).symm)
      norm_num at heq
    · exact hopen _ Subset.rfl isOpen_ball
  have hcont_cb : ContinuousOn rationalStarKernel (Metric.closedBall 0 1) := by
    rw [rationalStarKernel_def]
    have hk0 : ((Real.sqrt 2 + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    exact continuousOn_const.add
      ((continuousOn_id.mul (continuousOn_const.add continuousOn_id)).div
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        fun z hz ↦ mul_ne_zero hk0 (rationalK_sub_ne_zero hz))
  have hclosed_img : IsClosed (rationalStarKernel '' Metric.closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hcont_cb).isClosed
  let γ : ℝ → ℂ := fun t ↦ (1 - t) • (1 : ℂ) + t • w
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let U₁ : Set ℝ := γ ⁻¹' (rationalStarKernel '' Metric.ball 0 1)
  let U₂ : Set ℝ := (γ ⁻¹' (rationalStarKernel '' Metric.closedBall 0 1))ᶜ
  have hU₁ : IsOpen U₁ := hopen_img.preimage hγ_cont
  have hU₂ : IsOpen U₂ := (hclosed_img.preimage hγ_cont).isOpen_compl
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := fun t ht ↦ by
    by_cases hmem : γ t ∈ rationalStarKernel '' Metric.closedBall 0 1
    · left
      obtain ⟨z, hz_cb, hz_eq⟩ := hmem
      have hz_ne_sphere : z ∉ Metric.sphere (0 : ℂ) 1 := fun hz_sph ↦ by
        have hγ_ball : γ t ∈ Metric.ball (Real.sqrt 2 : ℂ) (2 - Real.sqrt 2) :=
          convex_ball (Real.sqrt 2 : ℂ) (2 - Real.sqrt 2) h1_ball hw_ball
            (sub_nonneg.mpr ht.2) ht.1 (by ring)
        rw [← hz_eq, mem_ball_iff_norm] at hγ_ball
        linarith [rationalStarKernel_sphere_dist_ge hz_sph]
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        rw [mem_closedBall_zero_iff] at hz_cb
        rw [mem_sphere_zero_iff_norm] at hz_ne_sphere
        exact lt_of_le_of_ne hz_cb hz_ne_sphere
      exact ⟨z, hz_ball, hz_eq⟩
    · exact Or.inr hmem
  have hdisj : Disjoint U₁ U₂ :=
    Set.disjoint_compl_right_iff_subset.mpr fun t ht ↦ Set.image_mono ball_subset_closedBall ht
  have hne : (Set.Icc (0 : ℝ) 1 ∩ U₁).Nonempty :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨0, mem_ball_self one_pos, by simp [γ]⟩⟩
  have hsub := isPreconnected_Icc.subset_left_of_subset_union hU₁ hU₂ hdisj hIcc_sub hne
  have h1 := hsub ⟨zero_le_one, le_rfl⟩
  simpa [U₁, γ] using h1

/-- Open disc containment `Metric.ball (a : ℂ) R ⊆ rationalStarKernel '' Metric.ball 0 1` for
`a ≤ Real.sqrt 2` and `R ≤ a + 2 - 2 * Real.sqrt 2`. -/
theorem ball_subset_image_rationalStarKernel {a R : ℝ} (ha : a ≤ Real.sqrt 2)
    (hR : R ≤ a + 2 - 2 * Real.sqrt 2) :
    Metric.ball (a : ℂ) R ⊆ rationalStarKernel '' Metric.ball 0 1 :=
  fun _ hw ↦ mem_image_rationalStarKernel_of_norm_sub_lt ha hR (mem_ball_iff_norm.mp hw)

/-- Subdisc `PaperLib.Complex.IsMaMindaStarlikeOnBall rationalStarKernel` sufficiency from a
real-disc bound on `Complex.logDerivNormalized f`. -/
theorem isMaMindaStarlikeOnBall_rationalStarKernel_of_forall {a R r : ℝ} {f : ℂ → ℂ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hf : IsNormalizedAnalytic f)
    (hne : ∀ w ∈ Metric.ball (0 : ℂ) r, dslope f 0 w ≠ 0) (ha : a ≤ Real.sqrt 2)
    (hR : R ≤ a + 2 - 2 * Real.sqrt 2)
    (hbound : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖logDerivNormalized f w - (a : ℂ)‖ < R) :
    IsMaMindaStarlikeOnBall rationalStarKernel r f :=
  isMaMindaStarlikeOnBall_of_forall_mem_image differentiableOn_rationalStarKernel
    injOn_rationalStarKernel rationalStarKernel_zero hr0 hr1 hf hne
    fun w hw ↦ mem_image_rationalStarKernel_of_norm_sub_lt ha hR (hbound w hw)

end RationalStarKernel

/-! ### 6. Left-lemniscate kernel `leftLemniscateKernel` -/

section LeftLemniscateKernel

private noncomputable def leftLemC : ℝ := 2 * (Real.sqrt 2 - 1)

private lemma leftLemC_pos : 0 < leftLemC := by
  dsimp only [leftLemC]; linarith [one_lt_sqrt_two]

private lemma leftLemC_lt_one : leftLemC < 1 := by
  dsimp only [leftLemC]; linarith [sqrt_two_lt_three_halves]

private lemma one_sub_leftLemC : 1 - leftLemC = (Real.sqrt 2 - 1) ^ 2 := by
  dsimp only [leftLemC]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private noncomputable def leftLemMob (z : ℂ) : ℂ := (1 - z) / (1 + (leftLemC : ℂ) * z)

private lemma one_add_leftLemC_mul_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 + (leftLemC : ℂ) * z).re := by
  rw [add_re, one_re, re_ofReal_mul]
  have hle : -1 < z.re := by
    linarith [abs_lt.mp ((abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))]
  nlinarith [leftLemC_pos, leftLemC_lt_one]

private lemma one_add_leftLemC_mul_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + (leftLemC : ℂ) * z ≠ 0 := fun h ↦ by
  have hre := one_add_leftLemC_mul_re_pos hz
  rw [h, zero_re] at hre
  exact lt_irrefl 0 hre

private lemma leftLemMob_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (leftLemMob z).re := by
  have hden : 1 + (leftLemC : ℂ) * z ≠ 0 := one_add_leftLemC_mul_ne_zero hz
  refine div_re_pos_of_mul_conj_pos hden ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hre_le : z.re ≤ ‖z‖ := re_le_norm z
  have hnorm_parts : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, sq, sq]
  have hexp : ((1 - z) * starRingEnd ℂ (1 + (leftLemC : ℂ) * z)).re =
      1 - leftLemC * ‖z‖ ^ 2 + (leftLemC - 1) * z.re := by
    simp only [map_add, map_one, map_mul, conj_ofReal, mul_re, sub_re, sub_im, one_re, one_im,
      add_re, add_im, ofReal_re, ofReal_im, im_ofReal_mul, conj_re, conj_im]
    linear_combination -leftLemC * hnorm_parts
  rw [hexp]
  have h1 : 0 < (1 - ‖z‖) * (1 + leftLemC * ‖z‖) :=
    mul_pos (sub_pos.mpr hz1) (by nlinarith [leftLemC_pos, norm_nonneg z])
  nlinarith [leftLemC_lt_one]

/-- `PaperLib.Complex.leftLemniscateKernel` is complex differentiable on `Metric.ball (0 : ℂ) 1`.
-/
theorem differentiableOn_leftLemniscateKernel :
    DifferentiableOn ℂ leftLemniscateKernel (Metric.ball 0 1) := by
  have heq : Set.EqOn leftLemniscateKernel
      (fun z ↦ (Real.sqrt 2 : ℂ) - ((Real.sqrt 2 - 1 : ℝ) : ℂ) *
        _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log (leftLemMob z))) (Metric.ball 0 1) :=
    fun z _ ↦ by
      rw [leftLemniscateKernel_apply]
      rfl
  refine DifferentiableOn.congr ?_ heq
  have hmob : DifferentiableOn ℂ leftLemMob (Metric.ball 0 1) :=
    ((differentiableOn_const 1).sub differentiableOn_id).div
      ((differentiableOn_const 1).add ((differentiableOn_const _).mul differentiableOn_id))
      fun _ hz ↦ one_add_leftLemC_mul_ne_zero hz
  exact (differentiableOn_const _).sub ((differentiableOn_const _).mul
    (((hmob.clog fun _ hz ↦ mem_slitPlane_of_re_pos (leftLemMob_re_pos hz)).const_mul _).cexp))

/-- `PaperLib.Complex.leftLemniscateKernel` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_leftLemniscateKernel : Set.InjOn leftLemniscateKernel (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [leftLemniscateKernel_apply, leftLemniscateKernel_apply] at heq
  have hc_ne : ((Real.sqrt 2 - 1 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (sub_pos.mpr one_lt_sqrt_two).ne'
  have hexp : _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log (leftLemMob z₁)) =
      _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log (leftLemMob z₂)) := by
    have hsub := congrArg (fun u : ℂ ↦ (Real.sqrt 2 : ℂ) - u) heq
    simp only [sub_sub_cancel] at hsub
    exact mul_left_cancel₀ hc_ne hsub
  have h1 : leftLemMob z₁ ≠ 0 := fun h ↦ by
    have hre := leftLemMob_re_pos hz₁; rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  have h2 : leftLemMob z₂ ≠ 0 := fun h ↦ by
    have hre := leftLemMob_re_pos hz₂; rw [h, zero_re] at hre; exact lt_irrefl 0 hre
  have hsq := congrArg (· ^ 2) hexp
  rw [sq_exp_half_log h1, sq_exp_half_log h2] at hsq
  dsimp only [leftLemMob] at hsq
  rw [div_eq_div_iff (one_add_leftLemC_mul_ne_zero hz₁) (one_add_leftLemC_mul_ne_zero hz₂)] at hsq
  have hfac : ((1 + leftLemC : ℝ) : ℂ) * (z₂ - z₁) = 0 := by
    push_cast; linear_combination hsq
  have h1c : ((1 + leftLemC : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by linarith [leftLemC_pos])
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h1c)).symm

/-- `PaperLib.Complex.leftLemniscateKernel` has strictly positive real part on
`Metric.ball (0 : ℂ) 1`. -/
theorem re_pos_leftLemniscateKernel {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (leftLemniscateKernel z).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set u := _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log (leftLemMob z))
  have hm_pos : 0 < (leftLemMob z).re := leftLemMob_re_pos hz
  have hm_ne : leftLemMob z ≠ 0 := fun h ↦ by rw [h, zero_re] at hm_pos; exact lt_irrefl 0 hm_pos
  have hu_sq : u ^ 2 = leftLemMob z := sq_exp_half_log hm_ne
  have hu_re : 0 < u.re := re_pos_exp_half_log hm_pos
  have hnum : ‖1 - z‖ < 2 := calc
    ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
    _ < 1 + 1 := by rw [norm_one]; linarith
    _ = 2 := by norm_num
  have hden : (Real.sqrt 2 - 1) ^ 2 < ‖1 + (leftLemC : ℂ) * z‖ := by
    have htri : 1 - leftLemC * ‖z‖ ≤ ‖1 + (leftLemC : ℂ) * z‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-((leftLemC : ℂ) * z))
      simpa [sub_neg_eq_add, norm_real, Real.norm_of_nonneg leftLemC_pos.le] using h
    have hlt : 1 - leftLemC < 1 - leftLemC * ‖z‖ := by nlinarith [leftLemC_pos]
    linarith [one_sub_leftLemC]
  have hu_norm_sq : ‖u‖ ^ 2 < 2 / (Real.sqrt 2 - 1) ^ 2 := by
    rw [← norm_pow, hu_sq]
    dsimp only [leftLemMob]
    rw [norm_div]
    exact div_lt_div₀ hnum hden.le (by norm_num) (sq_pos_of_pos (sub_pos.mpr one_lt_sqrt_two))
  have hprod_sq : ((Real.sqrt 2 - 1) * u.re) ^ 2 < 2 := by
    have h1 : u.re ^ 2 ≤ ‖u‖ ^ 2 := by
      nlinarith [re_le_norm u, hu_re]
    calc ((Real.sqrt 2 - 1) * u.re) ^ 2 = (Real.sqrt 2 - 1) ^ 2 * u.re ^ 2 := by ring
      _ ≤ (Real.sqrt 2 - 1) ^ 2 * ‖u‖ ^ 2 := by gcongr
      _ < (Real.sqrt 2 - 1) ^ 2 * (2 / (Real.sqrt 2 - 1) ^ 2) :=
          mul_lt_mul_of_pos_left hu_norm_sq (sq_pos_of_pos (sub_pos.mpr one_lt_sqrt_two))
      _ = 2 := mul_div_cancel₀ _ (sq_pos_of_pos (sub_pos.mpr one_lt_sqrt_two)).ne'
  have hlt : (Real.sqrt 2 - 1) * u.re < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_lt_sqrt_two, hu_re]
  rw [leftLemniscateKernel_apply]
  change 0 < ((Real.sqrt 2 : ℂ) - ((Real.sqrt 2 - 1 : ℝ) : ℂ) * u).re
  rw [sub_re, ofReal_re, re_ofReal_mul]
  linarith

/-- The image of `Metric.ball (0 : ℂ) 1` under `PaperLib.Complex.leftLemniscateKernel` is
`{w : ℂ | ‖w ^ 2 - 2 * (Real.sqrt 2 : ℂ) * w + 1‖ < 1 ∧ w.re < Real.sqrt 2}`. -/
theorem image_leftLemniscateKernel_ball :
    leftLemniscateKernel '' Metric.ball 0 1 =
      {w : ℂ | ‖w ^ 2 - 2 * (Real.sqrt 2 : ℂ) * w + 1‖ < 1 ∧ w.re < Real.sqrt 2} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    set u := _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log (leftLemMob z))
    have hm_pos : 0 < (leftLemMob z).re := leftLemMob_re_pos hz
    have hm_ne : leftLemMob z ≠ 0 := fun h ↦ by rw [h, zero_re] at hm_pos; exact lt_irrefl 0 hm_pos
    have hu_sq : u ^ 2 = leftLemMob z := sq_exp_half_log hm_ne
    have hu_re : 0 < u.re := re_pos_exp_half_log hm_pos
    have hre : (leftLemniscateKernel z).re < Real.sqrt 2 := by
      rw [leftLemniscateKernel_apply]
      change ((Real.sqrt 2 : ℂ) - ((Real.sqrt 2 - 1 : ℝ) : ℂ) * u).re < Real.sqrt 2
      rw [sub_re, ofReal_re, re_ofReal_mul]
      nlinarith [sub_pos.mpr one_lt_sqrt_two]
    have hden : 1 + (leftLemC : ℂ) * z ≠ 0 := one_add_leftLemC_mul_ne_zero hz
    have hpoly : leftLemniscateKernel z ^ 2 - 2 * (Real.sqrt 2 : ℂ) * leftLemniscateKernel z + 1 =
        -((z + (leftLemC : ℂ)) / (1 + (leftLemC : ℂ) * z)) := by
      rw [leftLemniscateKernel_apply]
      change ((Real.sqrt 2 : ℂ) - ((Real.sqrt 2 - 1 : ℝ) : ℂ) * u) ^ 2 -
        2 * (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) - ((Real.sqrt 2 - 1 : ℝ) : ℂ) * u) + 1 = _
      have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have h1c : ((Real.sqrt 2 - 1 : ℝ) : ℂ) ^ 2 = ((1 - leftLemC : ℝ) : ℂ) := by
        exact_mod_cast one_sub_leftLemC.symm
      have hstep1 : ((Real.sqrt 2 : ℂ) - ((Real.sqrt 2 - 1 : ℝ) : ℂ) * u) ^ 2 -
          2 * (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) - ((Real.sqrt 2 - 1 : ℝ) : ℂ) * u) + 1 =
          ((1 - leftLemC : ℝ) : ℂ) * u ^ 2 - 1 := by
        linear_combination -hsqrt2 + u ^ 2 * h1c
      rw [hstep1, hu_sq]
      dsimp only [leftLemMob]
      push_cast
      field_simp [hden]
      ring
    have hnorm :
        ‖leftLemniscateKernel z ^ 2 - 2 * (Real.sqrt 2 : ℂ) * leftLemniscateKernel z + 1‖ < 1 := by
      rw [hpoly, norm_neg, norm_div, div_lt_one (norm_pos_iff.mpr hden)]
      have hdiff_sq : ‖1 + (leftLemC : ℂ) * z‖ ^ 2 - ‖z + (leftLemC : ℂ)‖ ^ 2 =
          (1 - leftLemC ^ 2) * (1 - ‖z‖ ^ 2) := by
        have hzp : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
          rw [← normSq_eq_norm_sq, normSq_apply, sq, sq]
        simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, one_im, ofReal_re,
          ofReal_im, re_ofReal_mul, im_ofReal_mul]
        nlinarith [hzp]
      have hpos : 0 < (1 - leftLemC ^ 2) * (1 - ‖z‖ ^ 2) :=
        mul_pos (by nlinarith [leftLemC_pos, leftLemC_lt_one])
          (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z])
      nlinarith [norm_nonneg (1 + (leftLemC : ℂ) * z), norm_nonneg (z + (leftLemC : ℂ))]
    exact ⟨hnorm, hre⟩
  · rintro ⟨hw_norm, hw_re⟩
    let u : ℂ := ((Real.sqrt 2 : ℂ) - w) / ((Real.sqrt 2 - 1 : ℝ) : ℂ)
    let t : ℂ := u ^ 2
    have hu_re : 0 < u.re := by
      dsimp only [u]
      rw [div_ofReal_re, sub_re, ofReal_re]
      exact div_pos (sub_pos.mpr hw_re) (sub_pos.mpr one_lt_sqrt_two)
    have hpoly_t : ((1 - leftLemC : ℝ) : ℂ) * t - 1 = w ^ 2 - 2 * (Real.sqrt 2 : ℂ) * w + 1 := by
      dsimp only [t, u]
      have h1c : ((1 - leftLemC : ℝ) : ℂ) = ((Real.sqrt 2 - 1 : ℝ) : ℂ) ^ 2 := by
        exact_mod_cast one_sub_leftLemC
      have hc_ne : ((Real.sqrt 2 - 1 : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (sub_pos.mpr one_lt_sqrt_two).ne'
      have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      rw [h1c, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hc_ne)]
      linear_combination hsqrt2
    have ht_norm : ‖((1 - leftLemC : ℝ) : ℂ) * t - 1‖ < 1 := by rwa [hpoly_t]
    have ht_re : 0 < t.re := by
      have h := TauCeti.re_pos_of_norm_sub_one_lt_one ht_norm
      rw [re_ofReal_mul] at h
      exact (mul_pos_iff_of_pos_left (by linarith [leftLemC_lt_one])).mp h
    have hexp : _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log t) = u :=
      exp_half_log_eq_of_sq_eq_of_re_pos ht_re rfl hu_re
    let z : ℂ := (1 - t) / (1 + (leftLemC : ℂ) * t)
    have hden_re : 0 < (1 + (leftLemC : ℂ) * t).re := by
      rw [add_re, one_re, re_ofReal_mul]
      nlinarith [leftLemC_pos, ht_re]
    have hden_ne : 1 + (leftLemC : ℂ) * t ≠ 0 := fun h ↦ by
      rw [h, zero_re] at hden_re; exact lt_irrefl 0 hden_re
    have hdiff_sq : ‖1 + (leftLemC : ℂ) * t‖ ^ 2 - ‖1 - t‖ ^ 2 =
        ((1 + leftLemC) / (1 - leftLemC)) * (1 - ‖((1 - leftLemC : ℝ) : ℂ) * t - 1‖ ^ 2) := by
      have h1c : 1 - leftLemC ≠ 0 := (sub_pos.mpr leftLemC_lt_one).ne'
      rw [← normSq_eq_norm_sq, normSq_apply, ← normSq_eq_norm_sq, normSq_apply,
        ← normSq_eq_norm_sq, normSq_apply]
      simp only [add_re, sub_re, one_re, add_im, sub_im, one_im, re_ofReal_mul, im_ofReal_mul]
      field_simp [h1c]
      ring
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      dsimp only [z]
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
      have hrhs : 0 < ((1 + leftLemC) / (1 - leftLemC)) *
          (1 - ‖((1 - leftLemC : ℝ) : ℂ) * t - 1‖ ^ 2) :=
        mul_pos (div_pos (by linarith [leftLemC_pos]) (sub_pos.mpr leftLemC_lt_one))
          (by nlinarith [norm_nonneg (((1 - leftLemC : ℝ) : ℂ) * t - 1)])
      nlinarith [norm_nonneg (1 + (leftLemC : ℂ) * t), norm_nonneg (1 - t)]
    refine ⟨z, hz_ball, ?_⟩
    have hmob : (1 - z) / (1 + ((2 * (Real.sqrt 2 - 1) : ℝ) : ℂ) * z) = t := by
      change (1 - z) / (1 + (leftLemC : ℂ) * z) = t
      have h1cz : 1 + (leftLemC : ℂ) * z ≠ 0 := one_add_leftLemC_mul_ne_zero hz_ball
      have hden_ne' : 1 + t * (leftLemC : ℂ) ≠ 0 := by rwa [mul_comm]
      dsimp only [z] at h1cz ⊢
      rw [div_eq_iff h1cz]
      field_simp [hden_ne, hden_ne']
      ring
    rw [leftLemniscateKernel_apply, hmob, hexp]
    have hc_ne : ((Real.sqrt 2 - 1 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (sub_pos.mpr one_lt_sqrt_two).ne'
    dsimp only [u]
    field_simp [hc_ne]
    ring

/-- **Disc containment criterion for `PaperLib.Complex.leftLemniscateKernel`.** If `1 ≤ a`,
`a < Real.sqrt 2`, `x := 1 - (Real.sqrt 2 - a) ^ 2`, `R ≤ Real.sqrt (Real.sqrt x - x)`, and
`‖w - (a : ℂ)‖ < R`, then `w ∈ leftLemniscateKernel '' Metric.ball 0 1`. -/
theorem mem_image_leftLemniscateKernel_of_norm_sub_lt {a R : ℝ} (ha1 : 1 ≤ a)
    (ha2 : a < Real.sqrt 2)
    (hR : R ≤ Real.sqrt (Real.sqrt (1 - (Real.sqrt 2 - a) ^ 2) - (1 - (Real.sqrt 2 - a) ^ 2)))
    {w : ℂ} (hw : ‖w - (a : ℂ)‖ < R) : w ∈ leftLemniscateKernel '' Metric.ball 0 1 := by
  rw [image_leftLemniscateKernel_ball]
  let δ : ℝ := Real.sqrt 2 - a
  let x : ℝ := 1 - δ ^ 2
  let s : ℝ := w.re - a
  let ρ : ℝ := ‖w - (a : ℂ)‖
  have _hδ_pos : 0 < δ := sub_pos.mpr ha2
  have hδ_lt_one : δ < 1 := by
    dsimp only [δ]
    linarith [sqrt_two_lt_two]
  have hx_pos : 0 < x := by dsimp only [x]; nlinarith
  have hx_lt_one : x < 1 := by dsimp only [x]; nlinarith
  have hsqrt_x_lt_one : Real.sqrt x < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hx_pos.le hx_lt_one
  have hsqrt_x_gt_x : x < Real.sqrt x := by
    conv_lhs => rw [← Real.sqrt_sq hx_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith)
  have hρ_sq_lt : ρ ^ 2 < Real.sqrt x - x := by
    have hρ2 : ρ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (w - (a : ℂ))]
    have hR2 : R ^ 2 ≤ Real.sqrt x - x := by
      have hR_nonneg : 0 ≤ R := (norm_nonneg _).trans_lt hw |>.le
      calc R ^ 2 ≤ (Real.sqrt (Real.sqrt x - x)) ^ 2 := by gcongr
        _ = Real.sqrt x - x := Real.sq_sqrt (sub_nonneg.mpr hsqrt_x_gt_x.le)
    exact hρ2.trans_le hR2
  have hx_add_sq_lt : (x + ρ ^ 2) ^ 2 < x := by
    have _h1 : x + ρ ^ 2 < Real.sqrt x := by linarith
    have h2 : (x + ρ ^ 2) ^ 2 < Real.sqrt x ^ 2 := by nlinarith [sq_nonneg ρ]
    rwa [Real.sq_sqrt hx_pos.le] at h2
  have hρ_sq_eq : ρ ^ 2 = s ^ 2 + w.im ^ 2 := by
    dsimp only [ρ, s]
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    ring
  have hid : x * (1 - ‖w ^ 2 - 2 * (Real.sqrt 2 : ℂ) * w + 1‖ ^ 2) =
      x - (x + ρ ^ 2) ^ 2 + (2 * x * s - δ * (x - ρ ^ 2)) ^ 2 := by
    have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hrew : w ^ 2 - 2 * (Real.sqrt 2 : ℂ) * w + 1 = (w - (Real.sqrt 2 : ℂ)) ^ 2 - 1 := by
      linear_combination -hsqrt2
    have hparts : ‖(w - (Real.sqrt 2 : ℂ)) ^ 2 - 1‖ ^ 2 =
        ((s - δ) ^ 2 - w.im ^ 2 - 1) ^ 2 + 4 * (s - δ) ^ 2 * w.im ^ 2 := by
      have hre : (w - (Real.sqrt 2 : ℂ)).re = s - δ := by
        dsimp only [s, δ]; rw [sub_re, ofReal_re]; ring
      have him : (w - (Real.sqrt 2 : ℂ)).im = w.im := by rw [sub_im, ofReal_im, sub_zero]
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp only [sub_re, sub_im, one_re, one_im, sub_zero, sq, mul_re, mul_im, hre, him]
      ring
    rw [hrew, hparts, hρ_sq_eq]
    dsimp only [x]
    ring
  have hnorm : ‖w ^ 2 - 2 * (Real.sqrt 2 : ℂ) * w + 1‖ < 1 := by
    have hrhs_pos : 0 < x * (1 - ‖w ^ 2 - 2 * (Real.sqrt 2 : ℂ) * w + 1‖ ^ 2) := by
      rw [hid]
      nlinarith [sq_nonneg (2 * x * s - δ * (x - ρ ^ 2))]
    have h1_sub_pos : 0 < 1 - ‖w ^ 2 - 2 * (Real.sqrt 2 : ℂ) * w + 1‖ ^ 2 :=
      (mul_pos_iff_of_pos_left hx_pos).mp hrhs_pos
    nlinarith [norm_nonneg (w ^ 2 - 2 * (Real.sqrt 2 : ℂ) * w + 1)]
  have hre : w.re < Real.sqrt 2 := by
    have hR_lt_δ : R < δ := by
      have hR_nonneg : 0 ≤ R := (norm_nonneg _).trans_lt hw |>.le
      have hsq : R ^ 2 < δ ^ 2 := calc
        R ^ 2 ≤ Real.sqrt x - x := by
          calc R ^ 2 ≤ (Real.sqrt (Real.sqrt x - x)) ^ 2 := by gcongr
            _ = Real.sqrt x - x := Real.sq_sqrt (sub_nonneg.mpr hsqrt_x_gt_x.le)
        _ < 1 - x := by linarith
        _ = δ ^ 2 := by dsimp only [x]; ring
      nlinarith
    have hle : w.re - a ≤ ρ := by
      simpa using _root_.Complex.re_le_norm (w - (a : ℂ))
    dsimp only [δ] at hR_lt_δ
    linarith
  exact ⟨hnorm, hre⟩

/-- Open disc containment `Metric.ball (a : ℂ) R ⊆ leftLemniscateKernel '' Metric.ball 0 1` for
`1 ≤ a`, `a < Real.sqrt 2`, and `R ≤ Real.sqrt (Real.sqrt x - x)` with
`x = 1 - (Real.sqrt 2 - a) ^ 2`. -/
theorem ball_subset_image_leftLemniscateKernel {a R : ℝ} (ha1 : 1 ≤ a) (ha2 : a < Real.sqrt 2)
    (hR : R ≤ Real.sqrt (Real.sqrt (1 - (Real.sqrt 2 - a) ^ 2) - (1 - (Real.sqrt 2 - a) ^ 2))) :
    Metric.ball (a : ℂ) R ⊆ leftLemniscateKernel '' Metric.ball 0 1 :=
  fun _ hw ↦ mem_image_leftLemniscateKernel_of_norm_sub_lt ha1 ha2 hR (mem_ball_iff_norm.mp hw)

/-- Subdisc `PaperLib.Complex.IsMaMindaStarlikeOnBall leftLemniscateKernel` sufficiency from a
real-disc bound on `Complex.logDerivNormalized f`. -/
theorem isMaMindaStarlikeOnBall_leftLemniscateKernel_of_forall {a R r : ℝ} {f : ℂ → ℂ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsNormalizedAnalytic f)
    (hne : ∀ w ∈ Metric.ball (0 : ℂ) r, dslope f 0 w ≠ 0) (ha1 : 1 ≤ a) (ha2 : a < Real.sqrt 2)
    (hR : R ≤ Real.sqrt (Real.sqrt (1 - (Real.sqrt 2 - a) ^ 2) - (1 - (Real.sqrt 2 - a) ^ 2)))
    (hbound : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖logDerivNormalized f w - (a : ℂ)‖ < R) :
    IsMaMindaStarlikeOnBall leftLemniscateKernel r f :=
  isMaMindaStarlikeOnBall_of_forall_mem_image differentiableOn_leftLemniscateKernel
    injOn_leftLemniscateKernel leftLemniscateKernel_zero hr0 hr1 hf hne
    fun w hw ↦ mem_image_leftLemniscateKernel_of_norm_sub_lt ha1 ha2 hR (hbound w hw)

end LeftLemniscateKernel

/-! ### 7. Nephroid kernel `nephroidKernel` -/

section NephroidKernel

/-- `PaperLib.Complex.nephroidKernel` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_nephroidKernel : DifferentiableOn ℂ nephroidKernel (Metric.ball 0 1) := by
  rw [nephroidKernel_def]
  exact ((differentiableOn_const 1).add differentiableOn_id).sub
    ((differentiableOn_id.pow 3).div_const 3)

/-- `PaperLib.Complex.nephroidKernel` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_nephroidKernel : Set.InjOn nephroidKernel (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [nephroidKernel_apply, nephroidKernel_apply] at heq
  have hfac : (z₁ - z₂) * (3 - (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2)) = 0 := by linear_combination 3 * heq
  rcases mul_eq_zero.mp hfac with hsub | hquad
  · exact sub_eq_zero.mp hsub
  · exfalso
    have h3 : z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 = 3 := (sub_eq_zero.mp hquad).symm
    have hz1 : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
    have hz2 : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
    have hnorm : (3 : ℝ) < 3 := calc
      (3 : ℝ) = ‖(3 : ℂ)‖ := by rw [_root_.Complex.norm_ofNat]
      _ = ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2‖ := by rw [← h3]
      _ ≤ ‖z₁ ^ 2 + z₁ * z₂‖ + ‖z₂ ^ 2‖ := norm_add_le _ _
      _ ≤ ‖z₁ ^ 2‖ + ‖z₁ * z₂‖ + ‖z₂ ^ 2‖ := by gcongr; exact norm_add_le _ _
      _ = ‖z₁‖ ^ 2 + ‖z₁‖ * ‖z₂‖ + ‖z₂‖ ^ 2 := by rw [norm_pow, norm_mul, norm_pow]
      _ < 1 + 1 + 1 := by nlinarith [norm_nonneg z₁, norm_nonneg z₂]
      _ = 3 := by norm_num
    exact lt_irrefl 3 hnorm

/-- `PaperLib.Complex.nephroidKernel` has strictly positive real part on `Metric.ball (0 : ℂ) 1`.
-/
theorem re_pos_nephroidKernel {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (nephroidKernel z).re := by
  have hz_sq : z.re ^ 2 + z.im ^ 2 < 1 := ball_re_sq_add_im_sq_lt_one hz
  have hre : (nephroidKernel z).re = (3 + 3 * z.re - z.re ^ 3 + 3 * z.re * z.im ^ 2) / 3 := by
    rw [nephroidKernel_apply, sub_re, add_re, one_re,
      show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, div_ofReal_re,
      show z ^ 3 = z * z * z by ring, mul_re, mul_re, mul_im]
    ring
  rw [hre]
  refine div_pos ?_ (by norm_num)
  by_cases hx : 0 ≤ z.re
  · have hx1 : z.re < 1 := by nlinarith [sq_nonneg z.im]
    nlinarith [mul_nonneg hx (sq_nonneg z.im)]
  · have hx1 : z.re < Real.sqrt 2 := (not_le.mp hx).le.trans_lt (by linarith [one_lt_sqrt_two])
    have hlow : 3 + 6 * z.re - 4 * z.re ^ 3 < 3 + 3 * z.re - z.re ^ 3 + 3 * z.re * z.im ^ 2 := by
      nlinarith [mul_lt_mul_of_neg_left (show z.im ^ 2 < 1 - z.re ^ 2 by linarith) (not_le.mp hx)]
    have hid : 3 + 6 * z.re - 4 * z.re ^ 3 =
        (3 - 2 * Real.sqrt 2) + 2 * (Real.sqrt 2 - z.re) * (Real.sqrt 2 * z.re + 1) ^ 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h1 : (Real.sqrt 2 * z.re + 1) ^ 2 = 2 * z.re ^ 2 + 2 * Real.sqrt 2 * z.re + 1 := by
        linear_combination z.re ^ 2 * hs2
      rw [h1]
      linear_combination -4 * z.re * hs2
    have hpos : 0 < 3 - 2 * Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_lt_sqrt_two]
    linarith [hid, mul_nonneg (by linarith : 0 ≤ 2 * (Real.sqrt 2 - z.re))
      (sq_nonneg (Real.sqrt 2 * z.re + 1))]

/-- Centered-at-`1` disc containment for `PaperLib.Complex.nephroidKernel`: if `‖w - 1‖ < 2 / 3`,
then `w ∈ nephroidKernel '' Metric.ball 0 1`. -/
theorem mem_image_nephroidKernel_of_norm_sub_one_lt {w : ℂ} (hw : ‖w - 1‖ < 2 / 3) :
    w ∈ nephroidKernel '' Metric.ball 0 1 := by
  have hlim : Tendsto (fun r : ℝ ↦ r - r ^ 3 / 3) (𝓝 1) (𝓝 (2 / 3)) := by
    convert (by fun_prop : Continuous fun r : ℝ ↦ r - r ^ 3 / 3).tendsto 1
    norm_num
  have hIoo : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 ∧ ‖w - 1‖ < r - r ^ 3 / 3 :=
    hIoo.and (nhdsWithin_le_nhds (hlim.eventually (lt_mem_nhds hw)))
  obtain ⟨r, ⟨hr0, hr1⟩, hwr⟩ := hev.exists
  let T : ℂ → ℂ := fun z ↦ (w - 1) + z ^ 3 / 3
  let s : Set ℂ := Metric.closedBall 0 r
  have hsf : Set.MapsTo T s s := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz ⊢
    calc ‖(w - 1) + z ^ 3 / 3‖ ≤ ‖w - 1‖ + ‖z ^ 3 / 3‖ := norm_add_le _ _
      _ = ‖w - 1‖ + ‖z‖ ^ 3 / 3 := by rw [norm_div, norm_pow, _root_.Complex.norm_ofNat]
      _ ≤ (r - r ^ 3 / 3) + r ^ 3 / 3 := by gcongr
      _ = r := by ring
  let K : NNReal := ⟨r ^ 2, sq_nonneg r⟩
  have hLip : LipschitzWith K (hsf.restrict T s s) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    have hz1 : ‖(z₁ : ℂ)‖ ≤ r := mem_closedBall_zero_iff.mp z₁.property
    have hz2 : ‖(z₂ : ℂ)‖ ≤ r := mem_closedBall_zero_iff.mp z₂.property
    rw [Subtype.dist_eq, _root_.Complex.dist_eq, Subtype.dist_eq, _root_.Complex.dist_eq]
    change ‖T z₁ - T z₂‖ ≤ r ^ 2 * ‖(z₁ : ℂ) - z₂‖
    have hdiff : T z₁ - T z₂ = ((z₁ : ℂ) - z₂) * ((z₁ : ℂ) ^ 2 + z₁ * z₂ + z₂ ^ 2) / 3 := by
      dsimp only [T]; ring
    rw [hdiff, norm_div, norm_mul, _root_.Complex.norm_ofNat, mul_div_assoc]
    have hquad : ‖(z₁ : ℂ) ^ 2 + z₁ * z₂ + z₂ ^ 2‖ / 3 ≤ r ^ 2 := by
      have htri : ‖(z₁ : ℂ) ^ 2 + z₁ * z₂ + z₂ ^ 2‖ ≤
          ‖(z₁ : ℂ)‖ ^ 2 + ‖(z₁ : ℂ)‖ * ‖(z₂ : ℂ)‖ + ‖(z₂ : ℂ)‖ ^ 2 := by
        calc ‖(z₁ : ℂ) ^ 2 + z₁ * z₂ + z₂ ^ 2‖ ≤ ‖(z₁ : ℂ) ^ 2 + z₁ * z₂‖ + ‖(z₂ : ℂ) ^ 2‖ :=
              norm_add_le _ _
          _ ≤ ‖(z₁ : ℂ) ^ 2‖ + ‖(z₁ : ℂ) * z₂‖ + ‖(z₂ : ℂ) ^ 2‖ := by
              gcongr; exact norm_add_le _ _
          _ = ‖(z₁ : ℂ)‖ ^ 2 + ‖(z₁ : ℂ)‖ * ‖(z₂ : ℂ)‖ + ‖(z₂ : ℂ)‖ ^ 2 := by
              rw [norm_pow, norm_mul, norm_pow]
      nlinarith [norm_nonneg (z₁ : ℂ), norm_nonneg (z₂ : ℂ)]
    calc ‖(z₁ : ℂ) - z₂‖ * (‖(z₁ : ℂ) ^ 2 + z₁ * z₂ + z₂ ^ 2‖ / 3)
        ≤ ‖(z₁ : ℂ) - z₂‖ * r ^ 2 := mul_le_mul_of_nonneg_left hquad (norm_nonneg _)
      _ = r ^ 2 * ‖(z₁ : ℂ) - z₂‖ := mul_comm _ _
  have hcw : ContractingWith K (hsf.restrict T s s) := ⟨show r ^ 2 < 1 by nlinarith, hLip⟩
  obtain ⟨z, hz_s, hz_fix, -, -⟩ := hcw.exists_fixedPoint' isClosed_closedBall.isComplete hsf
    (mem_closedBall_self hr0.le) (edist_ne_top 0 (T 0))
  refine ⟨z, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz_s).trans_lt hr1), ?_⟩
  rw [nephroidKernel_apply]
  change (w - 1) + z ^ 3 / 3 = z at hz_fix
  linear_combination -hz_fix

/-- **Disc containment criterion for `PaperLib.Complex.nephroidKernel`.** If `1 ≤ a`,
`R ≤ 5 / 3 - a`, and `‖w - (a : ℂ)‖ < R`, then `w ∈ nephroidKernel '' Metric.ball 0 1`. -/
theorem mem_image_nephroidKernel_of_norm_sub_lt {a R : ℝ} (ha : 1 ≤ a) (hR : R ≤ 5 / 3 - a)
    {w : ℂ} (hw : ‖w - (a : ℂ)‖ < R) : w ∈ nephroidKernel '' Metric.ball 0 1 := by
  have hw1 : ‖w - 1‖ < 2 / 3 := by
    calc ‖w - 1‖ ≤ ‖w - (a : ℂ)‖ + ‖(a : ℂ) - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < R + (a - 1) := by rw [norm_sub_one_of_one_le ha]; linarith
      _ ≤ 2 / 3 := by linarith
  exact mem_image_nephroidKernel_of_norm_sub_one_lt hw1

/-- Open disc containment `Metric.ball (a : ℂ) R ⊆ nephroidKernel '' Metric.ball 0 1` for
`1 ≤ a` and `R ≤ 5 / 3 - a`. -/
theorem ball_subset_image_nephroidKernel {a R : ℝ} (ha : 1 ≤ a) (hR : R ≤ 5 / 3 - a) :
    Metric.ball (a : ℂ) R ⊆ nephroidKernel '' Metric.ball 0 1 :=
  fun _ hw ↦ mem_image_nephroidKernel_of_norm_sub_lt ha hR (mem_ball_iff_norm.mp hw)

/-- Subdisc `PaperLib.Complex.IsMaMindaStarlikeOnBall nephroidKernel` sufficiency from a real-disc
bound on `Complex.logDerivNormalized f`. -/
theorem isMaMindaStarlikeOnBall_nephroidKernel_of_forall {a R r : ℝ} {f : ℂ → ℂ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hf : IsNormalizedAnalytic f)
    (hne : ∀ w ∈ Metric.ball (0 : ℂ) r, dslope f 0 w ≠ 0) (ha : 1 ≤ a) (hR : R ≤ 5 / 3 - a)
    (hbound : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖logDerivNormalized f w - (a : ℂ)‖ < R) :
    IsMaMindaStarlikeOnBall nephroidKernel r f :=
  isMaMindaStarlikeOnBall_of_forall_mem_image differentiableOn_nephroidKernel injOn_nephroidKernel
    nephroidKernel_zero hr0 hr1 hf hne
    fun w hw ↦ mem_image_nephroidKernel_of_norm_sub_lt ha hR (hbound w hw)

end NephroidKernel

end PaperLib.Complex
