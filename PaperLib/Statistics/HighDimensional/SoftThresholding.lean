module

public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Statistics.HighDimensional.SubgaussianProcess

/-!
# Soft Thresholding, Proximal Variational Optimality, and Sub-Gaussian Sequence Shrinkage

This module develops the scalar and coordinatewise Euclidean soft-thresholding operators of Donoho
and Johnstone, their regularity and firm non-expansiveness, their exact quadratic strong-convexity
gap and unique optimality for the $\ell_1$-penalized proximal objective, the pointwise ideal
adaptation and signed support-recovery bounds under bounded noise, and the non-asymptotic
high-probability oracle inequality for sparse signals in the sub-Gaussian sequence model.

## Main declarations

- `Real.softThreshold`, `EuclideanSpace.softThreshold`: scalar and coordinatewise Euclidean
  soft-thresholding operators $S_\lambda(x) = \max(x - \lambda, 0) - \max(-x - \lambda, 0)$.
- `Real.softThreshold_eq_zero_iff`, `Real.abs_softThreshold`, `Real.abs_softThreshold_sub_self_le`,
  `Real.firmly_nonexpansive_softThreshold`,
  `EuclideanSpace.norm_softThreshold_sub_sq_add_residual_sq_le`:
  deadzone characterization, $\lambda$-shrinkage bound, and scalar and Euclidean firm
  non-expansiveness and $1$-Lipschitz continuity.
- `Real.proximal_gap_softThreshold`, `Real.proximal_le_forall_iff_eq_softThreshold`,
  `EuclideanSpace.proximal_gap_softThreshold`,
  `EuclideanSpace.proximal_le_forall_iff_eq_softThreshold`: quadratic strong-convexity gap and
  unique global optimality of soft thresholding for the $\ell_1$-penalized proximal variational
  problem on $\mathbb{R}$ and `EuclideanSpace ℝ J`.
- `Real.abs_softThreshold_add_sub_le_min`, `Real.sq_softThreshold_add_sub_le_min`,
  `Real.softThreshold_add_eq_zero_of_eq_zero`, `Real.mul_softThreshold_add_pos_of_two_mul_lt_abs`:
  Donoho–Johnstone pointwise ideal-adaptation, zero-preservation, and signed support-recovery
  lemmas under $|w| \le \lambda$.
- `ProbabilityTheory.sequenceShrinkageThreshold`,
  `ProbabilityTheory.measureReal_forall_abs_le_sequenceShrinkageThreshold`,
  `ProbabilityTheory.subgaussian_sequence_shrinkage_oracle`: universal logarithmic threshold
  $\lambda = \sqrt{2 \sigma^2 (\log(2 |J|) + \delta)}$, high-probability noise-event bound
  $1 - \exp(-\delta) \le \mu.\mathrm{real}\{\omega \mid \forall j, |w_j(\omega)| \le \lambda\}$,
  and simultaneous oracle adaptation, $8 \sigma^2 |S| (\log(2 |J|) + \delta)$ sparsity rate,
  false-positive exclusion, and exact signed support recovery.

## References

* Anqi Dong, Amirhossein Taghvaei, Tryphon T. Georgiou, *Lasso formulation of the shortest path
  problem*, arXiv:2005.09152 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ProbabilityTheory

/-! ### 1. Scalar soft thresholding: piecewise geometry, firm non-expansiveness, and proximal gap -/

namespace Real

/-- Scalar soft-thresholding operator $S_\lambda(x) = \max(x - \lambda, 0) - \max(-x - \lambda, 0)$
for threshold $\lambda \in \mathbb{R}$ and input $x \in \mathbb{R}$. -/
def softThreshold (lam x : ℝ) : ℝ :=
  max (x - lam) 0 - max (-x - lam) 0

/-- Definitional equality for `Real.softThreshold`. -/
lemma softThreshold_def (lam x : ℝ) :
    softThreshold lam x = max (x - lam) 0 - max (-x - lam) 0 := rfl

/-- At threshold $\lambda = 0$, scalar soft thresholding is the identity on $\mathbb{R}$. -/
@[simp, grind =]
lemma softThreshold_zero_left (x : ℝ) : softThreshold 0 x = x := by
  rw [softThreshold_def, sub_zero, sub_zero]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right hx, max_eq_left (by linarith), zero_sub, neg_neg]

/-- Scalar soft thresholding is odd in its input $x$ for every $\lambda \in \mathbb{R}$. -/
@[simp, grind =]
lemma softThreshold_neg (lam x : ℝ) : softThreshold lam (-x) = -softThreshold lam x := by
  rw [softThreshold_def, softThreshold_def, neg_neg, neg_sub]

/-- For nonnegative threshold $0 \le \lambda$, soft thresholding maps $0$ to $0$. -/
lemma softThreshold_zero_right_of_nonneg {lam : ℝ} (hlam : 0 ≤ lam) :
    softThreshold lam 0 = 0 := by
  rw [softThreshold_def, zero_sub, neg_zero, zero_sub, max_eq_right (by linarith), sub_self]

/-- Upper active branch: for $0 \le \lambda \le x$, $S_\lambda(x) = x - \lambda$. -/
theorem softThreshold_of_ge {lam x : ℝ} (hlam : 0 ≤ lam) (hx : lam ≤ x) :
    softThreshold lam x = x - lam := by
  rw [softThreshold_def, max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]

/-- Deadzone branch: whenever $|x| \le \lambda$, $S_\lambda(x) = 0$. -/
theorem softThreshold_of_abs_le {lam x : ℝ} (hx : |x| ≤ lam) :
    softThreshold lam x = 0 := by
  have h1 : x ≤ lam := (le_abs_self x).trans hx
  have h2 : -x ≤ lam := (neg_le_abs x).trans hx
  rw [softThreshold_def, max_eq_right (by linarith), max_eq_right (by linarith), sub_self]

/-- Lower active branch: for $0 \le \lambda$ and $x \le -\lambda$, $S_\lambda(x) = x + \lambda$. -/
theorem softThreshold_of_le_neg {lam x : ℝ} (hlam : 0 ≤ lam) (hx : x ≤ -lam) :
    softThreshold lam x = x + lam := by
  rw [softThreshold_def, max_eq_right (by linarith), max_eq_left (by linarith)]
  ring

/-- For $0 \le \lambda$, scalar soft thresholding is strictly positive iff $\lambda < x$. -/
theorem softThreshold_pos_iff {lam x : ℝ} (hlam : 0 ≤ lam) :
    0 < softThreshold lam x ↔ lam < x := by
  constructor
  · intro hpos
    by_contra hle
    push Not at hle
    rcases le_or_gt (-lam) x with hlow | hlow
    · have habs : |x| ≤ lam := abs_le.mpr ⟨hlow, hle⟩
      rw [softThreshold_of_abs_le habs] at hpos
      exact lt_irrefl 0 hpos
    · rw [softThreshold_of_le_neg hlam hlow.le] at hpos
      linarith
  · intro hlt
    rw [softThreshold_of_ge hlam hlt.le]
    linarith

/-- For $0 \le \lambda$, scalar soft thresholding is strictly negative iff $x < -\lambda$. -/
theorem softThreshold_neg_iff {lam x : ℝ} (hlam : 0 ≤ lam) :
    softThreshold lam x < 0 ↔ x < -lam := by
  have h := softThreshold_pos_iff (x := -x) hlam
  rw [softThreshold_neg] at h
  constructor
  · intro hlt
    have hpos : 0 < -softThreshold lam x := neg_pos.mpr hlt
    have hlt' : lam < -x := h.mp hpos
    linarith
  · intro hlt
    have hlt' : lam < -x := by linarith
    have hpos : 0 < -softThreshold lam x := h.mpr hlt'
    linarith

/-- Exact deadzone characterization: for $0 \le \lambda$, $S_\lambda(x) = 0$ iff
$|x| \le \lambda$. -/
theorem softThreshold_eq_zero_iff {lam x : ℝ} (hlam : 0 ≤ lam) :
    softThreshold lam x = 0 ↔ |x| ≤ lam := by
  refine ⟨fun h0 ↦ ?_, softThreshold_of_abs_le⟩
  by_contra hgt
  push Not at hgt
  rcases lt_abs.mp hgt with hx | hx
  · have hpos : 0 < softThreshold lam x := (softThreshold_pos_iff hlam).mpr hx
    linarith
  · have hneg : softThreshold lam x < 0 := (softThreshold_neg_iff hlam).mpr (by linarith)
    linarith

/-- Magnitude formula $|S_\lambda(x)| = \max(|x| - \lambda, 0)$ for $0 \le \lambda$. -/
theorem abs_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    |softThreshold lam x| = max (|x| - lam) 0 := by
  rcases le_or_gt |x| lam with habs | habs
  · rw [softThreshold_of_abs_le habs, abs_zero, max_eq_right (by linarith)]
  · rcases lt_abs.mp habs with hx | hx
    · have hx0 : 0 ≤ x := by linarith
      rw [softThreshold_of_ge hlam hx.le, abs_of_nonneg (by linarith), abs_of_nonneg hx0,
        max_eq_left (by linarith)]
    · have hx0 : x ≤ 0 := by linarith
      rw [softThreshold_of_le_neg hlam (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos hx0, max_eq_left (by linarith)]
      ring

/-- Bounded perturbation: for $0 \le \lambda$, $|S_\lambda(x) - x| \le \lambda$. -/
theorem abs_softThreshold_sub_self_le {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    |softThreshold lam x - x| ≤ lam := by
  rcases le_or_gt |x| lam with habs | habs
  · rw [softThreshold_of_abs_le habs, zero_sub, abs_neg]
    exact habs
  · rcases lt_abs.mp habs with hx | hx
    · rw [softThreshold_of_ge hlam hx.le, sub_sub_cancel_left, abs_neg, abs_of_nonneg hlam]
    · rw [softThreshold_of_le_neg hlam (by linarith), add_sub_cancel_left, abs_of_nonneg hlam]

/-- Shrinkage toward the origin: for $0 \le \lambda$, $|S_\lambda(x)| \le |x|$. -/
theorem abs_softThreshold_le_abs {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    |softThreshold lam x| ≤ |x| := by
  rw [abs_softThreshold hlam]
  exact max_le (sub_le_self |x| hlam) (abs_nonneg x)

/-- Residual clamping identity: for $0 \le \lambda$, $x - S_\lambda(x) = \min(\max(x, -\lambda),
\lambda)$ is the Euclidean projection onto $[-\lambda, \lambda]$. -/
theorem sub_softThreshold_eq_min_max {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    x - softThreshold lam x = min (max x (-lam)) lam := by
  rcases le_or_gt |x| lam with habs | habs
  · obtain ⟨hlow, hhigh⟩ := abs_le.mp habs
    rw [softThreshold_of_abs_le habs, sub_zero, max_eq_left hlow, min_eq_left hhigh]
  · rcases lt_abs.mp habs with hx | hx
    · rw [softThreshold_of_ge hlam hx.le, sub_sub_cancel, max_eq_left (by linarith),
        min_eq_right hx.le]
    · have hle : x ≤ -lam := by linarith
      rw [softThreshold_of_le_neg hlam hle, max_eq_right hle, min_eq_left (by linarith)]
      ring

/-- Scalar soft thresholding $x \mapsto S_\lambda(x)$ is monotone nondecreasing on $\mathbb{R}$
for every $\lambda \in \mathbb{R}$. -/
theorem monotone_softThreshold (lam : ℝ) : Monotone (softThreshold lam) := by
  intro x y hxy
  rw [softThreshold_def, softThreshold_def]
  have h1 : max (x - lam) 0 ≤ max (y - lam) 0 :=
    max_le_max_right 0 (sub_le_sub_right hxy lam)
  have h2 : max (-y - lam) 0 ≤ max (-x - lam) 0 :=
    max_le_max_right 0 (sub_le_sub_right (neg_le_neg hxy) lam)
  linarith

/-- For $0 \le \lambda$, the residual map $x \mapsto x - S_\lambda(x)$ is monotone nondecreasing
on $\mathbb{R}$. -/
theorem monotone_sub_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) :
    Monotone (fun x ↦ x - softThreshold lam x) := by
  intro x y hxy
  dsimp only
  rw [sub_softThreshold_eq_min_max hlam x, sub_softThreshold_eq_min_max hlam y]
  exact min_le_min_right lam (max_le_max_right (-lam) hxy)

/-- Scalar firm non-expansiveness of soft thresholding: for $0 \le \lambda$ and all
$x, y \in \mathbb{R}$,
$(S_\lambda(x) - S_\lambda(y))^2 + ((x - S_\lambda(x)) - (y - S_\lambda(y)))^2 \le (x - y)^2$. -/
theorem firmly_nonexpansive_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) (x y : ℝ) :
    (softThreshold lam x - softThreshold lam y) ^ 2 +
        ((x - softThreshold lam x) - (y - softThreshold lam y)) ^ 2 ≤
      (x - y) ^ 2 := by
  have hcross :
      0 ≤ (softThreshold lam x - softThreshold lam y) *
        ((x - softThreshold lam x) - (y - softThreshold lam y)) := by
    rcases le_total y x with hxy | hxy
    · exact mul_nonneg (sub_nonneg.mpr (monotone_softThreshold lam hxy))
        (sub_nonneg.mpr (monotone_sub_softThreshold hlam hxy))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (monotone_softThreshold lam hxy))
        (sub_nonpos.mpr (monotone_sub_softThreshold hlam hxy))
  have hid :
      (x - y) ^ 2 =
        (softThreshold lam x - softThreshold lam y) ^ 2 +
          ((x - softThreshold lam x) - (y - softThreshold lam y)) ^ 2 +
          2 * ((softThreshold lam x - softThreshold lam y) *
            ((x - softThreshold lam x) - (y - softThreshold lam y))) := by
    ring
  linarith

/-- Non-expansiveness ($1$-Lipschitz bound) of scalar soft thresholding for $0 \le \lambda$. -/
theorem abs_softThreshold_sub_softThreshold_le {lam : ℝ} (hlam : 0 ≤ lam) (x y : ℝ) :
    |softThreshold lam x - softThreshold lam y| ≤ |x - y| := by
  rw [← sq_le_sq]
  have hfirm := firmly_nonexpansive_softThreshold hlam x y
  have hres : 0 ≤ ((x - softThreshold lam x) - (y - softThreshold lam y)) ^ 2 := sq_nonneg _
  linarith

/-- For $0 \le \lambda$, `Real.softThreshold lam` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) :
    LipschitzWith 1 (softThreshold lam) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
    abs_softThreshold_sub_softThreshold_le hlam x y

/-- Scalar soft thresholding is continuous in $x$ for every $\lambda \in \mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_softThreshold (lam : ℝ) : Continuous (softThreshold lam) := by
  rw [show softThreshold lam = _ from funext (softThreshold_def lam)]
  fun_prop

/-- Scalar proximal $\ell_1$ strong-convexity gap: for $0 \le \lambda$ and all
$x, \theta \in \mathbb{R}$,
$\frac{1}{2}(x - S_\lambda(x))^2 + \lambda |S_\lambda(x)| + \frac{1}{2}(\theta - S_\lambda(x))^2
\le \frac{1}{2}(x - \theta)^2 + \lambda |\theta|$. -/
theorem proximal_gap_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) (x θ : ℝ) :
    (1 / 2) * (x - softThreshold lam x) ^ 2 + lam * |softThreshold lam x| +
        (1 / 2) * (θ - softThreshold lam x) ^ 2 ≤
      (1 / 2) * (x - θ) ^ 2 + lam * |θ| := by
  set s := softThreshold lam x
  have hsubgrad : (x - s) * (θ - s) ≤ lam * (|θ| - |s|) := by
    rcases le_or_gt |x| lam with habs | habs
    · have hs : s = 0 := softThreshold_of_abs_le habs
      rw [hs, sub_zero, sub_zero, abs_zero, sub_zero]
      calc
        x * θ ≤ |x * θ| := le_abs_self _
        _ = |x| * |θ| := abs_mul x θ
        _ ≤ lam * |θ| := mul_le_mul_of_nonneg_right habs (abs_nonneg θ)
    · rcases lt_abs.mp habs with hx | hx
      · have hs : s = x - lam := softThreshold_of_ge hlam hx.le
        have hs_nonneg : 0 ≤ s := by linarith
        rw [abs_of_nonneg hs_nonneg]
        have hxs : x - s = lam := by linarith
        rw [hxs]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (le_abs_self θ) s) hlam
      · have hs : s = x + lam := softThreshold_of_le_neg hlam (by linarith)
        have hs_nonpos : s ≤ 0 := by linarith
        rw [abs_of_nonpos hs_nonpos]
        have hxs : x - s = -lam := by linarith
        rw [hxs]
        have hθ : -(θ - s) ≤ |θ| - -s := by
          have := neg_le_abs θ
          linarith
        nlinarith
  have hid :
      (1 / 2) * (x - θ) ^ 2 - (1 / 2) * (x - s) ^ 2 - (1 / 2) * (θ - s) ^ 2 =
        -(x - s) * (θ - s) := by
    ring
  linarith

/-- Comparison at the proximal minimum: for $0 \le \lambda$, the scalar proximal objective at
$\theta$ is at most its value at $S_\lambda(x)$ iff $\theta = S_\lambda(x)$. -/
theorem proximal_le_iff_eq_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) (x θ : ℝ) :
    (1 / 2) * (x - θ) ^ 2 + lam * |θ| ≤
        (1 / 2) * (x - softThreshold lam x) ^ 2 + lam * |softThreshold lam x| ↔
      θ = softThreshold lam x := by
  constructor
  · intro hle
    have hgap := proximal_gap_softThreshold hlam x θ
    have hsq : (θ - softThreshold lam x) ^ 2 ≤ 0 := by linarith
    have hzero : (θ - softThreshold lam x) ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  · rintro rfl
    exact le_rfl

/-- Unique global optimality of scalar soft thresholding: for $0 \le \lambda$, $\theta$ minimizes
$\theta' \mapsto \frac{1}{2}(x - \theta')^2 + \lambda |\theta'|$ over $\mathbb{R}$ iff
$\theta = S_\lambda(x)$. -/
theorem proximal_le_forall_iff_eq_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) (x θ : ℝ) :
    (∀ θ' : ℝ,
        (1 / 2) * (x - θ) ^ 2 + lam * |θ| ≤ (1 / 2) * (x - θ') ^ 2 + lam * |θ'|) ↔
      θ = softThreshold lam x := by
  constructor
  · intro hmin
    exact (proximal_le_iff_eq_softThreshold hlam x θ).mp (hmin (softThreshold lam x))
  · rintro rfl θ'
    have hgap := proximal_gap_softThreshold hlam x θ'
    have hsq : 0 ≤ (1 / 2 : ℝ) * (θ' - softThreshold lam x) ^ 2 := by positivity
    linarith

/-- `Real.softThreshold lam x` is a global minimizer on `Set.univ` of the scalar proximal
$\ell_1$ objective for $0 \le \lambda$. -/
theorem isMinOn_proximal_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    IsMinOn (fun θ ↦ (1 / 2) * (x - θ) ^ 2 + lam * |θ|) Set.univ (softThreshold lam x) :=
  isMinOn_univ_iff.mpr
    ((proximal_le_forall_iff_eq_softThreshold hlam x (softThreshold lam x)).mpr rfl)

/-! ### 2. Donoho–Johnstone pointwise ideal adaptation and signed support recovery -/

/-- Donoho–Johnstone pointwise ideal-adaptation bound: whenever $|w| \le \lambda$,
$|S_\lambda(\theta + w) - \theta| \le \min(|\theta|, 2\lambda)$. -/
theorem abs_softThreshold_add_sub_le_min {lam θ w : ℝ} (hw : |w| ≤ lam) :
    |softThreshold lam (θ + w) - θ| ≤ min |θ| (2 * lam) := by
  have hlam : 0 ≤ lam := (abs_nonneg w).trans hw
  refine le_min ?_ ?_
  · have hnonneg_case : ∀ u v : ℝ, 0 ≤ u → |v| ≤ lam → |softThreshold lam (u + v) - u| ≤ u := by
      intro u v hu hv
      obtain ⟨hv1, hv2⟩ := abs_le.mp hv
      have hlow : 0 ≤ softThreshold lam (u + v) := by
        have h1 : -lam ≤ u + v := by linarith
        have h2 := monotone_softThreshold lam h1
        have h0 : softThreshold lam (-lam) = 0 :=
          softThreshold_of_abs_le (by rw [abs_neg, abs_of_nonneg hlam])
        rwa [h0] at h2
      have hhigh : softThreshold lam (u + v) ≤ u := by
        have h1 : u + v ≤ u + lam := by linarith
        have h2 := monotone_softThreshold lam h1
        have hu_eq : softThreshold lam (u + lam) = u := by
          rw [softThreshold_of_ge hlam (by linarith), add_sub_cancel_right]
        rwa [hu_eq] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rcases le_total 0 θ with hθ | hθ
    · rw [abs_of_nonneg hθ]
      exact hnonneg_case θ w hθ hw
    · have hθ' : 0 ≤ -θ := by linarith
      have hw' : |-w| ≤ lam := by simpa only [abs_neg] using hw
      have hstep := hnonneg_case (-θ) (-w) hθ' hw'
      have heq : |softThreshold lam (θ + w) - θ| = |softThreshold lam (-θ + -w) - -θ| := by
        have hneg : -θ + -w = -(θ + w) := by ring
        rw [hneg, softThreshold_neg, ← abs_neg]
        congr 1
        ring
      rw [heq, abs_of_nonpos hθ]
      exact hstep
  · calc
      |softThreshold lam (θ + w) - θ|
          = |(softThreshold lam (θ + w) - (θ + w)) + w| := by ring_nf
      _ ≤ |softThreshold lam (θ + w) - (θ + w)| + |w| := abs_add_le _ _
      _ ≤ lam + lam := add_le_add (abs_softThreshold_sub_self_le hlam (θ + w)) hw
      _ = 2 * lam := by ring

/-- Squared Donoho–Johnstone pointwise ideal-adaptation bound: whenever $|w| \le \lambda$,
$(S_\lambda(\theta + w) - \theta)^2 \le \min(\theta^2, 4\lambda^2)$. -/
theorem sq_softThreshold_add_sub_le_min {lam θ w : ℝ} (hw : |w| ≤ lam) :
    (softThreshold lam (θ + w) - θ) ^ 2 ≤ min (θ ^ 2) (4 * lam ^ 2) := by
  have hlam : 0 ≤ lam := (abs_nonneg w).trans hw
  have habs := abs_softThreshold_add_sub_le_min (θ := θ) hw
  refine le_min ?_ ?_
  · have h1 : |softThreshold lam (θ + w) - θ| ≤ |θ| := habs.trans (min_le_left _ _)
    exact sq_le_sq.mpr h1
  · have h2 : |softThreshold lam (θ + w) - θ| ≤ |2 * lam| := by
      have h2lam : 0 ≤ 2 * lam := by linarith
      rw [abs_of_nonneg h2lam]
      exact habs.trans (min_le_right _ _)
    calc
      (softThreshold lam (θ + w) - θ) ^ 2 ≤ (2 * lam) ^ 2 := sq_le_sq.mpr h2
      _ = 4 * lam ^ 2 := by ring

/-- Exact noise annihilation on inactive coordinates: if $\theta = 0$ and $|w| \le \lambda$, then
$S_\lambda(\theta + w) = 0$. -/
theorem softThreshold_add_eq_zero_of_eq_zero {lam θ w : ℝ} (hw : |w| ≤ lam) (hθ : θ = 0) :
    softThreshold lam (θ + w) = 0 := by
  rw [hθ, zero_add]
  exact softThreshold_of_abs_le hw

/-- Exact signed signal preservation above twice the noise threshold: if $|w| \le \lambda$ and
$2\lambda < |\theta|$, then $0 < \theta \cdot S_\lambda(\theta + w)$. -/
theorem mul_softThreshold_add_pos_of_two_mul_lt_abs {lam θ w : ℝ} (hw : |w| ≤ lam)
    (hθ : 2 * lam < |θ|) :
    0 < θ * softThreshold lam (θ + w) := by
  have herr : |softThreshold lam (θ + w) - θ| ≤ 2 * lam :=
    (abs_softThreshold_add_sub_le_min hw).trans (min_le_right _ _)
  obtain ⟨hlow, hhigh⟩ := abs_le.mp herr
  rcases lt_abs.mp hθ with hpos | hneg
  · have hlam : 0 ≤ lam := (abs_nonneg w).trans hw
    have hθ_pos : 0 < θ := by linarith
    have hs_pos : 0 < softThreshold lam (θ + w) := by linarith
    exact mul_pos hθ_pos hs_pos
  · have hlam : 0 ≤ lam := (abs_nonneg w).trans hw
    have hθ_neg : θ < 0 := by linarith
    have hs_neg : softThreshold lam (θ + w) < 0 := by linarith
    exact mul_pos_of_neg_of_neg hθ_neg hs_neg

/-- Active-coordinate recovery under minimum signal strength: if $|w| \le \lambda$ and
$2\lambda < |\theta|$, then $S_\lambda(\theta + w) \ne 0$. -/
theorem softThreshold_add_ne_zero_of_two_mul_lt_abs {lam θ w : ℝ} (hw : |w| ≤ lam)
    (hθ : 2 * lam < |θ|) :
    softThreshold lam (θ + w) ≠ 0 := by
  intro h0
  have hpos := mul_softThreshold_add_pos_of_two_mul_lt_abs hw hθ
  rw [h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Negative witness for threshold failure: when noise strictly exceeds the threshold
($|w| > \lambda \ge 0$), a zero true coordinate $\theta = 0$ suffers a nonzero false positive
$S_\lambda(0 + w) \ne 0$. -/
theorem exists_softThreshold_false_positive_of_lt_abs :
    ∃ lam w : ℝ, 0 ≤ lam ∧ lam < |w| ∧ softThreshold lam (0 + w) ≠ 0 := by
  refine ⟨1, 2, by norm_num, by norm_num, ?_⟩
  rw [zero_add, softThreshold_of_ge (by norm_num) (by norm_num)]
  norm_num

end Real

/-! ### 3. Coordinatewise Euclidean soft thresholding and proximal $\ell_1$ optimality -/

namespace EuclideanSpace

section Pointwise

variable {J : Type*}

/-- Coordinatewise soft-thresholding operator $S_\lambda : \mathbb{R}^J \to \mathbb{R}^J$ on
`EuclideanSpace ℝ J`, defined by $(S_\lambda(y))_j = S_\lambda(y_j)$. -/
noncomputable def softThreshold (lam : ℝ) (y : EuclideanSpace ℝ J) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 (fun j ↦ Real.softThreshold lam (y j))

/-- Definitional equality for `EuclideanSpace.softThreshold`. -/
lemma softThreshold_def (lam : ℝ) (y : EuclideanSpace ℝ J) :
    softThreshold lam y = WithLp.toLp 2 (fun j ↦ Real.softThreshold lam (y j)) := rfl

/-- Coordinate evaluation of `EuclideanSpace.softThreshold`. -/
@[simp, grind =]
lemma softThreshold_apply (lam : ℝ) (y : EuclideanSpace ℝ J) (j : J) :
    (softThreshold lam y) j = Real.softThreshold lam (y j) := rfl

/-- At $\lambda = 0$, coordinatewise Euclidean soft thresholding is the identity. -/
@[simp, grind =]
lemma softThreshold_zero_left (y : EuclideanSpace ℝ J) : softThreshold 0 y = y := by
  ext j
  exact Real.softThreshold_zero_left (y j)

/-- Coordinatewise Euclidean soft thresholding is odd in $y$. -/
@[simp, grind =]
lemma softThreshold_neg (lam : ℝ) (y : EuclideanSpace ℝ J) :
    softThreshold lam (-y) = -softThreshold lam y := by
  ext j
  exact Real.softThreshold_neg lam (y j)

/-- For $0 \le \lambda$, coordinatewise Euclidean soft thresholding maps $0$ to $0$. -/
lemma softThreshold_zero_right_of_nonneg {lam : ℝ} (hlam : 0 ≤ lam) :
    softThreshold lam (0 : EuclideanSpace ℝ J) = 0 := by
  ext j
  exact Real.softThreshold_zero_right_of_nonneg hlam

/-- Coordinatewise deadzone characterization on `EuclideanSpace ℝ J` for $0 \le \lambda$. -/
theorem softThreshold_apply_eq_zero_iff {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ J) (j : J) :
    (softThreshold lam y) j = 0 ↔ |y j| ≤ lam :=
  Real.softThreshold_eq_zero_iff hlam

/-- Vector deadzone characterization: for $0 \le \lambda$, $S_\lambda(y) = 0$ iff
$|y_j| \le \lambda$ for every $j \in J$. -/
theorem softThreshold_eq_zero_iff {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ J) :
    softThreshold lam y = 0 ↔ ∀ j : J, |y j| ≤ lam := by
  rw [PiLp.ext_iff]
  exact forall_congr' fun j ↦ Real.softThreshold_eq_zero_iff hlam

/-- Coordinatewise Euclidean soft thresholding is continuous for every $\lambda \in \mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_softThreshold (lam : ℝ) :
    Continuous (softThreshold lam : EuclideanSpace ℝ J → EuclideanSpace ℝ J) := by
  refine (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  exact (Real.continuous_softThreshold lam).comp
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : J ↦ ℝ)))

end Pointwise

section FiniteDimensional

variable {J : Type*} [Fintype J]

/-- Euclidean $\ell_2$ firm non-expansiveness of coordinatewise soft thresholding for
$0 \le \lambda$ and all $u, v \in \mathbb{R}^J$:
$\|S_\lambda(u) - S_\lambda(v)\|_2^2 + \|(u - S_\lambda(u)) - (v - S_\lambda(v))\|_2^2 \le
\|u - v\|_2^2$. -/
theorem norm_softThreshold_sub_sq_add_residual_sq_le {lam : ℝ} (hlam : 0 ≤ lam)
    (u v : EuclideanSpace ℝ J) :
    ‖softThreshold lam u - softThreshold lam v‖ ^ 2 +
        ‖(u - softThreshold lam u) - (v - softThreshold lam v)‖ ^ 2 ≤
      ‖u - v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [WithLp.ofLp_sub, Pi.sub_apply, softThreshold_apply] using
    Real.firmly_nonexpansive_softThreshold hlam (u j) (v j)

/-- Euclidean $\ell_2$ non-expansiveness of coordinatewise soft thresholding for $0 \le \lambda$. -/
theorem norm_softThreshold_sub_le {lam : ℝ} (hlam : 0 ≤ lam) (u v : EuclideanSpace ℝ J) :
    ‖softThreshold lam u - softThreshold lam v‖ ≤ ‖u - v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hfirm := norm_softThreshold_sub_sq_add_residual_sq_le hlam u v
  have hres : 0 ≤ ‖(u - softThreshold lam u) - (v - softThreshold lam v)‖ ^ 2 := sq_nonneg _
  linarith

/-- For $0 \le \lambda$, `EuclideanSpace.softThreshold lam` is $1$-Lipschitz with respect to the
Euclidean $\ell_2$ metric. -/
theorem lipschitzWith_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) :
    LipschitzWith 1 (softThreshold lam : EuclideanSpace ℝ J → EuclideanSpace ℝ J) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using norm_softThreshold_sub_le hlam u v

/-- Multivariate proximal $\ell_1$ strong-convexity gap on `EuclideanSpace ℝ J`: for $0 \le \lambda$
and all $y, \theta \in \mathbb{R}^J$,
$\frac{1}{2}\|y - S_\lambda(y)\|_2^2 + \lambda \sum_{j \in J} |(S_\lambda(y))_j|
+ \frac{1}{2}\|\theta - S_\lambda(y)\|_2^2 \le \frac{1}{2}\|y - \theta\|_2^2 +
\lambda \sum_{j \in J} |\theta_j|$. -/
theorem proximal_gap_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) (y θ : EuclideanSpace ℝ J) :
    (1 / 2) * ‖y - softThreshold lam y‖ ^ 2 + lam * (∑ j : J, |(softThreshold lam y) j|) +
        (1 / 2) * ‖θ - softThreshold lam y‖ ^ 2 ≤
      (1 / 2) * ‖y - θ‖ ^ 2 + lam * (∑ j : J, |θ j|) := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [WithLp.ofLp_sub, Pi.sub_apply, softThreshold_apply] using
    Real.proximal_gap_softThreshold hlam (y j) (θ j)

/-- Comparison at the multivariate proximal $\ell_1$ minimum: for $0 \le \lambda$, the objective at
$\theta$ is at most its value at $S_\lambda(y)$ iff $\theta = S_\lambda(y)$. -/
theorem proximal_le_iff_eq_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) (y θ : EuclideanSpace ℝ J) :
    (1 / 2) * ‖y - θ‖ ^ 2 + lam * (∑ j : J, |θ j|) ≤
        (1 / 2) * ‖y - softThreshold lam y‖ ^ 2 + lam * (∑ j : J, |(softThreshold lam y) j|) ↔
      θ = softThreshold lam y := by
  constructor
  · intro hle
    have hgap := proximal_gap_softThreshold hlam y θ
    have hsq : ‖θ - softThreshold lam y‖ ^ 2 ≤ 0 := by linarith
    have hzero : ‖θ - softThreshold lam y‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  · rintro rfl
    exact le_rfl

/-- Unique global optimality of coordinatewise soft thresholding for the proximal $\ell_1$
variational problem on `EuclideanSpace ℝ J` ($0 \le \lambda$). -/
theorem proximal_le_forall_iff_eq_softThreshold {lam : ℝ} (hlam : 0 ≤ lam)
    (y θ : EuclideanSpace ℝ J) :
    (∀ θ' : EuclideanSpace ℝ J,
        (1 / 2) * ‖y - θ‖ ^ 2 + lam * (∑ j : J, |θ j|) ≤
          (1 / 2) * ‖y - θ'‖ ^ 2 + lam * (∑ j : J, |θ' j|)) ↔
      θ = softThreshold lam y := by
  constructor
  · intro hmin
    exact (proximal_le_iff_eq_softThreshold hlam y θ).mp (hmin (softThreshold lam y))
  · rintro rfl θ'
    have hgap := proximal_gap_softThreshold hlam y θ'
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖θ' - softThreshold lam y‖ ^ 2 := by positivity
    linarith

/-- `EuclideanSpace.softThreshold lam y` is a global minimizer on `Set.univ` of the multivariate
proximal $\ell_1$ objective for $0 \le \lambda$. -/
theorem isMinOn_proximal_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ J) :
    IsMinOn (fun θ : EuclideanSpace ℝ J ↦ (1 / 2) * ‖y - θ‖ ^ 2 + lam * (∑ j : J, |θ j|))
      Set.univ (softThreshold lam y) :=
  isMinOn_univ_iff.mpr
    ((proximal_le_forall_iff_eq_softThreshold hlam y (softThreshold lam y)).mpr rfl)

end FiniteDimensional

end EuclideanSpace

/-! ### 4. Sub-Gaussian sequence-shrinkage oracle inequality and support recovery -/

namespace ProbabilityTheory

section DeterministicSequenceOracle

variable {J : Type*} [Fintype J]

/-- Deterministic sequence-model ideal-adaptation oracle inequality: if every noise coordinate
satisfies $|w_j| \le \lambda$, then
$\|S_\lambda(\theta^* + w) - \theta^*\|_2^2 \le \sum_{j \in J} \min((\theta^*_j)^2, 4\lambda^2)$. -/
theorem norm_softThreshold_add_sub_sq_le_sum_min {lam : ℝ}
    (θStar w : EuclideanSpace ℝ J) (hw : ∀ j : J, |w j| ≤ lam) :
    ‖EuclideanSpace.softThreshold lam (θStar + w) - θStar‖ ^ 2 ≤
      ∑ j : J, min ((θStar j) ^ 2) (4 * lam ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply,
    EuclideanSpace.softThreshold_apply] using Real.sq_softThreshold_add_sub_le_min (hw j)

/-- Deterministic sparsity bound on the ideal-adaptation oracle sum: if $\theta^*_j = 0$ for every
$j \notin S$, then $\sum_{j \in J} \min((\theta^*_j)^2, 4\lambda^2) \le 4 |S| \lambda^2$. -/
theorem sum_min_sq_four_mul_sq_le_card_support (lam : ℝ) (θStar : EuclideanSpace ℝ J)
    (S : Finset J) (hS : ∀ j ∉ S, θStar j = 0) :
    (∑ j : J, min ((θStar j) ^ 2) (4 * lam ^ 2)) ≤ 4 * (S.card : ℝ) * lam ^ 2 := by
  classical
  have hsplit :
      (∑ j : J, min ((θStar j) ^ 2) (4 * lam ^ 2)) =
        ∑ j ∈ S, min ((θStar j) ^ 2) (4 * lam ^ 2) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
    rw [hS j hjS, sq, mul_zero, min_eq_left (by positivity)]
  rw [hsplit]
  calc
    (∑ j ∈ S, min ((θStar j) ^ 2) (4 * lam ^ 2))
        ≤ ∑ _j ∈ S, 4 * lam ^ 2 := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
    _ = 4 * (S.card : ℝ) * lam ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Deterministic sparse sequence-shrinkage $\ell_2$ bound: if $|w_j| \le \lambda$ for all $j \in J$
and $\theta^*$ vanishes outside $S$, then $\|S_\lambda(\theta^* + w) - \theta^*\|_2^2 \le 4 |S|
\lambda^2$. -/
theorem norm_softThreshold_add_sub_sq_le_card_support {lam : ℝ}
    (θStar w : EuclideanSpace ℝ J) (hw : ∀ j : J, |w j| ≤ lam)
    (S : Finset J) (hS : ∀ j ∉ S, θStar j = 0) :
    ‖EuclideanSpace.softThreshold lam (θStar + w) - θStar‖ ^ 2 ≤
      4 * (S.card : ℝ) * lam ^ 2 :=
  (norm_softThreshold_add_sub_sq_le_sum_min θStar w hw).trans
    (sum_min_sq_four_mul_sq_le_card_support lam θStar S hS)

end DeterministicSequenceOracle

section SubgaussianSequenceOracle

/-- Universal logarithmic soft-thresholding level
$\lambda = \sqrt{2 \sigma^2 (\log(2 |J|) + \delta)}$ for sequence shrinkage over an index type $J$
with sub-Gaussian variance proxy $\sigma^2$ and confidence parameter $\delta \in \mathbb{R}$. -/
noncomputable def sequenceShrinkageThreshold (J : Type*) [Fintype J] (σSq : ℝ≥0) (δ : ℝ) : ℝ :=
  Real.sqrt (2 * (σSq : ℝ) * (Real.log (2 * Fintype.card J) + δ))

/-- Definitional equality for `ProbabilityTheory.sequenceShrinkageThreshold`. -/
lemma sequenceShrinkageThreshold_def (J : Type*) [Fintype J] (σSq : ℝ≥0) (δ : ℝ) :
    sequenceShrinkageThreshold J σSq δ =
      Real.sqrt (2 * (σSq : ℝ) * (Real.log (2 * Fintype.card J) + δ)) := rfl

/-- `ProbabilityTheory.sequenceShrinkageThreshold` is nonnegative. -/
@[simp]
lemma sequenceShrinkageThreshold_nonneg (J : Type*) [Fintype J] (σSq : ℝ≥0) (δ : ℝ) :
    0 ≤ sequenceShrinkageThreshold J σSq δ := Real.sqrt_nonneg _

/-- At zero variance proxy $\sigma^2 = 0$, `sequenceShrinkageThreshold` vanishes. -/
@[simp, grind =]
lemma sequenceShrinkageThreshold_zero_left (J : Type*) [Fintype J] (δ : ℝ) :
    sequenceShrinkageThreshold J 0 δ = 0 := by simp [sequenceShrinkageThreshold]

/-- Squared sequence-shrinkage threshold identity when $J$ is nonempty and $0 \le \delta$. -/
theorem sq_sequenceShrinkageThreshold (J : Type*) [Fintype J] [Nonempty J]
    (σSq : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    (sequenceShrinkageThreshold J σSq δ) ^ 2 =
      2 * (σSq : ℝ) * (Real.log (2 * Fintype.card J) + δ) := by
  rw [sequenceShrinkageThreshold_def]
  refine Real.sq_sqrt ?_
  have hlog : 0 ≤ Real.log (2 * (Fintype.card J : ℝ)) := by
    refine Real.log_nonneg ?_
    have hcard : (1 : ℕ) ≤ Fintype.card J := Fintype.card_pos
    have hcard_real : (1 : ℝ) ≤ (Fintype.card J : ℝ) := by exact_mod_cast hcard
    linarith
  positivity

/-- High-probability control of the uniform noise event
$\mathcal{E} = \{\omega \in \Omega : \forall j \in J, |w_j(\omega)| \le \lambda\}$ under arbitrary
(possibly dependent) coordinatewise $\sigma^2$-sub-Gaussian noise: without any extra measurability
assumption beyond `HasSubgaussianMGF`, one has
$1 - \exp(-\delta) \le \mu.\mathrm{real}(\mathcal{E})$. -/
theorem measureReal_forall_abs_le_sequenceShrinkageThreshold
    {Ω J : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype J] [Nonempty J] {w : J → Ω → ℝ} {σSq : ℝ≥0}
    (hw : ∀ j : J, HasSubgaussianMGF (w j) σSq μ) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - Real.exp (-δ) ≤
      μ.real {ω : Ω | ∀ j : J, |w j ω| ≤ sequenceShrinkageThreshold J σSq δ} := by
  have hprob := probReal_sup'_abs_le_sqrt_ge_of_hasSubgaussianMGF
    (s := (Finset.univ : Finset J)) Finset.univ_nonempty (fun j _ ↦ hw j) hδ
  have hset :
      {ω : Ω | Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |w j ω|) ≤
          Real.sqrt (2 * (σSq : ℝ) * (Real.log (2 * (Finset.univ : Finset J).card) + δ))} =
        {ω : Ω | ∀ j : J, |w j ω| ≤ sequenceShrinkageThreshold J σSq δ} := by
    ext ω
    simp [Finset.sup'_le_iff, sequenceShrinkageThreshold_def]
  rwa [hset] at hprob

/-- Non-asymptotic sub-Gaussian sequence-shrinkage oracle inequality and signed support recovery:
for a probability measure $\mu$, nonempty finite index type $J$, signal $\theta^* \in \mathbb{R}^J$
vanishing outside $S \subseteq J$, coordinatewise $\sigma^2$-sub-Gaussian noise $w : J \to \Omega
\to \mathbb{R}$, confidence parameter $\delta \ge 0$, and universal threshold
$\lambda = \sqrt{2 \sigma^2 (\log(2 |J|) + \delta)}$, the noise event
$\mathcal{E} = \{\omega : \forall j, |w_j(\omega)| \le \lambda\}$ has probability at least
$1 - \exp(-\delta)$, and for every $\omega \in \mathcal{E}$ the soft-thresholding estimator
$\hat{\theta}(\omega) = S_\lambda(\theta^* + w(\omega))$ simultaneously satisfies:
1. Ideal adaptation $\|\hat{\theta}(\omega) - \theta^*\|_2^2 \le \sum_{j \in J}
   \min((\theta^*_j)^2, 4\lambda^2) \le 4 |S| \lambda^2 = 8 \sigma^2 |S| (\log(2 |J|) + \delta)$;
2. False-positive exclusion $\hat{\theta}_j(\omega) = 0$ for all $j \notin S$;
3. Exact signed support recovery $\theta^*_j \hat{\theta}_j(\omega) > 0$ (and hence
   $\hat{\theta}_j(\omega) \ne 0$) whenever $j \in S$ and $|\theta^*_j| > 2\lambda$. -/
theorem subgaussian_sequence_shrinkage_oracle
    {Ω J : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype J] [Nonempty J] (θStar : EuclideanSpace ℝ J) {w : J → Ω → ℝ} {σSq : ℝ≥0}
    (hw : ∀ j : J, HasSubgaussianMGF (w j) σSq μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (S : Finset J) (hS : ∀ j ∉ S, θStar j = 0) :
    let lam := sequenceShrinkageThreshold J σSq δ
    let θHat : Ω → EuclideanSpace ℝ J :=
      fun ω ↦ EuclideanSpace.softThreshold lam (θStar + WithLp.toLp 2 (fun j ↦ w j ω))
    1 - Real.exp (-δ) ≤ μ.real {ω : Ω | ∀ j : J, |w j ω| ≤ lam} ∧
      ∀ ω ∈ {ω : Ω | ∀ j : J, |w j ω| ≤ lam},
        (‖θHat ω - θStar‖ ^ 2 ≤ ∑ j : J, min ((θStar j) ^ 2) (4 * lam ^ 2) ∧
          (∑ j : J, min ((θStar j) ^ 2) (4 * lam ^ 2)) ≤ 4 * (S.card : ℝ) * lam ^ 2 ∧
          4 * (S.card : ℝ) * lam ^ 2 =
            8 * (σSq : ℝ) * (S.card : ℝ) * (Real.log (2 * Fintype.card J) + δ)) ∧
        (∀ j ∉ S, (θHat ω) j = 0) ∧
        (∀ j ∈ S, 2 * lam < |θStar j| → 0 < θStar j * (θHat ω) j ∧ (θHat ω) j ≠ 0) := by
  intro lam θHat
  refine ⟨measureReal_forall_abs_le_sequenceShrinkageThreshold hw hδ, ?_⟩
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω
  set wVec : EuclideanSpace ℝ J := WithLp.toLp 2 (fun j ↦ w j ω)
  have hwVec : ∀ j : J, |wVec j| ≤ lam := fun j ↦ hω j
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact norm_softThreshold_add_sub_sq_le_sum_min θStar wVec hwVec
  · exact sum_min_sq_four_mul_sq_le_card_support lam θStar S hS
  · rw [sq_sequenceShrinkageThreshold J σSq hδ]
    ring
  · intro j hjS
    simpa only [θHat, EuclideanSpace.softThreshold_apply, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_toLp] using Real.softThreshold_add_eq_zero_of_eq_zero (hω j) (hS j hjS)
  · intro j _ hj_sig
    refine ⟨?_, ?_⟩
    · simpa only [θHat, EuclideanSpace.softThreshold_apply, WithLp.ofLp_add, Pi.add_apply,
        WithLp.ofLp_toLp] using Real.mul_softThreshold_add_pos_of_two_mul_lt_abs (hω j) hj_sig
    · simpa only [θHat, EuclideanSpace.softThreshold_apply, WithLp.ofLp_add, Pi.add_apply,
        WithLp.ofLp_toLp] using Real.softThreshold_add_ne_zero_of_two_mul_lt_abs (hω j) hj_sig

/-! ### 5. Non-vacuity witness: sparse recovery on `EuclideanSpace ℝ (Fin 2)` -/

/-- Domain-authentic `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` driven by
Rademacher signs on `Fin 2 → Bool`: there exist a probability measure $\mu$ on `Fin 2 → Bool`, a
$1$-sparse signal $\theta^*$ ($\theta^*_0 = 10 \ne 0$, $\theta^*_1 = 0$), and $1$-sub-Gaussian
Rademacher coordinates $w_j(\omega) \in \{-1, 1\}$ such that at $\delta = 1$ the universal
threshold $\lambda = \sqrt{2(\log 4 + 1)}$ satisfies $1 < \lambda < 5$, every realization lies in
the noise event $|w_j(\omega)| \le \lambda$, soft thresholding achieves exact false-positive
exclusion $\hat{\theta}_1(\omega) = 0$ and strict active sign recovery
$\theta^*_0 \hat{\theta}_0(\omega) > 0$, and the oracle bound $4\lambda^2$ is strictly tighter
than the unregularized dense bound $4 |J| \lambda^2$. -/
theorem exists_rademacher_fin_two_sequence_shrinkage_witness :
    ∃ (μ : Measure (Fin 2 → Bool)) (θStar : EuclideanSpace ℝ (Fin 2))
      (w : Fin 2 → (Fin 2 → Bool) → ℝ),
      IsProbabilityMeasure μ ∧
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      θStar 0 ≠ 0 ∧ θStar 1 = 0 ∧
      (∀ j : Fin 2, ∀ ω : Fin 2 → Bool, w j ω = 1 ∨ w j ω = -1) ∧
      (∀ j : Fin 2, HasSubgaussianMGF (w j) 1 μ) ∧
      let lam := sequenceShrinkageThreshold (Fin 2) 1 1
      1 - Real.exp (-1) ≤ μ.real {ω : Fin 2 → Bool | ∀ j : Fin 2, |w j ω| ≤ lam} ∧
        (∀ ω : Fin 2 → Bool,
          let θHat := EuclideanSpace.softThreshold lam
            (θStar + WithLp.toLp 2 (fun j ↦ w j ω))
          (θHat 1 = 0 ∧ 0 < θStar 0 * θHat 0) ∧
          ‖θHat - θStar‖ ^ 2 ≤ 4 * lam ^ 2 ∧
          4 * lam ^ 2 < 4 * (Fintype.card (Fin 2) : ℝ) * lam ^ 2) := by
  let μ : Measure (Fin 2 → Bool) := rademacherProductMeasure (Fin 2)
  let θStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
  let w : Fin 2 → (Fin 2 → Bool) → ℝ := fun j ω ↦ rademacherEuclideanVec (Fin 2) ω j
  have hw_subG : ∀ j : Fin 2, HasSubgaussianMGF (w j) 1 μ := fun j ↦
    (isSubgaussianVec_rademacherEuclideanVec (Fin 2)).hasSubgaussianMGF_coord_euclideanSpace j
  refine ⟨μ, θStar, w, inferInstance, inferInstance, ?_, ?_, ?_, hw_subG, ?_⟩
  · norm_num [θStar]
  · rfl
  · intro j ω
    dsimp only [w]
    rw [rademacherEuclideanVec_apply]
    cases ω j <;> [exact Or.inr rfl; exact Or.inl rfl]
  · set lam := sequenceShrinkageThreshold (Fin 2) 1 1
    have hS : ∀ j ∉ ({0} : Finset (Fin 2)), θStar j = 0 := by
      intro j hj
      fin_cases j
      · exact absurd (Finset.mem_singleton_self 0) hj
      · rfl
    have horacle := subgaussian_sequence_shrinkage_oracle (μ := μ)
      θStar hw_subG (δ := 1) (by norm_num) ({0} : Finset (Fin 2)) hS
    refine ⟨horacle.1, fun ω ↦ ?_⟩
    have hlog_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlog_lt : Real.log 4 < 2 := by
      have hexp : (4 : ℝ) < Real.exp 2 := by
        have he3 : (1 : ℝ) + 2 / 3 < Real.exp (2 / 3) := by
          linarith [Real.add_one_lt_exp (by norm_num : (2 / 3 : ℝ) ≠ 0)]
        have hcube : (5 / 3 : ℝ) ^ 3 < Real.exp 2 := by
          calc
            (5 / 3 : ℝ) ^ 3 < (Real.exp (2 / 3)) ^ 3 :=
              pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
            _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
        norm_num at hcube
        linarith
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
    have hlam_def : lam = Real.sqrt (2 * (1 : ℝ) * (Real.log (2 * Fintype.card (Fin 2)) + 1)) :=
      rfl
    have hlam_gt_one : 1 < lam := by
      rw [hlam_def, Fintype.card_fin, Real.lt_sqrt (by norm_num)]
      norm_num at hlog_pos ⊢
      linarith
    have hlam_lt_five : 2 * lam < |θStar 0| := by
      have hlt5 : lam < 5 := by
        rw [hlam_def, Fintype.card_fin, Real.sqrt_lt' (by norm_num)]
        norm_num at hlog_lt ⊢
        linarith
      have hθ0 : |θStar 0| = 10 := by norm_num [θStar]
      linarith
    have hω_mem : ω ∈ {ω' : Fin 2 → Bool | ∀ j : Fin 2, |w j ω'| ≤ lam} := by
      simp only [Set.mem_ofPred_eq]
      intro j
      dsimp only [w]
      rw [rademacherEuclideanVec_apply]
      cases ω j <;> norm_num <;> linarith
    obtain ⟨⟨h_adapt, h_card, _⟩, h_fp, h_rec⟩ := horacle.2 ω hω_mem
    have h1_not_mem : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    have h0_mem : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := Finset.mem_singleton_self 0
    refine ⟨⟨h_fp 1 h1_not_mem, (h_rec 0 h0_mem hlam_lt_five).1⟩, ?_, ?_⟩
    · have hle := h_adapt.trans h_card
      simpa only [Finset.card_singleton, Nat.cast_one, mul_one] using hle
    · rw [Fintype.card_fin, Nat.cast_ofNat]
      have hlam_sq_pos : 0 < lam ^ 2 := sq_pos_of_pos (by linarith)
      linarith

end SubgaussianSequenceOracle

end ProbabilityTheory
