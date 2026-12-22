module

public import PaperLib.Probability.LevyProcess.LevyKhintchine
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Symmetric Nonlocal Jump Generators and Small-Jump Second Moment Bounds

This module develops the analytic and semigroup prerequisites for symmetric pure-jump Lévy processes
on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), building on
`PaperLib.Probability.LevyProcess.LevyKhintchine`:

1. **Symmetric nonlocal jump generator** (`ProbabilityTheory.symJumpGenerator`): defined via the
   symmetrized second difference $\frac{1}{2} \int (f(x+y) + f(x-y) - 2 f(x))\,\mathrm{d}\nu(y)$,
   uniform quadratic Taylor bounds on closed balls inside $C^2$ domains, $\nu$-integrability for
   arbitrary Lévy measures, and equivalence for symmetric Lévy measures with both the unit-ball
   compensated gradient integral and the principal-value limit as $\varepsilon \to 0^+$.
2. **Small-jump second moment bound**: preservation of zero drift, zero Gaussian covariance, and
   reflection symmetry under `LevyTriplet.smallJump`, reflection symmetry of the associated
   Lévy–Khintchine semigroup, and the Fatou characteristic-function bound
   $\int \|w\|^2\,\mathrm{d}P_t^{\tau_\eta}(w) \le t \int_{\|z\| < \eta} \|z\|^2\,\mathrm{d}\nu(z)$.
3. **Uniform short-time semigroup differentiation**
   (`ProbabilityTheory.uniform_tendsto_semigroup_generator_closedBall`): uniform convergence on
   $\overline{B}(0, \rho)$ of $h^{-1}(\int f(y+w)\,\mathrm{d}P_h^\tau(w) - f(y))$ to
   `symJumpGenerator τ.levyMeasure f y` as $h \to 0^+$.

## Main declarations

* `ProbabilityTheory.symJumpGenerator`,
  `ProbabilityTheory.exists_abs_symJumpDiff_le_of_contDiffOn_ball`,
  `ProbabilityTheory.integrable_symJumpDiff_of_contDiffAt`,
  `ProbabilityTheory.integrable_symJumpDiff_of_mem_closedBall`,
  `ProbabilityTheory.symJumpGenerator_eq_integral_closedBall_comp`,
  `ProbabilityTheory.tendsto_setIntegral_compl_norm_eq_symJumpGenerator`.
* `ProbabilityTheory.LevyTriplet.smallJump_drift_eq_zero`,
  `ProbabilityTheory.LevyTriplet.smallJump_cov_eq_zero`,
  `ProbabilityTheory.LevyTriplet.map_neg_smallJump_levyMeasure`,
  `ProbabilityTheory.map_neg_levyKhintchineSemigroup`,
  `ProbabilityTheory.integrable_norm_sq_levyKhintchineSemigroup_smallJump`,
  `ProbabilityTheory.integral_norm_sq_levyKhintchineSemigroup_smallJump_le`.
* `ProbabilityTheory.uniform_tendsto_semigroup_generator_closedBall`.

## References

* Michal Ryznar, *On the mean exit time from a ball for a symmetric stable process*,
  arXiv:2503.12272 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient Nat NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Symmetric nonlocal jump generator and equivalent representations -/

section SymJumpGenerator

variable {d : ℕ}

/-- The symmetric nonlocal jump generator associated with a jump measure $\nu$ on $\mathbb{R}^d$,
defined via the symmetrized second difference
$\frac{1}{2} \int_{\mathbb{R}^d} (f(x + y) + f(x - y) - 2 f(x))\,\mathrm{d}\nu(y)$. -/
def symJumpGenerator (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∫ y, (f (x + y) + f (x - y) - 2 * f x) ∂ν

/-- Defining equation for `ProbabilityTheory.symJumpGenerator`. -/
theorem symJumpGenerator_def (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    symJumpGenerator ν f =
      fun x ↦ (1 / 2 : ℝ) * ∫ y, (f (x + y) + f (x - y) - 2 * f x) ∂ν := (rfl)

@[simp, grind =]
theorem symJumpGenerator_apply (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    symJumpGenerator ν f x =
      (1 / 2 : ℝ) * ∫ y, (f (x + y) + f (x - y) - 2 * f x) ∂ν := (rfl)

/-- The symmetric jump generator vanishes identically for the zero jump measure. -/
theorem symJumpGenerator_zero_measure (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    symJumpGenerator (0 : Measure (EuclideanSpace ℝ (Fin d))) f x = 0 := by
  simp [symJumpGenerator_apply]

/-- The symmetric jump generator annihilates every constant observable. -/
theorem symJumpGenerator_const (ν : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    symJumpGenerator ν (fun _ ↦ c) x = 0 := by
  simp only [symJumpGenerator_apply]
  have h0 : (fun _ : EuclideanSpace ℝ (Fin d) ↦ c + c - 2 * c) = fun _ ↦ 0 := by
    ext; ring
  simp [h0]

private lemma exists_taylor_first_order_closedBall {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {ρ R : ℝ} (hρR : ρ < R)
    (hf : ContDiffOn ℝ 2 f (Metric.ball x₀ R)) :
    ∃ M₂ ≥ 0, ∀ x ∈ Metric.closedBall x₀ ρ, ∀ y : EuclideanSpace ℝ (Fin d),
      ‖y‖ ≤ (R - ρ) / 2 → |f (x + y) - f x - fderiv ℝ f x y| ≤ M₂ * ‖y‖ ^ 2 := by
  set δ : ℝ := (R - ρ) / 2
  have hρδ_lt : ρ + δ < R := by dsimp only [δ]; linarith
  set K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x₀ (ρ + δ)
  have hc2 : ∀ z ∈ K, ContDiffAt ℝ 2 f z := fun z hz ↦
    hf.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hρδ_lt hz))
  have hd1 : ∀ z ∈ K, ContDiffAt ℝ 1 (fderiv ℝ f) z := fun z hz ↦
    (hc2 z hz).fderiv_right (m := 1) (by norm_num)
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall x₀ (ρ + δ)).exists_bound_of_continuousOn
    fun z hz ↦ ((hd1 z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt
  set M₂ : ℝ := max C₀ 0
  refine ⟨M₂, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  have hxK : x ∈ K := Metric.closedBall_subset_closedBall (by dsimp only [δ]; linarith) hx
  have hxyK : x + y ∈ K := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
    linarith [Metric.mem_closedBall.mp hx, dist_eq_norm x x₀, norm_add_le (x - x₀) y]
  have hsegK : segment ℝ x (x + y) ⊆ K := (convex_closedBall x₀ (ρ + δ)).segment_subset hxK hxyK
  have hseg_norm : ∀ z ∈ segment ℝ x (x + y), ‖z - x‖ ≤ ‖y‖ := fun z hz ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using (convex_closedBall x ‖y‖).segment_subset
      (Metric.mem_closedBall_self (norm_nonneg y))
      (by simp [Metric.mem_closedBall, dist_eq_norm]) hz
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f z - fderiv ℝ f x (z - x)
  have hg_has : ∀ z ∈ segment ℝ x (x + y), HasFDerivAt g (fderiv ℝ f z - fderiv ℝ f x) z :=
    fun z hz ↦ ((hc2 z (hsegK hz)).differentiableAt two_ne_zero).hasFDerivAt.sub
      (((fderiv ℝ f x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)).congr_fderiv
        (by ext; simp))
  have hg_bound := (convex_segment x (x + y)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hg_has z hz).differentiableAt)
    (fun z hz ↦ by
      rw [(hg_has z hz).fderiv]
      calc ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M₂ * ‖z - x‖ :=
            (convex_closedBall x₀ (ρ + δ)).norm_image_sub_le_of_norm_fderiv_le
              (fun w hw ↦ (hd1 w hw).differentiableAt one_ne_zero)
              (fun w hw ↦ (hC₀ w hw).trans (le_max_left _ _)) hxK (hsegK hz)
        _ ≤ M₂ * ‖y‖ := mul_le_mul_of_nonneg_left (hseg_norm z hz) (le_max_right _ _))
    (left_mem_segment ℝ x (x + y)) (right_mem_segment ℝ x (x + y))
  have hdiff_eq : g (x + y) - g x = f (x + y) - f x - fderiv ℝ f x y := by
    simp only [g, add_sub_cancel_left, sub_self, map_zero, sub_zero]; ring
  rw [hdiff_eq, Real.norm_eq_abs, add_sub_cancel_left] at hg_bound
  simpa only [sq, mul_assoc] using hg_bound

/-- Uniform quadratic domination of the symmetrized second difference on closed balls inside a
$C^2$ open ball: if $|f| \le M$ globally and $f$ is $C^2$ on $B(0, R)$ with $\rho < R$, then
there exists $C \ge 0$ such that $|f(x+y) + f(x-y) - 2 f(x)| \le C \min(1, \|y\|^2)$ and
$|f(x+y) + f(x-y) - 2 f(x)| \le C \|y\|^2$ for all $x \in \overline{B}(0, \rho)$ and
$y \in \mathbb{R}^d$. -/
theorem exists_abs_symJumpDiff_le_of_contDiffOn_ball {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M ρ R : ℝ} (hρR : ρ < R) (hM : ∀ y, |f y| ≤ M)
    (hf : ContDiffOn ℝ 2 f (Metric.ball 0 R)) :
    ∃ C ≥ 0, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
      ∀ y : EuclideanSpace ℝ (Fin d),
        |f (x + y) + f (x - y) - 2 * f x| ≤ C * min 1 (‖y‖ ^ 2) ∧
          |f (x + y) + f (x - y) - 2 * f x| ≤ C * ‖y‖ ^ 2 := by
  obtain ⟨M₂, _, htaylor⟩ := exists_taylor_first_order_closedBall hρR hf
  set δ : ℝ := min ((R - ρ) / 2) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  set M₀ : ℝ := max M 0
  set C : ℝ := max (2 * M₂) (4 * M₀ / δ ^ 2)
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C, hC0, fun x hx y ↦ ?_⟩
  suffices hmin : |f (x + y) + f (x - y) - 2 * f x| ≤ C * min 1 (‖y‖ ^ 2) by
    exact ⟨hmin, hmin.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC0)⟩
  by_cases hy : ‖y‖ ≤ δ
  · have h1 := htaylor x hx y (hy.trans (min_le_left _ _))
    have h2 := htaylor x hx (-y) (by simpa only [norm_neg] using hy.trans (min_le_left _ _))
    simp only [← sub_eq_add_neg, map_neg, norm_neg] at h2
    have hsplit : f (x + y) + f (x - y) - 2 * f x =
        (f (x + y) - f x - fderiv ℝ f x y) + (f (x - y) - f x - -fderiv ℝ f x y) := by ring
    rw [min_eq_right (by nlinarith [norm_nonneg y, hy.trans (min_le_right _ _)]), hsplit]
    calc |(f (x + y) - f x - fderiv ℝ f x y) + (f (x - y) - f x - -fderiv ℝ f x y)|
          ≤ |f (x + y) - f x - fderiv ℝ f x y| + |f (x - y) - f x - -fderiv ℝ f x y| :=
        abs_add_le _ _
      _ ≤ (2 * M₂) * ‖y‖ ^ 2 := by linarith
      _ ≤ C * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have hδ2_le : δ ^ 2 ≤ min (1 : ℝ) (‖y‖ ^ 2) :=
      le_min (by nlinarith [hδ_pos, min_le_right ((R - ρ) / 2) 1])
        (pow_le_pow_left₀ hδ_pos.le (not_le.mp hy).le 2)
    have hbd : |f (x + y) + f (x - y) - 2 * f x| ≤ 4 * M₀ := by
      have ha := (hM (x + y)).trans (le_max_left M 0)
      have hb := (hM (x - y)).trans (le_max_left M 0)
      have hc := (hM x).trans (le_max_left M 0)
      linarith [abs_sub (f (x + y) + f (x - y)) (2 * f x), abs_add_le (f (x + y)) (f (x - y)),
        show |2 * f x| = 2 * |f x| by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]]
    calc |f (x + y) + f (x - y) - 2 * f x| ≤ 4 * M₀ := hbd
      _ = (4 * M₀ / δ ^ 2) * δ ^ 2 := by field_simp [hδ_pos.ne']
      _ ≤ (4 * M₀ / δ ^ 2) * min 1 (‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hδ2_le (by positivity)
      _ ≤ C * min 1 (‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (le_min zero_le_one (sq_nonneg _))

private lemma exists_abs_closedBall_comp_le_of_contDiffAt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    ∃ C ≥ 0, ∀ y : EuclideanSpace ℝ (Fin d),
      |f (x + y) - f x -
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
          (fun z ↦ ⟪gradient f x, z⟫_ℝ) y| ≤ C * min 1 (‖y‖ ^ 2) := by
  obtain ⟨u, hu_open, hxu, hu_c2⟩ := hf.contDiffOn' le_rfl (by simp)
  simp only [mem_univ, insert_eq_of_mem, univ_inter] at hu_c2
  obtain ⟨R, hR_pos, hball_sub⟩ := Metric.isOpen_iff.mp hu_open x hxu
  obtain ⟨M₂, hM₂, htaylor⟩ := exists_taylor_first_order_closedBall hR_pos (hu_c2.mono hball_sub)
  set δ : ℝ := min (R / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hR_pos) zero_lt_one
  set M₀ : ℝ := max M 0
  set C : ℝ := max M₂ ((2 * M₀ + ‖gradient f x‖) / δ ^ 2)
  refine ⟨C, le_trans hM₂ (le_max_left _ _), fun y ↦ ?_⟩
  by_cases hy : ‖y‖ ≤ δ
  · have hy1 : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simpa [Metric.mem_closedBall] using hy.trans (min_le_right _ _)
    rw [Set.indicator_of_mem hy1, inner_gradient_left,
      min_eq_right (by nlinarith [norm_nonneg y, hy.trans (min_le_right _ _)])]
    exact (htaylor x (Metric.mem_closedBall_self le_rfl) y
      (hy.trans (by simpa only [sub_zero] using min_le_left (R / 2) 1))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hδ2_le : δ ^ 2 ≤ min (1 : ℝ) (‖y‖ ^ 2) :=
      le_min (by nlinarith [hδ_pos, min_le_right (R / 2) 1])
        (pow_le_pow_left₀ hδ_pos.le (not_le.mp hy).le 2)
    have hind_le : |(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun z ↦ ⟪gradient f x, z⟫_ℝ) y| ≤ ‖gradient f x‖ := by
      by_cases hy1 : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
      · rw [Set.indicator_of_mem hy1]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
          (by simpa [Metric.mem_closedBall] using hy1))
      · rw [Set.indicator_of_notMem hy1, abs_zero]; exact norm_nonneg _
    have hbd : |f (x + y) - f x - (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun z ↦ ⟪gradient f x, z⟫_ℝ) y| ≤ 2 * M₀ + ‖gradient f x‖ := by
      have ha := (hM (x + y)).trans (le_max_left M 0)
      have hb := (hM x).trans (le_max_left M 0)
      linarith [abs_sub (f (x + y) - f x)
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
          (fun z ↦ ⟪gradient f x, z⟫_ℝ) y), abs_sub (f (x + y)) (f x)]
    calc |f (x + y) - f x - (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun z ↦ ⟪gradient f x, z⟫_ℝ) y| ≤ 2 * M₀ + ‖gradient f x‖ := hbd
      _ = ((2 * M₀ + ‖gradient f x‖) / δ ^ 2) * δ ^ 2 := by field_simp [hδ_pos.ne']
      _ ≤ ((2 * M₀ + ‖gradient f x‖) / δ ^ 2) * min 1 (‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hδ2_le (by positivity)
      _ ≤ C * min 1 (‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (le_min zero_le_one (sq_nonneg _))

private def closedBallComp (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (x + y) - f x -
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
      (fun z ↦ ⟪gradient f x, z⟫_ℝ) y

private lemma closedBallComp_add_neg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    f (x + y) + f (x - y) - 2 * f x = closedBallComp f x y + closedBallComp f x (-y) := by
  dsimp only [closedBallComp]
  by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  · have hny : -y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simpa [Metric.mem_closedBall] using hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hny, inner_neg_right, ← sub_eq_add_neg]
    ring
  · have hny : -y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simpa [Metric.mem_closedBall] using hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hny, ← sub_eq_add_neg]
    ring

private lemma integrable_closedBall_comp_of_contDiffAt
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    Integrable (closedBallComp f x) ν := by
  obtain ⟨C, _, hC⟩ := exists_abs_closedBall_comp_le_of_contDiffAt hM hf
  have hm : Measurable (closedBallComp f x) :=
    ((hf_meas.comp (measurable_const_add x)).sub measurable_const).sub
      ((continuous_const.inner continuous_id).measurable.indicator
        Metric.isClosed_closedBall.measurableSet)
  refine (hν.integrable_min_one_norm_sq.const_mul C).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  simpa only [Real.norm_eq_abs, closedBallComp] using hC y

/-- Pointwise $\nu$-integrability of the symmetrized second difference for any Lévy measure $\nu$,
bounded measurable $f$, and $C^2$ point $x$. -/
theorem integrable_symJumpDiff_of_contDiffAt {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMeasure ν) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    Integrable (fun y ↦ f (x + y) + f (x - y) - 2 * f x) ν := by
  obtain ⟨C, _, hC⟩ := exists_abs_closedBall_comp_le_of_contDiffAt hM hf
  have hg_int : Integrable (closedBallComp f x) ν :=
    integrable_closedBall_comp_of_contDiffAt hν hf_meas hM hf
  have hg_meas : Measurable (fun y ↦ closedBallComp f x (-y)) :=
    (((hf_meas.comp (measurable_const_add x)).sub measurable_const).sub
      ((continuous_const.inner continuous_id).measurable.indicator
        Metric.isClosed_closedBall.measurableSet)).comp measurable_neg
  have hg_neg_int : Integrable (fun y ↦ closedBallComp f x (-y)) ν :=
    (hν.integrable_min_one_norm_sq.const_mul C).mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        simpa only [Real.norm_eq_abs, norm_neg, closedBallComp] using hC (-y))
  exact (hg_int.add hg_neg_int).congr (ae_of_all _ fun y ↦ (closedBallComp_add_neg f x y).symm)

/-- Uniform-ball $\nu$-integrability of the symmetrized second difference for every
$x \in \overline{B}(0, \rho)$ when $\rho < R$ and $f$ is $C^2$ on $B(0, R)$. -/
theorem integrable_symJumpDiff_of_mem_closedBall {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMeasure ν) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M ρ R : ℝ} (hρR : ρ < R) (hM : ∀ y, |f y| ≤ M)
    (hf : ContDiffOn ℝ 2 f (Metric.ball 0 R)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ) :
    Integrable (fun y ↦ f (x + y) + f (x - y) - 2 * f x) ν :=
  integrable_symJumpDiff_of_contDiffAt hν hf_meas hM
    (hf.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hρR hx)))

private lemma integral_comp_neg_of_map_neg_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hsym : μ.map Neg.neg = μ)
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : AEStronglyMeasurable g μ) :
    ∫ y, g (-y) ∂μ = ∫ y, g y ∂μ := by
  have hg' : AEStronglyMeasurable g (μ.map Neg.neg) := by rwa [hsym]
  exact (integral_map measurable_neg.aemeasurable hg').symm.trans (by rw [hsym])

private lemma integral_eq_zero_of_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hsym : μ.map Neg.neg = μ)
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : AEStronglyMeasurable g μ)
    (hodd : ∀ y, g (-y) = -g y) :
    ∫ y, g y ∂μ = 0 := by
  have heq : ∫ y, g y ∂μ = -∫ y, g y ∂μ := by
    conv_lhs => rw [← integral_comp_neg_of_map_neg_eq hsym hg]
    simp_rw [hodd, integral_neg]
  have h2 : (2 : ℝ) • ∫ y, g y ∂μ = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr heq
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Compensated unit-ball representation**: for a symmetric Lévy measure $\nu$, bounded
measurable $f$, and $C^2$ point $x$, `symJumpGenerator ν f x` equals the unit-ball gradient
compensated jump integral. -/
theorem symJumpGenerator_eq_integral_closedBall_comp {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMeasure ν) (hsym : ν.map Neg.neg = ν) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) :
    symJumpGenerator ν f x =
      ∫ y, (f (x + y) - f x -
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
          (fun z ↦ ⟪gradient f x, z⟫_ℝ) y) ∂ν := by
  have hg_int : Integrable (closedBallComp f x) ν :=
    integrable_closedBall_comp_of_contDiffAt hν hf_meas hM hf
  have hg_neg_int : Integrable (fun y ↦ closedBallComp f x (-y)) ν := by
    have hmap : Integrable (closedBallComp f x) (ν.map Neg.neg) := by rwa [hsym]
    exact hmap.comp_measurable measurable_neg
  rw [symJumpGenerator_apply]
  simp_rw [closedBallComp_add_neg f x]
  rw [integral_add hg_int hg_neg_int,
    integral_comp_neg_of_map_neg_eq hsym hg_int.aestronglyMeasurable]
  change (1 / 2 : ℝ) * (∫ y, closedBallComp f x y ∂ν + ∫ y, closedBallComp f x y ∂ν) =
    ∫ y, closedBallComp f x y ∂ν
  ring

/-- **Principal-value representation**: for a symmetric Lévy measure $\nu$, bounded measurable $f$,
and $C^2$ point $x$, $\int_{\|y\| > \varepsilon} (f(x+y) - f(x))\,\mathrm{d}\nu(y)$ converges as
$\varepsilon \to 0^+$ to `symJumpGenerator ν f x`. -/
theorem tendsto_setIntegral_compl_norm_eq_symJumpGenerator
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν) (hsym : ν.map Neg.neg = ν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    Tendsto (fun ε : ℝ ↦ ∫ y in {y | ε < ‖y‖}, (f (x + y) - f x) ∂ν) (𝓝[>] 0)
      (𝓝 (symJumpGenerator ν f x)) := by
  have hg_int : Integrable (closedBallComp f x) ν :=
    integrable_closedBall_comp_of_contDiffAt hν hf_meas hM hf
  rw [symJumpGenerator_eq_integral_closedBall_comp hν hsym hf_meas hM hf]
  have heq_pos : ∀ ε : ℝ, 0 < ε →
      (∫ y in {y | ε < ‖y‖}, (f (x + y) - f x) ∂ν) =
        ∫ y, ({y : EuclideanSpace ℝ (Fin d) | ε < ‖y‖}).indicator (closedBallComp f x) y ∂ν := by
    intro ε hε
    set S : Set (EuclideanSpace ℝ (Fin d)) := {y | ε < ‖y‖}
    have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
    have hsub_ge : S ⊆ {y : EuclideanSpace ℝ (Fin d) | ε ≤ ‖y‖} := fun _ (hy : ε < ‖_‖) ↦ hy.le
    have hfin_S : IsFiniteMeasure (ν.restrict S) :=
      ⟨lt_of_le_of_lt (Measure.restrict_mono hsub_ge le_rfl Set.univ)
        (hν.isFiniteMeasure_restrict_norm_ge hε).measure_univ_lt_top⟩
    have hf_S : IntegrableOn (fun y ↦ f (x + y) - f x) S ν := by
      refine Integrable.of_bound
        ((hf_meas.comp (measurable_const_add x)).sub measurable_const).aestronglyMeasurable
        (2 * max M 0) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      linarith [abs_sub (f (x + y)) (f x), (hM (x + y)).trans (le_max_left M 0),
        (hM x).trans (le_max_left M 0)]
    set c_ind : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun z ↦ ⟪gradient f x, z⟫_ℝ) y
    have hc_meas : Measurable c_ind :=
      (continuous_const.inner continuous_id).measurable.indicator
        Metric.isClosed_closedBall.measurableSet
    have hc_S : IntegrableOn c_ind S ν := by
      refine Integrable.of_bound hc_meas.aestronglyMeasurable ‖gradient f x‖
        (ae_of_all _ fun y ↦ ?_)
      dsimp only [c_ind]
      by_cases hy1 : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
      · rw [Set.indicator_of_mem hy1, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
          (by simpa [Metric.mem_closedBall] using hy1))
      · simp [hy1]
    have hc_zero : ∫ y in S, c_ind y ∂ν = 0 := by
      rw [← integral_indicator hS]
      refine integral_eq_zero_of_odd hsym (hc_meas.indicator hS).aestronglyMeasurable fun y ↦ ?_
      by_cases hyS : y ∈ S
      · have hnyS : -y ∈ S := by simpa [S] using hyS
        rw [Set.indicator_of_mem hnyS, Set.indicator_of_mem hyS]
        dsimp only [c_ind]
        by_cases hy1 : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
        · have hny1 : -y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
            simpa [Metric.mem_closedBall] using hy1
          rw [Set.indicator_of_mem hny1, Set.indicator_of_mem hy1, inner_neg_right]
        · have hny1 : -y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
            simpa [Metric.mem_closedBall] using hy1
          simp [hy1, hny1]
      · have hnyS : -y ∉ S := by simpa [S] using hyS
        simp [hyS, hnyS]
    rw [← integral_indicator hS, show S.indicator (closedBallComp f x) = fun y ↦ S.indicator
        (fun z ↦ f (x + z) - f x) y - S.indicator c_ind y by
      ext y; by_cases hy : y ∈ S <;> simp [closedBallComp, c_ind, hy],
      integral_sub ((integrable_indicator_iff hS).mpr hf_S)
        ((integrable_indicator_iff hS).mpr hc_S),
      integral_indicator hS, integral_indicator hS, hc_zero, sub_zero]
  have hlim : Tendsto (fun ε : ℝ ↦
      ∫ y, ({y : EuclideanSpace ℝ (Fin d) | ε < ‖y‖}).indicator (closedBallComp f x) y ∂ν)
      (𝓝[>] 0) (𝓝 (∫ y, closedBallComp f x y ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖closedBallComp f x y‖)
      (Eventually.of_forall fun ε ↦ hg_int.aestronglyMeasurable.indicator
        (isOpen_lt continuous_const continuous_norm).measurableSet)
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun y ↦ norm_indicator_le_norm_self _ _)
      hg_int.norm ?_
    have hae : ∀ᵐ y ∂ν, y ≠ 0 := by
      rw [ae_iff]; simpa [not_not] using hν.measure_singleton_zero
    filter_upwards [hae] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hy)] with ε hε
    exact (Set.indicator_of_mem hε.2 _).symm
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (heq_pos ε hε).symm

end SymJumpGenerator

/-! ### Small-jump second moment bound -/

section SmallJumpSecondMoment

variable {d : ℕ}

private lemma map_neg_restrict_of_sym {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hsym : ν.map Neg.neg = ν) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hS_neg : Neg.neg ⁻¹' S = S) :
    (ν.restrict S).map Neg.neg = ν.restrict S := by
  ext A hA
  rw [Measure.map_apply measurable_neg hA, Measure.restrict_apply (measurable_neg hA),
    Measure.restrict_apply hA, ← hS_neg, ← Set.preimage_inter,
    ← Measure.map_apply measurable_neg (hA.inter hS), hsym, hS_neg]

/-- Reflection symmetry of a measure is preserved under `bigJumpMeasure`. -/
theorem map_neg_bigJumpMeasure {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hsym : ν.map Neg.neg = ν) (η : ℝ) :
    (bigJumpMeasure ν η).map Neg.neg = bigJumpMeasure ν η := by
  by_cases hfin : ν Set.univ < ⊤
  · simp [hfin, hsym]
  · rw [bigJumpMeasure_of_eq_top (top_unique (not_lt.mp hfin))]
    exact map_neg_restrict_of_sym hsym
      (isClosed_le continuous_const continuous_norm).measurableSet (by ext z; simp)

/-- Reflection symmetry of a measure is preserved under `smallJumpMeasure`. -/
theorem map_neg_smallJumpMeasure {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hsym : ν.map Neg.neg = ν) (η : ℝ) :
    (smallJumpMeasure ν η).map Neg.neg = smallJumpMeasure ν η := by
  by_cases hfin : ν Set.univ < ⊤
  · simp [hfin]
  · rw [smallJumpMeasure_of_eq_top (top_unique (not_lt.mp hfin))]
    exact map_neg_restrict_of_sym hsym
      (isOpen_lt continuous_norm continuous_const).measurableSet (by ext z; simp)

namespace LevyTriplet

/-- For a driftless Lévy triplet with symmetric Lévy measure, `smallJump` has zero drift because
the compensating big-jump drift integral vanishes by oddness. -/
theorem smallJump_drift_eq_zero {τ : LevyTriplet d} (hdrift : τ.drift = 0)
    (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure) (η : ℝ) :
    (τ.smallJump η).drift = 0 := by
  rw [smallJump_drift, hdrift, zero_sub, neg_eq_zero]
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / (1 + ‖z‖ ^ 2)) • z :=
    (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      fun z ↦ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne').smul continuous_id
  exact integral_eq_zero_of_odd (map_neg_bigJumpMeasure hsym η) hcont.aestronglyMeasurable
    fun z ↦ by simp [smul_neg]

/-- `smallJump` preserves vanishing Gaussian covariance. -/
theorem smallJump_cov_eq_zero {τ : LevyTriplet d} (hcov : τ.cov = 0) (η : ℝ) :
    (τ.smallJump η).cov = 0 := by
  rw [smallJump_cov, hcov]

/-- `smallJump` preserves reflection symmetry of the Lévy measure. -/
theorem map_neg_smallJump_levyMeasure {τ : LevyTriplet d}
    (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure) (η : ℝ) :
    (τ.smallJump η).levyMeasure.map Neg.neg = (τ.smallJump η).levyMeasure := by
  rw [smallJump_levyMeasure]
  exact map_neg_smallJumpMeasure hsym η

end LevyTriplet

private lemma one_sub_cos_bounds (θ : ℝ) :
    0 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  refine ⟨by linarith [Real.cos_le_one θ], ?_⟩
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  nlinarith

private lemma integrable_one_sub_cos {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMeasure ν) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ 1 - Real.cos ⟪z, u⟫_ℝ) ν := by
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ 1 - Real.cos ⟪z, u⟫_ℝ :=
    continuous_const.sub (Real.continuous_cos.comp (continuous_id.inner continuous_const))
  refine (hν.integrable_min_one_norm_sq.const_mul (max 2 (‖u‖ ^ 2 / 2))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hb := one_sub_cos_bounds ⟪z, u⟫_ℝ
  rw [Real.norm_of_nonneg hb.1]
  by_cases hz : ‖z‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg z])]
    have hcs : ⟪z, u⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [← sq_abs ⟪z, u⟫_ℝ, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z u) 2
    exact hb.2.trans ((by linarith : ⟪z, u⟫_ℝ ^ 2 / 2 ≤ (‖u‖ ^ 2 / 2) * ‖z‖ ^ 2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  · rw [min_eq_left (by nlinarith [not_le.mp hz]), mul_one]
    exact (show 1 - Real.cos ⟪z, u⟫_ℝ ≤ 2 by linarith [Real.neg_one_le_cos ⟪z, u⟫_ℝ]).trans
      (le_max_left _ _)

/-- For a symmetric pure-jump Lévy triplet ($\tau.\mathrm{drift} = 0$, $\tau.\mathrm{cov} = 0$,
$\tau.\mathrm{levyMeasure} \circ (-\mathrm{id})^{-1} = \tau.\mathrm{levyMeasure}$), the
Lévy–Khintchine characteristic exponent is purely real and nonpositive:
$\Psi_\tau(u) = -\int_{\mathbb{R}^d} (1 - \cos \langle z, u \rangle)\,\mathrm{d}\nu(z)$. -/
theorem levyKhintchineExponent_eq_neg_integral_one_sub_cos {τ : LevyTriplet d}
    (hdrift : τ.drift = 0) (hcov : τ.cov = 0)
    (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure) (u : EuclideanSpace ℝ (Fin d)) :
    levyKhintchineExponent τ u =
      -((∫ z, (1 - Real.cos ⟪z, u⟫_ℝ) ∂τ.levyMeasure : ℝ) : ℂ) := by
  rw [levyKhintchineExponent_def, hdrift, hcov]
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Matrix.zero_mulVec, dotProduct_zero,
    mul_zero, sub_self, zero_add]
  have hint := integrable_levyKhintchineKernel τ.isLevyMeasure u
  have hint_neg : Integrable (fun z ↦ levyKhintchineKernel u (-z)) τ.levyMeasure := by
    have hmap : Integrable (levyKhintchineKernel u) (τ.levyMeasure.map Neg.neg) := by rwa [hsym]
    exact hmap.comp_measurable measurable_neg
  have havg : ∫ z, levyKhintchineKernel u z ∂τ.levyMeasure =
      ((1 / 2 : ℝ) : ℂ) * ∫ z, (levyKhintchineKernel u z + levyKhintchineKernel u (-z))
        ∂τ.levyMeasure := by
    rw [integral_add hint hint_neg,
      integral_comp_neg_of_map_neg_eq hsym hint.aestronglyMeasurable]
    push_cast; ring
  have hpair : ∀ z : EuclideanSpace ℝ (Fin d),
      levyKhintchineKernel u z + levyKhintchineKernel u (-z) =
        ((-2 * (1 - Real.cos ⟪z, u⟫_ℝ) : ℝ) : ℂ) := fun z ↦ by
    rw [levyKhintchineKernel_def, levyKhintchineKernel_def, inner_neg_left, norm_neg]
    have hexp1 := Complex.exp_mul_I (⟪z, u⟫_ℝ : ℂ)
    have hexp2 := Complex.exp_mul_I ((-⟪z, u⟫_ℝ : ℝ) : ℂ)
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] at hexp1 hexp2
    simp only [Complex.ofReal_neg]
    rw [hexp1, hexp2]; push_cast; ring
  rw [havg]
  simp_rw [hpair, integral_complex_ofReal, integral_const_mul]
  push_cast; ring

/-- The Lévy–Khintchine semigroup of a symmetric pure-jump Lévy triplet is reflection-symmetric at
every time $t \in \mathbb{R}_{\ge 0}$. -/
theorem map_neg_levyKhintchineSemigroup {τ : LevyTriplet d} (hdrift : τ.drift = 0)
    (hcov : τ.cov = 0) (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure) (t : ℝ≥0) :
    (levyKhintchineSemigroup τ t).map Neg.neg = levyKhintchineSemigroup τ t := by
  let : IsProbabilityMeasure ((levyKhintchineSemigroup τ t).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  refine levyKhintchineSemigroup_eq_of_charFun fun u ↦ ?_
  have hchar_neg : charFun ((levyKhintchineSemigroup τ t).map Neg.neg) u =
      charFun (levyKhintchineSemigroup τ t) (-u) := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((⟪x, u⟫_ℝ : ℂ) * Complex.I) := by fun_prop
    rw [charFun_apply, charFun_apply,
      integral_map measurable_neg.aemeasurable hcont.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [inner_neg_left, inner_neg_right])
  rw [hchar_neg, charFun_levyKhintchineSemigroup,
    levyKhintchineExponent_eq_neg_integral_one_sub_cos hdrift hcov hsym (-u),
    levyKhintchineExponent_eq_neg_integral_one_sub_cos hdrift hcov hsym u]
  have hint_eq : (∫ z, (1 - Real.cos ⟪z, -u⟫_ℝ) ∂τ.levyMeasure) =
      ∫ z, (1 - Real.cos ⟪z, u⟫_ℝ) ∂τ.levyMeasure :=
    integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [inner_neg_right, Real.cos_neg])
  rw [hint_eq]

private lemma continuous_coord (i : Fin d) :
    Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ z i :=
  PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i

private lemma integrableOn_norm_sq_lt {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMeasure ν) (η : ℝ) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) {z | ‖z‖ < η} ν := by
  have hS : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | ‖z‖ < η} :=
    isOpen_lt continuous_norm continuous_const |>.measurableSet
  rw [IntegrableOn]
  refine ((hν.integrable_min_one_norm_sq.const_mul (max 1 (η ^ 2))).restrict).mono'
    (continuous_norm.pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hS] with z (hz : ‖z‖ < η)
  rw [Real.norm_of_nonneg (sq_nonneg ‖z‖)]
  by_cases hz1 : ‖z‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg z])]
    exact le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)
  · rw [min_eq_left (by nlinarith [not_le.mp hz1]), mul_one]
    exact (pow_le_pow_left₀ (norm_nonneg z) hz.le 2).trans (le_max_right _ _)

private lemma lintegral_coord_sq_smallJump_le {τ : LevyTriplet d} (hdrift : τ.drift = 0)
    (hcov : τ.cov = 0) (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure) (η : ℝ)
    (t : ℝ≥0) (i : Fin d) :
    ∫⁻ w, ENNReal.ofReal ((w i) ^ 2) ∂(levyKhintchineSemigroup (τ.smallJump η) t) ≤
      ENNReal.ofReal ((t : ℝ) * ∫ z in {z | ‖z‖ < η}, (z i) ^ 2 ∂τ.levyMeasure) := by
  set μ := levyKhintchineSemigroup (τ.smallJump η) t
  set νs := smallJumpMeasure τ.levyMeasure η
  have hcoord_le : ∀ z : EuclideanSpace ℝ (Fin d), (z i) ^ 2 ≤ ‖z‖ ^ 2 := fun z ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun j : Fin d ↦ (z j) ^ 2) (fun j _ ↦ sq_nonneg (z j))
        (Finset.mem_univ i)
  have hint_lt : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ (z i) ^ 2)
      {z | ‖z‖ < η} τ.levyMeasure :=
    (integrableOn_norm_sq_lt τ.isLevyMeasure η).mono'
      ((continuous_coord i).pow 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hcoord_le z)
  have hint_νs : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (z i) ^ 2) νs := by
    by_cases hfin : τ.levyMeasure Set.univ < ⊤
    · simp [νs, hfin]
    · rw [show νs = τ.levyMeasure.restrict {z | ‖z‖ < η} from
        smallJumpMeasure_of_eq_top (top_unique (not_lt.mp hfin)) η]
      exact hint_lt
  have hint_νs_le : ∫ z, (z i) ^ 2 ∂νs ≤ ∫ z in {z | ‖z‖ < η}, (z i) ^ 2 ∂τ.levyMeasure := by
    by_cases hfin : τ.levyMeasure Set.univ < ⊤
    · simp only [νs, smallJumpMeasure_of_lt_top hfin, integral_zero_measure]
      exact integral_nonneg fun z ↦ sq_nonneg _
    · rw [show νs = τ.levyMeasure.restrict {z | ‖z‖ < η} from
        smallJumpMeasure_of_eq_top (top_unique (not_lt.mp hfin)) η]
  let m (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  let g (k : ℕ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
    2 * (1 - Real.cos (m k * w i)) / m k ^ 2
  have hm_pos (k : ℕ) : 0 < m k := by dsimp only [m]; positivity
  have hg_nn (k : ℕ) (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ g k w :=
    div_nonneg (mul_nonneg zero_le_two (one_sub_cos_bounds _).1) (sq_nonneg _)
  have hg_cont (k : ℕ) : Continuous (g k) :=
    (continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.mul (continuous_coord i))))).div_const _
  have hg_step (k : ℕ) :
      ∫⁻ w, ENNReal.ofReal (g k w) ∂μ ≤
        ENNReal.ofReal ((t : ℝ) * ∫ z in {z | ‖z‖ < η}, (z i) ^ 2 ∂τ.levyMeasure) := by
    let u : EuclideanSpace ℝ (Fin d) := m k • EuclideanSpace.single i 1
    have hinner : ∀ z : EuclideanSpace ℝ (Fin d), ⟪z, u⟫_ℝ = m k * z i := fun z ↦ by
      simp [u, PiLp.inner_apply]
    have hg_int : Integrable (g k) μ :=
      Integrable.of_bound (hg_cont k).aestronglyMeasurable (4 / m k ^ 2) (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (hg_nn k w)]
        exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (m k * w i)])
          (sq_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ (hg_nn k))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hchar_μ : (charFun μ u).re = ∫ w, Real.cos (m k * w i) ∂μ := by
      have hexp_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp ((⟪w, u⟫_ℝ : ℂ) * Complex.I)) μ :=
        Integrable.of_bound (by fun_prop) 1
          (ae_of_all _ fun w ↦ by simp [Complex.norm_exp_ofReal_mul_I])
      rw [charFun_apply]
      have hre := Complex.reCLM.integral_comp_comm hexp_int
      simp only [Complex.reCLM_apply] at hre
      rw [← hre]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only
      rw [hinner w, Complex.exp_ofReal_mul_I_re]
    have hcos_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.cos (m k * w i)) μ :=
      Integrable.of_bound
        (Real.continuous_cos.comp (continuous_const.mul (continuous_coord i))).aestronglyMeasurable
        1 (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
    have hint_diff : ∫ w, (1 - Real.cos (m k * w i)) ∂μ = 1 - (charFun μ u).re := by
      rw [integral_sub (integrable_const 1) hcos_int, integral_const, probReal_univ, smul_eq_mul,
        one_mul, hchar_μ]
    have hchar_lk : (charFun μ u).re =
        Real.exp (-(t : ℝ) * ∫ z, (1 - Real.cos (m k * z i)) ∂νs) := by
      rw [charFun_levyKhintchineSemigroup,
        levyKhintchineExponent_eq_neg_integral_one_sub_cos
          (LevyTriplet.smallJump_drift_eq_zero hdrift hsym η)
          (LevyTriplet.smallJump_cov_eq_zero hcov η)
          (LevyTriplet.map_neg_smallJump_levyMeasure hsym η) u,
        LevyTriplet.smallJump_levyMeasure]
      simp_rw [hinner]
      have hcast : (t : ℂ) * -((∫ z, (1 - Real.cos (m k * z i)) ∂νs : ℝ) : ℂ) =
          ((-(t : ℝ) * ∫ z, (1 - Real.cos (m k * z i)) ∂νs : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.exp_ofReal_re]
    have hexp_le : 1 - (charFun μ u).re ≤ (t : ℝ) * ∫ z, (1 - Real.cos (m k * z i)) ∂νs := by
      rw [hchar_lk]
      linarith [Real.add_one_le_exp (-(t : ℝ) * ∫ z, (1 - Real.cos (m k * z i)) ∂νs)]
    have hcos_νs : ∫ z, (1 - Real.cos (m k * z i)) ∂νs ≤
        (m k ^ 2 / 2) * ∫ z in {z | ‖z‖ < η}, (z i) ^ 2 ∂τ.levyMeasure := by
      have hint1 := integrable_one_sub_cos (isLevyMeasure_smallJumpMeasure τ.isLevyMeasure η) u
      simp_rw [hinner] at hint1
      calc ∫ z, (1 - Real.cos (m k * z i)) ∂νs
            ≤ ∫ z, (m k ^ 2 / 2) * (z i) ^ 2 ∂νs :=
              integral_mono hint1 (hint_νs.const_mul _) fun z ↦
                (one_sub_cos_bounds _).2.trans_eq (by ring)
        _ = (m k ^ 2 / 2) * ∫ z, (z i) ^ 2 ∂νs := integral_const_mul _ _
        _ ≤ (m k ^ 2 / 2) * ∫ z in {z | ‖z‖ < η}, (z i) ^ 2 ∂τ.levyMeasure :=
              mul_le_mul_of_nonneg_left hint_νs_le (by positivity)
    rw [show g k = fun w ↦ (2 / m k ^ 2) * (1 - Real.cos (m k * w i)) by ext w; dsimp [g]; ring,
      integral_const_mul, hint_diff]
    calc (2 / m k ^ 2) * (1 - (charFun μ u).re)
          ≤ (2 / m k ^ 2) * ((t : ℝ) * ((m k ^ 2 / 2) *
              ∫ z in {z | ‖z‖ < η}, (z i) ^ 2 ∂τ.levyMeasure)) :=
            mul_le_mul_of_nonneg_left
              (hexp_le.trans (mul_le_mul_of_nonneg_left hcos_νs t.coe_nonneg)) (by positivity)
      _ = (t : ℝ) * ∫ z in {z | ‖z‖ < η}, (z i) ^ 2 ∂τ.levyMeasure := by
            field_simp [(hm_pos k).ne']
  have hg_lim : ∀ w : EuclideanSpace ℝ (Fin d),
      Tendsto (fun k : ℕ ↦ ENNReal.ofReal (g k w)) atTop (𝓝 (ENNReal.ofReal ((w i) ^ 2))) := by
    intro w
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    by_cases hw : w i = 0
    · simp [g, hw]
    · have hm_lim : Tendsto m atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have harg_lim : Tendsto (fun k : ℕ ↦ m k * w i / 2) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (hm_lim.mul_const (w i)).div_const 2)
          (Eventually.of_forall fun k ↦ div_ne_zero (mul_ne_zero (hm_pos k).ne' hw) two_ne_zero)
      have hslope : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
        have h0 := (Real.hasDerivAt_sin 0).tendsto_slope_zero
        rw [Real.cos_zero] at h0
        exact h0.congr fun x ↦ by simp only [zero_add, Real.sin_zero, sub_zero, smul_eq_mul]; ring
      have hsin_sq : Tendsto (fun k : ℕ ↦ (w i) ^ 2 * (Real.sin (m k * w i / 2) /
          (m k * w i / 2)) ^ 2) atTop (𝓝 ((w i) ^ 2)) := by
        simpa using ((hslope.comp harg_lim).pow 2).const_mul ((w i) ^ 2)
      refine hsin_sq.congr fun k ↦ ?_
      have hcos : 1 - Real.cos (m k * w i) = 2 * Real.sin (m k * w i / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (m k * w i / 2)
        have hsc := Real.sin_sq_add_cos_sq (m k * w i / 2)
        rw [show 2 * (m k * w i / 2) = m k * w i by ring] at h2
        linarith
      dsimp only [g]; rw [hcos]; have hmk := (hm_pos k).ne'; field_simp [hmk, hw]
  calc ∫⁻ w, ENNReal.ofReal ((w i) ^ 2) ∂μ
        = ∫⁻ w, liminf (fun k : ℕ ↦ ENNReal.ofReal (g k w)) atTop ∂μ :=
          lintegral_congr fun w ↦ (hg_lim w).liminf_eq.symm
    _ ≤ liminf (fun k : ℕ ↦ ∫⁻ w, ENNReal.ofReal (g k w) ∂μ) atTop :=
          lintegral_liminf_le fun k ↦ ENNReal.measurable_ofReal.comp (hg_cont k).measurable
    _ ≤ ENNReal.ofReal ((t : ℝ) * ∫ z in {z | ‖z‖ < η}, (z i) ^ 2 ∂τ.levyMeasure) :=
          liminf_le_of_frequently_le' (Frequently.of_forall hg_step)

/-- **Small-jump second moment integrability**: for a symmetric pure-jump Lévy triplet $\tau$ and
any $\eta \in \mathbb{R}$, $w \mapsto \|w\|^2$ is integrable against
`levyKhintchineSemigroup (τ.smallJump η) t`. -/
theorem integrable_norm_sq_levyKhintchineSemigroup_smallJump {τ : LevyTriplet d}
    (hdrift : τ.drift = 0) (hcov : τ.cov = 0)
    (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure) (η : ℝ) (t : ℝ≥0) :
    Integrable (fun w ↦ ‖w‖ ^ 2) (levyKhintchineSemigroup (τ.smallJump η) t) := by
  set μ := levyKhintchineSemigroup (τ.smallJump η) t
  refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hsum : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖‖w‖ ^ 2‖ₑ = ∑ i : Fin d, ENNReal.ofReal ((w i) ^ 2) := fun w ↦ by
    rw [Real.eNorm_eq_ofReal (sq_nonneg ‖w‖), PiLp.norm_sq_eq_of_L2]
    simp_rw [Real.norm_eq_abs, sq_abs]
    exact ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg (w i)
  simp_rw [hsum]
  rw [lintegral_finsetSum Finset.univ
    (f := fun (i : Fin d) (w : EuclideanSpace ℝ (Fin d)) ↦ ENNReal.ofReal ((w i) ^ 2)) fun i _ ↦
    ENNReal.measurable_ofReal.comp ((continuous_coord i).pow 2).measurable]
  exact ENNReal.sum_lt_top.mpr fun i _ ↦
    (lintegral_coord_sq_smallJump_le hdrift hcov hsym η t i).trans_lt ENNReal.ofReal_lt_top

/-- **Small-jump second moment bound**: for a symmetric pure-jump Lévy triplet $\tau$, threshold
$\eta \in \mathbb{R}$, and time $t \in \mathbb{R}_{\ge 0}$,
$\int \|w\|^2\,\mathrm{d}P_t^{\tau_\eta}(w) \le t \int_{\|z\| < \eta} \|z\|^2\,\mathrm{d}\nu(z)$. -/
theorem integral_norm_sq_levyKhintchineSemigroup_smallJump_le {τ : LevyTriplet d}
    (hdrift : τ.drift = 0) (hcov : τ.cov = 0)
    (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure) (η : ℝ) (t : ℝ≥0) :
    ∫ w, ‖w‖ ^ 2 ∂(levyKhintchineSemigroup (τ.smallJump η) t) ≤
      (t : ℝ) * ∫ z in {z | ‖z‖ < η}, ‖z‖ ^ 2 ∂τ.levyMeasure := by
  set μ := levyKhintchineSemigroup (τ.smallJump η) t
  have hint_μ := integrable_norm_sq_levyKhintchineSemigroup_smallJump hdrift hcov hsym η t
  have hcoord_int_μ (i : Fin d) : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (w i) ^ 2) μ :=
    hint_μ.mono' ((continuous_coord i).pow 2).aestronglyMeasurable (ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), PiLp.norm_sq_eq_of_L2]
      simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun j : Fin d ↦ (w j) ^ 2) (fun j _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
  have hint_lt := integrableOn_norm_sq_lt τ.isLevyMeasure η
  have hcoord_int_lt (i : Fin d) :
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ (z i) ^ 2) {z | ‖z‖ < η} τ.levyMeasure :=
    hint_lt.mono' ((continuous_coord i).pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), PiLp.norm_sq_eq_of_L2]
      simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun j : Fin d ↦ (z j) ^ 2) (fun j _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
  have hcoord_le (i : Fin d) :
      ∫ w, (w i) ^ 2 ∂μ ≤ (t : ℝ) * ∫ z in {z | ‖z‖ < η}, (z i) ^ 2 ∂τ.levyMeasure := by
    have h1 := lintegral_coord_sq_smallJump_le hdrift hcov hsym η t i
    rw [← ofReal_integral_eq_lintegral_ofReal (hcoord_int_μ i)
      (ae_of_all _ fun w ↦ sq_nonneg _)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg t.coe_nonneg (integral_nonneg fun z ↦ sq_nonneg _))).mp h1
  have hnorm_eq : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 = ∑ i : Fin d, (z i) ^ 2 := fun z ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_eq]
  rw [integral_finsetSum _ fun i _ ↦ hcoord_int_μ i,
    integral_finsetSum _ fun i _ ↦ hcoord_int_lt i, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hcoord_le i

end SmallJumpSecondMoment

/-! ### Uniform short-time generator limit on closed balls -/

section UniformGeneratorLimit

variable {d : ℕ}

private lemma abs_integral_compoundPoisson_sub_self_sub_gen_le
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) {M₀ : ℝ}
    (hbd : ∀ x, |g x| ≤ M₀) {t : ℝ≥0} (ht1 : t ≤ 1) (y : EuclideanSpace ℝ (Fin d)) :
    |(∫ z, g z ∂(Measure.dirac y ∗ compoundPoissonSemigroup ν t)) - g y -
        (t : ℝ) * compoundPoissonGenerator ν g y| ≤
      (t : ℝ) ^ 2 * ((2 * ν.real Set.univ) ^ 2 * M₀ * Real.exp (2 * ν.real Set.univ)) := by
  have htsum := integral_dirac_conv_compoundPoissonSemigroup_eq_tsum_generator ν hg hbd t y
  have hsum0 := summable_pow_div_factorial_mul_iterate_compoundPoissonGenerator ν hbd (t : ℝ) y
  have hsum1 := (summable_nat_add_iff 1).mpr hsum0
  have hsum2 := (summable_nat_add_iff 1).mpr hsum1
  rw [hsum0.tsum_eq_zero_add, hsum1.tsum_eq_zero_add] at htsum
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Function.iterate_zero_apply,
    one_mul, zero_add, pow_one, Nat.factorial_one, Function.iterate_one] at htsum
  have hrem_eq : (∫ z, g z ∂(Measure.dirac y ∗ compoundPoissonSemigroup ν t)) - g y -
      (t : ℝ) * compoundPoissonGenerator ν g y =
      ∑' n : ℕ, ((t : ℝ) ^ (n + 2) / ((n + 2) ! : ℝ)) *
        (compoundPoissonGenerator ν)^[n + 2] g y := by linarith
  rw [hrem_eq]
  have hdom : Summable fun n : ℕ ↦ (t : ℝ) ^ 2 * ((2 * ν.real Set.univ) ^ 2 * M₀) *
      ((2 * ν.real Set.univ) ^ n / (n ! : ℝ)) :=
    (Real.summable_pow_div_factorial (2 * ν.real Set.univ)).mul_left _
  calc |∑' n : ℕ, ((t : ℝ) ^ (n + 2) / ((n + 2) ! : ℝ)) *
          (compoundPoissonGenerator ν)^[n + 2] g y|
        ≤ ∑' n : ℕ, |((t : ℝ) ^ (n + 2) / ((n + 2) ! : ℝ)) *
            (compoundPoissonGenerator ν)^[n + 2] g y| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum2.norm
    _ ≤ ∑' n : ℕ, (t : ℝ) ^ 2 * ((2 * ν.real Set.univ) ^ 2 * M₀) *
          ((2 * ν.real Set.univ) ^ n / (n ! : ℝ)) := by
          refine hsum2.abs.tsum_le_tsum (fun n ↦ ?_) hdom
          rw [abs_mul, abs_div, abs_pow, abs_of_nonneg t.coe_nonneg,
            abs_of_nonneg (Nat.cast_nonneg ((n + 2) !))]
          have ht_pow : (t : ℝ) ^ (n + 2) ≤ (t : ℝ) ^ 2 := by
            rw [pow_add]
            exact mul_le_of_le_one_left (sq_nonneg _)
              (pow_le_one₀ t.coe_nonneg (NNReal.coe_le_coe.mpr ht1))
          have hfac_le : (n ! : ℝ) ≤ ((n + 2) ! : ℝ) := by
            exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2)
          calc (t : ℝ) ^ (n + 2) / ((n + 2) ! : ℝ) *
                  |(compoundPoissonGenerator ν)^[n + 2] g y|
                ≤ (t : ℝ) ^ 2 / (n ! : ℝ) * ((2 * ν.real Set.univ) ^ (n + 2) * M₀) :=
              mul_le_mul (div_le_div₀ (sq_nonneg _) ht_pow (by positivity) hfac_le)
                (abs_iterate_compoundPoissonGenerator_le ν hbd (n + 2) y)
                (abs_nonneg _) (by positivity)
            _ = (t : ℝ) ^ 2 * ((2 * ν.real Set.univ) ^ 2 * M₀) *
                  ((2 * ν.real Set.univ) ^ n / (n ! : ℝ)) := by rw [pow_add]; ring
    _ = (t : ℝ) ^ 2 * ((2 * ν.real Set.univ) ^ 2 * M₀ * Real.exp (2 * ν.real Set.univ)) := by
          rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp (2 * ν.real Set.univ)).tsum_eq,
            ← Real.exp_eq_exp_ℝ]; ring

private lemma exists_smallJump_second_moment_lt {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMeasure ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ (∫ z in {z | ‖z‖ < η}, ‖z‖ ^ 2 ∂ν) < δ := by
  let r (k : ℕ) : ℝ := ((k : ℝ) + 2)⁻¹
  have hr_pos (k : ℕ) : 0 < r k := by dsimp only [r]; positivity
  have hr_lt1 (k : ℕ) : r k < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hS (k : ℕ) : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | ‖z‖ < r k} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hlim : Tendsto (fun k : ℕ ↦
      ∫ z, ({z : EuclideanSpace ℝ (Fin d) | ‖z‖ < r k}).indicator (fun z ↦ ‖z‖ ^ 2) z ∂ν)
      atTop (𝓝 (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ min 1 (‖z‖ ^ 2))
      (fun k ↦ (continuous_norm.pow 2).aestronglyMeasurable.indicator (hS k))
      hν.integrable_min_one_norm_sq (fun k ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
    · by_cases hz : ‖z‖ < r k
      · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _),
          min_eq_right (by nlinarith [norm_nonneg z, hr_lt1 k])]
      · rw [Set.indicator_of_notMem hz, norm_zero]; exact le_min zero_le_one (sq_nonneg _)
    · by_cases hz0 : z = 0
      · subst hz0
        have hind0 : ∀ k : ℕ,
            ({w : EuclideanSpace ℝ (Fin d) | ‖w‖ < r k}).indicator (fun w ↦ ‖w‖ ^ 2) 0 = 0 :=
          fun k ↦ by rw [Set.indicator_of_mem (by simpa using hr_pos k), norm_zero]; ring
        simp_rw [hind0]; exact tendsto_const_nhds
      · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hz0)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with k hk
        have hge : ‖z‖ ≥ r k := le_trans (by
          dsimp only [r]; rw [← one_div]
          exact one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (by omega : N + 1 ≤ k + 2)))
          hN.le
        exact (Set.indicator_of_notMem (not_lt.mpr hge) _).symm
  simp only [integral_zero] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  exact ⟨r k, hr_pos k, by rwa [integral_indicator (hS k)] at hk⟩

/-- **Uniform short-time generator limit on closed balls**: for a symmetric pure-jump Lévy triplet
$\tau$, if $f$ is uniformly continuous, globally bounded by $M$, and $C^2$ on $B(0, R)$ with
$\rho < R$, then $h^{-1}(\int f(y+w)\,\mathrm{d}P_h^\tau(w) - f(y))$ converges uniformly on
$\overline{B}(0, \rho)$ to `symJumpGenerator τ.levyMeasure f y` as $h \to 0^+$. -/
theorem uniform_tendsto_semigroup_generator_closedBall {τ : LevyTriplet d}
    (hdrift : τ.drift = 0) (hcov : τ.cov = 0)
    (hsym : τ.levyMeasure.map Neg.neg = τ.levyMeasure) {ρ R M : ℝ} (hρR : ρ < R)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_uc : UniformContinuous f) (hM : ∀ y, |f y| ≤ M)
    (hf_c2 : ContDiffOn ℝ 2 f (Metric.ball 0 R)) :
    ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
      |((∫ w, f (y + w) ∂(levyKhintchineSemigroup τ h.toNNReal)) - f y) / h -
        symJumpGenerator τ.levyMeasure f y| ≤ ε := by
  intro ε hε
  have hf_meas : Measurable f := hf_uc.continuous.measurable
  set M₀ : ℝ := max M 0
  have hf_bd : ∀ x, |f x| ≤ M₀ := fun x ↦ (hM x).trans (le_max_left _ _)
  obtain ⟨C₀, hC₀, hquad⟩ := exists_abs_symJumpDiff_le_of_contDiffOn_ball hρR hM hf_c2
  set C : ℝ := C₀ + 1
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  obtain ⟨η, hη, hV_lt⟩ := exists_smallJump_second_moment_lt τ.isLevyMeasure
    (show 0 < ε / (4 * C) by positivity)
  set V : ℝ := ∫ z in {z | ‖z‖ < η}, ‖z‖ ^ 2 ∂τ.levyMeasure
  have hV_nn : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  have hCV : C * V ≤ ε / 4 := by
    have := (lt_div_iff₀ (by positivity : 0 < 4 * C)).mp hV_lt; linarith
  set νb := bigJumpMeasure τ.levyMeasure η
  set νs := smallJumpMeasure τ.levyMeasure η
  let := isFiniteMeasure_bigJumpMeasure τ.isLevyMeasure hη
  set lam : ℝ := νb.real Set.univ
  have hlam_nn : 0 ≤ lam := measureReal_nonneg
  have hνb_sym : νb.map Neg.neg = νb := map_neg_bigJumpMeasure hsym η
  have hgen_split : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
      |compoundPoissonGenerator νb f y - symJumpGenerator τ.levyMeasure f y| ≤ ε / 8 := by
    intro y hy
    have hint_full := integrable_symJumpDiff_of_mem_closedBall τ.isLevyMeasure hf_meas hρR hM
      hf_c2 hy
    have hadd_meas := bigJumpMeasure_add_smallJumpMeasure τ.levyMeasure η
    rw [← hadd_meas] at hint_full
    have hgen_add : symJumpGenerator τ.levyMeasure f y =
        symJumpGenerator νb f y + symJumpGenerator νs f y := by
      rw [symJumpGenerator_apply, ← hadd_meas,
        integral_add_measure hint_full.left_of_add_measure hint_full.right_of_add_measure,
        symJumpGenerator_apply, symJumpGenerator_apply]; ring
    have hνb_eq : symJumpGenerator νb f y = compoundPoissonGenerator νb f y := by
      have hint1 : Integrable (fun z ↦ f (y + z) - f y) νb :=
        Integrable.of_bound
          (((hf_meas.comp (measurable_const_add y)).sub measurable_const).aestronglyMeasurable)
          (2 * M₀) (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs]; linarith [abs_sub (f (y + z)) (f y), hf_bd (y + z), hf_bd y])
      have hint2 : Integrable (fun z ↦ f (y - z) - f y) νb := by
        have hm : Integrable (fun z ↦ f (y + z) - f y) (νb.map Neg.neg) := by rwa [hνb_sym]
        exact (hm.comp_measurable measurable_neg).congr (ae_of_all _ fun z ↦ by
          change f (y + -z) - f y = f (y - z) - f y; rw [← sub_eq_add_neg])
      rw [symJumpGenerator_apply, compoundPoissonGenerator_apply,
        show (fun z ↦ f (y + z) + f (y - z) - 2 * f y) =
          fun z ↦ (f (y + z) - f y) + (f (y - z) - f y) by ext; ring,
        integral_add hint1 hint2]
      have hneg_eq := integral_comp_neg_of_map_neg_eq hνb_sym hint1.aestronglyMeasurable
      simp only [← sub_eq_add_neg] at hneg_eq; linarith
    have hνs_le : |symJumpGenerator νs f y| ≤ (C / 2) * V := by
      rw [symJumpGenerator_apply, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      by_cases hfin : τ.levyMeasure Set.univ < ⊤
      · simp only [νs, smallJumpMeasure_of_lt_top hfin, integral_zero_measure, abs_zero, mul_zero]
        positivity
      · have hνs_def : νs = τ.levyMeasure.restrict {z | ‖z‖ < η} :=
          smallJumpMeasure_of_eq_top (top_unique (not_lt.mp hfin)) η
        have hint_sub : Integrable (fun z ↦ f (y + z) + f (y - z) - 2 * f y)
            (τ.levyMeasure.restrict {z | ‖z‖ < η}) := by
          rw [← hνs_def]; exact hint_full.right_of_add_measure
        rw [hνs_def]
        have hnorm_le : |∫ z in {z | ‖z‖ < η}, (f (y + z) + f (y - z) - 2 * f y) ∂τ.levyMeasure| ≤
            ∫ z in {z | ‖z‖ < η}, |f (y + z) + f (y - z) - 2 * f y| ∂τ.levyMeasure := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := τ.levyMeasure.restrict {z | ‖z‖ < η})
              (fun z ↦ f (y + z) + f (y - z) - 2 * f y)
        have hmono_le : ∫ z in {z | ‖z‖ < η}, |f (y + z) + f (y - z) - 2 * f y| ∂τ.levyMeasure ≤
            ∫ z in {z | ‖z‖ < η}, C * ‖z‖ ^ 2 ∂τ.levyMeasure := by
          refine integral_mono hint_sub.abs
            ((integrableOn_norm_sq_lt τ.isLevyMeasure η).const_mul C) fun z ↦ ?_
          have hq := (hquad y hy z).2; have hz2 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
          dsimp only [C]; nlinarith
        calc (1 / 2 : ℝ) * |∫ z in {z | ‖z‖ < η}, (f (y + z) + f (y - z) - 2 * f y) ∂τ.levyMeasure|
              ≤ (1 / 2 : ℝ) * ∫ z in {z | ‖z‖ < η}, C * ‖z‖ ^ 2 ∂τ.levyMeasure :=
                mul_le_mul_of_nonneg_left (hnorm_le.trans hmono_le) (by norm_num)
          _ = (C / 2) * V := by rw [integral_const_mul]; dsimp only [V]; ring
    rw [hgen_add, hνb_eq]
    have hdiff_eq : compoundPoissonGenerator νb f y -
        (compoundPoissonGenerator νb f y + symJumpGenerator νs f y) = -symJumpGenerator νs f y := by
      ring
    rw [hdiff_eq, abs_neg]; linarith
  obtain ⟨δ', hδ'_pos, hδ'_uc⟩ := Metric.uniformContinuous_iff.mp hf_uc
    (ε / (16 * (lam + 1))) (by positivity)
  have hf_mod : ∀ x w : EuclideanSpace ℝ (Fin d),
      |f (x + w) - f x| ≤ ε / (16 * (lam + 1)) + (2 * M₀ / δ' ^ 2) * ‖w‖ ^ 2 := fun x w ↦ by
    by_cases hw : ‖w‖ < δ'
    · have hlt : |f (x + w) - f x| < ε / (16 * (lam + 1)) := by
        simpa [Real.dist_eq] using hδ'_uc (by simpa [dist_eq_norm] using hw)
      exact hlt.le.trans (le_add_of_nonneg_right (by positivity))
    · have hw_ge : δ' ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hδ'_pos.le (not_lt.mp hw) 2
      have hbd2 : |f (x + w) - f x| ≤ 2 * M₀ := by
        linarith [abs_sub (f (x + w)) (f x), hf_bd (x + w), hf_bd x]
      calc |f (x + w) - f x| ≤ 2 * M₀ := hbd2
        _ = (2 * M₀ / δ' ^ 2) * δ' ^ 2 := by field_simp [hδ'_pos.ne']
        _ ≤ (2 * M₀ / δ' ^ 2) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hw_ge (by positivity)
        _ ≤ ε / (16 * (lam + 1)) + (2 * M₀ / δ' ^ 2) * ‖w‖ ^ 2 :=
          le_add_of_nonneg_left (by positivity)
  set K₁ : ℝ := 2 * M₀ * V / δ' ^ 2 + 1
  set K₂ : ℝ := (2 * lam) ^ 2 * M₀ * Real.exp (2 * lam) + 1
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  have hK₂_pos : 0 < K₂ := by dsimp only [K₂]; positivity
  set h₀ : ℝ := min 1 (min (ε / (16 * (lam + 1) * K₁)) (ε / (4 * K₂)))
  have hh₀_pos : 0 < h₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hh₀_pos] with h ⟨hh_pos, hh_lt⟩ y hy
  have hh_K₁ : h * (2 * M₀ * V / δ' ^ 2) ≤ ε / (16 * (lam + 1)) := by
    have hle := hh_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc h * (2 * M₀ * V / δ' ^ 2) ≤ h * K₁ := by gcongr; dsimp only [K₁]; linarith
      _ ≤ (ε / (16 * (lam + 1) * K₁)) * K₁ := mul_le_mul_of_nonneg_right hle hK₁_pos.le
      _ = ε / (16 * (lam + 1)) := by field_simp [hK₁_pos.ne']
  have hh_K₂ : h * ((2 * lam) ^ 2 * M₀ * Real.exp (2 * lam)) ≤ ε / 4 := by
    have hle := hh_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc h * ((2 * lam) ^ 2 * M₀ * Real.exp (2 * lam)) ≤ h * K₂ := by
          gcongr; dsimp only [K₂]; linarith
      _ ≤ (ε / (4 * K₂)) * K₂ := mul_le_mul_of_nonneg_right hle hK₂_pos.le
      _ = ε / 4 := by field_simp [hK₂_pos.ne']
  set t : ℝ≥0 := h.toNNReal
  have ht_coe : (t : ℝ) = h := Real.coe_toNNReal h hh_pos.le
  have ht_le1 : t ≤ 1 := by
    rw [← NNReal.coe_le_coe, ht_coe, NNReal.coe_one]; exact hh_lt.le.trans (min_le_left _ _)
  set Pb := compoundPoissonSemigroup νb t
  set Ps := levyKhintchineSemigroup (τ.smallJump η) t
  set gh : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ w, f (x + w) ∂Ps
  have hgh_meas : Measurable gh :=
    (hf_uc.continuous.comp continuous_add).stronglyMeasurable.integral_prod_right'.measurable
  have hgh_bd : ∀ x, |gh x| ≤ M₀ := fun x ↦ by
    have hint : Integrable (fun w ↦ f (x + w)) Ps :=
      Integrable.of_bound (hf_uc.continuous.comp (continuous_const_add x)).aestronglyMeasurable M₀
        (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hf_bd (x + w))
    calc |gh x| ≤ ∫ w, ‖f (x + w)‖ ∂Ps := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun w ↦ f (x + w))
      _ ≤ ∫ _, M₀ ∂Ps := integral_mono hint.norm (integrable_const M₀) fun w ↦ by
          simpa [Real.norm_eq_abs] using hf_bd (x + w)
      _ = M₀ := by rw [integral_const, probReal_univ, one_smul]
  have hconv_eq : (∫ w, f (y + w) ∂(levyKhintchineSemigroup τ t)) =
      ∫ z, gh z ∂(Measure.dirac y ∗ Pb) := by
    have hshift : Continuous fun w ↦ f (y + w) := hf_uc.continuous.comp (continuous_const_add y)
    have hconv_int : Integrable (fun w ↦ f (y + w)) (Pb ∗ Ps) :=
      Integrable.of_bound hshift.aestronglyMeasurable M₀
        (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hf_bd (y + w))
    rw [levyKhintchineSemigroup_eq_conv_bigJump τ hη t, integral_conv hconv_int,
      Measure.dirac_conv,
      integral_map (measurable_const_add y).aemeasurable hgh_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [Function.comp_apply, gh]; simp_rw [add_assoc]
  have hPs_sym : Ps.map Neg.neg = Ps :=
    map_neg_levyKhintchineSemigroup (LevyTriplet.smallJump_drift_eq_zero hdrift hsym η)
      (LevyTriplet.smallJump_cov_eq_zero hcov η)
      (LevyTriplet.map_neg_smallJump_levyMeasure hsym η) t
  have hPs_sq_int : Integrable (fun w ↦ ‖w‖ ^ 2) Ps :=
    integrable_norm_sq_levyKhintchineSemigroup_smallJump hdrift hcov hsym η t
  have hPs_sq_le : ∫ w, ‖w‖ ^ 2 ∂Ps ≤ h * V := by
    simpa only [ht_coe] using
      integral_norm_sq_levyKhintchineSemigroup_smallJump_le hdrift hcov hsym η t
  have hterm0 : |(gh y - f y) / h| ≤ ε / 8 := by
    have hint1 : Integrable (fun w ↦ f (y + w)) Ps :=
      Integrable.of_bound (hf_uc.continuous.comp (continuous_const_add y)).aestronglyMeasurable M₀
        (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hf_bd (y + w))
    have hint2 : Integrable (fun w ↦ f (y - w)) Ps :=
      Integrable.of_bound
        (hf_uc.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable M₀
        (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hf_bd (y - w))
    have hneg_eq := integral_comp_neg_of_map_neg_eq hPs_sym hint1.aestronglyMeasurable
    simp only [← sub_eq_add_neg] at hneg_eq
    have hgh_diff : gh y - f y = (1 / 2 : ℝ) * ∫ w, (f (y + w) + f (y - w) - 2 * f y) ∂Ps := by
      have hsub : ∫ w, (f (y + w) + f (y - w) - 2 * f y) ∂Ps =
          (∫ w, (f (y + w) + f (y - w)) ∂Ps) - ∫ _, 2 * f y ∂Ps :=
        integral_sub (hint1.add hint2) (integrable_const (2 * f y))
      rw [integral_add hint1 hint2, integral_const, probReal_univ, one_smul] at hsub
      dsimp only [gh] at hneg_eq ⊢; linarith [hsub]
    have habs_int : |∫ w, (f (y + w) + f (y - w) - 2 * f y) ∂Ps| ≤ C * (h * V) := by
      calc |∫ w, (f (y + w) + f (y - w) - 2 * f y) ∂Ps|
            ≤ ∫ w, |f (y + w) + f (y - w) - 2 * f y| ∂Ps := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun w ↦ f (y + w) + f (y - w) - 2 * f y)
        _ ≤ ∫ w, C * ‖w‖ ^ 2 ∂Ps := by
              refine integral_mono ((hint1.add hint2).sub (integrable_const _)).abs
                (hPs_sq_int.const_mul C) fun w ↦ ?_
              exact ((hquad y hy w).2).trans (by dsimp only [C]; nlinarith [sq_nonneg ‖w‖])
        _ = C * ∫ w, ‖w‖ ^ 2 ∂Ps := integral_const_mul _ _
        _ ≤ C * (h * V) := mul_le_mul_of_nonneg_left hPs_sq_le hC_pos.le
    rw [hgh_diff, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_pos hh_pos]
    calc (1 / 2 : ℝ) * |∫ w, (f (y + w) + f (y - w) - 2 * f y) ∂Ps| / h
          ≤ (1 / 2 : ℝ) * (C * (h * V)) / h := by gcongr
      _ = (C / 2) * V := by field_simp [hh_pos.ne']
      _ ≤ ε / 8 := by linarith
  have hlam1_ne : lam + 1 ≠ 0 := by positivity
  have hgh_unif : ∀ x, |gh x - f x| ≤ ε / (8 * (lam + 1)) := fun x ↦ by
    have hint_x : Integrable (fun w ↦ f (x + w)) Ps :=
      Integrable.of_bound (hf_uc.continuous.comp (continuous_const_add x)).aestronglyMeasurable M₀
        (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hf_bd (x + w))
    have heq : gh x - f x = ∫ w, (f (x + w) - f x) ∂Ps := by
      have hsub := integral_sub hint_x (integrable_const (f x))
      rw [integral_const, probReal_univ, one_smul] at hsub; exact hsub.symm
    rw [heq]
    calc |∫ w, (f (x + w) - f x) ∂Ps| ≤ ∫ w, |f (x + w) - f x| ∂Ps := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun w ↦ f (x + w) - f x)
      _ ≤ ∫ w, (ε / (16 * (lam + 1)) + (2 * M₀ / δ' ^ 2) * ‖w‖ ^ 2) ∂Ps :=
          integral_mono (hint_x.sub (integrable_const _)).abs
            ((integrable_const _).add (hPs_sq_int.const_mul _)) (hf_mod x)
      _ = ε / (16 * (lam + 1)) + (2 * M₀ / δ' ^ 2) * ∫ w, ‖w‖ ^ 2 ∂Ps := by
          rw [integral_add (integrable_const _) (hPs_sq_int.const_mul _), integral_const,
            probReal_univ, one_smul, integral_const_mul]
      _ ≤ ε / (16 * (lam + 1)) + h * (2 * M₀ * V / δ' ^ 2) := by
          have h1 : (2 * M₀ / δ' ^ 2) * ∫ w, ‖w‖ ^ 2 ∂Ps ≤ (2 * M₀ / δ' ^ 2) * (h * V) := by gcongr
          linarith [show (2 * M₀ / δ' ^ 2) * (h * V) = h * (2 * M₀ * V / δ' ^ 2) by ring]
      _ ≤ ε / (16 * (lam + 1)) + ε / (16 * (lam + 1)) := add_le_add le_rfl hh_K₁
      _ = ε / (8 * (lam + 1)) := by field_simp [hlam1_ne]; ring
  have hterm1 : |compoundPoissonGenerator νb gh y - compoundPoissonGenerator νb f y| ≤ ε / 4 := by
    have hint_gh : Integrable (fun z ↦ gh (y + z) - gh y) νb :=
      Integrable.of_bound (((hgh_meas.comp (measurable_const_add y)).sub
        measurable_const).aestronglyMeasurable) (2 * M₀) (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]; linarith [abs_sub (gh (y + z)) (gh y), hgh_bd (y + z), hgh_bd y])
    have hint_f : Integrable (fun z ↦ f (y + z) - f y) νb :=
      Integrable.of_bound (((hf_meas.comp (measurable_const_add y)).sub
        measurable_const).aestronglyMeasurable) (2 * M₀) (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]; linarith [abs_sub (f (y + z)) (f y), hf_bd (y + z), hf_bd y])
    rw [compoundPoissonGenerator_apply, compoundPoissonGenerator_apply,
      ← integral_sub hint_gh hint_f]
    calc |∫ z, ((gh (y + z) - gh y) - (f (y + z) - f y)) ∂νb|
          ≤ ∫ z, |(gh (y + z) - gh y) - (f (y + z) - f y)| ∂νb := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun z ↦ (gh (y + z) - gh y) - (f (y + z) - f y))
      _ ≤ ∫ _, 2 * (ε / (8 * (lam + 1))) ∂νb :=
            integral_mono (hint_gh.sub hint_f).abs (integrable_const _) fun z ↦ by
              rw [show (gh (y + z) - gh y) - (f (y + z) - f y) =
                (gh (y + z) - f (y + z)) - (gh y - f y) by ring]
              linarith [abs_sub (gh (y + z) - f (y + z)) (gh y - f y),
                hgh_unif (y + z), hgh_unif y]
      _ = (ε / 4) * (lam / (lam + 1)) := by
            rw [integral_const, smul_eq_mul]; dsimp only [lam]; field_simp [hlam1_ne]; ring
      _ ≤ (ε / 4) * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = ε / 4 := mul_one _
  have htail := abs_integral_compoundPoisson_sub_self_sub_gen_le νb hgh_meas hgh_bd ht_le1 y
  rw [ht_coe] at htail
  have hterm2 : |((∫ z, gh z ∂(Measure.dirac y ∗ Pb)) - gh y -
      h * compoundPoissonGenerator νb gh y) / h| ≤ ε / 4 := by
    rw [abs_div, abs_of_pos hh_pos]
    calc |(∫ z, gh z ∂(Measure.dirac y ∗ Pb)) - gh y - h * compoundPoissonGenerator νb gh y| / h
          ≤ (h ^ 2 * ((2 * lam) ^ 2 * M₀ * Real.exp (2 * lam))) / h := by gcongr
      _ = h * ((2 * lam) ^ 2 * M₀ * Real.exp (2 * lam)) := by field_simp [hh_pos.ne']
      _ ≤ ε / 4 := hh_K₂
  rw [hconv_eq]
  have hdecomp : ((∫ z, gh z ∂(Measure.dirac y ∗ Pb)) - f y) / h -
      symJumpGenerator τ.levyMeasure f y =
      ((∫ z, gh z ∂(Measure.dirac y ∗ Pb)) - gh y - h * compoundPoissonGenerator νb gh y) / h +
        (gh y - f y) / h +
        (compoundPoissonGenerator νb gh y - compoundPoissonGenerator νb f y) +
        (compoundPoissonGenerator νb f y - symJumpGenerator τ.levyMeasure f y) := by
    field_simp [hh_pos.ne']; ring
  rw [hdecomp]
  have htri1 := abs_add_le
    (((∫ z, gh z ∂(Measure.dirac y ∗ Pb)) - gh y - h * compoundPoissonGenerator νb gh y) / h +
      (gh y - f y) / h + (compoundPoissonGenerator νb gh y - compoundPoissonGenerator νb f y))
    (compoundPoissonGenerator νb f y - symJumpGenerator τ.levyMeasure f y)
  have htri2 := abs_add_le
    (((∫ z, gh z ∂(Measure.dirac y ∗ Pb)) - gh y - h * compoundPoissonGenerator νb gh y) / h +
      (gh y - f y) / h)
    (compoundPoissonGenerator νb gh y - compoundPoissonGenerator νb f y)
  have htri3 := abs_add_le
    (((∫ z, gh z ∂(Measure.dirac y ∗ Pb)) - gh y - h * compoundPoissonGenerator νb gh y) / h)
    ((gh y - f y) / h)
  linarith [hgen_split y hy]

end UniformGeneratorLimit

end ProbabilityTheory
