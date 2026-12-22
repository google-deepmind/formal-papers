module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Fefferman–de la Llave Coulomb Identity in Three Dimensions

This module proves the three-dimensional Fefferman–de la Llave representation of the Coulomb
kernel $|x - y|^{-1}$ as a positive superposition of overlapping open-ball indicators:
$$\frac{1}{|x - y|}
  = \frac{1}{\pi} \int_0^\infty \frac{dr}{r^5} \int_{\mathbb{R}^3}
    \mathbf{1}_{B_r(z)}(x)\,\mathbf{1}_{B_r(z)}(y)\,dz.$$

Geometrically, for each radius $r > 0$, the inner integral is the Lebesgue measure of the lens
$B_r(x) \cap B_r(y)$ in $\mathbb{R}^3$, which vanishes when $\|x - y\| \ge 2r$ and equals
$\pi\bigl(\frac{4}{3}r^3 - \|x - y\| r^2 + \frac{1}{12}\|x - y\|^3\bigr)$ when $\|x - y\| < 2r$.
Integrating that lens volume against $\pi^{-1} r^{-5}\,dr$ over $(\|x - y\| / 2, \infty)$ yields
$\|x - y\|^{-1}$ for $x \ne y$, while on the diagonal $x = y$ the extended-real integral diverges
to $\infty = \|x - x\|^{-1}$.

## Main declarations

* `LiebThirring.ballIndicator`, `LiebThirring.ballIndicator_def`,
  `LiebThirring.ballIndicator_apply`: open-ball indicator
  $\mathbf{1}_{B_r(z)}(x) \in \{0, 1\}$ on $\mathbb{R}^3$.
* `LiebThirring.ballIndicator_nonneg`, `LiebThirring.ballIndicator_le_one`,
  `LiebThirring.ballIndicator_sq`, `LiebThirring.ballIndicator_symm`: elementary pointwise bounds,
  idempotence, and center-point symmetry.
* `LiebThirring.measurable_ballIndicator_uncurry`, `LiebThirring.measurable_ballIndicator`: joint
  measurability in $(r, z, x)$ and spatial measurability in $x$.
* `LiebThirring.lintegral_ballIndicator_self_eq`, `LiebThirring.lintegral_ballIndicator_mul_eq`,
  `LiebThirring.integrable_ballIndicator_mul`, `LiebThirring.integral_ballIndicator_mul_eq`:
  exact Lebesgue and Bochner evaluations of the two-ball intersection volume in $\mathbb{R}^3$.
* `LiebThirring.integrableOn_ballIndicator_coulomb`, `LiebThirring.feffermanDeLaLlave_real`,
  `LiebThirring.lintegral_ballIndicator_self_eq_top`, `LiebThirring.feffermanDeLaLlave_ennreal`,
  `LiebThirring.feffermanDeLaLlave_zero_single`: Bochner and `ℝ≥0∞` Fefferman–de la Llave
  identities, diagonal divergence, and unit-separation evaluation witness.

## References

* C. Fefferman and R. de la Llave, *Relativistic stability of matter. I*, Rev. Mat. Iberoam.
  **2** (1986), no. 1–2, 119–213.
* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace LiebThirring

/-! ### Open-Ball Indicator in Three Dimensions -/

/-- Indicator function of the open ball $B_r(z) \subset \mathbb{R}^3$: equals $1$ when
$\|x - z\| < r$ and $0$ otherwise. -/
def ballIndicator (r : ℝ) (z x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ‖x - z‖ < r then 1 else 0

/-- Definitional unfolding of `LiebThirring.ballIndicator`. -/
theorem ballIndicator_def (r : ℝ) (z x : EuclideanSpace ℝ (Fin 3)) :
    ballIndicator r z x = if ‖x - z‖ < r then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `LiebThirring.ballIndicator`. -/
@[simp]
theorem ballIndicator_apply (r : ℝ) (z x : EuclideanSpace ℝ (Fin 3)) :
    ballIndicator r z x = if ‖x - z‖ < r then 1 else 0 := by
  rw [ballIndicator]

/-- Pointwise nonnegativity of `LiebThirring.ballIndicator`. -/
theorem ballIndicator_nonneg (r : ℝ) (z x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ballIndicator r z x := by
  rw [ballIndicator_def]; split_ifs <;> norm_num

/-- Pointwise upper bound `ballIndicator r z x ≤ 1`. -/
theorem ballIndicator_le_one (r : ℝ) (z x : EuclideanSpace ℝ (Fin 3)) :
    ballIndicator r z x ≤ 1 := by
  rw [ballIndicator_def]; split_ifs <;> norm_num

/-- Idempotence `(ballIndicator r z x)^2 = ballIndicator r z x`. -/
theorem ballIndicator_sq (r : ℝ) (z x : EuclideanSpace ℝ (Fin 3)) :
    ballIndicator r z x ^ 2 = ballIndicator r z x := by
  rw [ballIndicator_def]; split_ifs <;> norm_num

/-- Symmetry between center and evaluation point: `ballIndicator r z x = ballIndicator r x z`. -/
theorem ballIndicator_symm (r : ℝ) (z x : EuclideanSpace ℝ (Fin 3)) :
    ballIndicator r z x = ballIndicator r x z := by
  simp only [ballIndicator_apply, norm_sub_rev]

/-- Joint measurability of `(r, z, x) ↦ ballIndicator r z x`. -/
theorem measurable_ballIndicator_uncurry :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ballIndicator p.1 p.2.1 p.2.2) := by
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
      ‖p.2.2 - p.2.1‖ < p.1} :=
    isOpen_lt ((continuous_snd.snd.sub continuous_snd.fst).norm) continuous_fst
  exact Measurable.ite hopen.measurableSet measurable_const measurable_const

/-- Spatial measurability of `x ↦ ballIndicator r z x`. -/
theorem measurable_ballIndicator (r : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    Measurable (ballIndicator r z) := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) | ‖x - z‖ < r} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  exact Measurable.ite hopen.measurableSet measurable_const measurable_const

/-! ### Two-Ball Intersection Volume in $\mathbb{R}^3$ -/

private theorem ballIndicator_mul_eq_indicator (r : ℝ) (x y z : EuclideanSpace ℝ (Fin 3)) :
    ballIndicator r z x * ballIndicator r z y = (ball x r ∩ ball y r).indicator 1 z := by
  by_cases h : z ∈ ball x r ∩ ball y r
  · rw [Set.indicator_of_mem h, Pi.one_apply, ballIndicator_def, ballIndicator_def,
      norm_sub_rev x z, norm_sub_rev y z]
    rcases h with ⟨hx, hy⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx hy
    simp [hx, hy]
  · rw [Set.indicator_of_notMem h, ballIndicator_def, ballIndicator_def,
      norm_sub_rev x z, norm_sub_rev y z]
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, not_and_or] at h
    rcases h with hx | hy
    · simp [hx]
    · simp [hy]

private theorem ofReal_ballIndicator_mul_eq_indicator (r : ℝ)
    (x y z : EuclideanSpace ℝ (Fin 3)) :
    ENNReal.ofReal (ballIndicator r z x * ballIndicator r z y) =
      (ball x r ∩ ball y r).indicator 1 z := by
  rw [ballIndicator_mul_eq_indicator]
  by_cases h : z ∈ ball x r ∩ ball y r <;> simp [h]

private theorem lintegral_ballIndicator_mul_eq_volume (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    (∫⁻ z : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (ballIndicator r z x * ballIndicator r z y)) =
      volume (ball x r ∩ ball y r) := by
  simp_rw [ofReal_ballIndicator_mul_eq_indicator]
  exact lintegral_indicator_one (isOpen_ball.inter isOpen_ball).measurableSet

/-- Self-overlap integral of `ballIndicator`: for $r > 0$,
$\int_{\mathbb{R}^3} \mathbf{1}_{B_r(z)}(x)^2\,dz = \frac{4}{3}\pi r^3$. -/
theorem lintegral_ballIndicator_self_eq {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (∫⁻ z : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (ballIndicator r z x * ballIndicator r z x)) =
      ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi * r ^ 3) := by
  rw [lintegral_ballIndicator_mul_eq_volume, Set.inter_self, EuclideanSpace.volume_ball_fin_three,
    ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le 3)]
  congr 1; ring

private def splitThreeFun (p : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm (p.1, p.2.ofLp))

private theorem measurePreserving_splitThreeFun :
    MeasurePreserving splitThreeFun
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2)))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  have h1 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (@WithLp.ofLp 2 (Fin 2 → ℝ)))
      volume volume := by
    rw [Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin 2)),
      Measure.volume_eq_prod ℝ (Fin 2 → ℝ)]
    exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 2))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  have h3 : MeasurePreserving (@WithLp.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  exact (h3.comp h2).comp h1

private theorem splitThreeFun_apply_zero (t : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    splitThreeFun (t, u) 0 = t :=
  Fin.insertNth_apply_same (α := fun _ : Fin 3 ↦ ℝ) 0 t u.ofLp

private theorem splitThreeFun_apply_one (t : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    splitThreeFun (t, u) 1 = u 0 :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) 0 t u.ofLp 0

private theorem splitThreeFun_apply_two (t : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    splitThreeFun (t, u) 2 = u 1 :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) 0 t u.ofLp 1

private theorem norm_sq_splitThreeFun (t : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖splitThreeFun (t, u)‖ ^ 2 = t ^ 2 + ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two,
    splitThreeFun_apply_zero, splitThreeFun_apply_one, splitThreeFun_apply_two,
    Real.norm_eq_abs, sq_abs, add_assoc]

private theorem norm_sq_splitThreeFun_sub_single (d t : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖splitThreeFun (t, u) - d • EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 =
      (t - d) ^ 2 + ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  have e0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 0 = 1 :=
    Pi.single_eq_same (M := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3) (1 : ℝ)
  have e1 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 1 = 0 :=
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0) (1 : ℝ)
  have e2 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 2 = 0 :=
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0) (1 : ℝ)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, splitThreeFun_apply_zero,
    splitThreeFun_apply_one, splitThreeFun_apply_two, e0, e1, e2, mul_one, mul_zero, sub_zero,
    Real.norm_eq_abs, sq_abs, add_assoc]

private theorem volume_ball_inter_axis_eq {r d : ℝ} (hr : 0 < r) (hd0 : 0 < d) (hd : d < 2 * r) :
    volume (ball (0 : EuclideanSpace ℝ (Fin 3)) r ∩
        ball (d • EuclideanSpace.single 0 (1 : ℝ)) r) =
      ENNReal.ofReal (Real.pi * (4 / 3 * r ^ 3 - d * r ^ 2 + d ^ 3 / 12)) := by
  set S : Set (EuclideanSpace ℝ (Fin 3)) :=
    ball 0 r ∩ ball (d • EuclideanSpace.single 0 (1 : ℝ)) r
  have hS_meas : MeasurableSet S := (isOpen_ball.inter isOpen_ball).measurableSet
  rw [← measurePreserving_splitThreeFun.measure_preimage hS_meas.nullMeasurableSet]
  have hpre_meas : MeasurableSet (splitThreeFun ⁻¹' S) :=
    measurePreserving_splitThreeFun.measurable hS_meas
  rw [Measure.volume_eq_prod, Measure.prod_apply hpre_meas]
  let m : ℝ → ℝ := fun t ↦ min (r ^ 2 - t ^ 2) (r ^ 2 - (t - d) ^ 2)
  have hslice : ∀ t : ℝ,
      Prod.mk t ⁻¹' (splitThreeFun ⁻¹' S) =
        ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (m t)) := by
    intro t; ext u
    simp only [Set.mem_preimage, S, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero]
    rw [← sq_lt_sq₀ (norm_nonneg (splitThreeFun (t, u))) hr.le, norm_sq_splitThreeFun,
      ← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_sq_splitThreeFun_sub_single]
    have hmin : (t ^ 2 + ‖u‖ ^ 2 < r ^ 2 ∧ (t - d) ^ 2 + ‖u‖ ^ 2 < r ^ 2) ↔ ‖u‖ ^ 2 < m t := by
      simp only [m, lt_min_iff]
      exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [hmin]
    by_cases hm : 0 < m t
    · rw [← sq_lt_sq₀ (norm_nonneg u) (Real.sqrt_nonneg (m t)), Real.sq_sqrt hm.le]
    · have hm' : m t ≤ 0 := le_of_not_gt hm
      rw [Real.sqrt_eq_zero_of_nonpos hm']
      exact ⟨fun hu ↦ by linarith [sq_nonneg ‖u‖], fun hu ↦ by linarith [norm_nonneg u]⟩
  let g : ℝ → ℝ := fun t ↦ max 0 (Real.pi * m t)
  have hslice_vol : ∀ t : ℝ,
      volume (Prod.mk t ⁻¹' (splitThreeFun ⁻¹' S)) = ENNReal.ofReal (g t) := by
    intro t
    rw [hslice t, EuclideanSpace.volume_ball_fin_two]
    by_cases hm : 0 ≤ m t
    · rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt hm, ← ENNReal.ofReal_mul hm]
      simp [g, max_eq_right (mul_nonneg Real.pi_nonneg hm), mul_comm]
    · have hm' : m t ≤ 0 := le_of_not_ge hm
      rw [Real.sqrt_eq_zero_of_nonpos hm']
      simp [g, max_eq_left (mul_nonpos_of_nonneg_of_nonpos Real.pi_nonneg hm')]
  simp_rw [hslice_vol]
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.mul
      ((continuous_const.sub (continuous_id.pow 2)).min
        (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))))
  have hg_supp : Function.support g ⊆ Set.Icc (d - r) r := by
    intro t ht
    rw [Function.mem_support] at ht
    by_contra hmem
    rw [Set.mem_Icc, not_and_or] at hmem
    have hm_le : m t ≤ 0 := by
      rcases hmem with hlt | hgt
      · have hlt' : t < d - r := lt_of_not_ge hlt
        exact le_trans (min_le_right _ _) (by nlinarith)
      · have hgt' : r < t := lt_of_not_ge hgt
        exact le_trans (min_le_left _ _) (by nlinarith)
    exact ht (max_eq_left (mul_nonpos_of_nonneg_of_nonpos Real.pi_nonneg hm_le))
  have hg_int : Integrable g volume :=
    hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hg_supp)
  have hg_nn : 0 ≤ᵐ[volume] g := Filter.Eventually.of_forall (fun _ ↦ le_max_left 0 _)
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
  congr 1
  have hint_eq : ∫ t : ℝ, g t = ∫ t in Set.Icc (d - r) r, g t :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht ↦ Function.notMem_support.mp fun h ↦ ht (hg_supp h))).symm
  rw [hint_eq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : d - r ≤ r)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (d - r) (d / 2)) (hg_cont.intervalIntegrable (d / 2) r)]
  have hleft_eq : ∫ t in (d - r)..(d / 2), g t =
      ∫ t in (d - r)..(d / 2), Real.pi * (r ^ 2 - (t - d) ^ 2) := by
    refine intervalIntegral.integral_congr (fun t ht ↦ ?_)
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hm_eq : m t = r ^ 2 - (t - d) ^ 2 := min_eq_right (by nlinarith [ht.1, ht.2])
    simp only [g, hm_eq]
    exact max_eq_right (mul_nonneg Real.pi_nonneg (by nlinarith [ht.1, ht.2]))
  have hright_eq : ∫ t in (d / 2)..r, g t =
      ∫ t in (d / 2)..r, Real.pi * (r ^ 2 - t ^ 2) := by
    refine intervalIntegral.integral_congr (fun t ht ↦ ?_)
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hm_eq : m t = r ^ 2 - t ^ 2 := min_eq_left (by nlinarith [ht.1, ht.2])
    simp only [g, hm_eq]
    exact max_eq_right (mul_nonneg Real.pi_nonneg (by nlinarith [ht.1, ht.2]))
  rw [hleft_eq, hright_eq]
  let F₁ : ℝ → ℝ := fun t ↦ Real.pi * (r ^ 2 * t - (t - d) ^ 3 / 3)
  let F₂ : ℝ → ℝ := fun t ↦ Real.pi * (r ^ 2 * t - t ^ 3 / 3)
  have hd1 : ∀ t ∈ Set.uIcc (d - r) (d / 2),
      HasDerivAt F₁ (Real.pi * (r ^ 2 - (t - d) ^ 2)) t := by
    intro t _
    have hpow : HasDerivAt (fun s : ℝ ↦ (s - d) ^ 3 / 3) ((t - d) ^ 2) t :=
      (((hasDerivAt_id t).sub_const d).pow 3 |>.div_const 3).congr_deriv (by dsimp only [id]; ring)
    have hid : HasDerivAt (fun s : ℝ ↦ r ^ 2 * s) (r ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (r ^ 2)
    exact (hid.sub hpow).const_mul Real.pi
  have hd2 : ∀ t ∈ Set.uIcc (d / 2) r,
      HasDerivAt F₂ (Real.pi * (r ^ 2 - t ^ 2)) t := by
    intro t _
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t :=
      (((hasDerivAt_id t).pow 3).div_const 3).congr_deriv (by dsimp only [id]; ring)
    have hid : HasDerivAt (fun s : ℝ ↦ r ^ 2 * s) (r ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (r ^ 2)
    exact (hid.sub hpow).const_mul Real.pi
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.pi * (r ^ 2 - (t - d) ^ 2))
      volume (d - r) (d / 2) :=
    (continuous_const.mul (continuous_const.sub
      ((continuous_id.sub continuous_const).pow 2))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.pi * (r ^ 2 - t ^ 2)) volume (d / 2) r :=
    (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hi1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hi2]
  simp only [F₁, F₂]; ring

private theorem rotate_ball_inter_volume {r : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    volume (ball 0 r ∩ ball v r) =
      volume (ball (0 : EuclideanSpace ℝ (Fin 3)) r ∩
        ball (‖v‖ • EuclideanSpace.single 0 (1 : ℝ)) r) := by
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u₀ : EuclideanSpace ℝ (Fin 3) := ‖v‖⁻¹ • v
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have horth : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ ↦ u₀)) :=
    ⟨fun _ ↦ hu₀_norm, fun i j hij ↦ absurd (Subtype.ext (i.property.trans j.property.symm)) hij⟩
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 3)) horth
  let rot : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := b.repr.symm
  have hrot_v : rot (‖v‖ • EuclideanSpace.single 0 (1 : ℝ)) = v := by
    rw [map_smul, OrthonormalBasis.repr_symm_single, hb 0 (Set.mem_singleton 0)]
    simp [u₀, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
  have hmeas : NullMeasurableSet (ball (0 : EuclideanSpace ℝ (Fin 3)) r ∩ ball v r) volume :=
    (isOpen_ball.inter isOpen_ball).measurableSet.nullMeasurableSet
  rw [← rot.measurePreserving.measure_preimage hmeas]
  congr 1; ext w
  simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero,
    LinearIsometryEquiv.norm_map]
  have hsub : ‖rot w - v‖ = ‖w - ‖v‖ • EuclideanSpace.single 0 (1 : ℝ)‖ := by
    conv_lhs => rw [← hrot_v, ← map_sub]
    exact LinearIsometryEquiv.norm_map rot _
  rw [hsub]

/-- Exact two-ball intersection volume in $\mathbb{R}^3$ for $r > 0$:
$$\int_{\mathbb{R}^3} \mathbf{1}_{B_r(z)}(x)\,\mathbf{1}_{B_r(z)}(y)\,dz
  = \begin{cases}
      \pi\bigl(\frac{4}{3}r^3 - \|x - y\| r^2 + \frac{1}{12}\|x - y\|^3\bigr), & \|x - y\| < 2r,\\
      0, & \|x - y\| \ge 2r.
    \end{cases}$$ -/
theorem lintegral_ballIndicator_mul_eq {r : ℝ} (hr : 0 < r)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    (∫⁻ z : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (ballIndicator r z x * ballIndicator r z y)) =
      if ‖x - y‖ < 2 * r then
        ENNReal.ofReal (Real.pi * (4 / 3 * r ^ 3 - ‖x - y‖ * r ^ 2 + ‖x - y‖ ^ 3 / 12))
      else 0 := by
  by_cases hxy : x = y
  · subst hxy
    have h2r : ‖x - x‖ < 2 * r := by rw [sub_self, norm_zero]; positivity
    rw [lintegral_ballIndicator_self_eq hr]
    split_ifs
    congr 1
    rw [sub_self, norm_zero]; ring
  · rw [lintegral_ballIndicator_mul_eq_volume]
    split_ifs with hlt
    · have htrans_mp : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin 3) ↦ w + x) volume volume :=
        measurePreserving_add_right volume x
      have hmeas : NullMeasurableSet (ball x r ∩ ball y r) volume :=
        (isOpen_ball.inter isOpen_ball).measurableSet.nullMeasurableSet
      rw [← htrans_mp.measure_preimage hmeas]
      have hpre : (fun w : EuclideanSpace ℝ (Fin 3) ↦ w + x) ⁻¹' (ball x r ∩ ball y r) =
          ball 0 r ∩ ball (y - x) r := by
        ext w
        simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero,
          add_sub_cancel_right]
        rw [show w + x - y = w - (y - x) by abel]
      rw [hpre, rotate_ball_inter_volume (sub_ne_zero.mpr (Ne.symm hxy)), norm_sub_rev y x]
      exact volume_ball_inter_axis_eq hr (norm_sub_pos_iff.mpr hxy) hlt
    · have hempty : ball x r ∩ ball y r = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_empty_iff_false, iff_false, not_and]
        intro hzx hzy
        have htri : ‖x - y‖ ≤ dist x z + dist z y := by
          rw [← dist_eq_norm]; exact dist_triangle x z y
        rw [dist_comm] at hzx; linarith
      simp [hempty]

/-- Integrability of `z ↦ ballIndicator r z x * ballIndicator r z y` on $\mathbb{R}^3$. -/
theorem integrable_ballIndicator_mul (r : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 3) ↦ ballIndicator r z x * ballIndicator r z y) := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin 3) ↦ ballIndicator r z x * ballIndicator r z y) =
      (ball x r ∩ ball y r).indicator 1 := funext (ballIndicator_mul_eq_indicator r x y)
  rw [hfun]
  refine (integrableOn_const (hs := ?_)).integrable_indicator
    (isOpen_ball.inter isOpen_ball).measurableSet
  exact (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
    (measure_ball_lt_top (μ := volume) (x := x) (r := r))).ne

/-- Bochner integral of the two-ball overlap in $\mathbb{R}^3$ for $r > 0$. -/
theorem integral_ballIndicator_mul_eq {r : ℝ} (hr : 0 < r)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    (∫ z : EuclideanSpace ℝ (Fin 3), ballIndicator r z x * ballIndicator r z y) =
      if ‖x - y‖ < 2 * r then
        Real.pi * (4 / 3 * r ^ 3 - ‖x - y‖ * r ^ 2 + ‖x - y‖ ^ 3 / 12)
      else 0 := by
  have hnn : 0 ≤ᵐ[volume] fun z : EuclideanSpace ℝ (Fin 3) ↦
      ballIndicator r z x * ballIndicator r z y :=
    Filter.Eventually.of_forall (fun z ↦ mul_nonneg (ballIndicator_nonneg r z x)
      (ballIndicator_nonneg r z y))
  have hmeas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ ballIndicator r z x * ballIndicator r z y) volume :=
    (integrable_ballIndicator_mul r x y).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, lintegral_ballIndicator_mul_eq hr]
  split_ifs with hlt
  · refine ENNReal.toReal_ofReal (mul_nonneg Real.pi_nonneg ?_)
    have hd_nn : 0 ≤ ‖x - y‖ := norm_nonneg _
    have hfac : 4 / 3 * r ^ 3 - ‖x - y‖ * r ^ 2 + ‖x - y‖ ^ 3 / 12 =
        (2 * r - ‖x - y‖) ^ 2 * (4 * r + ‖x - y‖) / 12 := by ring
    rw [hfac]; positivity
  · simp

/-! ### Fefferman–de la Llave Coulomb Identities -/

private theorem lens_weighted_eq_rpow {r d : ℝ} (hr : 0 < r) :
    (1 / r ^ 5) * (Real.pi * (4 / 3 * r ^ 3 - d * r ^ 2 + d ^ 3 / 12)) =
      Real.pi * ((4 / 3 : ℝ) * r ^ (-2 : ℝ) - d * r ^ (-3 : ℝ) + (d ^ 3 / 12) * r ^ (-5 : ℝ)) := by
  have hr2 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hr3 : r ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by
    rw [Real.rpow_neg hr.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hr5 : r ^ (-5 : ℝ) = (r ^ 5)⁻¹ := by
    rw [Real.rpow_neg hr.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hr2, hr3, hr5]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp

private theorem integrableOn_lens_rpow {d : ℝ} (hd : 0 < d) :
    IntegrableOn
      (fun r : ℝ ↦ Real.pi *
        ((4 / 3 : ℝ) * r ^ (-2 : ℝ) - d * r ^ (-3 : ℝ) + (d ^ 3 / 12) * r ^ (-5 : ℝ)))
      (Set.Ioi (d / 2)) := by
  have hc : 0 < d / 2 := half_pos hd
  have h2 : IntegrableOn (fun r : ℝ ↦ r ^ (-2 : ℝ)) (Set.Ioi (d / 2)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hc
  have h3 : IntegrableOn (fun r : ℝ ↦ r ^ (-3 : ℝ)) (Set.Ioi (d / 2)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hc
  have h5 : IntegrableOn (fun r : ℝ ↦ r ^ (-5 : ℝ)) (Set.Ioi (d / 2)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hc
  exact (Integrable.add (Integrable.sub (h2.const_mul (4 / 3 : ℝ)) (h3.const_mul d))
    (h5.const_mul (d ^ 3 / 12))).const_mul Real.pi

private theorem coulomb_integrand_eq_indicator_on_Ioi {x y : EuclideanSpace ℝ (Fin 3)}
    {r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ)) :
    (1 / r ^ 5) * (∫ z : EuclideanSpace ℝ (Fin 3), ballIndicator r z x * ballIndicator r z y) =
      (Set.Ioi (‖x - y‖ / 2)).indicator
        (fun s : ℝ ↦ Real.pi * ((4 / 3 : ℝ) * s ^ (-2 : ℝ) - ‖x - y‖ * s ^ (-3 : ℝ) +
          (‖x - y‖ ^ 3 / 12) * s ^ (-5 : ℝ))) r := by
  have hr_pos : 0 < r := hr
  rw [integral_ballIndicator_mul_eq hr_pos]
  by_cases hlt : ‖x - y‖ / 2 < r
  · rw [Set.indicator_of_mem hlt]
    split_ifs with h2
    · exact lens_weighted_eq_rpow hr_pos
    · exfalso; linarith
  · rw [Set.indicator_of_notMem hlt]
    split_ifs with h2
    · exfalso; linarith
    · ring

/-- Integrability of the radial Fefferman–de la Llave integrand on $(0, \infty)$ for $x \ne y$. -/
theorem integrableOn_ballIndicator_coulomb {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) :
    IntegrableOn
      (fun r : ℝ ↦ (1 / r ^ 5) *
        ∫ z : EuclideanSpace ℝ (Fin 3), ballIndicator r z x * ballIndicator r z y)
      (Set.Ioi (0 : ℝ)) := by
  have hd : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hind : IntegrableOn
      ((Set.Ioi (‖x - y‖ / 2)).indicator
        (fun s : ℝ ↦ Real.pi * ((4 / 3 : ℝ) * s ^ (-2 : ℝ) - ‖x - y‖ * s ^ (-3 : ℝ) +
          (‖x - y‖ ^ 3 / 12) * s ^ (-5 : ℝ))))
      (Set.Ioi (0 : ℝ)) :=
    ((integrableOn_lens_rpow hd).integrable_indicator measurableSet_Ioi).integrableOn
  exact IntegrableOn.congr_fun hind (fun _ hr ↦ (coulomb_integrand_eq_indicator_on_Ioi hr).symm)
    measurableSet_Ioi

/-- **Fefferman–de la Llave Coulomb identity** (Bochner integral version): for distinct points
$x \ne y$ in $\mathbb{R}^3$,
$$\frac{1}{\pi} \int_0^\infty \frac{1}{r^5}
  \left(\int_{\mathbb{R}^3} \mathbf{1}_{B_r(z)}(x)\,\mathbf{1}_{B_r(z)}(y)\,dz\right) dr
  = \frac{1}{\|x - y\|}.$$ -/
theorem feffermanDeLaLlave_real {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) :
    (1 / Real.pi) *
      (∫ r in Set.Ioi (0 : ℝ),
        (1 / r ^ 5) * ∫ z : EuclideanSpace ℝ (Fin 3), ballIndicator r z x * ballIndicator r z y) =
      1 / ‖x - y‖ := by
  set d : ℝ := ‖x - y‖
  have hd : 0 < d := norm_sub_pos_iff.mpr hxy
  have hc : 0 < d / 2 := half_pos hd
  have hcongr :
      (∫ r in Set.Ioi (0 : ℝ),
        (1 / r ^ 5) * ∫ z : EuclideanSpace ℝ (Fin 3), ballIndicator r z x * ballIndicator r z y) =
      ∫ r in Set.Ioi (d / 2),
        Real.pi * ((4 / 3 : ℝ) * r ^ (-2 : ℝ) - d * r ^ (-3 : ℝ) +
          (d ^ 3 / 12) * r ^ (-5 : ℝ)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (fun _ hr ↦ coulomb_integrand_eq_indicator_on_Ioi hr),
      setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hc.le)]
  rw [hcongr]
  have hint1 : IntegrableOn (fun r : ℝ ↦ (4 / 3 : ℝ) * r ^ (-2 : ℝ)) (Set.Ioi (d / 2)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul _
  have hint2 : IntegrableOn (fun r : ℝ ↦ d * r ^ (-3 : ℝ)) (Set.Ioi (d / 2)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul _
  have hint3 : IntegrableOn (fun r : ℝ ↦ (d ^ 3 / 12) * r ^ (-5 : ℝ)) (Set.Ioi (d / 2)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul _
  have hint12 : IntegrableOn (fun r : ℝ ↦ (4 / 3 : ℝ) * r ^ (-2 : ℝ) - d * r ^ (-3 : ℝ))
      (Set.Ioi (d / 2)) := Integrable.sub hint1 hint2
  rw [integral_const_mul, integral_add hint12 hint3, integral_sub hint1 hint2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hc,
    integral_Ioi_rpow_of_lt (by norm_num) hc,
    integral_Ioi_rpow_of_lt (by norm_num) hc]
  have hc1 : (d / 2) ^ ((-2 : ℝ) + 1) = (d / 2)⁻¹ := by
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  have hc2 : (d / 2) ^ ((-3 : ℝ) + 1) = ((d / 2) ^ 2)⁻¹ := by
    rw [show (-3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hc.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hc4 : (d / 2) ^ ((-5 : ℝ) + 1) = ((d / 2) ^ 4)⁻¹ := by
    rw [show (-5 : ℝ) + 1 = -(4 : ℝ) by norm_num, Real.rpow_neg hc.le,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hc1, hc2, hc4]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd_ne : d ≠ 0 := hd.ne'
  field_simp
  ring

/-- Diagonal divergence of the Fefferman–de la Llave integral at $x = y$. -/
theorem lintegral_ballIndicator_self_eq_top (x : EuclideanSpace ℝ (Fin 3)) :
    (∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (1 / r ^ 5) *
        ∫⁻ z : EuclideanSpace ℝ (Fin 3),
          ENNReal.ofReal (ballIndicator r z x * ballIndicator r z x)) = ∞ := by
  have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (1 / r ^ 5) *
        (∫⁻ z : EuclideanSpace ℝ (Fin 3),
          ENNReal.ofReal (ballIndicator r z x * ballIndicator r z x)) =
      ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi) * ENNReal.ofReal ((r ^ 2)⁻¹) := by
    intro r hr
    have hr_pos : 0 < r := hr
    rw [lintegral_ballIndicator_self_eq hr_pos x,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hr_ne : r ≠ 0 := hr_pos.ne'
    field_simp
  have hmeas_inv : Measurable (fun r : ℝ ↦ (r ^ 2)⁻¹) := (measurable_id.pow_const 2).inv
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul _ hmeas_inv.ennreal_ofReal]
  have hrpow_top : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((r ^ 2)⁻¹)) = ∞ := by
    by_contra hlt
    rw [← ne_eq, ← lt_top_iff_ne_top] at hlt
    have hae_eq : (fun r : ℝ ↦ (r ^ 2)⁻¹) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        (fun r : ℝ ↦ r ^ (-2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := hr
      rw [Real.rpow_neg hr_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hint : IntegrableOn (fun r : ℝ ↦ (r ^ 2)⁻¹) (Set.Ioi (0 : ℝ)) := by
      refine ⟨hmeas_inv.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have hen : ∀ r ∈ Set.Ioi (0 : ℝ), ‖(r ^ 2)⁻¹‖ₑ = ENNReal.ofReal ((r ^ 2)⁻¹) := by
        intro r _
        exact Real.eNorm_eq_ofReal (by positivity)
      rwa [setLIntegral_congr_fun measurableSet_Ioi hen]
    exact not_integrableOn_Ioi_rpow (-2 : ℝ) (hint.congr hae_eq)
  rw [hrpow_top, ENNReal.mul_top]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- **Fefferman–de la Llave Coulomb identity** (extended-real version): for all
$x, y \in \mathbb{R}^3$ (including the diagonal $x = y$, where both sides equal $\infty$),
$$\pi^{-1} \int_{(0, \infty)} r^{-5}
  \left(\int_{\mathbb{R}^3} \mathbf{1}_{B_r(z)}(x)\,\mathbf{1}_{B_r(z)}(y)\,dz\right) dr
  = \|x - y\|^{-1}.$$ -/
theorem feffermanDeLaLlave_ennreal (x y : EuclideanSpace ℝ (Fin 3)) :
    (ENNReal.ofReal Real.pi)⁻¹ *
      (∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (1 / r ^ 5) *
          ∫⁻ z : EuclideanSpace ℝ (Fin 3),
            ENNReal.ofReal (ballIndicator r z x * ballIndicator r z y)) =
      (‖x - y‖ₑ)⁻¹ := by
  by_cases hxy : x = y
  · subst hxy
    rw [lintegral_ballIndicator_self_eq_top, sub_self, eNorm_zero, ENNReal.inv_zero,
      ENNReal.mul_top]
    exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  · have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (1 / r ^ 5) *
          (∫⁻ z : EuclideanSpace ℝ (Fin 3),
            ENNReal.ofReal (ballIndicator r z x * ballIndicator r z y)) =
        ENNReal.ofReal ((1 / r ^ 5) *
          ∫ z : EuclideanSpace ℝ (Fin 3), ballIndicator r z x * ballIndicator r z y) := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnn : 0 ≤ᵐ[volume] fun z : EuclideanSpace ℝ (Fin 3) ↦
          ballIndicator r z x * ballIndicator r z y :=
        Filter.Eventually.of_forall (fun z ↦ mul_nonneg (ballIndicator_nonneg r z x)
          (ballIndicator_nonneg r z y))
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ballIndicator_mul r x y) hnn,
        ← ENNReal.ofReal_mul (by positivity)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    have houter_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun r : ℝ ↦
        (1 / r ^ 5) *
          ∫ z : EuclideanSpace ℝ (Fin 3), ballIndicator r z x * ballIndicator r z y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := hr
      exact mul_nonneg (by positivity) (integral_nonneg (fun z ↦
        mul_nonneg (ballIndicator_nonneg r z x) (ballIndicator_nonneg r z y)))
    have hen : ENNReal.ofReal ‖x - y‖ = ‖x - y‖ₑ := by
      rw [← Real.eNorm_eq_ofReal (norm_nonneg (x - y)), eNorm_norm]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_ballIndicator_coulomb hxy) houter_nn,
      ← ENNReal.ofReal_inv_of_pos Real.pi_pos, ← one_div,
      ← ENNReal.ofReal_mul (by positivity),
      feffermanDeLaLlave_real hxy, one_div,
      ENNReal.ofReal_inv_of_pos (norm_sub_pos_iff.mpr hxy), hen]

/-- Concrete evaluation witness at $x = 0$ and $y = e_0 = (1, 0, 0) \in \mathbb{R}^3$, where the
Fefferman–de la Llave integral evaluates to $1$. -/
theorem feffermanDeLaLlave_zero_single :
    (1 / Real.pi) *
      (∫ r in Set.Ioi (0 : ℝ),
        (1 / r ^ 5) *
          ∫ z : EuclideanSpace ℝ (Fin 3),
            ballIndicator r z 0 * ballIndicator r z (EuclideanSpace.single 0 (1 : ℝ))) = 1 := by
  have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 3)) - EuclideanSpace.single 0 (1 : ℝ)‖ = 1 := by
    rw [zero_sub, norm_neg]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have hne : (0 : EuclideanSpace ℝ (Fin 3)) ≠ EuclideanSpace.single 0 (1 : ℝ) := by
    intro h; rw [h, sub_self, norm_zero] at hnorm; norm_num at hnorm
  rw [feffermanDeLaLlave_real hne, hnorm, div_one]

end LiebThirring

end
