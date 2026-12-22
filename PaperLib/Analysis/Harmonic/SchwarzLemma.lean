module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Multidimensional Harmonic Schwarz Lemma

This module defines the sharp dimensional harmonic Schwarz constant `harmonicSchwarzConst n` and
proves the multidimensional **Schwarz lemma for bounded harmonic functions** on the open unit ball
of any finite-dimensional real inner product space `E` (Axler--Bourdon--Ramey, Theorem 6.26).

For $n = \dim_{\mathbb{R}} E \ge 1$, the Schwarz constant is
\[
  K_n = \frac{2\,m_{n-1}(\mathbb{B}^{n-1})}{m_n(\mathbb{B}^n)}
      = \frac{2\,\Gamma(n/2 + 1)}{\sqrt{\pi}\,\Gamma((n + 1)/2)},
\]
with $K_0 = 0$, $K_1 = 1$, $K_2 = 4 / \pi$, and $K_n \ge 1$ for all $n \ge 1$.
If $u : E \to \mathbb{R}$ is harmonic on the open unit ball `Metric.ball (0 : E) 1` and satisfies
$|u(x)| \le 1$ there, then every directional derivative satisfies
$|D u(0)(v)| \le K_n \|v\|$, so $\|\nabla u(0)\| \le K_n$. By Hahn--Banach and linear
post-composition, the operator-norm bound $\|D u(0)\| \le K_n$ extends verbatim to harmonic maps
$u : E \to F$ taking values in any real normed space $F$.

## Main declarations

* `InnerProductSpace.harmonicSchwarzConst`: dimensional Schwarz constant $K_n$ for bounded
  harmonic functions on the unit ball of $\mathbb{R}^n$.
* `InnerProductSpace.harmonicSchwarzConst_def`,
  `InnerProductSpace.harmonicSchwarzConst_zero`,
  `InnerProductSpace.harmonicSchwarzConst_succ`,
  `InnerProductSpace.harmonicSchwarzConst_one`,
  `InnerProductSpace.harmonicSchwarzConst_two`,
  `InnerProductSpace.harmonicSchwarzConst_eq_gamma`,
  `InnerProductSpace.harmonicSchwarzConst_pos`,
  `InnerProductSpace.harmonicSchwarzConst_nonneg`,
  `InnerProductSpace.one_le_harmonicSchwarzConst`: defining formula, low-dimensional evaluations,
  Gamma-function closed form, positivity, and lower bound by $1$.
* `InnerProductSpace.HarmonicOnNhd.abs_fderiv_zero_le_harmonicSchwarzConst`: directional derivative
  bound $|D u(0)(v)| \le K_n \|v\|$ for real-valued harmonic functions bounded by $1$ on the unit
  ball.
* `InnerProductSpace.HarmonicOnNhd.norm_fderiv_zero_le_harmonicSchwarzConst`: operator-norm
  derivative bound $\|D u(0)\| \le K_n$ for normed-space-valued harmonic maps bounded by $1$ on the
  unit ball.
* `InnerProductSpace.HarmonicOnNhd.norm_gradient_zero_le_harmonicSchwarzConst`: gradient bound
  $\|\nabla u(0)\| \le K_n$ for real-valued harmonic functions bounded by $1$ on the unit ball.
* `InnerProductSpace.harmonicSchwarzConst_one_attained`: exact attainment witness $u(x) = x_0$ in
  dimension $1$.
* `InnerProductSpace.exists_harmonicOnNhd_ball_norm_gradient_zero_gt_of_unbounded`: sharpness
  counterexample on $\mathbb{R}^2$ showing that the uniform unit-ball bound $|u| \le 1$ cannot be
  omitted.

## References

* Marijan Markovic, *A condition equivalent to the Hölder continuity of harmonic functions on
  unbounded Lipschitz domains*, arXiv:2507.14511 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Real Set
open scoped Gradient RealInnerProductSpace Topology

namespace InnerProductSpace

/-! ### 1. The Dimensional Harmonic Schwarz Constant -/

section Constant

/-- The dimensional constant $K_n$ in the multidimensional harmonic Schwarz lemma on the unit ball
of an $n$-dimensional real inner product space, defined as $0$ for $n = 0$ and as
$2 \, m_{n-1}(\mathbb{B}^{n-1}) / m_n(\mathbb{B}^n)$ for $n \ge 1$. -/
def harmonicSchwarzConst (n : ℕ) : ℝ :=
  if n = 0 then 0
  else
    2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- Explicit defining formula for `harmonicSchwarzConst`. -/
theorem harmonicSchwarzConst_def (n : ℕ) :
    harmonicSchwarzConst n =
      if n = 0 then 0
      else
        2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [harmonicSchwarzConst]

/-- In dimension $0$, `harmonicSchwarzConst 0 = 0`. -/
@[simp, grind =]
theorem harmonicSchwarzConst_zero : harmonicSchwarzConst 0 = 0 := by
  simp [harmonicSchwarzConst_def]

/-- Successor formula for `harmonicSchwarzConst`. -/
theorem harmonicSchwarzConst_succ (n : ℕ) :
    harmonicSchwarzConst (n + 1) =
      2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) /
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  simp [harmonicSchwarzConst_def]

/-- In dimension $1$, `harmonicSchwarzConst 1 = 1`. -/
@[simp]
theorem harmonicSchwarzConst_one : harmonicSchwarzConst 1 = 1 := by
  rw [harmonicSchwarzConst_succ]
  have h0 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1) = 1 := by
    rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin]
    simp
  have h1 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp)]
    simp
  rw [h0, h1]
  norm_num

/-- In dimension $2$, `harmonicSchwarzConst 2 = 4 / Real.pi`. -/
theorem harmonicSchwarzConst_two : harmonicSchwarzConst 2 = 4 / Real.pi := by
  rw [harmonicSchwarzConst_succ]
  have h1 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp)]
    simp
  have h2 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    simp [measureReal_def, Real.pi_pos.le]
  rw [h1, h2]
  norm_num

/-- Gamma-function closed form for `harmonicSchwarzConst n` when $n \ge 1$:
$$K_n = \frac{2\,\Gamma(n / 2 + 1)}{\sqrt{\pi}\,\Gamma((n + 1) / 2)}.$$ -/
theorem harmonicSchwarzConst_eq_gamma {n : ℕ} (hn : 0 < n) :
    harmonicSchwarzConst n =
      2 * Real.Gamma ((n : ℝ) / 2 + 1) / (√Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)) := by
  rw [harmonicSchwarzConst_def]
  split_ifs with h0
  · exact absurd h0 hn.ne'
  rw [TauCeti.volume_real_unitBall, TauCeti.volume_real_unitBall,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hsub : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hsub]
  have hhalf : ((n : ℝ) - 1) / 2 + 1 = ((n : ℝ) + 1) / 2 := by ring
  rw [hhalf]
  have hpi_pow : Real.pi ^ (((n : ℝ) - 1) / 2) / Real.pi ^ ((n : ℝ) / 2) = (√Real.pi)⁻¹ := by
    rw [← Real.rpow_sub Real.pi_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg Real.pi_pos.le]
    congr 1
    ring
  have hG1 : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hsqrt : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  calc
    2 * (Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)) /
        (Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1))
        = 2 * (Real.pi ^ (((n : ℝ) - 1) / 2) / Real.pi ^ ((n : ℝ) / 2)) *
            Real.Gamma ((n : ℝ) / 2 + 1) / Real.Gamma (((n : ℝ) + 1) / 2) := by
          field_simp
    _ = 2 * (√Real.pi)⁻¹ * Real.Gamma ((n : ℝ) / 2 + 1) / Real.Gamma (((n : ℝ) + 1) / 2) := by
          rw [hpi_pow]
    _ = 2 * Real.Gamma ((n : ℝ) / 2 + 1) / (√Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)) := by
          field_simp

/-- For every positive dimension $n \ge 1$, one has $1 \le K_n$. -/
theorem one_le_harmonicSchwarzConst {n : ℕ} (hn : 0 < n) :
    1 ≤ harmonicSchwarzConst n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [harmonicSchwarzConst_succ]
  have hmp : MeasurePreserving (EuclideanSpace.consEquivL ℝ m) :=
    EuclideanSpace.measurePreserving_consEquivL m
  have hsub : (EuclideanSpace.consEquivL ℝ m) ⁻¹'
      Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ⊆
      Set.Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    rintro ⟨t, y⟩ hty
    have hnorm : ‖EuclideanSpace.consEquivL ℝ m (t, y)‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hty
    have ht : |t| < 1 := by
      have h0 : ‖(EuclideanSpace.consEquivL ℝ m (t, y)) 0‖ ≤
          ‖EuclideanSpace.consEquivL ℝ m (t, y)‖ :=
        PiLp.norm_apply_le _ 0
      have hval : (EuclideanSpace.consEquivL ℝ m (t, y)) 0 = t := by simp
      rw [hval, Real.norm_eq_abs] at h0
      exact h0.trans_lt hnorm
    have hy : ‖y‖ < 1 := by
      have hsq_le : ‖y‖ ^ 2 ≤ ‖EuclideanSpace.consEquivL ℝ m (t, y)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        have h0 : 0 ≤ ‖(EuclideanSpace.consEquivL ℝ m (t, y)) 0‖ ^ 2 := sq_nonneg _
        have htail : ∀ j : Fin m,
            ‖y j‖ ^ 2 = ‖(EuclideanSpace.consEquivL ℝ m (t, y)) j.succ‖ ^ 2 := by
          intro j
          simp
        simp_rw [htail]
        linarith
      nlinarith [norm_nonneg y, norm_nonneg (EuclideanSpace.consEquivL ℝ m (t, y))]
    exact ⟨abs_lt.mp ht, by simpa [Metric.mem_ball, dist_zero_right] using hy⟩
  have hmeas_le : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ≤
      volume (Set.Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    rw [← hmp.measure_preimage measurableSet_ball.nullMeasurableSet]
    exact measure_mono hsub
  have hprod : volume (Set.Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) =
      ENNReal.ofReal 2 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    congr 1
    norm_num
  rw [hprod] at hmeas_le
  have hreal_le : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ≤
      2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) ≠ ⊤ :=
      measure_ball_lt_top.ne
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hmeas_le
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
      using htoReal
  have hpos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  exact (one_le_div hpos).mpr hreal_le

/-- For every positive dimension $n \ge 1$, `0 < harmonicSchwarzConst n`. -/
theorem harmonicSchwarzConst_pos {n : ℕ} (hn : 0 < n) : 0 < harmonicSchwarzConst n :=
  zero_lt_one.trans_le (one_le_harmonicSchwarzConst hn)

/-- For every dimension $n \in \mathbb{N}$, `0 ≤ harmonicSchwarzConst n`. -/
theorem harmonicSchwarzConst_nonneg (n : ℕ) : 0 ≤ harmonicSchwarzConst n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (harmonicSchwarzConst_pos hn).le

end Constant

/-! ### 2. The Multidimensional Harmonic Schwarz Lemma -/

section SchwarzLemma

private lemma setIntegral_ball_fderiv_unit_abs_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E → ℝ} (hu : HarmonicOnNhd u (Metric.ball (0 : E) 1))
    (hbound : ∀ x ∈ Metric.ball (0 : E) 1, |u x| ≤ 1)
    {e : E} (he : ‖e‖ = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    volume.real (Metric.ball (0 : E) r) * |fderiv ℝ u 0 e| ≤
      2 * volume.real (Metric.ball (0 : (ℝ ∙ e)ᗮ) r) := by
  let n := Module.finrank ℝ E
  have hu_sub : HarmonicOnNhd u (Metric.closedBall (0 : E) r) :=
    hu.mono (Metric.closedBall_subset_ball hr1)
  have hderiv_harm : HarmonicOnNhd (fun x ↦ fderiv ℝ u x e) (Metric.ball (0 : E) 1) :=
    hu.fderiv_apply e
  have hderiv_sub : HarmonicOnNhd (fun x ↦ fderiv ℝ u x e) (Metric.closedBall (0 : E) r) :=
    hderiv_harm.mono (Metric.closedBall_subset_ball hr1)
  have hm_eq : ∫ x in Metric.ball (0 : E) r, fderiv ℝ u x e =
      volume.real (Metric.ball (0 : E) r) * fderiv ℝ u 0 e := by
    simpa [smul_eq_mul] using hderiv_sub.setIntegral_ball_eq (μ := (volume : Measure E))
  have hint_ball : IntegrableOn (fun x ↦ fderiv ℝ u x e) (Metric.ball (0 : E) r) volume :=
    (hderiv_sub.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set Metric.ball_subset_closedBall
  let Φ := TauCeti.orthogonalLineEquiv e he
  have hmp : MeasurePreserving Φ (volume.prod volume) volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv e he
  have hemb : MeasurableEmbedding Φ := Φ.toHomeomorph.measurableEmbedding
  have hint_pre : IntegrableOn (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ fderiv ℝ u (Φ p) e)
      (Φ ⁻¹' Metric.ball (0 : E) r) (volume.prod volume) :=
    (hmp.integrableOn_comp_preimage hemb).mpr hint_ball
  have hint_ind : Integrable
      ((Φ ⁻¹' Metric.ball (0 : E) r).indicator fun p : (ℝ ∙ e)ᗮ × ℝ ↦ fderiv ℝ u (Φ p) e)
      (volume.prod volume) :=
    (integrable_indicator_iff (measurableSet_ball.preimage Φ.continuous.measurable)).2 hint_pre
  have hint_eq : ∫ x in Metric.ball (0 : E) r, fderiv ℝ u x e =
      ∫ y : (ℝ ∙ e)ᗮ, ∫ t : ℝ,
        (Φ ⁻¹' Metric.ball (0 : E) r).indicator
          (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ fderiv ℝ u (Φ p) e) (y, t) := by
    rw [← hmp.setIntegral_preimage_emb hemb (fun x ↦ fderiv ℝ u x e) (Metric.ball (0 : E) r),
      ← integral_indicator (measurableSet_ball.preimage Φ.continuous.measurable),
      integral_prod _ hint_ind]
  let h : (ℝ ∙ e)ᗮ → ℝ := fun y ↦ √(r ^ 2 - ‖(y : E)‖ ^ 2)
  have hmem_iff : ∀ (y : (ℝ ∙ e)ᗮ) (t : ℝ),
      (y, t) ∈ Φ ⁻¹' Metric.ball (0 : E) r ↔
        y ∈ Metric.ball (0 : (ℝ ∙ e)ᗮ) r ∧ t ∈ Set.Ioo (-h y) (h y) := by
    intro y t
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, TauCeti.orthogonalLineEquiv_apply]
    have hnorm_sq : ‖(y : E) + t • e‖ ^ 2 = ‖(y : E)‖ ^ 2 + t ^ 2 := by
      simpa using TauCeti.norm_add_smul_sq e he y t
    constructor
    · intro hlt
      have hy_sq : ‖(y : E)‖ ^ 2 < r ^ 2 := by
        have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
        have hlt_sq : ‖(y : E) + t • e‖ ^ 2 < r ^ 2 :=
          pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
        linarith
      have hy : y ∈ Metric.ball (0 : (ℝ ∙ e)ᗮ) r := by
        rw [Metric.mem_ball, dist_zero_right]
        have hy_sq' : ‖y‖ ^ 2 < r ^ 2 := by simpa using hy_sq
        exact lt_of_pow_lt_pow_left₀ 2 hr0.le hy_sq'
      have ht_sq : t ^ 2 < (h y) ^ 2 := by
        have hlt_sq : ‖(y : E) + t • e‖ ^ 2 < r ^ 2 :=
          pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
        have hr_sub : 0 ≤ r ^ 2 - ‖(y : E)‖ ^ 2 := sub_nonneg.mpr hy_sq.le
        rw [hnorm_sq] at hlt_sq
        dsimp [h]
        rw [Real.sq_sqrt hr_sub]
        linarith
      have habs_sq : |t| ^ 2 < (h y) ^ 2 := by simpa [sq_abs] using ht_sq
      have ht_abs : |t| < h y := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) habs_sq
      exact ⟨hy, abs_lt.mp ht_abs⟩
    · rintro ⟨hy, ht⟩
      have hy_lt : ‖(y : E)‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hr_sub : 0 ≤ r ^ 2 - ‖(y : E)‖ ^ 2 :=
        sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hy_lt.le 2)
      have ht_abs : |t| < h y := abs_lt.mpr ht
      have ht_sq : t ^ 2 < (h y) ^ 2 := by
        simpa [sq_abs] using pow_lt_pow_left₀ ht_abs (abs_nonneg t) two_ne_zero
      have hlt_sq : ‖(y : E) + t • e‖ ^ 2 < r ^ 2 := by
        rw [hnorm_sq]
        dsimp [h] at ht_sq
        rw [Real.sq_sqrt hr_sub] at ht_sq
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 hr0.le hlt_sq
  have hinner_eval : ∀ y : (ℝ ∙ e)ᗮ,
      (∫ t : ℝ, (Φ ⁻¹' Metric.ball (0 : E) r).indicator
        (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ fderiv ℝ u (Φ p) e) (y, t)) =
      (Metric.ball (0 : (ℝ ∙ e)ᗮ) r).indicator
        (fun y ↦ u ((y : E) + h y • e) - u ((y : E) - h y • e)) y := by
    intro y
    by_cases hy : y ∈ Metric.ball (0 : (ℝ ∙ e)ᗮ) r
    · rw [Set.indicator_of_mem hy]
      have hy_lt : ‖(y : E)‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hr_sub : 0 ≤ r ^ 2 - ‖(y : E)‖ ^ 2 :=
        sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hy_lt.le 2)
      have hy_pos : 0 < h y :=
        Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ hy_lt (norm_nonneg _) two_ne_zero))
      have hle : -h y ≤ h y := by linarith
      have hind_eq : (fun t : ℝ ↦ (Φ ⁻¹' Metric.ball (0 : E) r).indicator
          (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ fderiv ℝ u (Φ p) e) (y, t)) =
          (Set.Ioo (-h y) (h y)).indicator (fun t : ℝ ↦ fderiv ℝ u ((y : E) + t • e) e) := by
        ext t
        by_cases ht : t ∈ Set.Ioo (-h y) (h y)
        · have hp : (y, t) ∈ Φ ⁻¹' Metric.ball (0 : E) r := (hmem_iff y t).mpr ⟨hy, ht⟩
          simp [hp, ht, Φ, TauCeti.orthogonalLineEquiv_apply]
        · have hp : (y, t) ∉ Φ ⁻¹' Metric.ball (0 : E) r := fun hmem ↦ ht ((hmem_iff y t).mp hmem).2
          simp [hp, ht]
      rw [hind_eq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hle]
      have hmem_Icc : ∀ t ∈ Set.Icc (-h y) (h y), (y : E) + t • e ∈ Metric.ball (0 : E) 1 := by
        intro t ht
        rw [Metric.mem_ball, dist_zero_right]
        have ht_sq : t ^ 2 ≤ (h y) ^ 2 := by
          have habs : |t| ≤ h y := abs_le.mpr ht
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) habs 2
        have hsq : ‖(y : E) + t • e‖ ^ 2 ≤ r ^ 2 := by
          have hnorm_sq : ‖(y : E) + t • e‖ ^ 2 = ‖(y : E)‖ ^ 2 + t ^ 2 := by
            simpa using TauCeti.norm_add_smul_sq e he y t
          rw [hnorm_sq]
          dsimp [h] at ht_sq
          rw [Real.sq_sqrt hr_sub] at ht_sq
          linarith
        have hle_r : ‖(y : E) + t • e‖ ≤ r := lt_or_eq_of_le hsq |>.elim
          (fun hlt ↦ (lt_of_pow_lt_pow_left₀ 2 hr0.le hlt).le)
          (fun heq ↦ by
            have h0 : (‖(y : E) + t • e‖ - r) * (‖(y : E) + t • e‖ + r) = 0 := by linarith
            rcases mul_eq_zero.mp h0 with hm | hp
            · linarith
            · exfalso; linarith [norm_nonneg ((y : E) + t • e)])
        exact hle_r.trans_lt hr1
      have hderiv : ∀ t ∈ Set.uIcc (-h y) (h y),
          HasDerivAt (fun s : ℝ ↦ u ((y : E) + s • e)) (fderiv ℝ u ((y : E) + t • e) e) t := by
        intro t ht
        rw [Set.uIcc_of_le hle] at ht
        have hu_diff : DifferentiableAt ℝ u ((y : E) + t • e) :=
          (hu _ (hmem_Icc t ht)).1.differentiableAt two_ne_zero
        have hline : HasDerivAt (fun s : ℝ ↦ (y : E) + s • e) e t := by
          simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const e).const_add (y : E)
        exact hu_diff.hasFDerivAt.comp_hasDerivAt t hline
      have hcont_deriv : ContinuousOn (fun t : ℝ ↦ fderiv ℝ u ((y : E) + t • e) e)
          (Set.Icc (-h y) (h y)) := by
        refine hderiv_harm.continuousOn.comp ?_ (fun t ht ↦ hmem_Icc t ht)
        exact continuousOn_const.add (continuousOn_id.smul continuousOn_const)
      have hint_iv : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ u ((y : E) + t • e) e) volume
          (-h y) (h y) :=
        hcont_deriv.intervalIntegrable_of_Icc hle
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv, sub_eq_add_neg, neg_smul]
      simp [sub_eq_add_neg]
    · rw [Set.indicator_of_notMem hy]
      have hzero : ∀ t : ℝ, (Φ ⁻¹' Metric.ball (0 : E) r).indicator
          (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ fderiv ℝ u (Φ p) e) (y, t) = 0 := by
        intro t
        have hp : (y, t) ∉ Φ ⁻¹' Metric.ball (0 : E) r := fun hmem ↦ hy ((hmem_iff y t).mp hmem).1
        simp [hp]
      simp [hzero]
  simp_rw [hinner_eval] at hint_eq
  have h_pm_mem : ∀ (σ : ℝ), σ ^ 2 = 1 → ∀ y : (ℝ ∙ e)ᗮ, ‖(y : E)‖ ≤ r →
      (y : E) + (σ * h y) • e ∈ Metric.ball (0 : E) 1 := by
    intro σ hσ y hy
    rw [Metric.mem_ball, dist_zero_right]
    have hr_sub : 0 ≤ r ^ 2 - ‖(y : E)‖ ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hy 2)
    have hsq : ‖(y : E) + (σ * h y) • e‖ ^ 2 = r ^ 2 := by
      have hnorm_sq : ‖(y : E) + (σ * h y) • e‖ ^ 2 =
          ‖(y : E)‖ ^ 2 + (σ * h y) ^ 2 := by
        simpa using TauCeti.norm_add_smul_sq e he y (σ * h y)
      rw [hnorm_sq, mul_pow, hσ, one_mul]
      dsimp [h]
      rw [Real.sq_sqrt hr_sub]
      ring
    have hnorm_eq : ‖(y : E) + (σ * h y) • e‖ = r := by
      nlinarith [norm_nonneg ((y : E) + (σ * h y) • e)]
    exact hnorm_eq.symm ▸ hr1
  have houter_abs : |∫ y : (ℝ ∙ e)ᗮ, (Metric.ball (0 : (ℝ ∙ e)ᗮ) r).indicator
      (fun y ↦ u ((y : E) + h y • e) - u ((y : E) - h y • e)) y| ≤
      2 * volume.real (Metric.ball (0 : (ℝ ∙ e)ᗮ) r) := by
    rw [integral_indicator measurableSet_ball]
    calc
      |∫ y in Metric.ball (0 : (ℝ ∙ e)ᗮ) r, (u ((y : E) + h y • e) - u ((y : E) - h y • e))|
          ≤ ∫ y in Metric.ball (0 : (ℝ ∙ e)ᗮ) r,
              |u ((y : E) + h y • e) - u ((y : E) - h y • e)| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun y : (ℝ ∙ e)ᗮ ↦ u ((y : E) + h y • e) - u ((y : E) - h y • e))
              (μ := volume.restrict (Metric.ball (0 : (ℝ ∙ e)ᗮ) r))
      _ ≤ ∫ _ in Metric.ball (0 : (ℝ ∙ e)ᗮ) r, (2 : ℝ) := by
        refine setIntegral_mono_on ?_ (integrableOn_const measure_ball_lt_top.ne)
          measurableSet_ball ?_
        · refine IntegrableOn.mono_set ?_ Metric.ball_subset_closedBall
          refine ContinuousOn.integrableOn_compact (isCompact_closedBall 0 r) ?_
          have h_cont_h : ContinuousOn h (Metric.closedBall (0 : (ℝ ∙ e)ᗮ) r) := by
            refine ContinuousOn.sqrt (continuousOn_const.sub ?_)
            exact ((continuous_subtypeVal.norm).pow 2).continuousOn
          refine (ContinuousOn.sub ?_ ?_).abs
          · refine hu.continuousOn.comp
              (continuous_subtypeVal.continuousOn.add (h_cont_h.smul continuousOn_const))
              fun y hy ↦ by
                have hy' : ‖(y : E)‖ ≤ r := by
                  simpa [Metric.mem_closedBall, dist_zero_right] using hy
                simpa using h_pm_mem 1 (by norm_num) y hy'
          · refine hu.continuousOn.comp
              (continuous_subtypeVal.continuousOn.sub (h_cont_h.smul continuousOn_const))
              fun y hy ↦ by
                have hy' : ‖(y : E)‖ ≤ r := by
                  simpa [Metric.mem_closedBall, dist_zero_right] using hy
                simpa [sub_eq_add_neg, ← neg_smul] using h_pm_mem (-1) (by norm_num) y hy'
        · intro y hy
          have hy' : ‖(y : E)‖ ≤ r :=
            le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
          have h_mem_pos : (y : E) + h y • e ∈ Metric.ball (0 : E) 1 := by
            simpa using h_pm_mem 1 (by norm_num) y hy'
          have h_mem_neg : (y : E) - h y • e ∈ Metric.ball (0 : E) 1 := by
            simpa [sub_eq_add_neg, ← neg_smul] using h_pm_mem (-1) (by norm_num) y hy'
          calc
            |u ((y : E) + h y • e) - u ((y : E) - h y • e)|
                ≤ |u ((y : E) + h y • e)| + |u ((y : E) - h y • e)| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (hbound _ h_mem_pos) (hbound _ h_mem_neg)
            _ = 2 := by norm_num
      _ = 2 * volume.real (Metric.ball (0 : (ℝ ∙ e)ᗮ) r) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc
    volume.real (Metric.ball (0 : E) r) * |fderiv ℝ u 0 e|
        = |volume.real (Metric.ball (0 : E) r) * fderiv ℝ u 0 e| := by
          rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    _ = |∫ x in Metric.ball (0 : E) r, fderiv ℝ u x e| := by rw [hm_eq]
    _ = |∫ y : (ℝ ∙ e)ᗮ, (Metric.ball (0 : (ℝ ∙ e)ᗮ) r).indicator
          (fun y ↦ u ((y : E) + h y • e) - u ((y : E) - h y • e)) y| := by rw [hint_eq]
    _ ≤ 2 * volume.real (Metric.ball (0 : (ℝ ∙ e)ᗮ) r) := houter_abs

/-- **Multidimensional harmonic Schwarz lemma (directional derivative form)**: if
$u : E \to \mathbb{R}$ is harmonic on the open unit ball `Metric.ball (0 : E) 1` and satisfies
$|u(x)| \le 1$ on `Metric.ball (0 : E) 1`, then for every direction $v \in E$,
$$|D u(0)(v)| \le K_n \|v\|, \qquad n = \mathrm{finrank}_{\mathbb{R}} E.$$ -/
theorem HarmonicOnNhd.abs_fderiv_zero_le_harmonicSchwarzConst
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} (hu : HarmonicOnNhd u (Metric.ball (0 : E) 1))
    (hbound : ∀ x ∈ Metric.ball (0 : E) 1, |u x| ≤ 1) (v : E) :
    |fderiv ℝ u 0 v| ≤ harmonicSchwarzConst (Module.finrank ℝ E) * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv
    simp
  have : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
  let n := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  borelize E
  let e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hv_eq : v = ‖v‖ • e := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  suffices hunit : |fderiv ℝ u 0 e| ≤ harmonicSchwarzConst n by
    calc
      |fderiv ℝ u 0 v| = |fderiv ℝ u 0 (‖v‖ • e)| := by rw [← hv_eq]
      _ = ‖v‖ * |fderiv ℝ u 0 e| := by
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (norm_nonneg v)]
      _ ≤ ‖v‖ * harmonicSchwarzConst n := mul_le_mul_of_nonneg_left hunit (norm_nonneg v)
      _ = harmonicSchwarzConst n * ‖v‖ := mul_comm _ _
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have hdim_orth : Module.finrank ℝ (ℝ ∙ e)ᗮ = n - 1 := by
    have hsum := (ℝ ∙ e).finrank_add_finrank_orthogonal
    have hspan : Module.finrank ℝ (ℝ ∙ e) = 1 := finrank_span_singleton he0
    omega
  let bE : OrthonormalBasis (Fin n) ℝ E := stdOrthonormalBasis ℝ E
  let bO : OrthonormalBasis (Fin (n - 1)) ℝ (ℝ ∙ e)ᗮ :=
    (stdOrthonormalBasis ℝ (ℝ ∙ e)ᗮ).reindex (finCongr hdim_orth)
  have hvol_E : ∀ r : ℝ, 0 < r →
      volume.real (Metric.ball (0 : E) r) =
        r ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro r hr
    have hmpE : MeasurePreserving bE.repr volume volume := bE.repr.measurePreserving
    have hpre : bE.repr ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r =
        Metric.ball (0 : E) r := by
      ext x
      simp [Metric.mem_ball, dist_zero_right]
    rw [← hpre, hmpE.measureReal_preimage measurableSet_ball.nullMeasurableSet,
      measureReal_def, Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n)) hr,
      ENNReal.toReal_mul, finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (pow_nonneg hr.le n),
      ← measureReal_def]
  have hvol_O : ∀ r : ℝ, 0 < r →
      volume.real (Metric.ball (0 : (ℝ ∙ e)ᗮ) r) =
        r ^ (n - 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) := by
    intro r hr
    have hmpO : MeasurePreserving bO.repr volume volume := bO.repr.measurePreserving
    have hpre : bO.repr ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r =
        Metric.ball (0 : (ℝ ∙ e)ᗮ) r := by
      ext y
      simp [Metric.mem_ball, dist_zero_right]
    rw [← hpre, hmpO.measureReal_preimage measurableSet_ball.nullMeasurableSet,
      measureReal_def, Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin (n - 1))) hr,
      ENNReal.toReal_mul, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (pow_nonneg hr.le (n - 1)), ← measureReal_def]
  have hr_bound : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      |fderiv ℝ u 0 e| ≤ r⁻¹ * harmonicSchwarzConst n := by
    rintro r ⟨hr0, hr1⟩
    have hineq := setIntegral_ball_fderiv_unit_abs_le hu hbound he hr0 hr1
    rw [hvol_E r hr0, hvol_O r hr0] at hineq
    have hvn : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    have hden : 0 < r ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      mul_pos (pow_pos hr0 n) hvn
    have hdiv := (le_div_iff₀' hden).mpr hineq
    refine hdiv.trans_eq ?_
    rw [harmonicSchwarzConst_def]
    split_ifs with h0
    · exact absurd h0 hn_pos.ne'
    have hpow : r ^ (n - 1) / r ^ n = r⁻¹ := by
      obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [hk, Nat.add_sub_cancel, pow_succ]
      field_simp [hr0.ne']
    calc
      2 * (r ^ (n - 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)) /
          (r ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
          = (r ^ (n - 1) / r ^ n) *
              (2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
                volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
            ring
      _ = r⁻¹ * (2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
              volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
            rw [hpow]
  have htend : Tendsto (fun r : ℝ ↦ r⁻¹ * harmonicSchwarzConst n) (𝓝[<] (1 : ℝ))
      (𝓝 (1⁻¹ * harmonicSchwarzConst n)) :=
    ((continuousAt_inv₀ one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds).mul_const _
  rw [inv_one, one_mul] at htend
  exact ge_of_tendsto htend
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hr_bound)

/-- **Multidimensional harmonic Schwarz lemma (normed-space-valued operator-norm form)**: if
$u : E \to F$ is harmonic on the open unit ball `Metric.ball (0 : E) 1` into a real normed space
$F$ and satisfies $\|u(x)\| \le 1$ on `Metric.ball (0 : E) 1`, then
$$\|D u(0)\| \le K_n, \qquad n = \mathrm{finrank}_{\mathbb{R}} E.$$ -/
theorem HarmonicOnNhd.norm_fderiv_zero_le_harmonicSchwarzConst
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} (hu : HarmonicOnNhd u (Metric.ball (0 : E) 1))
    (hbound : ∀ x ∈ Metric.ball (0 : E) 1, ‖u x‖ ≤ 1) :
    ‖fderiv ℝ u 0‖ ≤ harmonicSchwarzConst (Module.finrank ℝ E) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (harmonicSchwarzConst_nonneg _) fun v ↦ ?_
  obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector'' ℝ (fderiv ℝ u 0 v)
  have hu_diff : DifferentiableAt ℝ u 0 :=
    (hu 0 (Metric.mem_ball_self zero_lt_one)).1.differentiableAt two_ne_zero
  have hcomp_fderiv : fderiv ℝ (ℓ ∘ u) 0 = ℓ.comp (fderiv ℝ u 0) :=
    (ℓ.hasFDerivAt.comp 0 hu_diff.hasFDerivAt).fderiv
  have hℓu_bound : ∀ x ∈ Metric.ball (0 : E) 1, |(ℓ ∘ u) x| ≤ 1 := fun x hx ↦ by
    change |ℓ (u x)| ≤ 1
    calc
      |ℓ (u x)| = ‖ℓ (u x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖u x‖ := ℓ.le_opNorm (u x)
      _ ≤ 1 * 1 := mul_le_mul hℓ_norm (hbound x hx) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h_abs := (hu.comp_CLM ℓ).abs_fderiv_zero_le_harmonicSchwarzConst hℓu_bound v
  simpa [hcomp_fderiv, ContinuousLinearMap.comp_apply, hℓ_apply, Real.norm_eq_abs] using h_abs

/-- **Multidimensional harmonic Schwarz lemma (gradient form)**: if $u : E \to \mathbb{R}$ is
harmonic on the open unit ball `Metric.ball (0 : E) 1` and satisfies $|u(x)| \le 1$ there, then
$$\|\nabla u(0)\| \le K_n, \qquad n = \mathrm{finrank}_{\mathbb{R}} E.$$ -/
theorem HarmonicOnNhd.norm_gradient_zero_le_harmonicSchwarzConst
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} (hu : HarmonicOnNhd u (Metric.ball (0 : E) 1))
    (hbound : ∀ x ∈ Metric.ball (0 : E) 1, |u x| ≤ 1) :
    ‖∇ u 0‖ ≤ harmonicSchwarzConst (Module.finrank ℝ E) := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  exact hu.norm_fderiv_zero_le_harmonicSchwarzConst
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hbound x hx)

end SchwarzLemma

/-! ### 3. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

private lemma harmonicOnNhd_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →L[ℝ] ℝ) (s : Set E) :
    HarmonicOnNhd T s := by
  intro x _
  refine ⟨(T.contDiff (n := 2)).contDiffAt, ?_⟩
  refine Filter.Eventually.of_forall fun y ↦ ?_
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  have hf : fderiv ℝ (T : E → ℝ) = fun _ ↦ T := funext fun z ↦ T.fderiv
  rw [hf]
  simp

/-- **One-dimensional attainment witness**: on `EuclideanSpace ℝ (Fin 1)`, the linear coordinate
$u(x) = x_0$ is harmonic on the unit ball, satisfies $|u(x)| \le 1$ there, and attains equality in
the Schwarz lemma: $\|\nabla u(0)\| = 1 = K_1$. -/
theorem harmonicSchwarzConst_one_attained :
    HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, |x 0| ≤ 1) ∧
      ‖∇ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) 0‖ = 1 ∧
      ‖∇ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) 0‖ = harmonicSchwarzConst 1 := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hproj_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = proj0 := rfl
  have hharm : HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    rw [hproj_eq]
    exact harmonicOnNhd_clm proj0 _
  have hbound : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, |x 0| ≤ 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h0 : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    exact h0.trans hx.le
  have hnorm : ‖∇ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) 0‖ = 1 := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv, hproj_eq, proj0.fderiv]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      simpa [proj0, Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le x 0
    · let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
      have hle := proj0.le_opNorm e0
      have hval : ‖proj0 e0‖ = 1 := by simp [proj0, e0]
      rwa [he0_norm, mul_one, hval] at hle
  exact ⟨hharm, hbound, hnorm, hnorm.trans harmonicSchwarzConst_one.symm⟩

/-- **Hypothesis-sharpness counterexample**: omitting the uniform unit-ball bound $|u| \le 1$ allows
harmonic functions on the planar unit disc whose gradient at the origin strictly exceeds
`harmonicSchwarzConst 2` (witnessed by $u(x) = (K_2 + 1) x_0$ on $\mathbb{R}^2$). -/
theorem exists_harmonicOnNhd_ball_norm_gradient_zero_gt_of_unbounded :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      HarmonicOnNhd u (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      harmonicSchwarzConst 2 < ‖∇ u 0‖ := by
  let c : ℝ := harmonicSchwarzConst 2 + 1
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let uCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := c • proj0
  refine ⟨uCLM, harmonicOnNhd_clm uCLM _, ?_⟩
  have hc_pos : 0 < c := by
    have := harmonicSchwarzConst_nonneg 2
    linarith
  have hproj_norm : ‖proj0‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      simpa [proj0, Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le x 0
    · let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
      have hle := proj0.le_opNorm e0
      have hval : ‖proj0 e0‖ = 1 := by simp [proj0, e0]
      rwa [he0_norm, mul_one, hval] at hle
  have hgrad : ‖∇ (fun x : EuclideanSpace ℝ (Fin 2) ↦ uCLM x) 0‖ = c := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv, uCLM.fderiv, norm_smul, hproj_norm, mul_one,
      Real.norm_of_nonneg hc_pos.le]
  rw [hgrad]
  linarith

end Witnesses

end InnerProductSpace
