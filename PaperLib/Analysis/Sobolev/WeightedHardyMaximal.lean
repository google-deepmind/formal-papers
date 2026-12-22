module

public import PaperLib.Analysis.Sobolev.VisualBoundary
public import PaperLib.MeasureTheory.Geometric.BallHausdorffContent
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.MeasureTheory.Integral.Average

/-!
# Ball Oscillation, Vitali–Hausdorff Maximal Bounds, and Weighted Hardy Inequalities

Under standard Lean axioms, this module develops ball-average oscillation bounds, dyadic
telescoping to the Hardy–Littlewood maximal function, Vitali covering estimates against open-ball
Hausdorff content, and the $L^p$ maximal-function criterion for weighted $(p, \beta)$-Hardy
inequalities on proper open subsets of $\mathbb{R}^n$.

## Main results

* `PaperLib.MeasureTheory.enorm_setAverage_sub_setAverage_le_of_ball_subset`: $L^1$ Poincaré
  oscillation estimate for nested Euclidean balls $B(z_1, r_1) \subseteq B(z_2, r_2)$.
* `PaperLib.MeasureTheory.enorm_setAverage_sub_setAverage_le_of_subset_ball`: comparison of ball
  averages over two balls contained in a common ambient ball $B(z_0, r_0)$.
* `PaperLib.MeasureTheory.enorm_sub_setAverage_ball_le_maximal`: dyadic telescoping estimate
  bounding $|u(x) - u_{B(x, r_0)}|$ by $r_0 (M(g^q)(x))^{1/q}$ when $|\nabla u| \le K g$ on
  $B(x, r_0)$.
* `PaperLib.MeasureTheory.enorm_le_of_hausdorffContent_ball_family`: Vitali covering estimate
  combining a lower bound on open-ball $s$-Hausdorff content with ball-average upper bounds to
  produce a pointwise $M_q$ bound.
* `PaperLib.MeasureTheory.admitsWeightedHardy_of_pointwise_maximal`: sufficiency of a pointwise
  maximal-function bound for the weighted $(p, \beta)$-Hardy inequality `AdmitsWeightedHardy`.

## References

* P. Koskela and J. Lehrbäck, *Weighted pointwise Hardy inequalities*, J. Lond. Math. Soc. (2)
  **79**(3) (2009), 757–779.
* J. Lehrbäck, *Weighted Hardy inequalities beyond Lipschitz domains*, Proc. Amer. Math. Soc.
  **142**(5) (2014), 1705–1715.
* H. Abbas, A. Azzouz, *Rectifiability of the straight visible boundary and the limits of
  segment-based Hardy criteria*, arXiv:2609.22407 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

private theorem volume_ball_eq_ofReal_pow_mul {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball z r) =
      ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  simpa only [finrank_euclideanSpace_fin] using
    (Measure.addHaar_ball_of_pos (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) z hr)

private theorem volume_unitBall_ne_zero {n : ℕ} :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
  isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr zero_lt_one)

private theorem volume_unitBall_ne_top {n : ℕ} :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
  isBounded_ball.measure_lt_top.ne

private theorem volume_ball_ne_zero {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball z r) ≠ 0 :=
  isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr hr)

private theorem volume_ball_ne_top {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    volume (Metric.ball z r) ≠ ⊤ :=
  isBounded_ball.measure_lt_top.ne

private theorem volume_ball_div_ball {n : ℕ}
    {z₁ z₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    volume (Metric.ball z₂ r₂) / volume (Metric.ball z₁ r₁) =
      ENNReal.ofReal ((r₂ / r₁) ^ n) := by
  rw [volume_ball_eq_ofReal_pow_mul z₂ hr₂, volume_ball_eq_ofReal_pow_mul z₁ hr₁,
    ENNReal.mul_div_mul_right _ _ volume_unitBall_ne_zero volume_unitBall_ne_top,
    ← ENNReal.ofReal_div_of_pos (pow_pos hr₁ n), div_pow]

/-- For nested Euclidean balls $B(z_1, r_1) \subseteq B(z_2, r_2)$ and a $C^1$ function
$u : \mathbb{R}^n \to \mathbb{R}$, the difference of the two ball averages is bounded by
$(r_2 / r_1)^n \cdot 2^{n+1} r_2$ times the $L^1$ average of $\|\mathrm{D}u\|$ over $B(z_2,
  r_2)$. -/
theorem enorm_setAverage_sub_setAverage_le_of_ball_subset
    {n : ℕ} {z₁ z₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hsub : Metric.ball z₁ r₁ ⊆ Metric.ball z₂ r₂)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    ‖(⨍ x in Metric.ball z₁ r₁, u x) - (⨍ x in Metric.ball z₂ r₂, u x)‖ₑ ≤
      ENNReal.ofReal ((r₂ / r₁) ^ n * (2 ^ (n + 1) * r₂)) *
        ⨍⁻ y in Metric.ball z₂ r₂, ‖fderiv ℝ u y‖ₑ := by
  have hB₁₀ : volume (Metric.ball z₁ r₁) ≠ 0 := volume_ball_ne_zero z₁ hr₁
  have hB₂₀ : volume (Metric.ball z₂ r₂) ≠ 0 := volume_ball_ne_zero z₂ hr₂
  have hB₂top : volume (Metric.ball z₂ r₂) ≠ ⊤ := volume_ball_ne_top z₂ r₂
  have hstep1 : ‖(⨍ x in Metric.ball z₁ r₁, u x) - (⨍ x in Metric.ball z₂ r₂, u x)‖ₑ ≤
      volume (Metric.ball z₂ r₂) / volume (Metric.ball z₁ r₁) *
        ⨍⁻ x in Metric.ball z₂ r₂, ‖u x - ⨍ y in Metric.ball z₂ r₂, u y‖ₑ :=
    TauCeti.enorm_setAverage_sub_le_of_subset hsub hB₁₀ hB₂top
      hu.continuous.aestronglyMeasurable _
  have hpoinc := TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (convex_ball z₂ r₂) isBounded_ball hu.contDiffOn Subset.rfl hB₂₀ le_rfl
  simp only [ENNReal.rpow_one, Real.rpow_one, finrank_euclideanSpace_fin] at hpoinc
  have hvol_unit_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos volume_unitBall_ne_zero volume_unitBall_ne_top
  have hvol_B₂_real :
      volume.real (Metric.ball z₂ r₂) =
        r₂ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [Measure.real, volume_ball_eq_ofReal_pow_mul z₂ hr₂,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr₂.le n)]
    rfl
  have hconst_le :
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          diam (Metric.ball z₂ r₂) ^ (n + 1) / volume.real (Metric.ball z₂ r₂) ≤
        2 ^ (n + 1) * r₂ := by
    rw [hvol_B₂_real]
    have hdiam : diam (Metric.ball z₂ r₂) ^ (n + 1) ≤ (2 * r₂) ^ (n + 1) :=
      pow_le_pow_left₀ diam_nonneg (Metric.diam_ball hr₂.le) (n + 1)
    have hden_pos :
        0 < r₂ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      mul_pos (pow_pos hr₂ n) hvol_unit_pos
    rw [div_le_iff₀ hden_pos]
    calc
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          diam (Metric.ball z₂ r₂) ^ (n + 1)
        ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * (2 * r₂) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hdiam hvol_unit_pos.le
      _ = 2 ^ (n + 1) * r₂ *
            (r₂ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
          rw [mul_pow, pow_succ]
          ring
  have hlavg :
      ⨍⁻ x in Metric.ball z₂ r₂, ‖u x - ⨍ y in Metric.ball z₂ r₂, u y‖ₑ ≤
        ENNReal.ofReal (2 ^ (n + 1) * r₂) * ⨍⁻ y in Metric.ball z₂ r₂, ‖fderiv ℝ u y‖ₑ := by
    rw [setLAverage_eq, setLAverage_eq]
    calc
      (∫⁻ x in Metric.ball z₂ r₂, ‖u x - ⨍ y in Metric.ball z₂ r₂, u y‖ₑ) /
          volume (Metric.ball z₂ r₂)
        ≤ (ENNReal.ofReal (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
              diam (Metric.ball z₂ r₂) ^ (n + 1) / volume.real (Metric.ball z₂ r₂)) *
            ∫⁻ y in Metric.ball z₂ r₂, ‖fderiv ℝ u y‖ₑ) / volume (Metric.ball z₂ r₂) :=
          ENNReal.div_le_div_right hpoinc _
      _ ≤ (ENNReal.ofReal (2 ^ (n + 1) * r₂) *
            ∫⁻ y in Metric.ball z₂ r₂, ‖fderiv ℝ u y‖ₑ) / volume (Metric.ball z₂ r₂) :=
          ENNReal.div_le_div_right
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal hconst_le) _) _
      _ = ENNReal.ofReal (2 ^ (n + 1) * r₂) *
            ((∫⁻ y in Metric.ball z₂ r₂, ‖fderiv ℝ u y‖ₑ) / volume (Metric.ball z₂ r₂)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  calc
    ‖(⨍ x in Metric.ball z₁ r₁, u x) - (⨍ x in Metric.ball z₂ r₂, u x)‖ₑ
      ≤ volume (Metric.ball z₂ r₂) / volume (Metric.ball z₁ r₁) *
          ⨍⁻ x in Metric.ball z₂ r₂, ‖u x - ⨍ y in Metric.ball z₂ r₂, u y‖ₑ := hstep1
    _ ≤ ENNReal.ofReal ((r₂ / r₁) ^ n) *
          (ENNReal.ofReal (2 ^ (n + 1) * r₂) * ⨍⁻ y in Metric.ball z₂ r₂, ‖fderiv ℝ u y‖ₑ) := by
        rw [volume_ball_div_ball hr₁ hr₂]
        exact mul_le_mul_right hlavg _
    _ = ENNReal.ofReal ((r₂ / r₁) ^ n * (2 ^ (n + 1) * r₂)) *
          ⨍⁻ y in Metric.ball z₂ r₂, ‖fderiv ℝ u y‖ₑ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- For two Euclidean balls $B(z_1, r_1)$ and $B(z_2, r_2)$ both contained in $B(z_0, r_0)$ and a
$C^1$ function $u : \mathbb{R}^n \to \mathbb{R}$, the difference of their averages is bounded by
$((r_0 / r_1)^n + (r_0 / r_2)^n) \cdot 2^{n+1} r_0$ times the $L^1$ average of $\|\mathrm{D}u\|$
over $B(z_0, r_0)$. -/
theorem enorm_setAverage_sub_setAverage_le_of_subset_ball
    {n : ℕ} {z₁ z₂ z₀ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ r₀ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₀ : 0 < r₀)
    (hsub₁ : Metric.ball z₁ r₁ ⊆ Metric.ball z₀ r₀)
    (hsub₂ : Metric.ball z₂ r₂ ⊆ Metric.ball z₀ r₀)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    ‖(⨍ x in Metric.ball z₁ r₁, u x) - (⨍ x in Metric.ball z₂ r₂, u x)‖ₑ ≤
      ENNReal.ofReal (((r₀ / r₁) ^ n + (r₀ / r₂) ^ n) * (2 ^ (n + 1) * r₀)) *
        ⨍⁻ y in Metric.ball z₀ r₀, ‖fderiv ℝ u y‖ₑ := by
  have h1 := enorm_setAverage_sub_setAverage_le_of_ball_subset hr₁ hr₀ hsub₁ hu
  have h2 := enorm_setAverage_sub_setAverage_le_of_ball_subset hr₂ hr₀ hsub₂ hu
  have hsplit :
      (⨍ x in Metric.ball z₁ r₁, u x) - (⨍ x in Metric.ball z₂ r₂, u x) =
        ((⨍ x in Metric.ball z₁ r₁, u x) - (⨍ x in Metric.ball z₀ r₀, u x)) -
        ((⨍ x in Metric.ball z₂ r₂, u x) - (⨍ x in Metric.ball z₀ r₀, u x)) := by
    ring
  calc
    ‖(⨍ x in Metric.ball z₁ r₁, u x) - (⨍ x in Metric.ball z₂ r₂, u x)‖ₑ
      = ‖((⨍ x in Metric.ball z₁ r₁, u x) - (⨍ x in Metric.ball z₀ r₀, u x)) -
          ((⨍ x in Metric.ball z₂ r₂, u x) - (⨍ x in Metric.ball z₀ r₀, u x))‖ₑ := by
        rw [hsplit]
    _ ≤ ‖(⨍ x in Metric.ball z₁ r₁, u x) - (⨍ x in Metric.ball z₀ r₀, u x)‖ₑ +
          ‖(⨍ x in Metric.ball z₂ r₂, u x) - (⨍ x in Metric.ball z₀ r₀, u x)‖ₑ :=
        eNorm_sub_le
    _ ≤ (ENNReal.ofReal ((r₀ / r₁) ^ n * (2 ^ (n + 1) * r₀)) *
            ⨍⁻ y in Metric.ball z₀ r₀, ‖fderiv ℝ u y‖ₑ) +
          (ENNReal.ofReal ((r₀ / r₂) ^ n * (2 ^ (n + 1) * r₀)) *
            ⨍⁻ y in Metric.ball z₀ r₀, ‖fderiv ℝ u y‖ₑ) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (((r₀ / r₁) ^ n + (r₀ / r₂) ^ n) * (2 ^ (n + 1) * r₀)) *
          ⨍⁻ y in Metric.ball z₀ r₀, ‖fderiv ℝ u y‖ₑ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

private theorem tendsto_setAverage_dyadic_ball {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Continuous u) :
    Tendsto (fun N : ℕ ↦ ⨍ y in Metric.ball x ((1 / 2 : ℝ) ^ N * r₀), u y) atTop (𝓝 (u x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hu.continuousAt (ε / 2) (half_pos hε)
  have hrad : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N * r₀) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using hpow.mul_const r₀
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hrad) δ hδ_pos
  refine ⟨N₀, fun N hN ↦ ?_⟩
  set rN : ℝ := (1 / 2 : ℝ) ^ N * r₀
  have hrN_pos : 0 < rN := mul_pos (pow_pos (by norm_num) N) hr₀
  have hrN_lt : rN < δ := by
    have h := hN₀ N hN
    rwa [Real.dist_eq, sub_zero, abs_of_pos hrN_pos] at h
  have hB₀ : volume (Metric.ball x rN) ≠ 0 := volume_ball_ne_zero x hrN_pos
  have hBtop : volume (Metric.ball x rN) ≠ ⊤ := volume_ball_ne_top x rN
  have hbound : ‖(⨍ y in Metric.ball x rN, u y) - u x‖ₑ ≤ ENNReal.ofReal (ε / 2) := by
    calc
      ‖(⨍ y in Metric.ball x rN, u y) - u x‖ₑ
        ≤ ⨍⁻ y in Metric.ball x rN, ‖u y - u x‖ₑ :=
          TauCeti.enorm_setAverage_sub_le_setLAverage hu.aestronglyMeasurable hB₀ hBtop (u x)
      _ ≤ ⨍⁻ _ in Metric.ball x rN, ENNReal.ofReal (ε / 2) := by
          refine laverage_mono_ae ?_
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          have hdist : dist (u y) (u x) < ε / 2 :=
            hδ ((Metric.mem_ball.mp hy).trans hrN_lt)
          rw [← ofReal_norm, Real.norm_eq_abs, ← Real.dist_eq]
          exact ENNReal.ofReal_le_ofReal hdist.le
      _ = ENNReal.ofReal (ε / 2) := setLAverage_const hB₀ hBtop _
  have hdist_le : dist (⨍ y in Metric.ball x rN, u y) (u x) ≤ ε / 2 := by
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    rw [← ENNReal.ofReal_le_ofReal_iff (half_pos hε).le]
    simpa only [ofReal_norm] using hbound
  linarith

/-- Dyadic telescoping pointwise bound: if $u : \mathbb{R}^n \to \mathbb{R}$ is $C^1$ and
$\|\mathrm{D}u(y)\| \le K g(y)$ on $B(x, r_0)$, then for any $q \ge 1$,
$|u(x) - u_{B(x, r_0)}| \le 2^{2n+2} K r_0 (M(g^q)(x))^{1/q}$. -/
theorem enorm_sub_setAverage_ball_le_maximal
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    {q : ℝ} (hq : 1 ≤ q) {K : ℝ} (hK : 0 ≤ K)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hgrad : ∀ y ∈ Metric.ball x r₀, ‖fderiv ℝ u y‖ₑ ≤ ENNReal.ofReal K * g y) :
    ‖u x - ⨍ y in Metric.ball x r₀, u y‖ₑ ≤
      ENNReal.ofReal (2 ^ (2 * n + 2) * K * r₀) *
        (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ q⁻¹ := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let r : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k * r₀
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ Metric.ball x (r k)
  let M : ℝ≥0∞ := (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ q⁻¹
  have hr_pos : ∀ k, 0 < r k := fun k ↦ mul_pos (pow_pos (by norm_num) k) hr₀
  have hB_sub_zero : ∀ k, B k ⊆ Metric.ball x r₀ := fun k ↦
    Metric.ball_subset_ball <| by
      have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp [r]
      nlinarith
  have hstep : ∀ k : ℕ,
      ‖(⨍ y in B (k + 1), u y) - (⨍ y in B k, u y)‖ₑ ≤
        ENNReal.ofReal (2 ^ (2 * n + 1) * K * r₀ * (1 / 2 : ℝ) ^ k) * M := by
    intro k
    have hsub : B (k + 1) ⊆ B k := Metric.ball_subset_ball <| by
      dsimp [r]
      rw [pow_succ]
      have hp : 0 < (1 / 2 : ℝ) ^ k * r₀ := hr_pos k
      linarith
    have hosc := enorm_setAverage_sub_setAverage_le_of_ball_subset
      (hr_pos (k + 1)) (hr_pos k) hsub hu
    have hratio : r k / r (k + 1) = 2 := by
      dsimp [r]
      rw [pow_succ]
      have hp : (1 / 2 : ℝ) ^ k * r₀ ≠ 0 := (hr_pos k).ne'
      field_simp
    have hconst : (r k / r (k + 1)) ^ n * (2 ^ (n + 1) * r k) =
        2 ^ (2 * n + 1) * r₀ * (1 / 2 : ℝ) ^ k := by
      rw [hratio]
      dsimp [r]
      rw [show 2 * n + 1 = n + (n + 1) by omega, pow_add]
      ring
    have hlavg_grad : ⨍⁻ y in B k, ‖fderiv ℝ u y‖ₑ ≤ ENNReal.ofReal K * ⨍⁻ y in B k, g y := by
      calc
        ⨍⁻ y in B k, ‖fderiv ℝ u y‖ₑ
          ≤ ⨍⁻ y in B k, ENNReal.ofReal K * g y := by
            refine laverage_mono_ae ?_
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
            exact hgrad y (hB_sub_zero k hy)
        _ = ENNReal.ofReal K * ⨍⁻ y in B k, g y :=
            TauCeti.laverage_const_mul ENNReal.ofReal_ne_top g
    have hlavg_g : ⨍⁻ y in B k, g y ≤ M := by
      have hjensen : (⨍⁻ y in B k, g y) ^ q ≤ ⨍⁻ y in B k, g y ^ q :=
        TauCeti.rpow_laverage_le_laverage_rpow hq
      have hmax : ⨍⁻ y in B k, g y ^ q ≤
          TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x := by
        simpa only [eNorm_eq_self] using
          TauCeti.setLAverage_le_maximalFunction volume (fun y ↦ g y ^ q) x (hr_pos k)
      calc
        ⨍⁻ y in B k, g y = ((⨍⁻ y in B k, g y) ^ q) ^ q⁻¹ := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one]
        _ ≤ (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ q⁻¹ :=
          ENNReal.rpow_le_rpow (hjensen.trans hmax) (inv_nonneg.mpr hq_pos.le)
    calc
      ‖(⨍ y in B (k + 1), u y) - (⨍ y in B k, u y)‖ₑ
        ≤ ENNReal.ofReal ((r k / r (k + 1)) ^ n * (2 ^ (n + 1) * r k)) *
            ⨍⁻ y in B k, ‖fderiv ℝ u y‖ₑ := hosc
      _ ≤ ENNReal.ofReal (2 ^ (2 * n + 1) * r₀ * (1 / 2 : ℝ) ^ k) *
            (ENNReal.ofReal K * M) := by
          rw [hconst]
          exact mul_le_mul_right (hlavg_grad.trans (mul_le_mul_right hlavg_g _)) _
      _ = ENNReal.ofReal (2 ^ (2 * n + 1) * K * r₀ * (1 / 2 : ℝ) ^ k) * M := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
  have htele : ∀ N : ℕ,
      ‖(⨍ y in B N, u y) - (⨍ y in B 0, u y)‖ₑ ≤
        ENNReal.ofReal (2 ^ (2 * n + 2) * K * r₀) * M := by
    intro N
    have hsum_le :
        ‖(⨍ y in B N, u y) - (⨍ y in B 0, u y)‖ₑ ≤
          (∑ k ∈ Finset.range N,
            ENNReal.ofReal (2 ^ (2 * n + 1) * K * r₀ * (1 / 2 : ℝ) ^ k)) * M := by
      induction N with
      | zero => simp
      | succ N ih =>
        have htri :
            ‖(⨍ y in B (N + 1), u y) - (⨍ y in B 0, u y)‖ₑ ≤
              ‖(⨍ y in B (N + 1), u y) - (⨍ y in B N, u y)‖ₑ +
                ‖(⨍ y in B N, u y) - (⨍ y in B 0, u y)‖ₑ := by
          have hs : (⨍ y in B (N + 1), u y) - (⨍ y in B 0, u y) =
              ((⨍ y in B (N + 1), u y) - (⨍ y in B N, u y)) +
                ((⨍ y in B N, u y) - (⨍ y in B 0, u y)) := by ring
          rw [hs]
          exact eNorm_add_le _ _
        calc
          ‖(⨍ y in B (N + 1), u y) - (⨍ y in B 0, u y)‖ₑ
            ≤ ENNReal.ofReal (2 ^ (2 * n + 1) * K * r₀ * (1 / 2 : ℝ) ^ N) * M +
                (∑ k ∈ Finset.range N,
                  ENNReal.ofReal (2 ^ (2 * n + 1) * K * r₀ * (1 / 2 : ℝ) ^ k)) * M :=
              htri.trans (add_le_add (hstep N) ih)
          _ = (∑ k ∈ Finset.range (N + 1),
                ENNReal.ofReal (2 ^ (2 * n + 1) * K * r₀ * (1 / 2 : ℝ) ^ k)) * M := by
              rw [Finset.sum_range_succ, add_mul, add_comm]
    have hgeom : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hp : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
      have hdiv : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by ring
      rw [hdiv]
      linarith
    have hsum_real :
        ∑ k ∈ Finset.range N, ENNReal.ofReal (2 ^ (2 * n + 1) * K * r₀ * (1 / 2 : ℝ) ^ k) ≤
          ENNReal.ofReal (2 ^ (2 * n + 2) * K * r₀) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.mul_sum]
      calc
        2 ^ (2 * n + 1) * K * r₀ * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k
          ≤ 2 ^ (2 * n + 1) * K * r₀ * 2 :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 2 ^ (2 * n + 2) * K * r₀ := by
            rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ]
            ring
    exact hsum_le.trans (mul_le_mul_left hsum_real M)
  have htend :
      Tendsto (fun N : ℕ ↦ ‖(⨍ y in B N, u y) - (⨍ y in Metric.ball x r₀, u y)‖ₑ)
        atTop (𝓝 ‖u x - ⨍ y in Metric.ball x r₀, u y‖ₑ) :=
    (continuous_eNorm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp
      (tendsto_setAverage_dyadic_ball hr₀ hu.continuous)
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ ?_)
  have hB0 : B 0 = Metric.ball x r₀ := by simp [B, r]
  simpa only [hB0] using htele N

/-- Vitali–Hausdorff maximal bound: if a set $E \subseteq \mathbb{R}^n$ has open-ball
$s$-Hausdorff content at least $C_E d^s$ and every point $\xi \in E$ is covered by an enlarged
ball $B(z, \Lambda \rho)$ with $B(z, \rho) \subseteq B(x, R_1 d)$ on which $M_0$ is bounded by
$A d^\varepsilon \rho^{1 - \theta - \varepsilon} \fint_{B(z,\rho)} g$, where
$q(1 - \theta - \varepsilon) = n - s$ and $q \ge 1$, then
$M_0 \le A ((5 \Lambda)^s R_1^n / C_E)^{1/q} d^{1-\theta} (M(g^q)(x))^{1/q}$. -/
theorem enorm_le_of_hausdorffContent_ball_family
    {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {d s q θ ε C_E Λ R_max R₁ A : ℝ}
    (hd : 0 < d) (hq : 1 ≤ q) (hC_E : 0 < C_E)
    (hΛ : 1 ≤ Λ) (hR₁ : 0 < R₁) (hA : 0 < A)
    (h_exp : q * (1 - θ - ε) = (n : ℝ) - s)
    {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : ENNReal.ofReal (C_E * d ^ s) ≤ ballHausdorffContent s E)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {M₀ : ℝ≥0∞}
    (hball : ∀ ξ ∈ E, ∃ (z : EuclideanSpace ℝ (Fin n)) (ρ : ℝ),
      0 < ρ ∧ ρ ≤ R_max * d ∧
      ξ ∈ Metric.ball z (Λ * ρ) ∧
      Metric.ball z ρ ⊆ Metric.ball x (R₁ * d) ∧
      M₀ ≤ ENNReal.ofReal (A * d ^ ε * ρ ^ (1 - θ - ε)) *
        ⨍⁻ y in Metric.ball z ρ, g y) :
    M₀ ≤ ENNReal.ofReal
      (A * ((5 * Λ) ^ s * R₁ ^ n / C_E) ^ q⁻¹ * d ^ (1 - θ)) *
      (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ q⁻¹ := by
  classical
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  let z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun ξ ↦
    if h : ξ ∈ E then (hball ξ h).choose else x
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    if h : ξ ∈ E then (hball ξ h).choose_spec.choose else 1
  have hzρ : ∀ ξ ∈ E,
      0 < ρ ξ ∧ ρ ξ ≤ R_max * d ∧
      ξ ∈ Metric.ball (z ξ) (Λ * ρ ξ) ∧
      Metric.ball (z ξ) (ρ ξ) ⊆ Metric.ball x (R₁ * d) ∧
      M₀ ≤ ENNReal.ofReal (A * d ^ ε * ρ ξ ^ (1 - θ - ε)) *
        ⨍⁻ y in Metric.ball (z ξ) (ρ ξ), g y := fun ξ hξ ↦ by
    simpa only [z, ρ, hξ, ↓reduceDIte] using (hball ξ hξ).choose_spec.choose_spec
  obtain ⟨I, hIE, hIdisj_Λ, hIcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      E z (fun ξ ↦ Λ * ρ ξ) (Λ * (R_max * d))
      (fun ξ hξ ↦ mul_le_mul_of_nonneg_left (hzρ ξ hξ).2.1 hΛ_pos.le)
      5 (by norm_num)
  have hI_cnt : I.Countable :=
    hIdisj_Λ.countable_of_isOpen (fun _ _ ↦ isOpen_ball) fun ξ hξ ↦
      Metric.nonempty_ball.mpr (mul_pos hΛ_pos (hzρ ξ (hIE hξ)).1)
  have hIdisj : I.PairwiseDisjoint (fun ξ ↦ Metric.ball (z ξ) (ρ ξ)) := by
    intro ξ₁ hξ₁ ξ₂ hξ₂ hne
    have hdis := hIdisj_Λ hξ₁ hξ₂ hne
    refine hdis.mono ?_ ?_
    · exact Metric.ball_subset_ball (le_mul_of_one_le_left (hzρ ξ₁ (hIE hξ₁)).1.le hΛ)
    · exact Metric.ball_subset_ball (le_mul_of_one_le_left (hzρ ξ₂ (hIE hξ₂)).1.le hΛ)
  have hE_cov : E ⊆ ⋃ ξ ∈ I, Metric.ball (z ξ) (5 * Λ * ρ ξ) := by
    intro ξ hξ
    obtain ⟨η, hηI, hηsub⟩ := hIcov ξ hξ
    refine mem_biUnion hηI ?_
    have hmem : ξ ∈ Metric.ball (z η) (5 * (Λ * ρ η)) := hηsub (hzρ ξ hξ).2.2.1
    simpa only [mul_assoc] using hmem
  -- Upper bound on `ballHausdorffContent s E` from the countable Vitali cover
  have : Countable I := hI_cnt.to_subtype
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat I
  have hρ_pos_all : ∀ ξ, 0 < ρ ξ := fun ξ ↦ by
    by_cases hξ : ξ ∈ E
    · exact (hzρ ξ hξ).1
    · simp only [ρ, hξ, ↓reduceDIte, zero_lt_one]
  let rad : EuclideanSpace ℝ (Fin n) → ℝ≥0 := fun ξ ↦
    ⟨5 * Λ * ρ ξ, by have := hρ_pos_all ξ; positivity⟩
  let c : ℕ → Option (EuclideanSpace ℝ (Fin n) × ℝ≥0) := fun k ↦
    if hk : ∃ i : I, e i = k then
      some (z hk.choose.val, rad hk.choose.val)
    else none
  have hc_at : ∀ i : I, c (e i) = some (z i.val, rad i.val) := by
    intro i
    have hk : ∃ j : I, e j = e i := ⟨i, rfl⟩
    have hch : hk.choose = i := he_inj hk.choose_spec
    simp only [c, hk, ↓reduceDIte, hch]
  have hc_cov : E ⊆ ⋃ k, Option.elim (c k) ∅ fun p ↦ Metric.ball p.1 p.2 := by
    refine hE_cov.trans (iUnion₂_subset fun ξ hξ ↦ ?_)
    refine subset_iUnion_of_subset (e ⟨ξ, hξ⟩) ?_
    rw [hc_at ⟨ξ, hξ⟩]
    exact Subset.rfl
  have hcont_le :
      ballHausdorffContent s E ≤
        ENNReal.ofReal ((5 * Λ) ^ s) * ∑' i : I, ENNReal.ofReal (ρ i.val ^ s) := by
    rw [ballHausdorffContent_def]
    refine (iInf₂_le c hc_cov).trans_eq ?_
    let f : ℕ → ℝ≥0∞ := fun k ↦ Option.elim (c k) 0 fun p ↦ (p.2 : ℝ≥0∞) ^ s
    have hsupp : Function.support f ⊆ Set.range e := by
      intro k hk
      by_contra hnot
      have hne : ¬ ∃ i : I, e i = k := fun ⟨i, hi⟩ ↦ hnot ⟨i, hi⟩
      exact hk (by simp only [f, c, hne, ↓reduceDIte, Option.elim_none])
    rw [← he_inj.tsum_eq hsupp, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    have hρi : 0 < ρ i.val := (hzρ i.val (hIE i.property)).1
    have h5Λ : 0 < 5 * Λ := by positivity
    simp only [f, hc_at i, Option.elim_some]
    have hcoe : (rad i.val : ℝ≥0∞) = ENNReal.ofReal (5 * Λ * ρ i.val) :=
      (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
    rw [hcoe, ENNReal.ofReal_rpow_of_pos (mul_pos h5Λ hρi),
      Real.mul_rpow h5Λ.le hρi.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg h5Λ.le s)]
  have hsum_lower :
      ENNReal.ofReal (C_E * d ^ s / (5 * Λ) ^ s) ≤ ∑' i : I, ENNReal.ofReal (ρ i.val ^ s) := by
    have h5Λs_pos : 0 < (5 * Λ) ^ s := Real.rpow_pos_of_pos (by positivity) s
    have hmul : ENNReal.ofReal ((5 * Λ) ^ s) * ENNReal.ofReal (C_E * d ^ s / (5 * Λ) ^ s) ≤
        ENNReal.ofReal ((5 * Λ) ^ s) * ∑' i : I, ENNReal.ofReal (ρ i.val ^ s) := by
      rw [← ENNReal.ofReal_mul h5Λs_pos.le, mul_div_cancel₀ _ h5Λs_pos.ne']
      exact hE.trans hcont_le
    have hinv := mul_le_mul_right hmul (ENNReal.ofReal ((5 * Λ) ^ s))⁻¹
    rwa [← mul_assoc, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h5Λs_pos).ne' ENNReal.ofReal_ne_top,
      one_mul, one_mul] at hinv
  -- Per-ball estimate in the Vitali subfamily
  have hper_ball : ∀ i : I,
      M₀ ^ q * ENNReal.ofReal (ρ i.val ^ s) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
        ENNReal.ofReal ((A * d ^ ε) ^ q) * ∫⁻ y in Metric.ball (z i.val) (ρ i.val), g y ^ q := by
    intro i
    obtain ⟨hρi, _, _, _, hM₀i⟩ := hzρ i.val (hIE i.property)
    have hAd_pos : 0 < A * d ^ ε := mul_pos hA (Real.rpow_pos_of_pos hd ε)
    have hpow :
        M₀ ^ q ≤ ENNReal.ofReal ((A * d ^ ε) ^ q * ρ i.val ^ ((n : ℝ) - s)) *
          ⨍⁻ y in Metric.ball (z i.val) (ρ i.val), g y ^ q := by
      calc
        M₀ ^ q
          ≤ (ENNReal.ofReal (A * d ^ ε * ρ i.val ^ (1 - θ - ε)) *
              ⨍⁻ y in Metric.ball (z i.val) (ρ i.val), g y) ^ q :=
            ENNReal.rpow_le_rpow hM₀i hq_pos.le
        _ = ENNReal.ofReal (A * d ^ ε * ρ i.val ^ (1 - θ - ε)) ^ q *
              (⨍⁻ y in Metric.ball (z i.val) (ρ i.val), g y) ^ q :=
            ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le
        _ ≤ ENNReal.ofReal ((A * d ^ ε) ^ q * ρ i.val ^ ((n : ℝ) - s)) *
              ⨍⁻ y in Metric.ball (z i.val) (ρ i.val), g y ^ q := by
            rw [ENNReal.ofReal_rpow_of_pos (mul_pos hAd_pos (Real.rpow_pos_of_pos hρi _)),
              Real.mul_rpow hAd_pos.le (Real.rpow_nonneg hρi.le _),
              ← Real.rpow_mul hρi.le, mul_comm (1 - θ - ε) q, h_exp]
            exact mul_le_mul_right (TauCeti.rpow_laverage_le_laverage_rpow hq) _
    have hvol_mul :
        M₀ ^ q * volume (Metric.ball (z i.val) (ρ i.val)) ≤
          ENNReal.ofReal ((A * d ^ ε) ^ q * ρ i.val ^ ((n : ℝ) - s)) *
            ∫⁻ y in Metric.ball (z i.val) (ρ i.val), g y ^ q := by
      have hB₀ := volume_ball_ne_zero (z i.val) hρi
      have hBtop := volume_ball_ne_top (z i.val) (ρ i.val)
      calc
        M₀ ^ q * volume (Metric.ball (z i.val) (ρ i.val))
          ≤ ENNReal.ofReal ((A * d ^ ε) ^ q * ρ i.val ^ ((n : ℝ) - s)) *
              (⨍⁻ y in Metric.ball (z i.val) (ρ i.val), g y ^ q) *
              volume (Metric.ball (z i.val) (ρ i.val)) :=
            mul_le_mul_left hpow _
        _ = ENNReal.ofReal ((A * d ^ ε) ^ q * ρ i.val ^ ((n : ℝ) - s)) *
              ∫⁻ y in Metric.ball (z i.val) (ρ i.val), g y ^ q := by
            rw [mul_assoc, setLAverage_eq, ENNReal.div_mul_cancel hB₀ hBtop]
    have hscale := mul_le_mul_right hvol_mul (ENNReal.ofReal (ρ i.val ^ (s - (n : ℝ))))
    have hlhs :
        ENNReal.ofReal (ρ i.val ^ (s - (n : ℝ))) *
            (M₀ ^ q * volume (Metric.ball (z i.val) (ρ i.val))) =
          M₀ ^ q * ENNReal.ofReal (ρ i.val ^ s) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [volume_ball_eq_ofReal_pow_mul (z i.val) hρi]
      have hprod :
          ENNReal.ofReal (ρ i.val ^ (s - (n : ℝ))) * ENNReal.ofReal (ρ i.val ^ n) =
            ENNReal.ofReal (ρ i.val ^ s) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρi.le _), ← Real.rpow_natCast,
          ← Real.rpow_add hρi, sub_add_cancel]
      calc
        ENNReal.ofReal (ρ i.val ^ (s - (n : ℝ))) *
            (M₀ ^ q * (ENNReal.ofReal (ρ i.val ^ n) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)))
          = M₀ ^ q * (ENNReal.ofReal (ρ i.val ^ (s - (n : ℝ))) * ENNReal.ofReal (ρ i.val ^ n)) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by ring
        _ = M₀ ^ q * ENNReal.ofReal (ρ i.val ^ s) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by rw [hprod]
    have hrhs :
        ENNReal.ofReal (ρ i.val ^ (s - (n : ℝ))) *
            (ENNReal.ofReal ((A * d ^ ε) ^ q * ρ i.val ^ ((n : ℝ) - s)) *
              ∫⁻ y in Metric.ball (z i.val) (ρ i.val), g y ^ q) =
          ENNReal.ofReal ((A * d ^ ε) ^ q) * ∫⁻ y in Metric.ball (z i.val) (ρ i.val), g y ^ q := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hρi.le _)]
      congr 2
      calc
        ρ i.val ^ (s - (n : ℝ)) * ((A * d ^ ε) ^ q * ρ i.val ^ ((n : ℝ) - s))
          = (A * d ^ ε) ^ q * (ρ i.val ^ (s - (n : ℝ)) * ρ i.val ^ ((n : ℝ) - s)) := by ring
        _ = (A * d ^ ε) ^ q * ρ i.val ^ ((s - (n : ℝ)) + ((n : ℝ) - s)) := by
            rw [← Real.rpow_add hρi]
        _ = (A * d ^ ε) ^ q := by simp
    rwa [hlhs, hrhs] at hscale
  -- Sum over the countable disjoint subfamily
  have hsum_balls :
      M₀ ^ q * (∑' i : I, ENNReal.ofReal (ρ i.val ^ s)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
        ENNReal.ofReal ((A * d ^ ε) ^ q) *
          ∫⁻ y in Metric.ball x (R₁ * d), g y ^ q := by
    have htsum :
        ∑' i : I, (M₀ ^ q * ENNReal.ofReal (ρ i.val ^ s) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ≤
          ∑' i : I, (ENNReal.ofReal ((A * d ^ ε) ^ q) *
            ∫⁻ y in Metric.ball (z i.val) (ρ i.val), g y ^ q) :=
      tsum_le_tsum hper_ball
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left] at htsum
    refine htsum.trans (mul_le_mul_right ?_ _)
    have hpair : Pairwise fun i j : I ↦ Disjoint (Metric.ball (z i.val) (ρ i.val))
        (Metric.ball (z j.val) (ρ j.val)) :=
      fun i j hij ↦ hIdisj i.property j.property (fun h ↦ hij (Subtype.ext h))
    rw [← lintegral_iUnion (fun _ ↦ isOpen_ball.measurableSet) hpair]
    exact lintegral_mono_set (iUnion_subset fun i ↦ (hzρ i.val (hIE i.property)).2.2.2.1)
  -- Bound the ambient ball integral by the maximal function
  have hR₁d_pos : 0 < R₁ * d := mul_pos hR₁ hd
  have hbig :
      ∫⁻ y in Metric.ball x (R₁ * d), g y ^ q ≤
        ENNReal.ofReal ((R₁ * d) ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x := by
    have hmax : ⨍⁻ y in Metric.ball x (R₁ * d), g y ^ q ≤
        TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x := by
      simpa only [eNorm_eq_self] using
        TauCeti.setLAverage_le_maximalFunction volume (fun y ↦ g y ^ q) x hR₁d_pos
    calc
      ∫⁻ y in Metric.ball x (R₁ * d), g y ^ q
        = volume (Metric.ball x (R₁ * d)) * ⨍⁻ y in Metric.ball x (R₁ * d), g y ^ q := by
          rw [setLAverage_eq, ENNReal.mul_div_cancel (volume_ball_ne_zero x hR₁d_pos)
            (volume_ball_ne_top x (R₁ * d))]
      _ ≤ volume (Metric.ball x (R₁ * d)) *
            TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x :=
          mul_le_mul_right hmax _
      _ = ENNReal.ofReal ((R₁ * d) ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
            TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x := by
          rw [volume_ball_eq_ofReal_pow_mul x hR₁d_pos]
  -- Combine lower bound on sum, cancel volume of unit ball, and take q-th root
  have hcomb :
      M₀ ^ q * ENNReal.ofReal (C_E * d ^ s / (5 * Λ) ^ s) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
        ENNReal.ofReal ((A * d ^ ε) ^ q * (R₁ * d) ^ n) *
          TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    calc
      M₀ ^ q * ENNReal.ofReal (C_E * d ^ s / (5 * Λ) ^ s) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        ≤ M₀ ^ q * (∑' i : I, ENNReal.ofReal (ρ i.val ^ s)) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
          mul_le_mul_left (mul_le_mul_right hsum_lower _) _
      _ ≤ ENNReal.ofReal ((A * d ^ ε) ^ q) *
            (ENNReal.ofReal ((R₁ * d) ^ n) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
              TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) :=
          hsum_balls.trans (mul_le_mul_right hbig _)
      _ = ENNReal.ofReal ((A * d ^ ε) ^ q * (R₁ * d) ^ n) *
            TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) q)]
          ring
  have hcancel_vol :
      M₀ ^ q * ENNReal.ofReal (C_E * d ^ s / (5 * Λ) ^ s) ≤
        ENNReal.ofReal ((A * d ^ ε) ^ q * (R₁ * d) ^ n) *
          TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x := by
    have hinv := mul_le_mul_left hcomb
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
    simpa only [mul_assoc,
      ENNReal.mul_inv_cancel volume_unitBall_ne_zero volume_unitBall_ne_top,
      mul_one] using hinv
  have hden_pos : 0 < C_E * d ^ s / (5 * Λ) ^ s :=
    div_pos (mul_pos hC_E (Real.rpow_pos_of_pos hd s))
      (Real.rpow_pos_of_pos (by positivity) s)
  have hM₀q :
      M₀ ^ q ≤
        ENNReal.ofReal ((A * d ^ ε) ^ q * (R₁ * d) ^ n / (C_E * d ^ s / (5 * Λ) ^ s)) *
          TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x := by
    have h := mul_le_mul_left hcancel_vol (ENNReal.ofReal (C_E * d ^ s / (5 * Λ) ^ s))⁻¹
    rw [mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hden_pos).ne'
      ENNReal.ofReal_ne_top, mul_one] at h
    refine h.trans_eq ?_
    rw [mul_right_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hden_pos]
  have hcoeff_eq :
      ((A * d ^ ε) ^ q * (R₁ * d) ^ n / (C_E * d ^ s / (5 * Λ) ^ s)) ^ q⁻¹ =
        A * ((5 * Λ) ^ s * R₁ ^ n / C_E) ^ q⁻¹ * d ^ (1 - θ) := by
    have hAd : (A * d ^ ε) ^ q = A ^ q * d ^ (q * ε) := by
      rw [Real.mul_rpow hA.le (Real.rpow_nonneg hd.le ε), ← Real.rpow_mul hd.le, mul_comm ε q]
    have hR₁d : (R₁ * d) ^ n = R₁ ^ n * d ^ (n : ℝ) := by
      rw [mul_pow, Real.rpow_natCast]
    have hd_comb : d ^ (q * ε) * d ^ (n : ℝ) / d ^ s = d ^ (q * (1 - θ)) := by
      rw [← Real.rpow_add hd, ← Real.rpow_sub hd]
      congr 1
      linarith
    have hinner :
        (A * d ^ ε) ^ q * (R₁ * d) ^ n / (C_E * d ^ s / (5 * Λ) ^ s) =
          A ^ q * ((5 * Λ) ^ s * R₁ ^ n / C_E) * d ^ (q * (1 - θ)) := by
      rw [hAd, hR₁d, ← hd_comb]
      field_simp
    have hfac_nn : 0 ≤ (5 * Λ) ^ s * R₁ ^ n / C_E := by positivity
    rw [hinner,
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hA.le q) hfac_nn) (Real.rpow_nonneg hd.le _),
      Real.mul_rpow (Real.rpow_nonneg hA.le q) hfac_nn,
      ← Real.rpow_mul hA.le, ← Real.rpow_mul hd.le,
      mul_inv_cancel₀ hq_pos.ne', Real.rpow_one,
      mul_assoc, mul_comm q (1 - θ), mul_assoc, mul_inv_cancel₀ hq_pos.ne', mul_one, mul_assoc]
  have hcoeff_pos : 0 < (A * d ^ ε) ^ q * (R₁ * d) ^ n / (C_E * d ^ s / (5 * Λ) ^ s) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos hA (Real.rpow_pos_of_pos hd ε)) q)
      (pow_pos hR₁d_pos n)) hden_pos
  calc
    M₀ = (M₀ ^ q) ^ q⁻¹ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal ((A * d ^ ε) ^ q * (R₁ * d) ^ n / (C_E * d ^ s / (5 * Λ) ^ s)) *
          TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ q⁻¹ :=
        ENNReal.rpow_le_rpow hM₀q (inv_nonneg.mpr hq_pos.le)
    _ = ENNReal.ofReal (A * ((5 * Λ) ^ s * R₁ ^ n / C_E) ^ q⁻¹ * d ^ (1 - θ)) *
          (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ q⁻¹ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq_pos.le),
          ENNReal.ofReal_rpow_of_pos hcoeff_pos, hcoeff_eq]

/-- Pointwise maximal-function criterion for weighted $(p, \beta)$-Hardy inequalities:
if $1 \le q < p$ and every smooth compactly supported $u \in C_c^\infty(\Omega)$ satisfies the
pointwise bound $|u(x)| \le K \, \mathrm{dist}(x, \partial\Omega)^{1 - \beta/p}
(M(\mathbf{1}_\Omega |\nabla u|^q \mathrm{dist}(\cdot, \partial\Omega)^{\beta q / p})(x))^{1/q}$
on a proper open set $\Omega \subsetneq \mathbb{R}^n$, then $\Omega$ admits the weighted
$(p, \beta)$-Hardy inequality `AdmitsWeightedHardy Ω p β`. -/
theorem admitsWeightedHardy_of_pointwise_maximal
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {p q β K : ℝ} (hp : 1 < p) (hq : 1 ≤ q) (hqp : q < p) (hK : 0 < K)
    (hpt : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → HasCompactSupport u → tsupport u ⊆ Ω →
      ∀ x ∈ Ω,
        ‖u x‖ₑ ≤ ENNReal.ofReal (K * Metric.infDist x (frontier Ω) ^ (1 - β / p)) *
          (TauCeti.maximalFunction volume
            (fun y ↦ (Set.indicator Ω
              (fun z ↦ ‖fderiv ℝ u z‖ₑ *
                ENNReal.ofReal (Metric.infDist z (frontier Ω) ^ (β / p))) y) ^ q)
            x) ^ q⁻¹) :
    AdmitsWeightedHardy Ω p β := by
  rw [admitsWeightedHardy_iff_fderiv]
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hpq_gt : 1 < p / q := (one_lt_div hq_pos).mpr hqp
  let C_max : ℝ := (TauCeti.maximalFunctionConst n (p / q)).toReal
  refine ⟨K ^ p * (C_max +
    1), mul_pos (Real.rpow_pos_of_pos hK p) (by linarith [ENNReal.toReal_nonneg (a :=
      TauCeti.maximalFunctionConst n (p / q))]), ?_⟩
  intro u hu_diff hu_supp hu_sub
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    Set.indicator Ω fun z ↦
      ‖fderiv ℝ u z‖ₑ * ENNReal.ofReal (Metric.infDist z (frontier Ω) ^ (β / p))
  have hg_meas : AEMeasurable (fun y ↦ ‖g y ^ q‖ₑ) volume := by
    simp only [eNorm_eq_self]
    have h1 : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦ ‖fderiv ℝ u z‖ₑ :=
      (continuous_eNorm.comp (hu_diff.continuous_fderiv (by simp))).measurable
    have h2 : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (Metric.infDist z (frontier Ω) ^ (β / p)) :=
      ENNReal.measurable_ofReal.comp
        ((Metric.continuous_infDist_pt (frontier Ω)).measurable.pow_const (β / p))
    exact (((h1.mul h2).indicator hΩ_open.measurableSet).pow_const q).aemeasurable
  have hpt_int :
      ∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p)) ≤
        ENNReal.ofReal (K ^ p) *
          ∫⁻ x, (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ (p / q) := by
    calc
      ∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p))
        ≤ ∫⁻ x in Ω, ENNReal.ofReal (K ^ p) *
            (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ (p / q) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
          have hd_pos : 0 < Metric.infDist x (frontier Ω) :=
            Metric.infDist_frontier_pos hΩ_open hΩ_proper hx
          have hpow := ENNReal.rpow_le_rpow (hpt u hu_diff hu_supp hu_sub x hx) hp_pos.le
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, inv_mul_eq_div,
            ENNReal.ofReal_rpow_of_pos (mul_pos hK (Real.rpow_pos_of_pos hd_pos _)),
            Real.mul_rpow hK.le (Real.rpow_nonneg hd_pos.le _),
            ← Real.rpow_mul hd_pos.le] at hpow
          have hmul := mul_le_mul_left hpow (ENNReal.ofReal (Metric.infDist x (frontier Ω) ^ (β -
            p)))
          have hlhs :
              ENNReal.ofReal (|u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p)) =
                ‖u x‖ₑ ^ p * ENNReal.ofReal (Metric.infDist x (frontier Ω) ^ (β - p)) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) p),
              ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
            congr 2
            exact ofReal_norm (u x)
          have hrhs :
              ENNReal.ofReal (K ^ p * Metric.infDist x (frontier Ω) ^ ((1 - β / p) * p)) *
                  (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ (p / q) *
                  ENNReal.ofReal (Metric.infDist x (frontier Ω) ^ (β - p)) =
                ENNReal.ofReal (K ^ p) *
                  (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ (p / q) := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul
              (mul_nonneg (Real.rpow_nonneg hK.le p) (Real.rpow_nonneg hd_pos.le _))]
            congr 2
            rw [mul_assoc, ← Real.rpow_add hd_pos]
            have hexp : (1 - β / p) * p + (β - p) = 0 := by
              field_simp
              ring
            rw [hexp, Real.rpow_zero, mul_one]
          rwa [← hlhs, hrhs] at hmul
      _ = ENNReal.ofReal (K ^ p) *
            ∫⁻ x in Ω, (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ (p / q) :=
          lintegral_const_mul _
            ((TauCeti.measurable_maximalFunction volume _).pow_const (p / q))
      _ ≤ ENNReal.ofReal (K ^ p) *
            ∫⁻ x, (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ (p / q) :=
          mul_le_mul_right (setLIntegral_le_lintegral Ω _) _
  have hmax_bound :
      ∫⁻ x, (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ (p / q) ≤
        TauCeti.maximalFunctionConst n (p / q) *
          ∫⁻ y in Ω, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p * Metric.infDist y (frontier Ω) ^ β) := by
    have hm := TauCeti.lintegral_rpow_maximalFunction_le
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hg_meas hpq_gt
    simp only [finrank_euclideanSpace_fin, eNorm_eq_self] at hm
    refine hm.trans_eq ?_
    congr 1
    have hgp :
        (fun y ↦ (g y ^ q) ^ (p / q)) =
          Set.indicator Ω fun y ↦
            ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p * Metric.infDist y (frontier Ω) ^ β) := by
      funext y
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ p hq_pos.ne']
      by_cases hy : y ∈ Ω
      · have hd_pos : 0 < Metric.infDist y (frontier Ω) :=
          Metric.infDist_frontier_pos hΩ_open hΩ_proper hy
        simp only [g, Set.indicator_of_mem hy]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hd_pos _),
          ← Real.rpow_mul hd_pos.le, div_mul_cancel₀ β hp_pos.ne',
          ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) p),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
          ofReal_norm]
      · simp only [g, Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hp_pos]
    rw [hgp, lintegral_indicator hΩ_open.measurableSet]
  have hconst_le :
      ENNReal.ofReal (K ^ p) * TauCeti.maximalFunctionConst n (p / q) ≤
        ENNReal.ofReal (K ^ p * (C_max + 1)) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hK.le p)]
    refine mul_le_mul_right ?_ _
    have h1 : TauCeti.maximalFunctionConst n (p / q) = ENNReal.ofReal C_max :=
      (ENNReal.ofReal_toReal (TauCeti.maximalFunctionConst_ne_top n (p / q))).symm
    rw [h1]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlint_ineq :
      ∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p)) ≤
        ENNReal.ofReal (K ^ p * (C_max + 1)) *
          ∫⁻ y in Ω, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p * Metric.infDist y (frontier Ω) ^ β) := by
    calc
      ∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p))
        ≤ ENNReal.ofReal (K ^ p) * (TauCeti.maximalFunctionConst n (p / q) *
            ∫⁻ y in Ω, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p * Metric.infDist y (frontier Ω) ^ β)) :=
          hpt_int.trans (mul_le_mul_right hmax_bound _)
      _ = ENNReal.ofReal (K ^ p) * TauCeti.maximalFunctionConst n (p / q) *
            ∫⁻ y in Ω, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p * Metric.infDist y (frontier Ω) ^ β) := by
          rw [mul_assoc]
      _ ≤ ENNReal.ofReal (K ^ p * (C_max + 1)) *
            ∫⁻ y in Ω, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ p * Metric.infDist y (frontier Ω) ^ β) :=
          mul_le_mul_left hconst_le _
  have hint_lhs :
      IntegrableOn (fun x ↦ |u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p)) Ω volume :=
    integrableOn_weightedHardy_lhs hΩ_open hΩ_proper hp_pos β hu_diff hu_supp hu_sub
  have hint_rhs :
      IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ p * Metric.infDist x (frontier Ω) ^ β) Ω volume := by
    have hrhs := integrableOn_weightedHardy_rhs hΩ_open hΩ_proper hp_pos β hu_diff hu_supp hu_sub
    have hgrad_eq : ∀ x, ‖gradient u x‖ = ‖fderiv ℝ u x‖ := fun x ↦ by
      rw [gradient, LinearIsometryEquiv.norm_map]
    simpa only [hgrad_eq] using hrhs
  have hnn_lhs :
      0 ≤ᵐ[volume.restrict Ω] fun x ↦ |u x| ^ p * Metric.infDist x (frontier Ω) ^ (β - p) :=
    Filter.Eventually.of_forall fun x ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg Metric.infDist_nonneg _)
  have hnn_rhs :
      0 ≤ᵐ[volume.restrict Ω] fun x ↦ ‖fderiv ℝ u x‖ ^ p * Metric.infDist x (frontier Ω) ^ β :=
    Filter.Eventually.of_forall fun x ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg Metric.infDist_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs hnn_lhs,
    ← ofReal_integral_eq_lintegral_ofReal hint_rhs hnn_rhs,
    ← ENNReal.ofReal_mul (by positivity)] at hlint_ineq
  have hrhs_nn :
      0 ≤ K ^ p * (C_max + 1) *
        ∫ y in Ω, ‖fderiv ℝ u y‖ ^ p * Metric.infDist y (frontier Ω) ^ β :=
    mul_nonneg (by positivity)
      (setIntegral_nonneg hΩ_open.measurableSet fun x _ ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg Metric.infDist_nonneg _))
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hlint_ineq

end PaperLib.MeasureTheory
