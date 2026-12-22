module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyIntegral.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Universal Doubling and Continuum Parameterization in the Plane

This module establishes the first geometric layer needed for David's Cauchy integral theorem on
connected Ahlfors–David $1$-regular planar sets $\Gamma \subseteq \mathbb{C}$:

1. **Universal upper growth and doubling**: For every $(1, D)$-Ahlfors–David regular planar set
   $\Gamma \subseteq \mathbb{C}$, the arc-length measure
   $\sigma_\Gamma = \mathcal{H}^1 \llcorner_\Gamma$ satisfies
   $\sigma_\Gamma(B(z, r)) \le 64 D r$ and $\sigma_\Gamma(\overline{B}(z, r)) \le 128 D r$
   for all $z \in \mathbb{C}$ and $r \ge 0$, and universal doubling
   $\sigma_\Gamma(\overline{B}(x, K r)) \le 128 D^2 K \sigma_\Gamma(B(x, r))$ for all
   $x \in \Gamma$, $r > 0$, and $K \ge 1$.
2. **Continuum parameterization**: Every compact connected planar set $K \subseteq \mathbb{C}$ with
   $0 < \mathrm{ediam}(K)$ and $\mathcal{H}^1(K) < \infty$ admits a $1$-Lipschitz surjective closed
   curve $\gamma : [0, 8 \mathcal{H}^1(K)] \to K$ starting and ending at any prescribed
   $x_0 \in K$.

## Main declarations

- `Complex.curveArcLengthMeasure_total_le_of_ediam_lt_top`,
  `Complex.curveArcLengthMeasure_ball_le`, `Complex.curveArcLengthMeasure_closedBall_le`,
  `Complex.curveArcLengthMeasure_closedBall_mul_le`, `Complex.curveArcLengthMeasure_ball_pos`:
  universal upper growth, positivity, and doubling bounds for $\sigma_\Gamma$.
- `Complex.exists_lipschitz_surj_of_isCompact_isConnected`: $1$-Lipschitz surjective
  parameterization of compact connected planar continua of finite $\mathcal{H}^1$-measure.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### 1. Universal upper growth and doubling for Ahlfors–David $1$-regular planar sets -/

/-- Total $\mathcal{H}^1$-measure bound for a bounded $(1, D)$-Ahlfors–David regular planar set
via an $8 \times 8$ square grid cover of side $\mathrm{diam}(\Gamma) / 4$. -/
theorem curveArcLengthMeasure_total_le_of_ediam_lt_top {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) (hdiam : Metric.ediam Γ < ⊤) :
    (μH[1] : Measure ℂ) Γ ≤ ENNReal.ofReal (32 * D * Metric.diam Γ) := by
  have hΓ' : MeasureTheory.IsADRegularSetWith 1 D Γ := isAhlforsDavidOneRegularSet_iff.mp hΓ
  have hD_pos : 0 < D := hΓ'.pos_constant
  have hediam_pos : 0 < Metric.ediam Γ := hΓ'.ediam_pos le_rfl
  set d : ℝ := Metric.diam Γ
  have hd_eq : ENNReal.ofReal d = Metric.ediam Γ := by
    simpa [d, Metric.diam] using ENNReal.ofReal_toReal hdiam.ne
  have hd_pos : 0 < d := ENNReal.toReal_pos hediam_pos.ne' hdiam.ne
  obtain ⟨x₀, hx₀⟩ := hΓ'.nonempty
  let S : Fin 8 × Fin 8 → Set ℂ := fun p ↦
    {z : ℂ | x₀.re - d + (p.1 : ℝ) * (d / 4) ≤ z.re ∧
      z.re ≤ x₀.re - d + ((p.1 : ℝ) + 1) * (d / 4) ∧
      x₀.im - d + (p.2 : ℝ) * (d / 4) ≤ z.im ∧
      z.im ≤ x₀.im - d + ((p.2 : ℝ) + 1) * (d / 4)}
  have hcoord : ∀ t : ℝ, -d ≤ t → t ≤ d →
      ∃ i : Fin 8, -d + (i : ℝ) * (d / 4) ≤ t ∧ t ≤ -d + ((i : ℝ) + 1) * (d / 4) := by
    intro t ht1 ht2
    set q : ℝ := (t + d) / (d / 4)
    have hq_nonneg : 0 ≤ q := div_nonneg (by linarith) (by positivity)
    have hq_le : q ≤ 8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    set k : ℕ := min 7 ⌊q⌋₊
    have hk_lt : k < 8 := Nat.lt_succ_of_le (min_le_left _ _)
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · have hk_le : (k : ℝ) ≤ q := by
        calc (k : ℝ) ≤ (⌊q⌋₊ : ℝ) := by exact_mod_cast min_le_right 7 ⌊q⌋₊
          _ ≤ q := Nat.floor_le hq_nonneg
      have hmul : (k : ℝ) * (d / 4) ≤ t + d := by
        have := (le_div_iff₀ (show (0 : ℝ) < d / 4 by positivity)).mp hk_le
        linarith
      linarith
    · by_cases h7 : ⌊q⌋₊ < 7
      · have hk_eq : k = ⌊q⌋₊ := min_eq_right (le_of_lt h7)
        have hq_lt : q < (k : ℝ) + 1 := by
          rw [hk_eq]
          exact Nat.lt_floor_add_one q
        have hmul : t + d < ((k : ℝ) + 1) * (d / 4) := by
          have := (div_lt_iff₀ (show (0 : ℝ) < d / 4 by positivity)).mp hq_lt
          linarith
        linarith
      · have hk_eq : k = 7 := min_eq_left (not_lt.mp h7)
        simp only [hk_eq, Nat.cast_ofNat]
        linarith
  have hcover : Γ ⊆ ⋃ p : Fin 8 × Fin 8, Γ ∩ S p := by
    intro z hz
    have hdist : dist z x₀ ≤ d :=
      Metric.dist_le_diam_of_mem (Metric.isBounded_iff_ediam_ne_top.mpr hdiam.ne) hz hx₀
    have hnorm : ‖z - x₀‖ ≤ d := by simpa [dist_eq_norm] using hdist
    have hre : |z.re - x₀.re| ≤ d := (Complex.abs_re_le_norm (z - x₀)).trans hnorm
    have him : |z.im - x₀.im| ≤ d := (Complex.abs_im_le_norm (z - x₀)).trans hnorm
    obtain ⟨i, hi1, hi2⟩ := hcoord (z.re - x₀.re) (neg_le_of_abs_le hre) (le_of_abs_le hre)
    obtain ⟨j, hj1, hj2⟩ := hcoord (z.im - x₀.im) (neg_le_of_abs_le him) (le_of_abs_le him)
    refine Set.mem_iUnion.mpr ⟨(i, j), hz, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hpiece : ∀ p : Fin 8 × Fin 8,
      (μH[1] : Measure ℂ) (Γ ∩ S p) ≤ ENNReal.ofReal (D * (d / 2)) := by
    intro p
    rcases (Γ ∩ S p).eq_empty_or_nonempty with hemp | ⟨w, hwΓ, hwS⟩
    · simp [hemp]
    have hstep1 : ((p.1 : ℝ) + 1) * (d / 4) - (p.1 : ℝ) * (d / 4) = d / 4 := by ring
    have hstep2 : ((p.2 : ℝ) + 1) * (d / 4) - (p.2 : ℝ) * (d / 4) = d / 4 := by ring
    have hsub : Γ ∩ S p ⊆ Γ ∩ Metric.ball w (d / 2) := by
      intro z ⟨hzΓ, hzS⟩
      refine ⟨hzΓ, Metric.mem_ball.mpr ?_⟩
      have hre : |z.re - w.re| ≤ d / 4 :=
        abs_le.mpr ⟨by linarith [hzS.1, hwS.2.1, hstep1], by linarith [hzS.2.1, hwS.1, hstep1]⟩
      have him : |z.im - w.im| ≤ d / 4 :=
        abs_le.mpr ⟨by linarith [hzS.2.2.1, hwS.2.2.2, hstep2],
          by linarith [hzS.2.2.2, hwS.2.2.1, hstep2]⟩
      have hsq : ‖z - w‖ ^ 2 < (d / 2) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_sq : (z.re - w.re) ^ 2 ≤ (d / 4) ^ 2 := by
          nlinarith [sq_abs (z.re - w.re), abs_nonneg (z.re - w.re), hre]
        have him_sq : (z.im - w.im) ^ 2 ≤ (d / 4) ^ 2 := by
          nlinarith [sq_abs (z.im - w.im), abs_nonneg (z.im - w.im), him]
        rw [Complex.sub_re, Complex.sub_im]
        nlinarith [hd_pos]
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (z - w), hd_pos]
    have hdiam_half : ENNReal.ofReal (d / 2) ≤ Metric.ediam Γ := by
      rw [← hd_eq]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc (μH[1] : Measure ℂ) (Γ ∩ S p)
        ≤ (μH[1] : Measure ℂ) (Γ ∩ Metric.ball w (d / 2)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (D * (d / 2) ^ 1) := by
          simpa [Nat.cast_one] using hΓ'.upper_bound hwΓ (by positivity) hdiam_half
      _ = ENNReal.ofReal (D * (d / 2)) := by simp
  calc (μH[1] : Measure ℂ) Γ
      ≤ (μH[1] : Measure ℂ) (⋃ p : Fin 8 × Fin 8, Γ ∩ S p) := measure_mono hcover
    _ ≤ ∑ p : Fin 8 × Fin 8, (μH[1] : Measure ℂ) (Γ ∩ S p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : Fin 8 × Fin 8, ENNReal.ofReal (D * (d / 2)) :=
        Finset.sum_le_sum fun p _ ↦ hpiece p
    _ = (64 : ℝ≥0∞) * ENNReal.ofReal (D * (d / 2)) := by simp
    _ = ENNReal.ofReal (64 : ℝ) * ENNReal.ofReal (D * (d / 2)) := by norm_num
    _ = ENNReal.ofReal (64 * (D * (d / 2))) := (ENNReal.ofReal_mul (by norm_num)).symm
    _ = ENNReal.ofReal (32 * D * d) := by ring_nf

/-- Universal upper growth bound on open balls for any $(1, D)$-Ahlfors–David regular planar set,
without any center or diameter restriction. -/
theorem curveArcLengthMeasure_ball_le {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    curveArcLengthMeasure Γ (Metric.ball z r) ≤ ENNReal.ofReal (64 * D * r) := by
  have hΓ' : MeasureTheory.IsADRegularSetWith 1 D Γ := isAhlforsDavidOneRegularSet_iff.mp hΓ
  have hD_pos : 0 < D := hΓ'.pos_constant
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [Metric.ball_zero]
  rw [curveArcLengthMeasure_def, Measure.restrict_apply measurableSet_ball, Set.inter_comm]
  rcases (Γ ∩ Metric.ball z r).eq_empty_or_nonempty with hemp | ⟨w, hwΓ, hwB⟩
  · simp [hemp]
  by_cases hdiam : ENNReal.ofReal (2 * r) ≤ Metric.ediam Γ
  · have hsub : Γ ∩ Metric.ball z r ⊆ Γ ∩ Metric.ball w (2 * r) := by
      intro y ⟨hyΓ, hyB⟩
      refine ⟨hyΓ, Metric.mem_ball.mpr ?_⟩
      calc dist y w ≤ dist y z + dist z w := dist_triangle y z w
        _ = dist y z + dist w z := by rw [dist_comm z w]
        _ < r + r := add_lt_add (Metric.mem_ball.mp hyB) (Metric.mem_ball.mp hwB)
        _ = 2 * r := by ring
    calc (μH[1] : Measure ℂ) (Γ ∩ Metric.ball z r)
        ≤ (μH[1] : Measure ℂ) (Γ ∩ Metric.ball w (2 * r)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (D * (2 * r) ^ 1) := by
          simpa [Nat.cast_one] using hΓ'.upper_bound hwΓ (by positivity) hdiam
      _ ≤ ENNReal.ofReal (64 * D * r) := ENNReal.ofReal_le_ofReal (by nlinarith)
  · have hlt : Metric.ediam Γ < ENNReal.ofReal (2 * r) := lt_of_not_ge hdiam
    have hfin : Metric.ediam Γ < ⊤ := hlt.trans ENNReal.ofReal_lt_top
    have hd_lt : Metric.diam Γ < 2 * r := by
      have h1 : ENNReal.ofReal (Metric.diam Γ) < ENNReal.ofReal (2 * r) := by
        rwa [Metric.diam, ENNReal.ofReal_toReal hfin.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1
    calc (μH[1] : Measure ℂ) (Γ ∩ Metric.ball z r)
        ≤ (μH[1] : Measure ℂ) Γ := measure_mono Set.inter_subset_left
      _ ≤ ENNReal.ofReal (32 * D * Metric.diam Γ) :=
          curveArcLengthMeasure_total_le_of_ediam_lt_top hΓ hfin
      _ ≤ ENNReal.ofReal (64 * D * r) := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Universal upper growth bound on closed balls for any $(1, D)$-Ahlfors–David regular
planar set. -/
theorem curveArcLengthMeasure_closedBall_le {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    curveArcLengthMeasure Γ (Metric.closedBall z r) ≤ ENNReal.ofReal (128 * D * r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [Metric.closedBall_zero, curveArcLengthMeasure_def,
      Measure.restrict_apply (MeasurableSet.singleton z)]
    have h0 : (μH[1] : Measure ℂ) ({z} : Set ℂ) = 0 :=
      (Measure.nullSingletonClass_hausdorff ℂ zero_lt_one).measure_singleton z
    have hle : (μH[1] : Measure ℂ) ({z} ∩ Γ) ≤ (μH[1] : Measure ℂ) ({z} : Set ℂ) :=
      measure_mono Set.inter_subset_left
    rw [h0, nonpos_iff_eq_zero] at hle
    simp [hle]
  calc curveArcLengthMeasure Γ (Metric.closedBall z r)
      ≤ curveArcLengthMeasure Γ (Metric.ball z (2 * r)) :=
        measure_mono (Metric.closedBall_subset_ball (by linarith))
    _ ≤ ENNReal.ofReal (64 * D * (2 * r)) :=
        curveArcLengthMeasure_ball_le hΓ z (by positivity)
    _ = ENNReal.ofReal (128 * D * r) := by ring_nf

/-- Every open ball centered at a point of a $(1, D)$-Ahlfors–David regular planar set has strictly
positive arc-length measure. -/
theorem curveArcLengthMeasure_ball_pos {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) {x : ℂ} (hx : x ∈ Γ) {r : ℝ} (hr : 0 < r) :
    0 < curveArcLengthMeasure Γ (Metric.ball x r) := by
  have hΓ' : MeasureTheory.IsADRegularSetWith 1 D Γ := isAhlforsDavidOneRegularSet_iff.mp hΓ
  have hD_pos : 0 < D := hΓ'.pos_constant
  rw [curveArcLengthMeasure_def, Measure.restrict_apply measurableSet_ball, Set.inter_comm]
  by_cases hdiam : ENNReal.ofReal r ≤ Metric.ediam Γ
  · have hlow := hΓ'.lower_bound hx hr hdiam
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (D⁻¹ * r ^ (1 : ℕ)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact hpos.trans_le (by simpa [Nat.cast_one] using hlow)
  · have hlt : Metric.ediam Γ < ENNReal.ofReal r := lt_of_not_ge hdiam
    have hsub : Γ ⊆ Metric.ball x r := by
      intro y hy
      rw [Metric.mem_ball]
      have hlt' : edist y x < ENNReal.ofReal r :=
        (Metric.edist_le_ediam_of_mem hy hx).trans_lt hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mp (by rwa [edist_dist] at hlt')
    rw [Set.inter_eq_left.mpr hsub]
    exact pos_iff_ne_zero.mpr (by simpa [Nat.cast_one] using hΓ'.hausdorffMeasure_ne_zero)

/-- Universal doubling inequality for $(1, D)$-Ahlfors–David regular planar sets:
$\sigma_\Gamma(\overline{B}(x, K r)) \le 128 D^2 K \, \sigma_\Gamma(B(x, r))$ for all
$x \in \Gamma$, $r > 0$, and $K \ge 1$. -/
theorem curveArcLengthMeasure_closedBall_mul_le {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) {x : ℂ} (hx : x ∈ Γ)
    {r : ℝ} (hr : 0 < r) {K : ℝ} (hK : 1 ≤ K) :
    curveArcLengthMeasure Γ (Metric.closedBall x (K * r)) ≤
      ENNReal.ofReal (128 * D ^ 2 * K) * curveArcLengthMeasure Γ (Metric.ball x r) := by
  have hΓ' : MeasureTheory.IsADRegularSetWith 1 D Γ := isAhlforsDavidOneRegularSet_iff.mp hΓ
  have hD_ge : 1 ≤ D := hΓ.one_le
  have hD_pos : 0 < D := by linarith
  by_cases hdiam : ENNReal.ofReal r ≤ Metric.ediam Γ
  · have hlow : ENNReal.ofReal (D⁻¹ * r) ≤ curveArcLengthMeasure Γ (Metric.ball x r) := by
      rw [curveArcLengthMeasure_def, Measure.restrict_apply measurableSet_ball, Set.inter_comm]
      simpa [Nat.cast_one] using hΓ'.lower_bound hx hr hdiam
    calc curveArcLengthMeasure Γ (Metric.closedBall x (K * r))
        ≤ ENNReal.ofReal (128 * D * (K * r)) :=
          curveArcLengthMeasure_closedBall_le hΓ x (by positivity)
      _ = ENNReal.ofReal ((128 * D ^ 2 * K) * (D⁻¹ * r)) := by
          congr 1; field_simp
      _ = ENNReal.ofReal (128 * D ^ 2 * K) * ENNReal.ofReal (D⁻¹ * r) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (128 * D ^ 2 * K) * curveArcLengthMeasure Γ (Metric.ball x r) :=
          mul_le_mul_right hlow _
  · have hlt : Metric.ediam Γ < ENNReal.ofReal r := lt_of_not_ge hdiam
    have hsub : Γ ⊆ Metric.ball x r := by
      intro y hy
      rw [Metric.mem_ball]
      have hlt' : edist y x < ENNReal.ofReal r :=
        (Metric.edist_le_ediam_of_mem hy hx).trans_lt hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mp (by rwa [edist_dist] at hlt')
    have hball_eq : curveArcLengthMeasure Γ (Metric.ball x r) = (μH[1] : Measure ℂ) Γ := by
      rw [curveArcLengthMeasure_def, Measure.restrict_apply measurableSet_ball,
        Set.inter_comm, Set.inter_eq_left.mpr hsub]
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (128 * D ^ 2 * K) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    calc curveArcLengthMeasure Γ (Metric.closedBall x (K * r))
        ≤ curveArcLengthMeasure Γ Set.univ := measure_mono (Set.subset_univ _)
      _ = (μH[1] : Measure ℂ) Γ := curveArcLengthMeasure_univ Γ
      _ = 1 * curveArcLengthMeasure Γ (Metric.ball x r) := by rw [one_mul, hball_eq]
      _ ≤ ENNReal.ofReal (128 * D ^ 2 * K) * curveArcLengthMeasure Γ (Metric.ball x r) :=
          mul_le_mul_left h1_le _

/-! ### 2. Continuum parameterization for compact connected planar sets -/

private lemma abs_clamp01_sub_le (t₁ t₂ : ℝ) :
    |max (0 : ℝ) (min 1 t₁) - max (0 : ℝ) (min 1 t₂)| ≤ |t₁ - t₂| := by
  rw [abs_le]
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_of_nonpos (sub_nonpos.mpr h12)]
    constructor
    · simp only [max_def, min_def]; split_ifs <;> linarith
    · simp only [max_def, min_def]; split_ifs <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
    constructor
    · simp only [max_def, min_def]; split_ifs <;> linarith
    · simp only [max_def, min_def]; split_ifs <;> linarith

/-- On a connected continuum $K \subseteq \mathbb{C}$, any open ball $B(u, r)$ centered at $u \in K$
with $2r < \mathrm{diam}(K)$ captures $\mathcal{H}^1$-measure at least $r$. -/
private lemma continuum_ball_hausdorff_ge {K : Set ℂ} (hK_conn : IsConnected K)
    {u : ℂ} (hu : u ∈ K) {r : ℝ} (hr : 0 < r) (hr_diam : 2 * r < Metric.diam K) :
    ENNReal.ofReal r ≤ (μH[1] : Measure ℂ) (K ∩ Metric.ball u r) := by
  have hex : ∃ v ∈ K, r < dist u v := by
    by_contra hno
    push Not at hno
    have hdiam_le : Metric.diam K ≤ 2 * r :=
      Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ by
        calc dist x y ≤ dist x u + dist u y := dist_triangle x u y
          _ = dist u x + dist u y := by rw [dist_comm x u]
          _ ≤ r + r := add_le_add (hno x hx) (hno y hy)
          _ = 2 * r := by ring
    linarith
  obtain ⟨v, hvK, hv_dist⟩ := hex
  let f : ℂ → ℝ := fun z ↦ dist u z
  have hflip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [f, NNReal.coe_one, one_mul, Real.dist_eq]
    rw [dist_comm u x, dist_comm u y]
    exact abs_dist_sub_le x y u
  have hf_conn : IsPreconnected (f '' K) :=
    hK_conn.isPreconnected.image f hflip.continuous.continuousOn
  have h0_mem : (0 : ℝ) ∈ f '' K := ⟨u, hu, dist_self u⟩
  have hv_mem : dist u v ∈ f '' K := ⟨v, hvK, rfl⟩
  have hIco : Set.Ico 0 r ⊆ f '' (K ∩ Metric.ball u r) := by
    intro t ⟨ht0, htr⟩
    have ht_mem : t ∈ f '' K :=
      hf_conn.ordConnected.out h0_mem hv_mem ⟨ht0, htr.le.trans hv_dist.le⟩
    rcases ht_mem with ⟨z, hzK, rfl⟩
    exact ⟨z, ⟨hzK, Metric.mem_ball.mpr (by simpa [f, dist_comm] using htr)⟩, rfl⟩
  calc ENNReal.ofReal r
      = ENNReal.ofReal (r - 0) := by simp
    _ = volume (Set.Ico (0 : ℝ) r) := Real.volume_Ico.symm
    _ = (μH[1] : Measure ℝ) (Set.Ico (0 : ℝ) r) := by rw [hausdorffMeasure_real]
    _ ≤ (μH[1] : Measure ℝ) (f '' (K ∩ Metric.ball u r)) := measure_mono hIco
    _ ≤ (1 : ℝ≥0∞) ^ (1 : ℝ) * (μH[1] : Measure ℂ) (K ∩ Metric.ball u r) := by
        simpa using hflip.hausdorffMeasure_image_le zero_le_one (K ∩ Metric.ball u r)
    _ = (μH[1] : Measure ℂ) (K ∩ Metric.ball u r) := by simp

/-- Existence of a maximal $\delta$-separated finite net $F \subseteq K$ containing $x_0$ with
cardinality bound $|F| \cdot (\delta / 2) \le H$. -/
private lemma exists_maximal_separated_net {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_conn : IsConnected K) (hK_fin : (μH[1] : Measure ℂ) K < ⊤)
    {x₀ : ℂ} (hx₀ : x₀ ∈ K) {δ : ℝ} (hδ : 0 < δ) (hδ_diam : δ < Metric.diam K) :
    ∃ F : Finset ℂ, x₀ ∈ F ∧ (F : Set ℂ) ⊆ K ∧
      (∀ u ∈ F, ∀ v ∈ F, u ≠ v → δ ≤ dist u v) ∧
      (∀ z ∈ K, ∃ u ∈ F, dist z u < δ) ∧
      (F.card : ℝ) * (δ / 2) ≤ ((μH[1] : Measure ℂ) K).toReal := by
  set H : ℝ := ((μH[1] : Measure ℂ) K).toReal
  have hH_eq : ENNReal.ofReal H = (μH[1] : Measure ℂ) K := ENNReal.ofReal_toReal hK_fin.ne
  have hcard_le : ∀ S : Finset ℂ, (S : Set ℂ) ⊆ K →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → δ ≤ dist u v) → (S.card : ℝ) * (δ / 2) ≤ H := by
    intro S hSK hSsep
    have hdisj : PairwiseDisjoint (S : Set ℂ) (fun u ↦ K ∩ Metric.ball u (δ / 2)) := by
      intro u hu v hv huv
      refine Set.disjoint_left.mpr fun z hzu hzv ↦ ?_
      have h1 : dist z u < δ / 2 := Metric.mem_ball.mp hzu.2
      have h2 : dist z v < δ / 2 := Metric.mem_ball.mp hzv.2
      have h3 : dist u v < δ := by
        calc dist u v ≤ dist u z + dist z v := dist_triangle u z v
          _ = dist z u + dist z v := by rw [dist_comm u z]
          _ < δ / 2 + δ / 2 := add_lt_add h1 h2
          _ = δ := by ring
      exact not_lt_of_ge (hSsep u hu v hv huv) h3
    have hsum_le : (S.card : ℝ≥0∞) * ENNReal.ofReal (δ / 2) ≤ ENNReal.ofReal H := by
      calc (S.card : ℝ≥0∞) * ENNReal.ofReal (δ / 2)
          = ∑ _u ∈ S, ENNReal.ofReal (δ / 2) := by simp
        _ ≤ ∑ u ∈ S, (μH[1] : Measure ℂ) (K ∩ Metric.ball u (δ / 2)) :=
            Finset.sum_le_sum fun u hu ↦
              continuum_ball_hausdorff_ge hK_conn (hSK hu) (by positivity) (by linarith)
        _ = (μH[1] : Measure ℂ) (⋃ u ∈ S, K ∩ Metric.ball u (δ / 2)) :=
            (measure_biUnion_finset hdisj fun _ _ ↦
              hK_comp.isClosed.measurableSet.inter measurableSet_ball).symm
        _ ≤ (μH[1] : Measure ℂ) K :=
            measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)
        _ = ENNReal.ofReal H := hH_eq.symm
    have hmul_eq : (S.card : ℝ≥0∞) * ENNReal.ofReal (δ / 2) =
        ENNReal.ofReal ((S.card : ℝ) * (δ / 2)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hmul_eq] at hsum_le
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hsum_le
  set N : ℕ := ⌊2 * H / δ⌋₊
  have hcard_nat : ∀ S : Finset ℂ, (S : Set ℂ) ⊆ K →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → δ ≤ dist u v) → S.card ≤ N := by
    intro S hSK hSsep
    have h1 := hcard_le S hSK hSsep
    have h2 : (S.card : ℝ) ≤ 2 * H / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    exact Nat.le_floor h2
  have hex_max : ∀ m : ℕ, ∀ S : Finset ℂ, x₀ ∈ S → (S : Set ℂ) ⊆ K →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → δ ≤ dist u v) → N - S.card ≤ m →
      ∃ F : Finset ℂ, x₀ ∈ F ∧ (F : Set ℂ) ⊆ K ∧
        (∀ u ∈ F, ∀ v ∈ F, u ≠ v → δ ≤ dist u v) ∧
        (∀ z ∈ K, ∃ u ∈ F, dist z u < δ) := by
    intro m
    induction m with
    | zero =>
      intro S hx₀S hSK hSsep hm
      refine ⟨S, hx₀S, hSK, hSsep, fun z hzK ↦ ?_⟩
      by_contra hno
      push Not at hno
      have hz_not : z ∉ S := fun hzS ↦ by
        have := hno z hzS
        rw [dist_self] at this
        linarith
      let S' : Finset ℂ := insert z S
      have hS'K : (S' : Set ℂ) ⊆ K := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwS
        · exact hzK
        · exact hSK hwS
      have hS'sep : ∀ u ∈ S', ∀ v ∈ S', u ≠ v → δ ≤ dist u v := by
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | huS <;>
          rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact absurd rfl huv
        · exact hno v hvS
        · rw [dist_comm]; exact hno u huS
        · exact hSsep u huS v hvS huv
      have hS'le : S'.card ≤ N := hcard_nat S' hS'K hS'sep
      have hS'card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hz_not
      omega
    | succ m ih =>
      intro S hx₀S hSK hSsep hm
      by_cases hcov : ∀ z ∈ K, ∃ u ∈ S, dist z u < δ
      · exact ⟨S, hx₀S, hSK, hSsep, hcov⟩
      · push Not at hcov
        obtain ⟨z, hzK, hzfar⟩ := hcov
        have hz_not : z ∉ S := fun hzS ↦ by
          have := hzfar z hzS
          rw [dist_self] at this
          linarith
        let S' : Finset ℂ := insert z S
        have hS'K : (S' : Set ℂ) ⊆ K := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwS
          · exact hzK
          · exact hSK hwS
        have hS'sep : ∀ u ∈ S', ∀ v ∈ S', u ≠ v → δ ≤ dist u v := by
          intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | huS <;>
            rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact absurd rfl huv
          · exact hzfar v hvS
          · rw [dist_comm]; exact hzfar u huS
          · exact hSsep u huS v hvS huv
        have hS'card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hz_not
        exact ih S' (Finset.mem_insert_of_mem hx₀S) hS'K hS'sep (by omega)
  obtain ⟨F, hx₀F, hFK, hFsep, hFcov⟩ := hex_max N {x₀} (Finset.mem_singleton_self x₀)
    (by simpa using Set.singleton_subset_iff.mpr hx₀)
    (fun u hu v hv huv ↦ absurd (by simp_all) huv) (Nat.sub_le N 1)
  exact ⟨F, hx₀F, hFK, hFsep, hFcov, hcard_le F hFK hFsep⟩

/-- Splicing a back-and-forth detour `[u, v, u]` at an occurrence of `u` preserves adjacency of
every consecutive pair in a walk. -/
private lemma splice_detour_adj {α : Type*} (adj : α → α → Prop)
    (hsym : ∀ a b, adj a b → adj b a) {w₁ w₂ : List α} {u v : α} (huv : adj u v)
    (hw : ∀ i (hi : i + 1 < (w₁ ++ u :: w₂).length),
      adj ((w₁ ++ u :: w₂)[i]'(Nat.lt_of_succ_lt hi)) ((w₁ ++ u :: w₂)[i + 1]'hi)) :
    ∀ i (hi : i + 1 < (w₁ ++ u :: v :: u :: w₂).length),
      adj ((w₁ ++ u :: v :: u :: w₂)[i]'(Nat.lt_of_succ_lt hi))
        ((w₁ ++ u :: v :: u :: w₂)[i + 1]'hi) := by
  intro i hi
  have hlen1 : (w₁ ++ u :: v :: u :: w₂).length = w₁.length + 3 + w₂.length := by
    simp; omega
  have hlen0 : (w₁ ++ u :: w₂).length = w₁.length + 1 + w₂.length := by
    simp; omega
  by_cases h1 : i + 1 < w₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    have h0 := hw i (by omega)
    rwa [List.getElem_append_left (by omega), List.getElem_append_left h1] at h0
  · by_cases h2 : i + 1 = w₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have h0 := hw i (by omega)
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h0
      simpa [h2] using h0
    · by_cases h3 : i = w₁.length
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simpa [h3] using huv
      · by_cases h4 : i = w₁.length + 1
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hi1 : i - w₁.length = 1 := by omega
          have hi2 : i + 1 - w₁.length = 2 := by omega
          simp only [hi1, hi2, List.getElem_cons_succ, List.getElem_cons_zero]
          exact hsym u v huv
        · have hi_ge : w₁.length + 2 ≤ i := by omega
          have h0 := hw (i - 2) (by omega)
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at h0 ⊢
          have hsub1 : i - w₁.length = (i - 2 - w₁.length) + 2 := by omega
          have hsub2 : i + 1 - w₁.length = (i - 2 + 1 - w₁.length) + 2 := by omega
          simp only [hsub1, hsub2, List.getElem_cons_succ]
          exact h0

/-- Any connected symmetric relation on a finite nonempty set `F` admits a closed walk starting and
ending at `x₀ ∈ F` of length `2 * (F.card - 1) + 1` visiting every element of `F`. -/
private lemma exists_closed_walk_visiting_all {α : Type*} [DecidableEq α]
    (F : Finset α) {x₀ : α} (hx₀ : x₀ ∈ F) (adj : α → α → Prop)
    (hsym : ∀ u v, adj u v → adj v u)
    (hconn : ∀ A : Finset α, A ⊆ F → x₀ ∈ A → A ≠ F → ∃ u ∈ A, ∃ v ∈ F \ A, adj u v) :
    ∃ w : List α, w.length = 2 * (F.card - 1) + 1 ∧
      w.head? = some x₀ ∧ w.getLast? = some x₀ ∧
      (∀ i (hi : i + 1 < w.length), adj (w[i]'(Nat.lt_of_succ_lt hi)) (w[i + 1]'hi)) ∧
      (∀ a, a ∈ w ↔ a ∈ F) := by
  have hbuild : ∀ k : ℕ, 1 ≤ k → k ≤ F.card →
      ∃ A : Finset α, A ⊆ F ∧ x₀ ∈ A ∧ A.card = k ∧
        ∃ w : List α, w.length = 2 * (k - 1) + 1 ∧
          w.head? = some x₀ ∧ w.getLast? = some x₀ ∧
          (∀ i (hi : i + 1 < w.length), adj (w[i]'(Nat.lt_of_succ_lt hi)) (w[i + 1]'hi)) ∧
          (∀ a, a ∈ w ↔ a ∈ A) := by
    intro k hk1
    induction k with
    | zero => omega
    | succ m ih =>
      intro hmF
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · refine ⟨{x₀}, Finset.singleton_subset_iff.mpr hx₀, Finset.mem_singleton_self x₀,
          Finset.card_singleton x₀, [x₀], by simp, rfl, rfl, fun i hi ↦ by simp at hi,
          fun a ↦ by simp⟩
      · obtain ⟨A, hAF, hx₀A, hAcard, w, hwlen, hwhead, hwlast, hwadj, hwmem⟩ :=
          ih hm_pos (Nat.le_of_succ_le hmF)
        have hAne : A ≠ F := by
          intro heq
          rw [heq] at hAcard
          omega
        obtain ⟨u, huA, v, hvFA, huv⟩ := hconn A hAF hx₀A hAne
        have hvF : v ∈ F := (Finset.mem_sdiff.mp hvFA).1
        have hv_notA : v ∉ A := (Finset.mem_sdiff.mp hvFA).2
        have huw : u ∈ w := (hwmem u).mpr huA
        obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem huw
        refine ⟨insert v A, Finset.insert_subset_iff.mpr ⟨hvF, hAF⟩,
          Finset.mem_insert_of_mem hx₀A, by rw [Finset.card_insert_of_notMem hv_notA, hAcard],
          w₁ ++ u :: v :: u :: w₂, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons] at hwlen ⊢
          omega
        · cases w₁ with
          | nil => simpa using hwhead
          | cons a t => simpa using hwhead
        · cases w₂ with
          | nil => simpa [List.getLast?_append] using hwlast
          | cons b t => simpa [List.getLast?_append] using hwlast
        · exact splice_detour_adj adj hsym huv hwadj
        · intro a
          simp only [List.mem_append, List.mem_cons, Finset.mem_insert]
          have hmem_a := hwmem a
          simp only [List.mem_append, List.mem_cons] at hmem_a
          tauto
  have hFpos : 1 ≤ F.card := Finset.one_le_card.mpr ⟨x₀, hx₀⟩
  obtain ⟨A, hAF, _, hAcard, w, hw⟩ := hbuild F.card hFpos le_rfl
  have hAeq : A = F := Finset.eq_of_subset_of_card_le hAF (by omega)
  exact ⟨w, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun a ↦ hAeq ▸ hw.2.2.2.2 a⟩

/-- Uniform piecewise-linear interpolation of a finite list of complex points on `[0, 1]`,
extended constantly outside `[0, 1]`. -/
private noncomputable def piecewiseLinearCurve (w : List ℂ) (t : ℝ) : ℂ :=
  let m : ℕ := w.length - 1
  let s : ℝ := max 0 (min 1 t)
  let k : ℕ := min (m - 1) ⌊(m : ℝ) * s⌋₊
  let θ : ℝ := (m : ℝ) * s - (k : ℝ)
  (1 - (θ : ℂ)) * (w[k]?).getD 0 + (θ : ℂ) * (w[k + 1]?).getD 0

private lemma piecewiseLinearCurve_grid (w : List ℂ) (hm : 0 < w.length - 1)
    {j : ℕ} (hj : j ≤ w.length - 1) :
    piecewiseLinearCurve w ((j : ℝ) / ((w.length - 1 : ℕ) : ℝ)) = w[j]'(by omega) := by
  unfold piecewiseLinearCurve
  dsimp only
  have hm_pos : (0 : ℝ) < ((w.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm
  have hs0 : 0 ≤ (j : ℝ) / ((w.length - 1 : ℕ) : ℝ) := by positivity
  have hs1 : (j : ℝ) / ((w.length - 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hm_pos).mpr (by exact_mod_cast hj)
  have hms : ((w.length - 1 : ℕ) : ℝ) * ((j : ℝ) / ((w.length - 1 : ℕ) : ℝ)) = (j : ℝ) :=
    mul_div_cancel₀ _ hm_pos.ne'
  rw [min_eq_right hs1, max_eq_right hs0, hms, Nat.floor_natCast]
  by_cases hlt : j < w.length - 1
  · have hmin : min (w.length - 1 - 1) j = j := min_eq_right (by omega)
    rw [hmin, sub_self, Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  · have hj_eq : j = w.length - 1 := by omega
    have hmin : min (w.length - 1 - 1) j = w.length - 1 - 1 := min_eq_left (by omega)
    have hcast : ((j : ℝ) - ((w.length - 1 - 1 : ℕ) : ℝ)) = 1 := by
      have : (j : ℝ) = ((w.length - 1 - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : j = (w.length - 1 - 1) + 1)
      linarith
    have hidx : (w.length - 1 - 1) + 1 = j := by omega
    rw [hmin, hcast, Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add, hidx,
      List.getElem?_eq_getElem (by omega), Option.getD_some]

private lemma piecewiseLinearCurve_lipschitz (w : List ℂ) (hm : 0 < w.length - 1) {L : ℝ}
    (hL : 0 ≤ L)
    (hstep : ∀ i (hi : i + 1 < w.length),
      ((w.length - 1 : ℕ) : ℝ) * ‖w[i + 1]'hi - w[i]'(Nat.lt_of_succ_lt hi)‖ ≤ L) :
    LipschitzWith (Real.toNNReal L) (piecewiseLinearCurve w) := by
  set m : ℕ := w.length - 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hseg : ∀ k (hk : k < m), ∀ s₁ s₂ : ℝ,
      (k : ℝ) / (m : ℝ) ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) →
      ‖piecewiseLinearCurve w s₂ - piecewiseLinearCurve w s₁‖ ≤ L * (s₂ - s₁) := by
    intro k hk s₁ s₂ hs₁ h12 hs₂
    have heval : ∀ s : ℝ, (k : ℝ) / (m : ℝ) ≤ s → s ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) →
        piecewiseLinearCurve w s =
          (1 - (((m : ℝ) * s - (k : ℝ) : ℝ) : ℂ)) * (w[k]'(by omega)) +
            (((m : ℝ) * s - (k : ℝ) : ℝ) : ℂ) * (w[k + 1]'(by omega)) := by
      intro s hks hsk
      have hs0 : 0 ≤ s := le_trans (by positivity) hks
      have hs1 : s ≤ 1 := hsk.trans ((div_le_one hm_pos).mpr (by exact_mod_cast hk))
      by_cases hlt : s < ((k + 1 : ℕ) : ℝ) / (m : ℝ)
      · have hms_ge : (k : ℝ) ≤ (m : ℝ) * s := by
          have := (div_le_iff₀ hm_pos).mp hks; linarith
        have hms_lt : (m : ℝ) * s < (k : ℝ) + 1 := by
          have := (lt_div_iff₀ hm_pos).mp hlt; push_cast at this; linarith
        have hfl : ⌊(m : ℝ) * s⌋₊ = k := by
          rw [Nat.floor_eq_iff (by positivity)]
          exact ⟨hms_ge, hms_lt⟩
        have hmin : min (m - 1) ⌊(m : ℝ) * s⌋₊ = k := by rw [hfl]; exact min_eq_right (by omega)
        unfold piecewiseLinearCurve
        dsimp only
        rw [min_eq_right hs1, max_eq_right hs0, hmin,
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
          Option.getD_some, Option.getD_some]
      · have hseq : s = ((k + 1 : ℕ) : ℝ) / (m : ℝ) := le_antisymm hsk (not_lt.mp hlt)
        rw [hseq, piecewiseLinearCurve_grid w hm (by omega)]
        have hms : (m : ℝ) * (((k + 1 : ℕ) : ℝ) / (m : ℝ)) - (k : ℝ) = 1 := by
          rw [mul_div_cancel₀ _ hm_pos.ne']; push_cast; ring
        rw [hms]
        simp
    rw [heval s₂ (hs₁.trans h12) hs₂, heval s₁ hs₁ (h12.trans hs₂)]
    have hdiff : ((1 - (((m : ℝ) * s₂ - (k : ℝ) : ℝ) : ℂ)) * (w[k]'(by omega)) +
        (((m : ℝ) * s₂ - (k : ℝ) : ℝ) : ℂ) * (w[k + 1]'(by omega))) -
        ((1 - (((m : ℝ) * s₁ - (k : ℝ) : ℝ) : ℂ)) * (w[k]'(by omega)) +
        (((m : ℝ) * s₁ - (k : ℝ) : ℝ) : ℂ) * (w[k + 1]'(by omega))) =
        (((m : ℝ) * (s₂ - s₁) : ℝ) : ℂ) * ((w[k + 1]'(by omega)) - (w[k]'(by omega))) := by
      push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hm_pos.le (sub_nonneg.mpr h12))]
    have hst := hstep k (by omega)
    nlinarith [sub_nonneg.mpr h12]
  have hon01 : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 1 →
      ‖piecewiseLinearCurve w s₂ - piecewiseLinearCurve w s₁‖ ≤ L * (s₂ - s₁) := by
    intro s₁ s₂ hs₁0 h12 hs₂1
    have hind : ∀ d : ℕ, ∀ k₁ k₂ : ℕ, k₁ < m → k₂ < m → k₂ - k₁ ≤ d →
        ∀ a b : ℝ, (k₁ : ℝ) / (m : ℝ) ≤ a → a ≤ ((k₁ + 1 : ℕ) : ℝ) / (m : ℝ) →
        (k₂ : ℝ) / (m : ℝ) ≤ b → b ≤ ((k₂ + 1 : ℕ) : ℝ) / (m : ℝ) → a ≤ b →
        ‖piecewiseLinearCurve w b - piecewiseLinearCurve w a‖ ≤ L * (b - a) := by
      intro d
      induction d with
      | zero =>
        intro k₁ k₂ hk₁ hk₂ hdiff a b ha1 ha2 hb1 hb2 hab
        by_cases hle : k₁ ≤ k₂
        · have heq : k₁ = k₂ := by omega
          subst heq
          exact hseg k₁ hk₁ a b ha1 hab hb2
        · have hba : b ≤ a := by
            have h1 : ((k₂ + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by
              exact_mod_cast (show k₂ + 1 ≤ k₁ by omega)
            calc b ≤ ((k₂ + 1 : ℕ) : ℝ) / (m : ℝ) := hb2
              _ ≤ (k₁ : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right h1 hm_pos.le
              _ ≤ a := ha1
          have heq : a = b := le_antisymm hab hba
          simp [heq]
      | succ d ih =>
        intro k₁ k₂ hk₁ hk₂ hdiff a b ha1 ha2 hb1 hb2 hab
        by_cases hle : k₂ ≤ k₁
        · exact ih k₁ k₂ hk₁ hk₂ (by omega) a b ha1 ha2 hb1 hb2 hab
        · set mid : ℝ := ((k₁ + 1 : ℕ) : ℝ) / (m : ℝ)
          have hmid_le : mid ≤ b := by
            have h1 : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by
              exact_mod_cast (show k₁ + 1 ≤ k₂ by omega)
            exact (div_le_div_of_nonneg_right h1 hm_pos.le).trans hb1
          have hpart1 := hseg k₁ hk₁ a mid ha1 ha2 le_rfl
          have hpart2 := ih (k₁ + 1) k₂ (by omega) hk₂ (by omega) mid b le_rfl
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (k₁ + 1)) hm_pos.le)
            hb1 hb2 hmid_le
          calc ‖piecewiseLinearCurve w b - piecewiseLinearCurve w a‖
              = ‖(piecewiseLinearCurve w b - piecewiseLinearCurve w mid) +
                  (piecewiseLinearCurve w mid - piecewiseLinearCurve w a)‖ := by ring_nf
            _ ≤ ‖piecewiseLinearCurve w b - piecewiseLinearCurve w mid‖ +
                  ‖piecewiseLinearCurve w mid - piecewiseLinearCurve w a‖ := norm_add_le _ _
            _ ≤ L * (b - mid) + L * (mid - a) := add_le_add hpart2 hpart1
            _ = L * (b - a) := by ring
    have hloc : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        ∃ k : ℕ, k < m ∧ (k : ℝ) / (m : ℝ) ≤ s ∧ s ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by
      intro s hs0 hs1
      refine ⟨min (m - 1) ⌊(m : ℝ) * s⌋₊, by omega, ?_, ?_⟩
      · rw [div_le_iff₀ hm_pos]
        calc ((min (m - 1) ⌊(m : ℝ) * s⌋₊ : ℕ) : ℝ)
            ≤ (⌊(m : ℝ) * s⌋₊ : ℝ) := by exact_mod_cast min_le_right (m - 1) ⌊(m : ℝ) * s⌋₊
          _ ≤ (m : ℝ) * s := Nat.floor_le (by positivity)
          _ = s * (m : ℝ) := mul_comm _ _
      · rw [le_div_iff₀ hm_pos]
        by_cases hlt : ⌊(m : ℝ) * s⌋₊ < m - 1
        · have hmin : min (m - 1) ⌊(m : ℝ) * s⌋₊ = ⌊(m : ℝ) * s⌋₊ := min_eq_right (le_of_lt hlt)
          rw [hmin]
          push_cast
          linarith [Nat.lt_floor_add_one ((m : ℝ) * s)]
        · have hmin : min (m - 1) ⌊(m : ℝ) * s⌋₊ = m - 1 := min_eq_left (not_lt.mp hlt)
          rw [hmin, Nat.sub_add_cancel hm]
          nlinarith
    obtain ⟨k₁, hk₁, ha1, ha2⟩ := hloc s₁ hs₁0 (h12.trans hs₂1)
    obtain ⟨k₂, hk₂, hb1, hb2⟩ := hloc s₂ (hs₁0.trans h12) hs₂1
    exact hind (k₂ - k₁) k₁ k₂ hk₁ hk₂ le_rfl s₁ s₂ ha1 ha2 hb1 hb2 h12
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [Real.coe_toNNReal L hL, dist_eq_norm, Real.dist_eq]
  have hclamp : ∀ t : ℝ, piecewiseLinearCurve w t =
      piecewiseLinearCurve w (max 0 (min 1 t)) := by
    intro t
    have h0 : 0 ≤ max (0 : ℝ) (min 1 t) := le_max_left _ _
    have h1 : max (0 : ℝ) (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    simp only [piecewiseLinearCurve, min_eq_right h1, max_eq_right h0]
  rw [hclamp t₁, hclamp t₂]
  set s₁ := max (0 : ℝ) (min 1 t₁)
  set s₂ := max (0 : ℝ) (min 1 t₂)
  have hs₁0 : 0 ≤ s₁ := le_max_left _ _
  have hs₁1 : s₁ ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hs₂0 : 0 ≤ s₂ := le_max_left _ _
  have hs₂1 : s₂ ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hdist_clamp : |s₁ - s₂| ≤ |t₁ - t₂| := abs_clamp01_sub_le t₁ t₂
  rcases le_total s₁ s₂ with h12 | h21
  · calc ‖piecewiseLinearCurve w s₁ - piecewiseLinearCurve w s₂‖
        = ‖piecewiseLinearCurve w s₂ - piecewiseLinearCurve w s₁‖ := norm_sub_rev _ _
      _ ≤ L * (s₂ - s₁) := hon01 s₁ s₂ hs₁0 h12 hs₂1
      _ ≤ L * |s₁ - s₂| := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
      _ ≤ L * |t₁ - t₂| := mul_le_mul_of_nonneg_left hdist_clamp hL
  · calc ‖piecewiseLinearCurve w s₁ - piecewiseLinearCurve w s₂‖
        ≤ L * (s₁ - s₂) := hon01 s₂ s₁ hs₂0 h21 hs₁1
      _ ≤ L * |s₁ - s₂| := by rw [abs_of_nonneg (sub_nonneg.mpr h21)]
      _ ≤ L * |t₁ - t₂| := mul_le_mul_of_nonneg_left hdist_clamp hL

private lemma piecewiseLinearCurve_dist_mem (w : List ℂ) (hm : 0 < w.length - 1) {r : ℝ}
    (hstep : ∀ i (hi : i + 1 < w.length), dist (w[i]'(Nat.lt_of_succ_lt hi)) (w[i + 1]'hi) ≤ r)
    (t : ℝ) :
    ∃ a ∈ w, dist (piecewiseLinearCurve w t) a ≤ r := by
  set m : ℕ := w.length - 1
  set s : ℝ := max 0 (min 1 t)
  set k : ℕ := min (m - 1) ⌊(m : ℝ) * s⌋₊
  set θ : ℝ := (m : ℝ) * s - (k : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs1 : s ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hθ0 : 0 ≤ θ := by
    have hk_le : (k : ℝ) ≤ (m : ℝ) * s := by
      calc (k : ℝ) ≤ (⌊(m : ℝ) * s⌋₊ : ℝ) := by
            exact_mod_cast min_le_right (m - 1) ⌊(m : ℝ) * s⌋₊
        _ ≤ (m : ℝ) * s := Nat.floor_le (by positivity)
    linarith
  have hθ1 : θ ≤ 1 := by
    by_cases hlt : ⌊(m : ℝ) * s⌋₊ < m - 1
    · have hmin : k = ⌊(m : ℝ) * s⌋₊ := min_eq_right (le_of_lt hlt)
      have := Nat.lt_floor_add_one ((m : ℝ) * s)
      dsimp [θ]; rw [hmin]; linarith
    · have hmin : k = m - 1 := min_eq_left (not_lt.mp hlt)
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
      dsimp [θ]; rw [hmin]; nlinarith
  refine ⟨w[k]'(by omega), List.getElem_mem (by omega), ?_⟩
  have hdiff : piecewiseLinearCurve w t - w[k]'(by omega) =
      (θ : ℂ) * (w[k + 1]'(by omega) - w[k]'(by omega)) := by
    unfold piecewiseLinearCurve
    dsimp only
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.getD_some, Option.getD_some]
    ring
  rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ0]
  have hst : ‖w[k + 1]'(by omega) - w[k]'(by omega)‖ ≤ r := by
    simpa [dist_eq_norm, norm_sub_rev] using hstep k (by omega)
  nlinarith [norm_nonneg (w[k + 1]'(by omega) - w[k]'(by omega))]

/-- Every compact connected planar set $K \subseteq \mathbb{C}$ with positive diameter and finite
$\mathcal{H}^1$-measure admits a $1$-Lipschitz surjective closed curve
$\gamma : [0, 8 \mathcal{H}^1(K)] \to K$ starting and ending at any prescribed basepoint
$x_0 \in K$. -/
theorem exists_lipschitz_surj_of_isCompact_isConnected {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_conn : IsConnected K) (hK_fin : (μH[1] : Measure ℂ) K < ⊤)
    (hK_diam : 0 < Metric.ediam K) {x₀ : ℂ} (hx₀ : x₀ ∈ K) :
    ∃ γ : ℝ → ℂ, LipschitzWith 1 γ ∧ γ 0 = x₀ ∧
      γ (8 * ((μH[1] : Measure ℂ) K).toReal) = x₀ ∧
      γ '' Set.Icc 0 (8 * ((μH[1] : Measure ℂ) K).toReal) = K := by
  set H : ℝ := ((μH[1] : Measure ℂ) K).toReal
  have hdiam_lt_top : Metric.ediam K < ⊤ :=
    (Metric.isBounded_iff_ediam_ne_top.mp hK_comp.isBounded).lt_top
  set d : ℝ := Metric.diam K
  have hd_pos : 0 < d := ENNReal.toReal_pos hK_diam.ne' hdiam_lt_top.ne
  have hH_pos : 0 < H := by
    have hlow : ENNReal.ofReal (d / 4) ≤ (μH[1] : Measure ℂ) K :=
      (continuum_ball_hausdorff_ge hK_conn hx₀ (by positivity) (by linarith)).trans
        (measure_mono Set.inter_subset_left)
    have hlow' : d / 4 ≤ H := by
      have := hlow
      rw [← ENNReal.ofReal_toReal hK_fin.ne] at this
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp this
    linarith
  set L : ℝ := 8 * H
  have hL_pos : 0 < L := by positivity
  have happrox : ∀ n : ℕ, ∃ γ : ℝ → ℂ,
      LipschitzWith (Real.toNNReal L) γ ∧ γ 0 = x₀ ∧ γ 1 = x₀ ∧
      (∀ t : ℝ, ∃ p ∈ K, dist (γ t) p ≤ d / (2 * (n + 1 : ℝ))) ∧
      (∀ z ∈ K, ∃ t ∈ Set.Icc (0 : ℝ) 1, dist (γ t) z < d / (4 * (n + 1 : ℝ))) := by
    intro n
    set δ : ℝ := d / (4 * (n + 1 : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < d := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨F, hx₀F, hFK, _, hFcov, hFcard⟩ :=
      exists_maximal_separated_net hK_comp hK_conn hK_fin hx₀ hδ_pos hδ_lt
    have hFge2 : 2 ≤ F.card := by
      by_contra hlt
      have hcard1 : F.card = 1 := by
        have hpos : 1 ≤ F.card := Finset.one_le_card.mpr ⟨x₀, hx₀F⟩
        omega
      have hFeq : F = {x₀} := by
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
        have hyx : x₀ = y := Finset.mem_singleton.mp (hy ▸ hx₀F)
        simpa [hyx] using hy
      have hdiam_le : d ≤ 2 * δ :=
        Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz ↦ by
          obtain ⟨u, hu, huy⟩ := hFcov y hy
          obtain ⟨v, hv, hvz⟩ := hFcov z hz
          rw [hFeq, Finset.mem_singleton] at hu hv
          rw [hu] at huy; rw [hv] at hvz
          calc dist y z ≤ dist y x₀ + dist x₀ z := dist_triangle y x₀ z
            _ = dist y x₀ + dist z x₀ := by rw [dist_comm x₀ z]
            _ ≤ δ + δ := add_le_add huy.le hvz.le
            _ = 2 * δ := by ring
      have h2δ_lt : 2 * δ < d := by
        dsimp [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    let adj : ℂ → ℂ → Prop := fun u v ↦ dist u v < 2 * δ
    have hsym : ∀ u v, adj u v → adj v u := fun u v h ↦ by simpa [adj, dist_comm] using h
    have hgraph_conn : ∀ A : Finset ℂ, A ⊆ F → x₀ ∈ A → A ≠ F →
        ∃ u ∈ A, ∃ v ∈ F \ A, adj u v := by
      intro A hAF hx₀A hAne
      by_contra hno
      push Not at hno
      let U : Set ℂ := ⋃ u ∈ A, Metric.ball u δ
      let V : Set ℂ := ⋃ v ∈ F \ A, Metric.ball v δ
      have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_ball
      have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ isOpen_ball
      have hK_sub : K ⊆ U ∪ V := by
        intro z hzK
        obtain ⟨u, huF, hzu⟩ := hFcov z hzK
        by_cases huA : u ∈ A
        · exact Or.inl (Set.mem_biUnion huA (Metric.mem_ball.mpr hzu))
        · exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨huF, huA⟩) (Metric.mem_ball.mpr hzu))
      have hKU : (K ∩ U).Nonempty :=
        ⟨x₀, hx₀, Set.mem_biUnion hx₀A (Metric.mem_ball_self hδ_pos)⟩
      have hFA_ne : (F \ A).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hFA
        exact hAne (Finset.Subset.antisymm hAF hFA)
      obtain ⟨v₀, hv₀⟩ := hFA_ne
      have hKV : (K ∩ V).Nonempty :=
        ⟨v₀, hFK (Finset.mem_sdiff.mp hv₀).1, Set.mem_biUnion hv₀ (Metric.mem_ball_self hδ_pos)⟩
      obtain ⟨z, _, hzU, hzV⟩ := hK_conn.isPreconnected U V hU_open hV_open hK_sub hKU hKV
      rcases Set.mem_iUnion₂.mp hzU with ⟨u, huA, hzu⟩
      rcases Set.mem_iUnion₂.mp hzV with ⟨v, hvFA, hzv⟩
      have huv : dist u v < 2 * δ := by
        calc dist u v ≤ dist u z + dist z v := dist_triangle u z v
          _ = dist z u + dist z v := by rw [dist_comm u z]
          _ < δ + δ := add_lt_add (Metric.mem_ball.mp hzu) (Metric.mem_ball.mp hzv)
          _ = 2 * δ := by ring
      exact not_lt_of_ge (by simpa [adj] using hno u huA v hvFA) huv
    obtain ⟨w, hwlen, hwhead, hwlast, hwadj, hwmem⟩ :=
      exists_closed_walk_visiting_all F hx₀F adj hsym hgraph_conn
    have hm_pos : 0 < w.length - 1 := by omega
    have hstep_L : ∀ i (hi : i + 1 < w.length),
        ((w.length - 1 : ℕ) : ℝ) * ‖w[i + 1]'hi - w[i]'(Nat.lt_of_succ_lt hi)‖ ≤ L := by
      intro i hi
      have hdist_lt : ‖w[i + 1]'hi - w[i]'(Nat.lt_of_succ_lt hi)‖ < 2 * δ := by
        simpa [adj, dist_eq_norm, norm_sub_rev] using hwadj i hi
      have hm_le : ((w.length - 1 : ℕ) : ℝ) ≤ 2 * (F.card : ℝ) := by
        have h1 : w.length - 1 = 2 * (F.card - 1) := by omega
        rw [h1]
        have : 2 * (F.card - 1) ≤ 2 * F.card := by omega
        exact_mod_cast this
      calc ((w.length - 1 : ℕ) : ℝ) * ‖w[i + 1]'hi - w[i]'(Nat.lt_of_succ_lt hi)‖
          ≤ (2 * (F.card : ℝ)) * (2 * δ) :=
            mul_le_mul hm_le hdist_lt.le (norm_nonneg _) (by positivity)
        _ = 8 * ((F.card : ℝ) * (δ / 2)) := by ring
        _ ≤ 8 * H := by linarith
    refine ⟨piecewiseLinearCurve w,
      piecewiseLinearCurve_lipschitz w hm_pos hL_pos.le hstep_L, ?_, ?_, ?_, ?_⟩
    · have h0 := piecewiseLinearCurve_grid w hm_pos (Nat.zero_le _)
      simp only [Nat.cast_zero, zero_div] at h0
      rw [h0]
      have hne : w ≠ [] := by intro h; simp [h] at hwhead
      have hhead_eq : w.head hne = w[0]'(by omega) := List.head_eq_getElem hne
      have hhead_some : w.head? = some (w.head hne) := List.head?_eq_some_head hne
      rw [hwhead] at hhead_some
      exact hhead_eq.symm.trans (Option.some.inj hhead_some).symm
    · have h1 := piecewiseLinearCurve_grid w hm_pos le_rfl
      have hdiv : (((w.length - 1 : ℕ) : ℝ) / ((w.length - 1 : ℕ) : ℝ)) = 1 :=
        div_self (Nat.cast_pos.mpr hm_pos).ne'
      rw [hdiv] at h1
      rw [h1]
      have hne : w ≠ [] := by intro h; simp [h] at hwhead
      have hlast_eq : w.getLast hne = w[w.length - 1]'(by omega) := List.getLast_eq_getElem hne
      have hlast_some : w.getLast? = some (w.getLast hne) := List.getLast?_eq_some_getLast hne
      rw [hwlast] at hlast_some
      exact hlast_eq.symm.trans (Option.some.inj hlast_some).symm
    · intro t
      obtain ⟨a, haw, hdist⟩ :=
        piecewiseLinearCurve_dist_mem w hm_pos (fun i hi ↦ (hwadj i hi).le) t
      refine ⟨a, hFK ((hwmem a).mp haw), hdist.trans_eq ?_⟩
      dsimp [δ]; field_simp; ring
    · intro z hzK
      obtain ⟨u, huF, hzu⟩ := hFcov z hzK
      have huw : u ∈ w := (hwmem u).mpr huF
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp huw
      have hj_le : j ≤ w.length - 1 := by omega
      have hm_rpos : (0 : ℝ) < ((w.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
      refine ⟨(j : ℝ) / ((w.length - 1 : ℕ) : ℝ),
        ⟨by positivity, (div_le_one hm_rpos).mpr (by exact_mod_cast hj_le)⟩, ?_⟩
      rw [piecewiseLinearCurve_grid w hm_pos hj_le, dist_comm]
      exact hzu
  choose γ_seq hγ_lip hγ_zero hγ_one hγ_closeK hγ_denseK using happrox
  let I := Set.Icc (0 : ℝ) 1
  let S : Set C(I, ℂ) :=
    {f | LipschitzWith (Real.toNNReal L) f ∧ ∀ t : I, f t ∈ Metric.closedBall x₀ L}
  have hS_closed : IsClosed (ContinuousMap.toFun '' S) := by
    have heq : ContinuousMap.toFun '' S =
        (⋂ (s : I) (t : I), {g : I → ℂ | dist (g s) (g t) ≤ L * dist s t}) ∩
        (⋂ (t : I), {g : I → ℂ | g t ∈ Metric.closedBall x₀ L}) := by
      ext g
      constructor
      · rintro ⟨f, ⟨hf_lip, hf_ball⟩, rfl⟩
        refine ⟨Set.mem_iInter₂.mpr fun s t ↦ ?_, Set.mem_iInter.mpr fun t ↦ hf_ball t⟩
        simpa [Real.coe_toNNReal L hL_pos.le] using hf_lip.dist_le_mul s t
      · rintro ⟨hg_lip, hg_ball⟩
        have hlip : LipschitzWith (Real.toNNReal L) g :=
          LipschitzWith.of_dist_le_mul fun s t ↦ by
            simpa [Real.coe_toNNReal L hL_pos.le] using Set.mem_iInter₂.mp hg_lip s t
        exact ⟨⟨g, hlip.continuous⟩, ⟨hlip, fun t ↦ Set.mem_iInter.mp hg_ball t⟩, rfl⟩
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ ?_)
      (isClosed_iInter fun t ↦ isClosed_closedBall.preimage (continuous_apply t))
    exact isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const
  have hS_pt_comp : IsCompact (ContinuousMap.toFun '' S) := by
    have hsub : ContinuousMap.toFun '' S ⊆
        Set.pi Set.univ (fun _ : I ↦ Metric.closedBall x₀ L) := by
      rintro _ ⟨f, ⟨_, hf_ball⟩, rfl⟩ t _
      exact hf_ball t
    exact (isCompact_univ_pi fun _ : I ↦ isCompact_closedBall x₀ L).of_isClosed_subset
      hS_closed hsub
  have hS_eqcont : Equicontinuous ((↑) : S → I → ℂ) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ L * r) ?_ _ fun s t f ↦ ?_
    · have hcont : ContinuousAt (fun r : ℝ ↦ L * r) 0 :=
        (continuous_const.mul continuous_id).continuousAt
      simpa using hcont.tendsto
    · simpa [Real.coe_toNNReal L hL_pos.le] using f.property.1.dist_le_mul s t
  have hS_comp : IsCompact S := ArzelaAscoli.isCompact_of_equicontinuous S hS_pt_comp hS_eqcont
  let F_seq : ℕ → C(I, ℂ) := fun n ↦
    ⟨fun t : I ↦ γ_seq n t.val, (hγ_lip n).continuous.comp continuous_subtypeVal⟩
  have hF_mem : ∀ n : ℕ, F_seq n ∈ S := by
    intro n
    refine ⟨LipschitzWith.of_dist_le_mul fun s t ↦ (hγ_lip n).dist_le_mul s.val t.val, fun t ↦ ?_⟩
    rw [Metric.mem_closedBall]
    calc dist (γ_seq n t.val) x₀ = dist (γ_seq n t.val) (γ_seq n 0) := by rw [hγ_zero n]
      _ ≤ Real.toNNReal L * dist t.val 0 := (hγ_lip n).dist_le_mul t.val 0
      _ = L * |t.val| := by simp [Real.coe_toNNReal L hL_pos.le]
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left
          (by rw [abs_of_nonneg t.property.1]; exact t.property.2) hL_pos.le
      _ = L := mul_one L
  obtain ⟨f_lim, hf_limS, φ, hφ_mono, hf_tendsto⟩ := hS_comp.isSeqCompact hF_mem
  have hf_unif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t : I, dist (γ_seq (φ n) t.val) (f_lim t) < ε := by
    intro ε hε
    rw [Metric.tendsto_atTop] at hf_tendsto
    obtain ⟨N, hN⟩ := hf_tendsto ε hε
    exact ⟨N, fun n hn t ↦ (ContinuousMap.dist_apply_le_dist t).trans_lt (hN n hn)⟩
  have hf_zero : f_lim ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = x₀ := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hf_unif ε hε
    have h1 := hN N le_rfl ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    rw [hγ_zero (φ N), dist_comm] at h1
    exact h1.le
  have hf_one : f_lim ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = x₀ := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hf_unif ε hε
    have h1 := hN N le_rfl ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    rw [hγ_one (φ N), dist_comm] at h1
    exact h1.le
  have hf_subK : ∀ t : I, f_lim t ∈ K := by
    intro t
    have hmem_clos : f_lim t ∈ closure K := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hf_unif (ε / 2) (by positivity)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (d / ε)
      set n := max N₁ N₂
      obtain ⟨p, hpK, hpdist⟩ := hγ_closeK (φ n) t.val
      refine ⟨p, hpK, ?_⟩
      have hφ_ge : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ_mono.id_le n
      have hsmall : d / (2 * ((φ n : ℝ) + 1)) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have hN₂' : d / ε < (n : ℝ) := hN₂.trans_le (by exact_mod_cast le_max_right N₁ N₂)
        have hlt : d < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hN₂'
        nlinarith
      calc dist (f_lim t) p
          ≤ dist (f_lim t) (γ_seq (φ n) t.val) + dist (γ_seq (φ n) t.val) p := dist_triangle _ _ _
        _ = dist (γ_seq (φ n) t.val) (f_lim t) + dist (γ_seq (φ n) t.val) p := by
            rw [dist_comm (f_lim t)]
        _ < ε / 2 + ε / 2 := add_lt_add (hN₁ n (le_max_left _ _) t) (hpdist.trans_lt hsmall)
        _ = ε := add_halves ε
    rwa [hK_comp.isClosed.closure_eq] at hmem_clos
  have hf_surjK : ∀ z ∈ K, ∃ t : I, f_lim t = z := by
    intro z hzK
    have hex_t : ∀ n : ℕ, ∃ t : I, dist (γ_seq (φ n) t.val) z < d / (4 * ((φ n : ℝ) + 1)) := by
      intro n
      obtain ⟨t, htI, htd⟩ := hγ_denseK (φ n) z hzK
      exact ⟨⟨t, htI⟩, htd⟩
    choose t_seq ht_dist using hex_t
    obtain ⟨t_lim, _, ψ, hψ_mono, ht_tendsto⟩ :=
      isCompact_univ.isSeqCompact (fun n ↦ Set.mem_univ (t_seq n))
    refine ⟨t_lim, eq_of_forall_dist_le fun ε hε ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := hf_unif (ε / 3) (by positivity)
    have hcont_t : Filter.Tendsto (fun k ↦ f_lim (t_seq (ψ k))) Filter.atTop (𝓝 (f_lim t_lim)) :=
      f_lim.continuous.continuousAt.tendsto.comp ht_tendsto
    rw [Metric.tendsto_atTop] at hcont_t
    obtain ⟨N₂, hN₂⟩ := hcont_t (ε / 3) (by positivity)
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (d / ε)
    set k := max N₁ (max N₂ N₃)
    have hψk_ge : k ≤ ψ k := hψ_mono.id_le k
    have hφψk_ge : (k : ℝ) ≤ (φ (ψ k) : ℝ) := by
      exact_mod_cast hψk_ge.trans (hφ_mono.id_le (ψ k))
    have hsmall : d / (4 * ((φ (ψ k) : ℝ) + 1)) < ε / 3 := by
      rw [div_lt_iff₀ (by positivity)]
      have hN₃' : d / ε < (k : ℝ) :=
        hN₃.trans_le (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
      have hlt : d < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hN₃'
      nlinarith
    have h1 : dist (f_lim t_lim) (f_lim (t_seq (ψ k))) < ε / 3 := by
      rw [dist_comm]
      exact hN₂ k (le_trans (le_max_left _ _) (le_max_right _ _))
    have h2 : dist (f_lim (t_seq (ψ k))) (γ_seq (φ (ψ k)) (t_seq (ψ k)).val) < ε / 3 := by
      rw [dist_comm]
      exact hN₁ (ψ k) (le_trans (le_max_left _ _) hψk_ge) (t_seq (ψ k))
    have h3 : dist (γ_seq (φ (ψ k)) (t_seq (ψ k)).val) z < ε / 3 :=
      (ht_dist (ψ k)).trans hsmall
    calc dist (f_lim t_lim) z
        ≤ dist (f_lim t_lim) (f_lim (t_seq (ψ k))) +
          dist (f_lim (t_seq (ψ k))) z := dist_triangle _ _ _
      _ ≤ dist (f_lim t_lim) (f_lim (t_seq (ψ k))) +
          (dist (f_lim (t_seq (ψ k))) (γ_seq (φ (ψ k)) (t_seq (ψ k)).val) +
           dist (γ_seq (φ (ψ k)) (t_seq (ψ k)).val) z) := by
          gcongr; exact dist_triangle _ _ _
      _ ≤ ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  let clampI : ℝ → I := fun s ↦
    ⟨max 0 (min 1 (s / L)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  let γ : ℝ → ℂ := fun s ↦ f_lim (clampI s)
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    have hlip := hf_limS.1.dist_le_mul (clampI s₁) (clampI s₂)
    have hclamp_dist : dist (clampI s₁) (clampI s₂) ≤ |s₁ - s₂| / L := by
      change |max (0 : ℝ) (min 1 (s₁ / L)) - max 0 (min 1 (s₂ / L))| ≤ |s₁ - s₂| / L
      calc |max (0 : ℝ) (min 1 (s₁ / L)) - max 0 (min 1 (s₂ / L))|
          ≤ |s₁ / L - s₂ / L| := abs_clamp01_sub_le (s₁ / L) (s₂ / L)
        _ = |(s₁ - s₂) / L| := by rw [sub_div]
        _ = |s₁ - s₂| / L := by rw [abs_div, abs_of_pos hL_pos]
    calc dist (γ s₁) (γ s₂)
        ≤ Real.toNNReal L * dist (clampI s₁) (clampI s₂) := hlip
      _ = L * dist (clampI s₁) (clampI s₂) := by rw [Real.coe_toNNReal L hL_pos.le]
      _ ≤ L * (|s₁ - s₂| / L) := mul_le_mul_of_nonneg_left hclamp_dist hL_pos.le
      _ = |s₁ - s₂| := mul_div_cancel₀ _ hL_pos.ne'
      _ = (1 : ℝ≥0) * dist s₁ s₂ := by simp [Real.dist_eq]
  · have hc0 : clampI 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by ext; simp [clampI]
    simp only [γ, hc0, hf_zero]
  · have hcL : clampI L = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by
      ext; simp [clampI, div_self hL_pos.ne']
    simp only [γ, hcL, hf_one]
  · ext z
    constructor
    · rintro ⟨s, _, rfl⟩
      exact hf_subK (clampI s)
    · intro hzK
      obtain ⟨t, rfl⟩ := hf_surjK z hzK
      refine ⟨L * t.val, ⟨mul_nonneg hL_pos.le t.property.1, by nlinarith [t.property.2]⟩, ?_⟩
      have hct : clampI (L * t.val) = t := by
        ext
        simp only [clampI, mul_div_cancel_left₀ _ hL_pos.ne', min_eq_right t.property.2,
          max_eq_right t.property.1]
      simp only [γ, hct]

end Complex
