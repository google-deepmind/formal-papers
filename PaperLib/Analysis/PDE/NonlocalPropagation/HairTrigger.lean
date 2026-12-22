module

public import PaperLib.Analysis.PDE.NonlocalPropagation.Comparison

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Compactness.Compact

/-!
# Hair-Trigger Half-Line Invasion and Positive Traveling-Wave Speed Lower Bounds

Hair-trigger spreading and positive minimal-speed lower bounds for global Barles--Imbert viscosity
solutions of one-dimensional nonlocal monostable reaction-dispersal equations
$\partial_t u - \mathcal{D}_J[u] - \tilde{f}(u) = 0$
associated with an arbitrary nontrivial symmetric nonnegative Lévy kernel
$J \colon \mathbb{R} \to [0, \infty)$ (covering both integrable dispersal kernels and singular
fractional-Laplacian kernels) and a monostable reaction $f$ that is Lipschitz on $[0, 1]$ with
$f(0) = f(1) = 0$ and $f(s) > 0$ on $(0, 1)$ (allowing degenerate reactions with $f'(0) = 0$).

The construction relies on a one-parameter family of smooth-transition concave ramps $\varphi_R$
($R > 0$) that are linear on $[-R/2, 0]$, identically $1$ on $(-\infty, -R]$, and $0$ on
$[0, \infty)$:
1. On $[-R/8, 0)$, the symmetric second difference of $\varphi_R$ is nonnegative everywhere and
   strictly positive on $(a, b_J)$ whenever $0 < a < b_J < R/4$ and $x \in [-a/2, 0)$, giving
   $\mathcal{D}_J[\varphi_R] \ge 0$ on $[-R/8, 0)$ and an explicit positive lower bound near $0^-$.
2. On $(-\infty, -R/8)$, $\sup_{x < -R/8} |\mathcal{D}_J[\varphi_R](x)| \to 0$ as $R \to \infty$
   uniformly in $x$.

Combining a leftward-drifting amplitude-boosting classical subsolution
$v(t, x) = (\eta + \delta t) \varphi_R(x - b + t)$ with a rightward-advancing uniform-speed
classical subsolution $w(t, x) = \lambda' \varphi_R(x - b_1 - c_0 t)$ via parabolic comparison
yields uniform positive spreading speed, half-line invasion, and a uniform strictly positive lower
bound on the speed of every $(1 \to 0)$ traveling-wave viscosity solution. All theorems are proved
under standard Lean axioms.

## Main declarations

* `NonlocalPropagation.exists_halfline_boost`: leftward-drifting amplitude boost raising any
  positive half-line lower bound $\eta > 0$ to any target level $\lambda' \in (\eta, 1)$ in finite
  time.
* `NonlocalPropagation.exists_uniform_spreading_speed`: uniform positive spreading speed
  $c_0 > 0$ and lag $R > 0$ (depending only on $J, f, \lambda'$) preserving any half-line lower
  bound $\lambda' \in (0, 1)$ along moving fronts $x \le b_1 + c_0 t - R$.
* `NonlocalPropagation.exists_pos_speed_halfline_invasion`: positive-speed half-line invasion from
  any positive half-line lower bound $\eta > 0$ to any target level $\lambda \in (0, 1)$.
* `NonlocalPropagation.halfline_invasion`: eventual half-line invasion above any
  $\lambda \in (0, 1)$ on every half-line $(-\infty, X]$.
* `NonlocalPropagation.exists_pos_lower_bound_travelingWave_speed`: uniform strictly positive
  lower bound $c_0 > 0$ on the wave speed $c$ of every $(1 \to 0)$ traveling-wave viscosity
  solution $(t, x) \mapsto \varphi(x - c t)$.

## References

* Emeric Bouin, Jérôme Coville, Xi Zhang, *Acceleration or finite speed propagation in
  integro-differential equations with logarithmic Allee effect*, arXiv:2412.06505 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NonlocalPropagation

open Filter _root_.MeasureTheory Set
open scoped ContDiff NNReal Topology

/-! ### Private smooth ramp profile and nonlocal operator estimates -/

private lemma measurableSet_le_abs (r : ℝ) : MeasurableSet {y : ℝ | r ≤ |y|} :=
  measurableSet_le measurable_const continuous_abs.measurable

private def rampDeriv (t : ℝ) : ℝ := 1 - Real.smoothTransition (2 * t - 1)

private lemma rampDeriv_contDiff {n : ℕ∞} : ContDiff ℝ n rampDeriv :=
  contDiff_const.sub ((Real.smoothTransition.contDiff (n := n)).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

private lemma rampDeriv_nonneg (t : ℝ) : 0 ≤ rampDeriv t :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

private lemma rampDeriv_le_one (t : ℝ) : rampDeriv t ≤ 1 :=
  sub_le_self 1 (Real.smoothTransition.nonneg _)

private lemma rampDeriv_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : rampDeriv t = 1 := by
  dsimp [rampDeriv]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private lemma rampDeriv_of_one_le {t : ℝ} (ht : 1 ≤ t) : rampDeriv t = 0 := by
  dsimp [rampDeriv]; rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private lemma exists_bound_deriv_rampDeriv :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ t : ℝ, |deriv rampDeriv t| ≤ M₂ := by
  have hcont : Continuous (deriv rampDeriv) := (rampDeriv_contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  rcases lt_or_ge t (1 / 2) with hlt | hge
  · have hev : rampDeriv =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with s (hs : s < 1 / 2)
      exact rampDeriv_of_le_half hs.le
    rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
  · rcases le_or_gt t 1 with hle | hgt
    · exact (Real.norm_eq_abs _ ▸ hM t ⟨hge, hle⟩).trans (le_max_left _ _)
    · have hev : rampDeriv =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s (hs : 1 < s)
        exact rampDeriv_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _

private def rampNorm : ℝ := ∫ t in (0 : ℝ)..1, rampDeriv t

private lemma half_le_rampNorm : (1 / 2 : ℝ) ≤ rampNorm := by
  have hcont : Continuous rampDeriv := (rampDeriv_contDiff (n := 0)).continuous
  rw [rampNorm, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have h1 : ∫ t in (0 : ℝ)..(1 / 2), rampDeriv t = 1 / 2 := by
    have hc : ∫ t in (0 : ℝ)..(1 / 2), rampDeriv t = ∫ _ in (0 : ℝ)..(1 / 2), (1 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦
        rampDeriv_of_le_half (by rw [Set.uIcc_of_le (by norm_num)] at ht; exact ht.2)
    rw [hc, intervalIntegral.integral_const]; norm_num
  have h2 : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, rampDeriv t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ rampDeriv_nonneg t
  linarith

private lemma rampNorm_le_one : rampNorm ≤ 1 := by
  have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    ((rampDeriv_contDiff (n := 0)).continuous.intervalIntegrable 0 1)
    ((continuous_const (y := (1 : ℝ))).intervalIntegrable (μ := volume) 0 1)
    fun t _ ↦ rampDeriv_le_one t
  simpa [rampNorm] using hle

private lemma rampNorm_pos : 0 < rampNorm := lt_of_lt_of_le (by norm_num) half_le_rampNorm

private lemma rampNorm_inv_le_two : rampNorm⁻¹ ≤ 2 := by
  rw [inv_le_comm₀ rampNorm_pos (by norm_num)]; simpa using half_le_rampNorm

private def rampProfile (s : ℝ) : ℝ := rampNorm⁻¹ * ∫ t in (0 : ℝ)..s, rampDeriv t

private lemma hasDerivAt_rampProfile (s : ℝ) :
    HasDerivAt rampProfile (rampNorm⁻¹ * rampDeriv s) s := by
  have hcont : Continuous rampDeriv := (rampDeriv_contDiff (n := 0)).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_mul rampNorm⁻¹

private lemma deriv_rampProfile (s : ℝ) : deriv rampProfile s = rampNorm⁻¹ * rampDeriv s :=
  (hasDerivAt_rampProfile s).deriv

private lemma rampProfile_contDiff : ContDiff ℝ 2 rampProfile := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_rampProfile s).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv rampProfile = fun s ↦ rampNorm⁻¹ * rampDeriv s from funext deriv_rampProfile]
  exact contDiff_const.mul (rampDeriv_contDiff (n := 1))

private lemma rampProfile_deriv_nonneg (s : ℝ) : 0 ≤ deriv rampProfile s := by
  rw [deriv_rampProfile]; exact mul_nonneg (inv_nonneg.mpr rampNorm_pos.le) (rampDeriv_nonneg s)

private lemma rampProfile_deriv_le_two (s : ℝ) : deriv rampProfile s ≤ 2 := by
  rw [deriv_rampProfile]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr rampNorm_pos.le) (rampDeriv_le_one s)).trans
    rampNorm_inv_le_two

private lemma rampProfile_monotone : Monotone rampProfile :=
  monotone_of_deriv_nonneg (fun s ↦ (hasDerivAt_rampProfile s).differentiableAt)
    rampProfile_deriv_nonneg

private lemma rampProfile_eq_div_of_le_half {s : ℝ} (hs : s ≤ 1 / 2) :
    rampProfile s = s / rampNorm := by
  have hc : ∫ t in (0 : ℝ)..s, rampDeriv t = ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦
      rampDeriv_of_le_half (ht.2.trans (max_le (by norm_num) hs))
  rw [rampProfile, hc, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    inv_mul_eq_div]

private lemma rampProfile_zero : rampProfile 0 = 0 := by
  rw [rampProfile_eq_div_of_le_half (by norm_num), zero_div]

private lemma rampProfile_eq_one_of_one_le {s : ℝ} (hs : 1 ≤ s) : rampProfile s = 1 := by
  have hcont : Continuous rampDeriv := (rampDeriv_contDiff (n := 0)).continuous
  have hzero : ∫ t in (1 : ℝ)..s, rampDeriv t = 0 := by
    have hc : ∫ t in (1 : ℝ)..s, rampDeriv t = ∫ _ in (1 : ℝ)..s, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦
        rampDeriv_of_one_le (by rw [Set.uIcc_of_le hs] at ht; exact ht.1)
    rw [hc, intervalIntegral.integral_zero]
  rw [rampProfile, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 s), hzero, add_zero]
  exact inv_mul_cancel₀ rampNorm_pos.ne'

private lemma rampProfile_le_one (s : ℝ) : rampProfile s ≤ 1 := by
  rcases le_total s 1 with hle | hge
  · exact (rampProfile_monotone hle).trans_eq (rampProfile_eq_one_of_one_le le_rfl)
  · exact (rampProfile_eq_one_of_one_le hge).le

private lemma abs_rampProfile_sub_le (s₁ s₂ : ℝ) :
    |rampProfile s₁ - rampProfile s₂| ≤ 2 * |s₁ - s₂| := by
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (fun z _ ↦ (hasDerivAt_rampProfile z).differentiableAt)
    (fun z _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (rampProfile_deriv_nonneg z)]
      exact rampProfile_deriv_le_two z)
    convex_univ (Set.mem_univ s₂) (Set.mem_univ s₁)
  simpa [Real.norm_eq_abs] using hmv

private lemma exists_bound_deriv_deriv_rampProfile :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ s : ℝ, |deriv (deriv rampProfile) s| ≤ M₂ := by
  obtain ⟨Mh, hMh_nn, hMh⟩ := exists_bound_deriv_rampDeriv
  refine ⟨2 * Mh, by positivity, fun s ↦ ?_⟩
  rw [show deriv rampProfile = fun z ↦ rampNorm⁻¹ * rampDeriv z from funext deriv_rampProfile,
    deriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr rampNorm_pos)]
  exact mul_le_mul rampNorm_inv_le_two (hMh s) (abs_nonneg _) (by norm_num)

private def rampFn (R : ℝ) (x : ℝ) : ℝ := if x < 0 then rampProfile (-x / R) else 0

private lemma rampFn_eq_max {R : ℝ} (hR : 0 < R) (x : ℝ) :
    rampFn R x = rampProfile (max 0 (-x / R)) := by
  dsimp [rampFn]
  split_ifs with hx
  · rw [max_eq_right (div_nonneg (by linarith) hR.le)]
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le), rampProfile_zero]

private lemma rampFn_continuous {R : ℝ} (hR : 0 < R) : Continuous (rampFn R) := by
  rw [show rampFn R = fun x ↦ rampProfile (max 0 (-x / R)) from funext (rampFn_eq_max hR)]
  exact rampProfile_contDiff.continuous.comp (continuous_const.max (continuous_neg.div_const R))

private lemma rampFn_nonneg {R : ℝ} (hR : 0 < R) (x : ℝ) : 0 ≤ rampFn R x := by
  rw [rampFn_eq_max hR]
  have h0 : rampProfile 0 ≤ rampProfile (max 0 (-x / R)) :=
    rampProfile_monotone (le_max_left 0 (-x / R))
  rwa [rampProfile_zero] at h0

private lemma rampFn_le_one {R : ℝ} (hR : 0 < R) (x : ℝ) : rampFn R x ≤ 1 := by
  rw [rampFn_eq_max hR]; exact rampProfile_le_one _

private lemma rampFn_antitone {R : ℝ} (hR : 0 < R) : Antitone (rampFn R) := fun x y hxy ↦ by
  rw [rampFn_eq_max hR, rampFn_eq_max hR]
  exact rampProfile_monotone (max_le_max_left 0 (div_le_div_of_nonneg_right (by linarith) hR.le))

private lemma rampFn_of_nonneg {R x : ℝ} (hx : 0 ≤ x) : rampFn R x = 0 := by
  simp [rampFn, not_lt.mpr hx]

private lemma rampFn_of_le_neg {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : x ≤ -R) : rampFn R x = 1 := by
  rw [rampFn, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h]
  exact rampProfile_eq_one_of_one_le ((one_le_div hR).mpr (by linarith))

private lemma rampFn_linear {R : ℝ} (hR : 0 < R) {x : ℝ} (hx1 : -R / 2 ≤ x) (hx2 : x ≤ 0) :
    rampFn R x = -x / (rampNorm * R) := by
  rcases eq_or_lt_of_le hx2 with rfl | hlt
  · simp [rampFn]
  · rw [rampFn, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      rampProfile_eq_div_of_le_half ((div_le_iff₀ hR).mpr (by linarith))]
    field_simp [hR.ne', rampNorm_pos.ne']

private lemma rampFn_ge_eighth_of_le {R x : ℝ} (hR : 0 < R) (hx : x ≤ -R / 8) :
    1 / 8 ≤ rampFn R x := by
  have h1 : rampFn R (-R / 8) ≤ rampFn R x := rampFn_antitone hR hx
  have h2 : rampFn R (-R / 8) = 1 / (8 * rampNorm) := by
    rw [rampFn_linear hR (by linarith) (by linarith)]
    field_simp [hR.ne', rampNorm_pos.ne']
  have h3 : (1 / 8 : ℝ) ≤ 1 / (8 * rampNorm) :=
    div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) rampNorm_pos)
      (by linarith [rampNorm_le_one])
  linarith

private lemma abs_rampFn_sub_le {R : ℝ} (hR : 0 < R) (x y : ℝ) :
    |rampFn R x - rampFn R y| ≤ (2 / R) * |x - y| := by
  rw [rampFn_eq_max hR, rampFn_eq_max hR]
  have h1 := abs_rampProfile_sub_le (max 0 (-x / R)) (max 0 (-y / R))
  have hmax : |max (0 : ℝ) (-x / R) - max 0 (-y / R)| ≤ |-x / R - (-y / R)| := by
    rw [abs_le]
    constructor <;> linarith [
      show max (0 : ℝ) (-x / R) ≤ max 0 (-y / R) + |-x / R - (-y / R)| from
        max_le (by linarith [le_max_left (0 : ℝ) (-y / R), abs_nonneg (-x / R - (-y / R))])
          (by linarith [le_max_right (0 : ℝ) (-y / R), le_abs_self (-x / R - (-y / R))]),
      show max (0 : ℝ) (-y / R) ≤ max 0 (-x / R) + |-x / R - (-y / R)| from
        max_le (by linarith [le_max_left (0 : ℝ) (-x / R), abs_nonneg (-x / R - (-y / R))])
          (by linarith [le_max_right (0 : ℝ) (-x / R), neg_le_abs (-x / R - (-y / R))])]
  have hdiv : |-x / R - (-y / R)| = |x - y| / R := by
    rw [show -x / R - (-y / R) = -(x - y) / R by ring, abs_div, abs_neg, abs_of_pos hR]
  linarith [show 2 * (|x - y| / R) = (2 / R) * |x - y| by ring]

private lemma rampFn_eventuallyEq_neg {R x : ℝ} (hx : x < 0) :
    rampFn R =ᶠ[𝓝 x] fun z ↦ rampProfile (-z / R) := by
  filter_upwards [isOpen_Iio.mem_nhds hx] with z (hz : z < 0)
  simp [rampFn, hz]

private lemma rampFn_contDiffOn_neg {R : ℝ} {s : Set ℝ} (hs : ∀ z ∈ s, z < 0) :
    ContDiffOn ℝ 2 (rampFn R) s :=
  (rampProfile_contDiff.comp (contDiff_neg.div_const R)).contDiffOn.congr fun z hz ↦ by
    simp [rampFn, hs z hz]

private lemma rampFn_hasDerivAt_neg {R x : ℝ} (hx : x < 0) :
    HasDerivAt (rampFn R) (-(deriv rampProfile (-x / R)) / R) x := by
  have hinner : HasDerivAt (fun z : ℝ ↦ -z / R) (-1 / R) x := by
    simpa using (hasDerivAt_id x).neg.div_const R
  have hcomp := (hasDerivAt_rampProfile (-x / R)).comp x hinner
  rw [← deriv_rampProfile] at hcomp
  exact (show deriv rampProfile (-x / R) * (-1 / R) = -(deriv rampProfile (-x / R)) / R by ring) ▸
    hcomp.congr_of_eventuallyEq (rampFn_eventuallyEq_neg hx)

private lemma rampFn_deriv_nonpos_of_neg {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : x < 0) :
    deriv (rampFn R) x ≤ 0 := by
  rw [(rampFn_hasDerivAt_neg hx).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rampProfile_deriv_nonneg _)) hR.le

private lemma rampFn_deriv_ge_neg_two_div {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : x < 0) :
    -(2 / R) ≤ deriv (rampFn R) x := by
  rw [(rampFn_hasDerivAt_neg hx).deriv, show -(2 / R) = -2 / R by ring]
  exact div_le_div_of_nonneg_right (neg_le_neg (rampProfile_deriv_le_two _)) hR.le

private lemma rampFn_deriv_linear {R : ℝ} (hR : 0 < R) {x : ℝ} (hx1 : -R / 2 ≤ x) (hx2 : x < 0) :
    deriv (rampFn R) x = -1 / (rampNorm * R) := by
  rw [(rampFn_hasDerivAt_neg hx2).deriv, deriv_rampProfile,
    rampDeriv_of_le_half ((div_le_iff₀ hR).mpr (by linarith))]
  field_simp [hR.ne', rampNorm_pos.ne']

private lemma rampFn_deriv_deriv_neg {R x : ℝ} (hx : x < 0) :
    deriv (deriv (rampFn R)) x = deriv (deriv rampProfile) (-x / R) / R ^ 2 := by
  have hev : deriv (rampFn R) =ᶠ[𝓝 x] fun z ↦ -(deriv rampProfile (-z / R)) / R := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with z (hz : z < 0)
    exact (rampFn_hasDerivAt_neg hz).deriv
  rw [hev.deriv_eq]
  have hd_prof : DifferentiableAt ℝ (deriv rampProfile) (-x / R) := by
    rw [show deriv rampProfile = fun s ↦ rampNorm⁻¹ * rampDeriv s from funext deriv_rampProfile]
    exact ((rampDeriv_contDiff (n := 1)).differentiable (by simp) _).const_mul _
  have hinner : HasDerivAt (fun z : ℝ ↦ -z / R) (-1 / R) x := by
    simpa using (hasDerivAt_id x).neg.div_const R
  have hcomp := ((hd_prof.hasDerivAt.comp x hinner).neg).div_const R
  change deriv (fun z ↦ (-deriv rampProfile ∘ fun z ↦ -z / R) z / R) x = _
  rw [hcomp.deriv]; ring

/-! ### Nonlocal second-difference positivity and uniform far-left smallness -/

private lemma rampFn_secondDiff_nonneg_of_pos {R x y : ℝ} (hR : 0 < R)
    (hx1 : -R / 8 ≤ x) (hx2 : x < 0) (hy : 0 < y) :
    0 ≤ rampFn R (x + y) + rampFn R (x - y) - 2 * rampFn R x := by
  have hx_lin : rampFn R x = -x / (rampNorm * R) := rampFn_linear hR (by linarith) hx2.le
  rcases le_or_gt y (-x) with hy1 | hy1
  · rw [rampFn_linear hR (by linarith) (by linarith),
      rampFn_linear hR (by linarith) (by linarith), hx_lin]
    linarith [show -(x + y) / (rampNorm * R) + -(x - y) / (rampNorm * R) -
      2 * (-x / (rampNorm * R)) = 0 by ring]
  · rcases le_or_gt y (R / 4) with hy2 | hy2
    · rw [rampFn_of_nonneg (by linarith),
        rampFn_linear hR (by linarith) (by linarith), hx_lin,
        show 0 + -(x - y) / (rampNorm * R) - 2 * (-x / (rampNorm * R)) =
          (y + x) / (rampNorm * R) by ring]
      exact div_nonneg (by linarith) (mul_nonneg rampNorm_pos.le hR.le)
    · have hxp : 0 ≤ rampFn R (x + y) := rampFn_nonneg hR (x + y)
      have hxm : 1 / (4 * rampNorm) ≤ rampFn R (x - y) := by
        have h1 : rampFn R (-R / 4) ≤ rampFn R (x - y) := rampFn_antitone hR (by linarith)
        have h2 : rampFn R (-R / 4) = 1 / (4 * rampNorm) := by
          rw [rampFn_linear hR (by linarith) (by linarith)]
          field_simp [hR.ne', rampNorm_pos.ne']
        linarith
      have h2x : 2 * rampFn R x ≤ 1 / (4 * rampNorm) := by
        rw [hx_lin]
        have hle : -x / (rampNorm * R) ≤ (R / 8) / (rampNorm * R) :=
          div_le_div_of_nonneg_right (by linarith) (mul_nonneg rampNorm_pos.le hR.le)
        have heq : 2 * ((R / 8) / (rampNorm * R)) = 1 / (4 * rampNorm) := by
          field_simp [hR.ne', rampNorm_pos.ne']; ring
        linarith
      linarith

private lemma rampFn_secondDiff_nonneg {R x : ℝ} (hR : 0 < R)
    (hx1 : -R / 8 ≤ x) (hx2 : x < 0) (y : ℝ) :
    0 ≤ rampFn R (x + y) + rampFn R (x - y) - 2 * rampFn R x := by
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · have h := rampFn_secondDiff_nonneg_of_pos hR hx1 hx2 (neg_pos.mpr hneg)
    rw [sub_neg_eq_add, ← sub_eq_add_neg] at h; linarith
  · simp [show rampFn R x + rampFn R x - 2 * rampFn R x = 0 by ring]
  · exact rampFn_secondDiff_nonneg_of_pos hR hx1 hx2 hpos

private lemma rampFn_secondDiff_eq_of_Ioc {R x y : ℝ} (hR : 0 < R)
    (hx1 : -R / 8 ≤ x) (hx2 : x < 0) (hy1 : -x < y) (hy2 : y ≤ R / 4) :
    rampFn R (x + y) + rampFn R (x - y) - 2 * rampFn R x = (y + x) / (rampNorm * R) := by
  rw [rampFn_of_nonneg (by linarith), rampFn_linear hR (by linarith) (by linarith),
    rampFn_linear hR (by linarith) hx2.le]
  ring

private lemma nonlocalOuterOp_eq_half_secondDiff {J u : ℝ → ℝ} {r x : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hr : 0 < r)
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∃ M, ∀ y, |u y| ≤ M) :
    nonlocalOuterOp J r u x =
      (1 / 2) * ∫ y in {y : ℝ | r ≤ |y|}, (u (x + y) + u (x - y) - 2 * u x) * J y := by
  have hint_m : IntegrableOn (fun y ↦ (u (x - y) - u x) * J y) {y : ℝ | r ≤ |y|} volume :=
    hJ.integrableOn_outer_diff x hr hu_meas hu_bdd
  have hpre : Neg.neg ⁻¹' {y : ℝ | r ≤ |y|} = {y : ℝ | r ≤ |y|} := by ext y; simp [abs_neg]
  have hint_p : IntegrableOn (fun y ↦ (u (x + y) - u x) * J y) {y : ℝ | r ≤ |y|} volume := by
    have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hint_m
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun y _ ↦ by dsimp; rw [sub_neg_eq_add, hJ.symm y])
      (measurableSet_le_abs r)
  have hadd := integral_add hint_p hint_m
  have heq : (fun y ↦ (u (x + y) - u x) * J y + (u (x - y) - u x) * J y) =
      fun y ↦ (u (x + y) + u (x - y) - 2 * u x) * J y := by ext y; ring
  rw [heq, nonlocalOuterOp_eq_add_symm hJ.symm r u x] at hadd
  rw [nonlocalOuterOp_def] at hadd ⊢; linarith

private lemma nonlocalPVOp_rampFn_nonneg {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J)
    {R x : ℝ} (hR : 0 < R) (hx1 : -R / 8 ≤ x) (hx2 : x < 0) :
    0 ≤ nonlocalPVOp J (rampFn R) x := by
  have hbdd : ∃ M, ∀ y, |rampFn R y| ≤ M :=
    ⟨1, fun y ↦ by rw [abs_of_nonneg (rampFn_nonneg hR y)]; exact rampFn_le_one hR y⟩
  rw [nonlocalPVOp_def, nonlocalInnerOp_def,
    nonlocalOuterOp_eq_half_secondDiff hJ zero_lt_one
      (rampFn_continuous hR).aestronglyMeasurable hbdd]
  refine add_nonneg ?_ ?_ <;>
    exact mul_nonneg (by norm_num) (integral_nonneg fun y ↦
      mul_nonneg (rampFn_secondDiff_nonneg hR hx1 hx2 y) (hJ.nonneg y))

private lemma nonlocalPVOp_rampFn_ge_of_Ioo {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J)
    {a b_J R x : ℝ} (ha : 0 < a) (hab : a < b_J) (hbR : b_J < R / 4)
    (hx1 : -a / 2 ≤ x) (hx2 : x < 0) :
    (a / (2 * rampNorm * R)) * (∫ y in Set.Ioo a b_J, J y) ≤ nonlocalPVOp J (rampFn R) x := by
  have hR : 0 < R := by linarith
  have hx8 : -R / 8 ≤ x := by linarith
  have hbdd : ∃ M, ∀ y, |rampFn R y| ≤ M :=
    ⟨1, fun y ↦ by rw [abs_of_nonneg (rampFn_nonneg hR y)]; exact rampFn_le_one hR y⟩
  have hc2 : ContDiffOn ℝ 2 (rampFn R) (Set.Icc (x - (-x / 2)) (x + (-x / 2))) :=
    rampFn_contDiffOn_neg fun z hz ↦ by linarith [hz.2]
  rw [hJ.nonlocalPVOp_eq_add_scale ha (by linarith : 0 < -x / 2)
    (rampFn_continuous hR).aestronglyMeasurable hbdd hc2]
  have hin_nn : 0 ≤ nonlocalInnerOp J a (rampFn R) x := by
    rw [nonlocalInnerOp_def]
    exact mul_nonneg (by norm_num) (integral_nonneg fun y ↦
      mul_nonneg (rampFn_secondDiff_nonneg hR hx8 hx2 y) (hJ.nonneg y))
  let F : ℝ → ℝ := fun y ↦ (rampFn R (x + y) + rampFn R (x - y) - 2 * rampFn R x) * J y
  have hF_nn : ∀ y, 0 ≤ F y := fun y ↦
    mul_nonneg (rampFn_secondDiff_nonneg hR hx8 hx2 y) (hJ.nonneg y)
  have hF_even : ∀ y, F (-y) = F y := fun y ↦ by
    dsimp [F]; rw [sub_neg_eq_add, ← sub_eq_add_neg, hJ.symm y]; ring
  have hF_int : IntegrableOn F {y : ℝ | a ≤ |y|} volume := by
    refine ((hJ.integrableOn_outer_of_pos ha).const_mul 4).mono'
      (((((rampFn_continuous hR).comp (continuous_const.add continuous_id)).add
        ((rampFn_continuous hR).comp (continuous_const.sub continuous_id))).sub
        continuous_const).aestronglyMeasurable.mul hJ.aestronglyMeasurable).restrict ?_
    rw [ae_restrict_iff' (measurableSet_le_abs a)]
    refine Eventually.of_forall fun y _ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn y)]
    have hle : rampFn R (x + y) + rampFn R (x - y) - 2 * rampFn R x ≤ 4 := by
      linarith [rampFn_le_one hR (x + y), rampFn_le_one hR (x - y), rampFn_nonneg hR x]
    dsimp [F]; nlinarith [hJ.nonneg y]
  have hsub_pos : Set.Ioo a b_J ⊆ {y : ℝ | a ≤ |y|} := fun y hy ↦ by
    change a ≤ |y|; rw [abs_of_pos (lt_trans ha hy.1)]; exact hy.1.le
  have hsub_neg : Set.Ioo (-b_J) (-a) ⊆ {y : ℝ | a ≤ |y|} := fun y hy ↦ by
    change a ≤ |y|; rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]
  have hdisj : Disjoint (Set.Ioo (-b_J) (-a)) (Set.Ioo a b_J) :=
    Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]
  have hsym_Ioo : ∫ y in Set.Ioo (-b_J) (-a), F y = ∫ y in Set.Ioo a b_J, F y := by
    have hpre : Neg.neg ⁻¹' Set.Ioo a b_J = Set.Ioo (-b_J) (-a) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have h1 := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding F (Set.Ioo a b_J)
    rw [hpre] at h1; rw [← h1]
    exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ (hF_even y).symm
  have hout_ge : ∫ y in Set.Ioo a b_J, F y ≤ nonlocalOuterOp J a (rampFn R) x := by
    rw [nonlocalOuterOp_eq_half_secondDiff hJ ha (rampFn_continuous hR).aestronglyMeasurable hbdd]
    have hmono := setIntegral_mono_set hF_int (Eventually.of_forall hF_nn)
      (Eventually.of_forall (Set.union_subset hsub_neg hsub_pos))
    rw [setIntegral_union hdisj measurableSet_Ioo (hF_int.mono_set hsub_neg)
      (hF_int.mono_set hsub_pos), hsym_Ioo] at hmono
    linarith
  have hJ_int : IntegrableOn J (Set.Ioo a b_J) volume :=
    (hJ.integrableOn_Ioi_of_pos ha).mono_set fun _ hy ↦ hy.1
  have hF_ge_const : (a / (2 * rampNorm * R)) * (∫ y in Set.Ioo a b_J, J y) ≤
      ∫ y in Set.Ioo a b_J, F y := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hJ_int.const_mul _) (hF_int.mono_set hsub_pos)
      measurableSet_Ioo fun y hy ↦ ?_
    dsimp [F]
    rw [rampFn_secondDiff_eq_of_Ioc hR hx8 hx2 (by linarith [hy.1]) (by linarith [hy.2])]
    have hc : a / (2 * rampNorm * R) ≤ (y + x) / (rampNorm * R) := by
      rw [show a / (2 * rampNorm * R) = (a / 2) / (rampNorm * R) by ring]
      exact div_le_div_of_nonneg_right (by linarith [hy.1]) (mul_nonneg rampNorm_pos.le hR.le)
    exact mul_le_mul_of_nonneg_right hc (hJ.nonneg y)
  linarith

private lemma exists_tail_threshold {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J)
    {ε R₀ : ℝ} (hε : 0 < ε) (hR₀ : 1 ≤ R₀) :
    ∃ R : ℝ, R₀ ≤ R ∧ ∫ y in {y : ℝ | R ≤ |y|}, J y ≤ ε := by
  let S : ℕ → Set ℝ := fun m ↦ {y : ℝ | R₀ + m ≤ |y|}
  have hmeasS : ∀ m, MeasurableSet (S m) := fun m ↦ measurableSet_le_abs (R₀ + m)
  have hsub : ∀ m, S m ⊆ {y : ℝ | 1 ≤ |y|} := fun m y (hy : R₀ + m ≤ |y|) ↦ by
    change 1 ≤ |y|; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have htend : Tendsto (fun m : ℕ ↦ ∫ y in S m, J y) atTop (𝓝 0) := by
    have heq : (fun m : ℕ ↦ ∫ y in S m, J y) =
        fun m : ℕ ↦ ∫ y in {y : ℝ | 1 ≤ |y|}, (S m).indicator J y := by
      ext m; rw [setIntegral_indicator (hmeasS m), Set.inter_eq_right.mpr (hsub m)]
    rw [heq, show (0 : ℝ) = ∫ _ in {y : ℝ | 1 ≤ |y|}, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ J y)
      (fun m ↦ hJ.aestronglyMeasurable.restrict.indicator (hmeasS m))
      hJ.integrableOn_outer (fun m ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ ?_)
    · rw [Real.norm_eq_abs]
      by_cases hy : y ∈ S m <;> simp [hy, abs_of_nonneg (hJ.nonneg y), hJ.nonneg y]
    · obtain ⟨m₀, hm₀⟩ := exists_nat_gt (|y| - R₀)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have hnot : y ∉ S m := by
        dsimp [S]; push Not; linarith [show (m₀ : ℝ) ≤ m from Nat.cast_le.mpr hm]
      simp [hnot]
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨R₀ + m, by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)], ?_⟩
  have hm0 := hm m le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun y ↦ hJ.nonneg y)] at hm0
  exact hm0.le

private lemma exists_rampFn_pvOp_small {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J)
    {ε R₀ : ℝ} (hε : 0 < ε) (hR₀ : 16 ≤ R₀) :
    ∃ R : ℝ, R₀ ≤ R ∧ ∀ x < -R / 8, |nonlocalPVOp J (rampFn R) x| ≤ ε := by
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_bound_deriv_deriv_rampProfile
  let C₁ : ℝ := ∫ y in Set.Icc (-1) 1, y ^ 2 * J y
  let C₂ : ℝ := ∫ y in {y : ℝ | 1 ≤ |y|}, J y
  have hC₁_nn : 0 ≤ C₁ := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg y) (hJ.nonneg y)
  have hC₂_nn : 0 ≤ C₂ := integral_nonneg fun y ↦ hJ.nonneg y
  obtain ⟨Rtail, hRtail_ge, hRtail⟩ := exists_tail_threshold hJ (by positivity : 0 < ε / 3) le_rfl
  let A₁ : ℝ := 3 * M₂ * C₁ / ε + 1
  let A₂ : ℝ := (6 * C₂ / ε) ^ 2 + 1
  let R : ℝ := max (max R₀ (Rtail ^ 2)) (max A₁ A₂)
  have hR_ge_R₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_ge_16 : 16 ≤ R := hR₀.trans hR_ge_R₀
  have hR_pos : 0 < R := by linarith
  have hsqrt_pos : 0 < √R := Real.sqrt_pos.mpr hR_pos
  have hsqrt_ge_one : 1 ≤ √R := (Real.le_sqrt zero_le_one hR_pos.le).mpr (by linarith)
  have hRtail_le_sqrt : Rtail ≤ √R := by
    rw [Real.le_sqrt (by linarith) hR_pos.le]
    exact (le_max_right R₀ (Rtail ^ 2)).trans (le_max_left _ _)
  have hR_ge_A₁ : A₁ ≤ R := (le_max_left A₁ A₂).trans (le_max_right _ _)
  have hR_ge_A₂ : A₂ ≤ R := (le_max_right A₁ A₂).trans (le_max_right _ _)
  refine ⟨R, hR_ge_R₀, fun x hx ↦ ?_⟩
  have hbdd : ∃ M, ∀ y, |rampFn R y| ≤ M :=
    ⟨1, fun y ↦ by rw [abs_of_nonneg (rampFn_nonneg hR_pos y)]; exact rampFn_le_one hR_pos y⟩
  have hin : |nonlocalInnerOp J 1 (rampFn R) x| ≤ ε / 3 := by
    have hc2 : ContDiffOn ℝ 2 (rampFn R) (Set.Icc (x - 1) (x + 1)) :=
      rampFn_contDiffOn_neg fun z hz ↦ by linarith [hz.2]
    have hbd2 : ∀ z ∈ Set.Ioo (x - 1) (x + 1), |deriv (deriv (rampFn R)) z| ≤ M₂ / R ^ 2 := by
      intro z hz
      rw [rampFn_deriv_deriv_neg (by linarith [hz.2]), abs_div,
        abs_of_pos (sq_pos_of_pos hR_pos)]
      exact div_le_div_of_nonneg_right (hM₂ _) (sq_nonneg R)
    have h1 := hJ.abs_nonlocalInnerOp_le (r := 1) x zero_lt_one hc2 hbd2
    have hR_ge_in : 3 * M₂ * C₁ / ε ≤ R := by dsimp [A₁] at hR_ge_A₁; linarith
    have hR_le_sq : R ≤ R ^ 2 := by nlinarith
    have hterm : (M₂ / R ^ 2 / 2) * C₁ ≤ ε / 3 := by
      have hmul : 3 * (M₂ * C₁) ≤ ε * R := by
        have := (div_le_iff₀ hε).mp hR_ge_in; linarith
      have h2 : M₂ * C₁ / (2 * R ^ 2) ≤ ε / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_nonneg hM₂_nn hC₁_nn]
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h2
    exact h1.trans hterm
  have hout : |nonlocalOuterOp J 1 (rampFn R) x| ≤ 2 * ε / 3 := by
    let S₁ : Set ℝ := {y : ℝ | 1 ≤ |y|} ∩ {y : ℝ | |y| < √R}
    let S₂ : Set ℝ := {y : ℝ | √R ≤ |y|}
    have hmeas1 : MeasurableSet S₁ :=
      (measurableSet_le_abs 1).inter (measurableSet_lt continuous_abs.measurable measurable_const)
    have hmeas2 : MeasurableSet S₂ := measurableSet_le_abs √R
    have hunion : {y : ℝ | 1 ≤ |y|} = S₁ ∪ S₂ := by
      ext y; simp only [S₁, S₂, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      exact ⟨fun h ↦ (lt_or_ge |y| √R).imp (fun hlt ↦ ⟨h, hlt⟩) id,
        fun h ↦ h.elim And.left (le_trans hsqrt_ge_one)⟩
    have hdisj : Disjoint S₁ S₂ :=
      Set.disjoint_iff.mpr fun y ⟨⟨_, (h1 : |y| < √R)⟩, (h2 : √R ≤ |y|)⟩ ↦ not_lt_of_ge h2 h1
    have hout_int := hJ.integrableOn_outer_diff x zero_lt_one
      (rampFn_continuous hR_pos).aestronglyMeasurable hbdd
    have hsplit : nonlocalOuterOp J 1 (rampFn R) x =
        (∫ y in S₁, (rampFn R (x - y) - rampFn R x) * J y) +
          ∫ y in S₂, (rampFn R (x - y) - rampFn R x) * J y := by
      rw [nonlocalOuterOp_def, hunion]
      exact setIntegral_union hdisj hmeas2
        (hout_int.mono_set (hunion ▸ Set.subset_union_left))
        (hout_int.mono_set (hunion ▸ Set.subset_union_right))
    have hI1 : |∫ y in S₁, (rampFn R (x - y) - rampFn R x) * J y| ≤ ε / 3 := by
      have hint1 := hout_int.mono_set (hunion ▸ Set.subset_union_left)
      have hJ1 : IntegrableOn J S₁ volume := hJ.integrableOn_outer.mono_set Set.inter_subset_left
      have h1 : |∫ y in S₁, (rampFn R (x - y) - rampFn R x) * J y| ≤
          (2 / √R) * ∫ y in S₁, J y := by
        rw [← Real.norm_eq_abs, ← integral_const_mul]
        refine (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on hint1.norm (hJ1.const_mul (2 / √R)) hmeas1 fun y hy ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
        have hlip : |rampFn R (x - y) - rampFn R x| ≤ 2 / √R := by
          have h := abs_rampFn_sub_le hR_pos (x - y) x
          rw [sub_sub_cancel_left, abs_neg] at h
          calc |rampFn R (x - y) - rampFn R x|
            _ ≤ (2 / R) * |y| := h
            _ ≤ (2 / R) * √R := mul_le_mul_of_nonneg_left hy.2.le (by positivity)
            _ = 2 / √R := by
                have hsq : √R * √R = R := Real.mul_self_sqrt hR_pos.le
                field_simp [hR_pos.ne', hsqrt_pos.ne']; linarith
        exact mul_le_mul_of_nonneg_right hlip (hJ.nonneg y)
      have hmono : ∫ y in S₁, J y ≤ C₂ :=
        setIntegral_mono_set hJ.integrableOn_outer (Eventually.of_forall hJ.nonneg)
          (Eventually.of_forall Set.inter_subset_left)
      have hsqrt_ge_mid : 6 * C₂ / ε ≤ √R := by
        rw [Real.le_sqrt (by positivity) hR_pos.le]; dsimp [A₂] at hR_ge_A₂; linarith
      have h2 : (2 / √R) * C₂ ≤ ε / 3 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hsqrt_pos (by norm_num)]
        have := (div_le_iff₀ hε).mp hsqrt_ge_mid; linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left hmono (by positivity)).trans h2)
    have hI2 : |∫ y in S₂, (rampFn R (x - y) - rampFn R x) * J y| ≤ ε / 3 := by
      have hint2 := hout_int.mono_set (hunion ▸ Set.subset_union_right)
      have hJ2 : IntegrableOn J S₂ volume :=
        hJ.integrableOn_outer.mono_set (hunion ▸ Set.subset_union_right)
      have h1 : |∫ y in S₂, (rampFn R (x - y) - rampFn R x) * J y| ≤ ∫ y in S₂, J y := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on hint2.norm hJ2 hmeas2 fun y _ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
        have hdiff : |rampFn R (x - y) - rampFn R x| ≤ 1 := by
          rw [abs_le]
          constructor <;>
            linarith [rampFn_nonneg hR_pos (x - y), rampFn_le_one hR_pos (x - y),
              rampFn_nonneg hR_pos x, rampFn_le_one hR_pos x]
        exact mul_le_of_le_one_left (hJ.nonneg y) hdiff
      have hsub_tail : S₂ ⊆ {y : ℝ | Rtail ≤ |y|} := fun y hy ↦ hRtail_le_sqrt.trans hy
      have hmono : ∫ y in S₂, J y ≤ ∫ y in {y : ℝ | Rtail ≤ |y|}, J y :=
        setIntegral_mono_set (hJ.integrableOn_outer_of_pos (by linarith))
          (Eventually.of_forall hJ.nonneg) (Eventually.of_forall hsub_tail)
      exact h1.trans (hmono.trans hRtail)
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  rw [nonlocalPVOp_def]
  exact (abs_add_le _ _).trans (by linarith)

/-! ### Private reaction and parabolic-domain helpers -/

private lemma exists_pos_lower_bound_on_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 1)) (hf_pos : ∀ s ∈ Set.Ioo 0 1, 0 < f s)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ m > 0, ∀ s ∈ Set.Icc a b, m ≤ f s := by
  have hsub : Set.Icc a b ⊆ Set.Icc 0 1 := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hab) (hcont.mono hsub)
  exact ⟨f s₀, hf_pos s₀ ⟨lt_of_lt_of_le ha hs₀_mem.1, lt_of_le_of_lt hs₀_mem.2 hb⟩,
    fun s hs ↦ hs₀_min hs⟩

private lemma reactionExt_nonneg_of_monostable {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf_pos : ∀ s ∈ Set.Ioo 0 1, 0 < f s) (s : ℝ) :
    0 ≤ reactionExt f s := by
  refine reactionExt_nonneg (fun r hr ↦ ?_) s
  rcases eq_or_lt_of_le hr.1 with rfl | h0
  · rw [hf0]
  · rcases eq_or_lt_of_le hr.2 with rfl | h1
    · rw [hf1]
    · exact (hf_pos r ⟨h0, h1⟩).le

private lemma isClosed_sdiff_halfline_domain (T b c : ℝ) :
    IsClosed ((Set.Icc 0 T ×ˢ Set.univ) \
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 T ∧ p.2 < b + c * p.1}) := by
  have heq : (Set.Icc 0 T ×ˢ (Set.univ : Set ℝ)) \
        {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 T ∧ p.2 < b + c * p.1} =
      (Set.Icc 0 T ×ˢ Set.univ) ∩
        (({(0 : ℝ)} ×ˢ Set.univ) ∪ {p : ℝ × ℝ | b + c * p.1 ≤ p.2}) := by
    ext ⟨t, x⟩
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true,
      Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨ht0, htT⟩, hnot⟩
      refine ⟨⟨ht0, htT⟩, ?_⟩
      rcases eq_or_lt_of_le ht0 with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr (not_lt.mp fun hlt ↦ hnot ⟨⟨hpos, htT⟩, hlt⟩)
    · rintro ⟨⟨ht0, htT⟩, h0 | hge⟩
      · subst h0; exact ⟨⟨ht0, htT⟩, fun h ↦ lt_irrefl 0 h.1.1⟩
      · exact ⟨⟨ht0, htT⟩, fun h ↦ not_lt_of_ge hge h.2⟩
  rw [heq]
  exact (isClosed_Icc.prod isClosed_univ).inter
    ((isClosed_singleton.prod isClosed_univ).union
      (isClosed_le (continuous_const.add (continuous_const.mul continuous_fst)) continuous_snd))

/-! ### Step 1: Leftward-drifting amplitude boost -/

/-- Leftward-drifting amplitude boost: for any symmetric nonnegative Lévy kernel $J$, monostable
reaction $f$ Lipschitz on $[0, 1]$ with $f(0) = f(1) = 0$ and $f > 0$ on $(0, 1)$, and global
viscosity solution $u$ with $u_0(\mathbb{R}) \subseteq [0, 1]$ and $u_0(x) \ge \eta > 0$ for all
$x \le b$, any target level $\lambda' \in (\eta, 1)$ is attained on some left half-line
$(-\infty, b_1]$ at some finite time $T \ge 0$. -/
theorem exists_halfline_boost {J f u₀ : ℝ → ℝ} {Lf : ℝ≥0} {u : ℝ → ℝ → ℝ}
    {η b lam' : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf_pos : ∀ s ∈ Set.Ioo 0 1, 0 < f s)
    (hu : IsGlobalNonlocalViscositySol J f u₀ u)
    (hinit : ∀ x, u₀ x ∈ Set.Icc 0 1)
    (hη : 0 < η) (hb : ∀ x ≤ b, η ≤ u₀ x) (hlam' : lam' ∈ Set.Ioo η 1) :
    ∃ T ≥ 0, ∃ b₁ : ℝ, ∀ x ≤ b₁, lam' ≤ u T x := by
  obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_on_Icc hLf.continuousOn hf_pos
    (by positivity : 0 < η / 8) (by linarith [hlam'.1]) hlam'.2
  obtain ⟨R, hR16, hR_small⟩ := exists_rampFn_pvOp_small hJ (by positivity : 0 < m / 2) le_rfl
  have hR_pos : 0 < R := by linarith
  let δ : ℝ := min (m / 2) (8 * η / R)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let T : ℝ := (lam' - η) / δ
  have hT_pos : 0 < T := div_pos (sub_pos.mpr hlam'.1) hδ_pos
  have hT_amp : η + δ * T = lam' := by dsimp [T]; field_simp [hδ_pos.ne']; ring
  let v : ℝ → ℝ → ℝ := fun t x ↦ (η + δ * t) * rampFn R (x - b + t)
  let Ω : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 T ∧ p.2 < b + (-1) * p.1}
  have hΩ_sub : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ := fun p hp ↦ ⟨hp.1, trivial⟩
  have hv_cont : Continuous (Function.uncurry v) :=
    (continuous_const.add (continuous_const.mul continuous_fst)).mul
      ((rampFn_continuous hR_pos).comp
        ((continuous_snd.sub continuous_const).add continuous_fst))
  have hv_subsol : IsNonlocalViscositySubsolOn J f T Ω v := by
    refine isNonlocalViscositySubsolOn_of_classical hJ hΩ_sub
      hv_cont.continuousOn.upperSemicontinuousOn
      ⟨1, fun t ht x ↦ ?_⟩
      (fun t _ ↦ (hv_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun t₀ x₀ hmem ↦ ?_) (fun t₀ x₀ hmem ↦ ?_) (fun t₀ x₀ hmem ↦ ?_)
    · have hamp_nn : 0 ≤ η + δ * t := by nlinarith [ht.1]
      have hamp_le : η + δ * t ≤ 1 := by
        have h1 : η + δ * t ≤ η + δ * T := by nlinarith [ht.2]
        linarith [hT_amp, hlam'.2]
      rw [abs_of_nonneg (mul_nonneg hamp_nn (rampFn_nonneg hR_pos _))]
      exact (mul_le_of_le_one_right hamp_nn (rampFn_le_one hR_pos _)).trans hamp_le
    · have hs₀ : x₀ - b + t₀ < 0 := by linarith [hmem.2]
      have h1 : HasDerivAt (fun s : ℝ ↦ η + δ * s) δ t₀ := by
        simpa using ((hasDerivAt_id t₀).const_mul δ).const_add η
      have h2 := (rampFn_hasDerivAt_neg (R := R) hs₀).comp t₀
        ((hasDerivAt_id t₀).const_add (x₀ - b))
      exact (h1.mul h2).differentiableAt
    · have hs₀ : x₀ - b + t₀ < 0 := by linarith [hmem.2]
      refine ⟨-(x₀ - b + t₀) / 2, by linarith, contDiffOn_const.mul ?_⟩
      exact (rampFn_contDiffOn_neg (R := R) (s := Set.Iio 0) fun _ hz ↦ hz).comp
        ((contDiff_id.sub contDiff_const).add contDiff_const).contDiffOn
        fun x hx ↦ by change x - b + t₀ < 0; linarith [hx.2]
    · have ht₀ : t₀ ∈ Set.Ioc 0 T := hmem.1
      let s₀ : ℝ := x₀ - b + t₀
      have hs₀ : s₀ < 0 := by dsimp [s₀]; linarith [hmem.2]
      have hamp_ge : η ≤ η + δ * t₀ := by nlinarith [ht₀.1]
      have hamp_le : η + δ * t₀ ≤ lam' := by
        have h1 : η + δ * t₀ ≤ η + δ * T := by nlinarith [ht₀.2]
        linarith [hT_amp]
      have hdt : deriv (fun s ↦ v s x₀) t₀ =
          δ * rampFn R s₀ + (η + δ * t₀) * deriv (rampFn R) s₀ := by
        have h1 : HasDerivAt (fun s : ℝ ↦ η + δ * s) δ t₀ := by
          simpa using ((hasDerivAt_id t₀).const_mul δ).const_add η
        have h2 : HasDerivAt (fun s : ℝ ↦ rampFn R (x₀ - b + s)) (deriv (rampFn R) s₀) t₀ := by
          have hd := (rampFn_hasDerivAt_neg (R := R) hs₀).comp t₀
            ((hasDerivAt_id t₀).const_add (x₀ - b))
          rw [← (rampFn_hasDerivAt_neg (R := R) hs₀).deriv, mul_one] at hd
          exact hd
        exact (h1.mul h2).deriv
      have hpv : nonlocalPVOp J (v t₀) x₀ = (η + δ * t₀) * nonlocalPVOp J (rampFn R) s₀ := by
        have heq : v t₀ = (η + δ * t₀) • fun z ↦ rampFn R (z + (t₀ - b)) := by
          ext z; dsimp [v]; ring_nf
        rw [heq, nonlocalPVOp_smul, nonlocalPVOp_translate]
        congr 2; dsimp [s₀]; ring
      rw [hdt, hpv]
      rcases le_or_gt (-R / 8) s₀ with hnear | hfar
      · have hval_le : rampFn R s₀ ≤ 1 / (8 * rampNorm) := by
          rw [rampFn_linear hR_pos (by linarith) hs₀.le]
          have h1 : -s₀ / (rampNorm * R) ≤ (R / 8) / (rampNorm * R) :=
            div_le_div_of_nonneg_right (by linarith) (mul_nonneg rampNorm_pos.le hR_pos.le)
          have h2 : (R / 8) / (rampNorm * R) = 1 / (8 * rampNorm) := by
            field_simp [hR_pos.ne', rampNorm_pos.ne']
          linarith
        have hdt_le : δ * rampFn R s₀ + (η + δ * t₀) * deriv (rampFn R) s₀ ≤ 0 := by
          rw [rampFn_deriv_linear hR_pos (by linarith) hs₀]
          have h1 : δ * rampFn R s₀ ≤ (8 * η / R) * (1 / (8 * rampNorm)) :=
            mul_le_mul (min_le_right _ _) hval_le (rampFn_nonneg hR_pos s₀) (by positivity)
          have h2 : (8 * η / R) * (1 / (8 * rampNorm)) = η / (rampNorm * R) := by
            field_simp [hR_pos.ne', rampNorm_pos.ne']
          have h3 : (η + δ * t₀) * (-1 / (rampNorm * R)) ≤ -(η / (rampNorm * R)) := by
            rw [show -(η / (rampNorm * R)) = η * (-1 / (rampNorm * R)) by ring]
            exact mul_le_mul_of_nonpos_right hamp_ge
              (div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg rampNorm_pos.le hR_pos.le))
          linarith
        have hpv_nn : 0 ≤ (η + δ * t₀) * nonlocalPVOp J (rampFn R) s₀ :=
          mul_nonneg (by linarith) (nonlocalPVOp_rampFn_nonneg hJ hR_pos hnear hs₀)
        linarith [reactionExt_nonneg_of_monostable hf0 hf1 hf_pos (v t₀ x₀)]
      · have hramp_ge : 1 / 8 ≤ rampFn R s₀ := rampFn_ge_eighth_of_le hR_pos hfar.le
        have hv_mem : v t₀ x₀ ∈ Set.Icc (η / 8) lam' :=
          ⟨by dsimp [v]; nlinarith,
            (mul_le_of_le_one_right (by linarith) (rampFn_le_one hR_pos s₀)).trans hamp_le⟩
        have hreac_ge : m ≤ reactionExt f (v t₀ x₀) := by
          rw [reactionExt_of_mem_Icc f ⟨by linarith [hv_mem.1], hv_mem.2.trans hlam'.2.le⟩]
          exact hm _ hv_mem
        have hdt_le : δ * rampFn R s₀ + (η + δ * t₀) * deriv (rampFn R) s₀ ≤ m / 2 := by
          have h1 : δ * rampFn R s₀ ≤ δ :=
            mul_le_of_le_one_right hδ_pos.le (rampFn_le_one hR_pos s₀)
          have h2 : (η + δ * t₀) * deriv (rampFn R) s₀ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (rampFn_deriv_nonpos_of_neg hR_pos hs₀)
          linarith [min_le_left (m / 2) (8 * η / R)]
        have hpv_ge : -(m / 2) ≤ (η + δ * t₀) * nonlocalPVOp J (rampFn R) s₀ := by
          have h1 : -(m / 2) ≤ nonlocalPVOp J (rampFn R) s₀ := neg_le_of_abs_le (hR_small s₀ hfar)
          have h2 : -((η + δ * t₀) * (m / 2)) ≤ (η + δ * t₀) * nonlocalPVOp J (rampFn R) s₀ := by
            nlinarith
          have h3 : (η + δ * t₀) * (m / 2) ≤ m / 2 :=
            mul_le_of_le_one_left (by positivity) (hamp_le.trans hlam'.2.le)
          linarith
        linarith
  have hu_nn : ∀ t ≥ 0, ∀ x, 0 ≤ u t x := fun t ht x ↦
    (hu.mem_Icc_zero_one hJ hLf hf0 hf1 hinit t ht x).1
  have hcomp_le := hu.ge_of_subsol_on hJ hLf hT_pos hΩ_sub
    (isClosed_sdiff_halfline_domain T b (-1)) hv_subsol
    (fun x ↦ by
      dsimp [v]; rw [mul_zero, add_zero, add_zero]
      rcases le_or_gt x b with hle | hgt
      · exact (mul_le_of_le_one_right hη.le (rampFn_le_one hR_pos _)).trans (hb x hle)
      · rw [rampFn_of_nonneg (by linarith), mul_zero]; exact (hinit x).1)
    (fun t ht x hnot ↦ by
      have hge : b - t ≤ x := by
        by_contra hlt; push Not at hlt; exact hnot ⟨ht, by linarith⟩
      dsimp [v]; rw [rampFn_of_nonneg (by linarith), mul_zero]
      exact hu_nn t ht.1.le x)
  refine ⟨T, hT_pos.le, b - T - R, fun x hx ↦ ?_⟩
  have hle := hcomp_le T ⟨hT_pos.le, le_rfl⟩ x
  dsimp [v] at hle
  rw [hT_amp, rampFn_of_le_neg hR_pos (by linarith), mul_one] at hle
  exact hle

/-! ### Step 2: Uniform positive spreading speed, invasion, and traveling-wave speed bound -/

/-- Uniform positive spreading speed for half-line lower bounds: for any nontrivial symmetric
nonnegative Lévy kernel $J$, monostable reaction $f$ Lipschitz on $[0, 1]$ with $f(0) = f(1) = 0$
and $f > 0$ on $(0, 1)$, and any level $\lambda' \in (0, 1)$, there exist $c_0 > 0$ and $R > 0$
depending only on $J, f, \lambda'$ such that every global viscosity solution with
$u_0(\mathbb{R}) \subseteq [0, 1]$ and $u_0(x) \ge \lambda'$ on $(-\infty, b_1]$ satisfies
$u(t, x) \ge \lambda'$ for all $t \ge 0$ and $x \le b_1 + c_0 t - R$. -/
theorem exists_uniform_spreading_speed {J f : ℝ → ℝ} {Lf : ℝ≥0} {lam' : ℝ}
    (hJ : IsNontrivialSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf_pos : ∀ s ∈ Set.Ioo 0 1, 0 < f s)
    (hlam' : lam' ∈ Set.Ioo 0 1) :
    ∃ c₀ > 0, ∃ R > 0,
      ∀ (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (b₁ : ℝ),
        IsGlobalNonlocalViscositySol J f u₀ u →
        (∀ x, u₀ x ∈ Set.Icc 0 1) →
        (∀ x ≤ b₁, lam' ≤ u₀ x) →
        ∀ t ≥ 0, ∀ x ≤ b₁ + c₀ * t - R, lam' ≤ u t x := by
  have hlam'_pos : 0 < lam' := hlam'.1
  obtain ⟨a, b_J, ha, hab, _, hcJ_pos⟩ := exists_pos_integral_Ioo_of_isNontrivial hJ
  let cJ : ℝ := ∫ y in Set.Ioo a b_J, J y
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := exists_pos_lower_bound_on_Icc hLf.continuousOn hf_pos
    (by positivity : 0 < lam' / 8) (by linarith) hlam'.2
  obtain ⟨R, hR_ge, hR_small⟩ := exists_rampFn_pvOp_small hJ.1
    (by positivity : 0 < m₀ / (2 * lam')) (le_max_left 16 (4 * b_J + 1))
  have hR16 : 16 ≤ R := (le_max_left 16 (4 * b_J + 1)).trans hR_ge
  have hRb : 4 * b_J + 1 ≤ R := (le_max_right 16 (4 * b_J + 1)).trans hR_ge
  have hR_pos : 0 < R := by linarith
  have hbR : b_J < R / 4 := by linarith
  have haR_lt : a / (2 * R) < 1 := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨mR, hmR_pos, hmR⟩ := exists_pos_lower_bound_on_Icc hLf.continuousOn hf_pos
    (by positivity : 0 < lam' * a / (2 * R))
    (by nlinarith [show lam' * a / (2 * R) = lam' * (a / (2 * R)) by ring]) hlam'.2
  let c₀ : ℝ := min (a * cJ / 2) (min (rampNorm * R * mR / lam') (R * m₀ / (4 * lam')))
  have hc₀_pos : 0 < c₀ :=
    lt_min (by positivity)
      (lt_min (div_pos (mul_pos (mul_pos rampNorm_pos hR_pos) hmR_pos) hlam'_pos) (by positivity))
  refine ⟨c₀, hc₀_pos, R, hR_pos, fun u₀ u b₁ hu hinit hb₁ t ht x hx ↦ ?_⟩
  let T : ℝ := t + 1
  have hT_pos : 0 < T := by linarith
  let v : ℝ → ℝ → ℝ := fun τ z ↦ lam' * rampFn R (z - b₁ - c₀ * τ)
  let Ω : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 T ∧ p.2 < b₁ + c₀ * p.1}
  have hΩ_sub : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ := fun p hp ↦ ⟨hp.1, trivial⟩
  have hv_cont : Continuous (Function.uncurry v) :=
    continuous_const.mul ((rampFn_continuous hR_pos).comp
      ((continuous_snd.sub continuous_const).sub (continuous_const.mul continuous_fst)))
  have hv_subsol : IsNonlocalViscositySubsolOn J f T Ω v := by
    refine isNonlocalViscositySubsolOn_of_classical hJ.1 hΩ_sub
      hv_cont.continuousOn.upperSemicontinuousOn
      ⟨1, fun τ _ z ↦ ?_⟩
      (fun τ _ ↦ (hv_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun τ₀ x₀ hmem ↦ ?_) (fun τ₀ x₀ hmem ↦ ?_) (fun τ₀ x₀ hmem ↦ ?_)
    · rw [abs_of_nonneg (mul_nonneg hlam'_pos.le (rampFn_nonneg hR_pos _))]
      exact (mul_le_of_le_one_right hlam'_pos.le (rampFn_le_one hR_pos _)).trans hlam'.2.le
    · have hs₀ : x₀ - b₁ - c₀ * τ₀ < 0 := by linarith [hmem.2]
      have harg : HasDerivAt (fun s : ℝ ↦ x₀ - b₁ - c₀ * s) (-c₀) τ₀ := by
        simpa using ((hasDerivAt_id τ₀).const_mul c₀).const_sub (x₀ - b₁)
      exact (((rampFn_hasDerivAt_neg (R := R) hs₀).comp τ₀ harg).const_mul lam').differentiableAt
    · have hs₀ : x₀ - b₁ - c₀ * τ₀ < 0 := by linarith [hmem.2]
      refine ⟨-(x₀ - b₁ - c₀ * τ₀) / 2, by linarith, contDiffOn_const.mul ?_⟩
      exact (rampFn_contDiffOn_neg (R := R) (s := Set.Iio 0) fun _ hz ↦ hz).comp
        ((contDiff_id.sub contDiff_const).sub contDiff_const).contDiffOn
        fun z hz ↦ by change z - b₁ - c₀ * τ₀ < 0; linarith [hz.2]
    · let s₀ : ℝ := x₀ - b₁ - c₀ * τ₀
      have hs₀ : s₀ < 0 := by dsimp [s₀]; linarith [hmem.2]
      have hdt : deriv (fun s ↦ v s x₀) τ₀ = -c₀ * lam' * deriv (rampFn R) s₀ := by
        have harg : HasDerivAt (fun s : ℝ ↦ x₀ - b₁ - c₀ * s) (-c₀) τ₀ := by
          simpa using ((hasDerivAt_id τ₀).const_mul c₀).const_sub (x₀ - b₁)
        have hd := ((rampFn_hasDerivAt_neg (R := R) hs₀).comp τ₀ harg).const_mul lam'
        change deriv (fun y ↦ lam' * (rampFn R ∘ fun s ↦ x₀ - b₁ - c₀ * s) y) τ₀ = _
        rw [hd.deriv, (rampFn_hasDerivAt_neg (R := R) hs₀).deriv]; ring
      have hpv : nonlocalPVOp J (v τ₀) x₀ = lam' * nonlocalPVOp J (rampFn R) s₀ := by
        have heq : v τ₀ = lam' • fun z ↦ rampFn R (z + (-b₁ - c₀ * τ₀)) := by
          ext z; dsimp [v]; ring_nf
        rw [heq, nonlocalPVOp_smul, nonlocalPVOp_translate]
        congr 2; dsimp [s₀]; ring
      rw [hdt, hpv]
      rcases le_or_gt (-a / 2) s₀ with hfront | hbehind
      · have hpv_ge := nonlocalPVOp_rampFn_ge_of_Ioo hJ.1 ha hab hbR hfront hs₀
        have hdt_le : -c₀ * lam' * deriv (rampFn R) s₀ ≤ lam' * nonlocalPVOp J (rampFn R) s₀ := by
          rw [rampFn_deriv_linear hR_pos (by linarith) hs₀,
            show -c₀ * lam' * (-1 / (rampNorm * R)) = lam' * (c₀ / (rampNorm * R)) by ring]
          have h2 : c₀ / (rampNorm * R) ≤ (a / (2 * rampNorm * R)) * cJ := by
            rw [show (a / (2 * rampNorm * R)) * cJ = (a * cJ / 2) / (rampNorm * R) by ring]
            exact div_le_div_of_nonneg_right (min_le_left _ _)
              (mul_nonneg rampNorm_pos.le hR_pos.le)
          exact mul_le_mul_of_nonneg_left (h2.trans hpv_ge) hlam'_pos.le
        linarith [reactionExt_nonneg_of_monostable hf0 hf1 hf_pos (v τ₀ x₀)]
      · rcases le_or_gt (-R / 8) s₀ with hmid | hfar
        · have hpv_nn : 0 ≤ lam' * nonlocalPVOp J (rampFn R) s₀ :=
            mul_nonneg hlam'_pos.le (nonlocalPVOp_rampFn_nonneg hJ.1 hR_pos hmid hs₀)
          have hramp_ge : a / (2 * R) ≤ rampFn R s₀ := by
            rw [rampFn_linear hR_pos (by linarith) hs₀.le]
            have h1 : a / (2 * R) ≤ (a / 2) / (rampNorm * R) := by
              rw [show a / (2 * R) = (a / 2) / R by ring,
                div_le_div_iff₀ hR_pos (mul_pos rampNorm_pos hR_pos)]
              nlinarith [rampNorm_le_one, mul_pos ha hR_pos]
            have h2 : (a / 2) / (rampNorm * R) ≤ -s₀ / (rampNorm * R) :=
              div_le_div_of_nonneg_right (by linarith) (mul_nonneg rampNorm_pos.le hR_pos.le)
            linarith
          have hv_mem : v τ₀ x₀ ∈ Set.Icc (lam' * a / (2 * R)) lam' :=
            ⟨by dsimp [v]; rw [show lam' * a / (2 * R) = lam' * (a / (2 * R)) by ring]
                exact mul_le_mul_of_nonneg_left hramp_ge hlam'_pos.le,
              mul_le_of_le_one_right hlam'_pos.le (rampFn_le_one hR_pos s₀)⟩
          have hreac_ge : mR ≤ reactionExt f (v τ₀ x₀) := by
            rw [reactionExt_of_mem_Icc f
              ⟨(by positivity : (0 : ℝ) ≤ lam' * a / (2 * R)).trans hv_mem.1,
                hv_mem.2.trans hlam'.2.le⟩]
            exact hmR _ hv_mem
          have hc₀_le : c₀ ≤ rampNorm * R * mR / lam' :=
            (min_le_right _ _).trans (min_le_left _ _)
          have hdt_le : -c₀ * lam' * deriv (rampFn R) s₀ ≤ mR := by
            rw [rampFn_deriv_linear hR_pos (by linarith) hs₀,
              show -c₀ * lam' * (-1 / (rampNorm * R)) = c₀ * lam' / (rampNorm * R) by ring,
              div_le_iff₀ (mul_pos rampNorm_pos hR_pos)]
            have := (le_div_iff₀ hlam'_pos).mp hc₀_le; linarith
          linarith
        · have hramp_ge : 1 / 8 ≤ rampFn R s₀ := rampFn_ge_eighth_of_le hR_pos hfar.le
          have hv_mem : v τ₀ x₀ ∈ Set.Icc (lam' / 8) lam' :=
            ⟨by dsimp [v]; nlinarith,
              mul_le_of_le_one_right hlam'_pos.le (rampFn_le_one hR_pos s₀)⟩
          have hreac_ge : m₀ ≤ reactionExt f (v τ₀ x₀) := by
            rw [reactionExt_of_mem_Icc f
              ⟨by linarith [hv_mem.1], hv_mem.2.trans hlam'.2.le⟩]
            exact hm₀ _ hv_mem
          have hc₀_le : c₀ ≤ R * m₀ / (4 * lam') := (min_le_right _ _).trans (min_le_right _ _)
          have hdt_le : -c₀ * lam' * deriv (rampFn R) s₀ ≤ m₀ / 2 := by
            have h1 : -c₀ * lam' * deriv (rampFn R) s₀ ≤ 2 * c₀ * lam' / R := by
              have := mul_le_mul_of_nonpos_left (rampFn_deriv_ge_neg_two_div hR_pos hs₀)
                (by nlinarith : -c₀ * lam' ≤ 0)
              linarith [show -c₀ * lam' * -(2 / R) = 2 * c₀ * lam' / R by ring]
            have h2 : 2 * c₀ * lam' / R ≤ m₀ / 2 := by
              rw [div_le_iff₀ hR_pos]
              have := (le_div_iff₀ (by positivity : 0 < 4 * lam')).mp hc₀_le; linarith
            linarith
          have hpv_ge : -(m₀ / 2) ≤ lam' * nonlocalPVOp J (rampFn R) s₀ := by
            have h2 := mul_le_mul_of_nonneg_left
              (neg_le_of_abs_le (hR_small s₀ hfar)) hlam'_pos.le
            rwa [show lam' * -(m₀ / (2 * lam')) = -(m₀ / 2) by field_simp [hlam'_pos.ne']] at h2
          linarith
  have hu_nn : ∀ τ ≥ 0, ∀ z, 0 ≤ u τ z := fun τ hτ z ↦
    (hu.mem_Icc_zero_one hJ.1 hLf hf0 hf1 hinit τ hτ z).1
  have hcomp_le := hu.ge_of_subsol_on hJ.1 hLf hT_pos hΩ_sub
    (isClosed_sdiff_halfline_domain T b₁ c₀) hv_subsol
    (fun z ↦ by
      dsimp [v]; rw [mul_zero, sub_zero]
      rcases le_or_gt z b₁ with hle | hgt
      · exact (mul_le_of_le_one_right hlam'_pos.le (rampFn_le_one hR_pos _)).trans (hb₁ z hle)
      · rw [rampFn_of_nonneg (by linarith), mul_zero]; exact (hinit z).1)
    (fun τ hτ z hnot ↦ by
      have hge : b₁ + c₀ * τ ≤ z := by
        by_contra hlt; push Not at hlt; exact hnot ⟨hτ, hlt⟩
      dsimp [v]; rw [rampFn_of_nonneg (by linarith), mul_zero]
      exact hu_nn τ hτ.1.le z)
  have hle := hcomp_le t ⟨ht, by linarith⟩ x
  dsimp [v] at hle
  rw [rampFn_of_le_neg hR_pos (by linarith), mul_one] at hle
  exact hle

/-- Positive-speed half-line invasion: if $J$ is a nontrivial symmetric nonnegative Lévy kernel,
$f$ is monostable and Lipschitz on $[0, 1]$, and $u$ is a global viscosity solution with
$u_0(\mathbb{R}) \subseteq [0, 1]$ bounded below by some $\eta > 0$ on some left half-line
$(-\infty, b]$, then for every $\lambda \in (0, 1)$ there exist $c_0 > 0$, $T \ge 0$, and
$b_2 \in \mathbb{R}$ such that $u(t, x) > \lambda$ for all $t \ge T$ and
$x \le b_2 + c_0 (t - T)$. -/
theorem exists_pos_speed_halfline_invasion {J f u₀ : ℝ → ℝ} {Lf : ℝ≥0} {u : ℝ → ℝ → ℝ} {lam : ℝ}
    (hJ : IsNontrivialSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf_pos : ∀ s ∈ Set.Ioo 0 1, 0 < f s)
    (hu : IsGlobalNonlocalViscositySol J f u₀ u)
    (hinit : ∀ x, u₀ x ∈ Set.Icc 0 1)
    (hhalf : ∃ η > 0, ∃ b : ℝ, ∀ x ≤ b, η ≤ u₀ x)
    (hlam : lam ∈ Set.Ioo 0 1) :
    ∃ c₀ > 0, ∃ T ≥ 0, ∃ b₂ : ℝ, ∀ t ≥ T, ∀ x ≤ b₂ + c₀ * (t - T), lam < u t x := by
  obtain ⟨η, hη, b, hb⟩ := hhalf
  let η' : ℝ := min η (lam / 2)
  have hη'_pos : 0 < η' := lt_min hη (by linarith [hlam.1])
  have hb' : ∀ x ≤ b, η' ≤ u₀ x := fun x hx ↦ (min_le_left _ _).trans (hb x hx)
  let lam' : ℝ := (lam + 1) / 2
  have hlam'_mem : lam' ∈ Set.Ioo η' 1 :=
    ⟨lt_of_le_of_lt (min_le_right η (lam / 2)) (by dsimp [lam']; linarith [hlam.1, hlam.2]),
      by dsimp [lam']; linarith [hlam.2]⟩
  obtain ⟨T, hT, b₁, hb₁⟩ := exists_halfline_boost hJ.1 hLf hf0 hf1 hf_pos hu hinit
    hη'_pos hb' hlam'_mem
  obtain ⟨c₀, hc₀_pos, R, _, hspread⟩ := exists_uniform_spreading_speed hJ hLf hf0 hf1 hf_pos
    ⟨lt_trans hη'_pos hlam'_mem.1, hlam'_mem.2⟩
  refine ⟨c₀, hc₀_pos, T, hT, b₁ - R, fun t ht x hx ↦ ?_⟩
  have hle := hspread (u T) (fun s z ↦ u (s + T) z) b₁ (hu.shift_time hT)
    (hu.mem_Icc_zero_one hJ.1 hLf hf0 hf1 hinit T hT) hb₁
    (t - T) (sub_nonneg.mpr ht) x (by linarith)
  rw [sub_add_cancel] at hle
  exact lt_of_lt_of_le (by dsimp [lam']; linarith [hlam.2]) hle

/-- Eventual half-line invasion: under the hypotheses of `exists_pos_speed_halfline_invasion`, for
every target level $\lambda \in (0, 1)$ and every $X \in \mathbb{R}$, there exists $T \ge 0$ such
that $u(t, x) > \lambda$ for all $t \ge T$ and $x \le X$. -/
theorem halfline_invasion {J f u₀ : ℝ → ℝ} {Lf : ℝ≥0} {u : ℝ → ℝ → ℝ} {lam : ℝ}
    (hJ : IsNontrivialSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf_pos : ∀ s ∈ Set.Ioo 0 1, 0 < f s)
    (hu : IsGlobalNonlocalViscositySol J f u₀ u)
    (hinit : ∀ x, u₀ x ∈ Set.Icc 0 1)
    (hhalf : ∃ η > 0, ∃ b : ℝ, ∀ x ≤ b, η ≤ u₀ x)
    (hlam : lam ∈ Set.Ioo 0 1) (X : ℝ) :
    ∃ T ≥ 0, ∀ t ≥ T, ∀ x ≤ X, lam < u t x := by
  obtain ⟨c₀, hc₀_pos, T₀, hT₀, b₂, hinv⟩ :=
    exists_pos_speed_halfline_invasion hJ hLf hf0 hf1 hf_pos hu hinit hhalf hlam
  refine ⟨max T₀ (T₀ + (X - b₂) / c₀), hT₀.trans (le_max_left _ _), fun t ht x hx ↦ ?_⟩
  have hmul := (div_le_iff₀ hc₀_pos).mp (show (X - b₂) / c₀ ≤ t - T₀ by
    linarith [(le_max_right T₀ _).trans ht])
  exact hinv t ((le_max_left _ _).trans ht) x (by linarith)

/-- Uniform strictly positive lower bound on traveling-wave speeds: for any nontrivial symmetric
nonnegative Lévy kernel $J$ and monostable reaction $f$ Lipschitz on $[0, 1]$ with
$f(0) = f(1) = 0$ and $f > 0$ on $(0, 1)$, there exists $c_0 > 0$ depending only on $J$ and $f$
such that every $(1 \to 0)$ traveling-wave global viscosity solution
$(t, x) \mapsto \varphi(x - c t)$ has wave speed $c \ge c_0$ (and in particular $c > 0$). -/
theorem exists_pos_lower_bound_travelingWave_speed {J f : ℝ → ℝ} {Lf : ℝ≥0}
    (hJ : IsNontrivialSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf_pos : ∀ s ∈ Set.Ioo 0 1, 0 < f s) :
    ∃ c₀ > 0, ∀ (c : ℝ) (φ : ℝ → ℝ),
      (∀ x, φ x ∈ Set.Icc 0 1) →
      Tendsto φ atBot (𝓝 1) →
      Tendsto φ atTop (𝓝 0) →
      IsGlobalNonlocalViscositySol J f φ (fun t x ↦ φ (x - c * t)) →
      c₀ ≤ c := by
  obtain ⟨c₀, hc₀_pos, R, _, hspread⟩ :=
    exists_uniform_spreading_speed hJ hLf hf0 hf1 hf_pos (lam' := 1 / 2) (by norm_num)
  refine ⟨c₀, hc₀_pos, fun c φ hφ_mem hφ_bot hφ_top hsol ↦ ?_⟩
  obtain ⟨b₁, hb₁⟩ := eventually_atBot.mp
    (hφ_bot (isOpen_Ioi.mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hφ_top (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  by_contra hlt
  push Not at hlt
  have hgap : 0 < c₀ - c := sub_pos.mpr hlt
  let t : ℝ := max 0 ((M - b₁ + R) / (c₀ - c))
  have ht_ge : (M - b₁ + R) / (c₀ - c) ≤ t := le_max_right _ _
  have hge : 1 / 2 ≤ φ ((b₁ + c₀ * t - R) - c * t) :=
    hspread φ (fun s z ↦ φ (z - c * s)) b₁ hsol hφ_mem
      (fun x hx ↦ (hb₁ x hx).le) t (le_max_left _ _) (b₁ + c₀ * t - R) le_rfl
  have hmul : M - b₁ + R ≤ t * (c₀ - c) := (div_le_iff₀ hgap).mp ht_ge
  have hlt_half : φ ((b₁ + c₀ * t - R) - c * t) < 1 / 2 := hM _ (by linarith)
  linarith

end NonlocalPropagation
