module

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
import TauCeti.Analysis.Normed.Lp.PiLp.ModuleTopology
import TauCeti.Analysis.Normed.Lp.PiLp.Sign
import TauCeti.Analysis.Normed.Lp.PiLp.Submodule
import TauCeti.Analysis.Normed.Lp.PiLp.Topology

/-!
# Sparse Optimization on the Euclidean Unit Sphere

This module develops closed-form $\ell_1$-regularized maximization on the Euclidean unit sphere and
closed unit ball over a general finite index type `ι`, together with the sharp soft-thresholding
energy lower bound and its Karush–Kuhn–Tucker (KKT) stationarity analysis.

## Main declarations

- `Real.signOne`, `Real.softThreshold_eq_sign_mul_max`: tie-breaking real sign function with
  `signOne 0 = 1` and sign-magnitude factorization of `Real.softThreshold`.
- `EuclideanSpace.l1Norm`, `EuclideanSpace.l0Norm`: coordinate $\ell_1$ norm and $\ell_0$ support
  cardinality on `EuclideanSpace ℝ ι`, together with Cauchy–Schwarz and $\ell_\infty$ bridges for
  `‖WithLp.ofLp x‖`.
- `EuclideanSpace.l1SphereObj`, `EuclideanSpace.sphereSoftThreshold`,
  `EuclideanSpace.inner_sphereSoftThreshold_pos`,
  `EuclideanSpace.isMaxOn_l1SphereObj_closedBall_of_ne_zero`,
  `EuclideanSpace.isMaxOn_l1SphereObj_sphereSoftThreshold`,
  `EuclideanSpace.sSup_l1SphereObj_sphere`:
  two-branch closed-form maximizer of $x \mapsto \langle a, x \rangle - \omega \|x\|_1$ on the unit
  sphere (Luss–Teboulle), active-regime uniqueness on the unit ball and unit sphere, and
  unconditional inner-product positivity for all $a \ne 0$ and $\omega \ge 0$.
- `EuclideanSpace.softThresholdEnergy`, `EuclideanSpace.sphereSoftThresholdInf`,
  `EuclideanSpace.one_sub_mul_sqrt_le_norm_softThreshold`,
  `EuclideanSpace.sphereSoftThresholdInf_eq_of_le`,
  `EuclideanSpace.sphereSoftThresholdInf_eq_zero_of_ge`:
  exact minimum soft-thresholding energy $\xi(\iota, \omega)$ on the Euclidean unit sphere.
- `Real.hasDerivAt_sq_max_abs_sub`, `EuclideanSpace.IsSphereEnergyKKT`,
  `EuclideanSpace.IsSphereEnergyKKT.abs_eq_inv_sqrt_l0Norm`,
  `Real.hasDerivAt_energyScaleFun`, `Real.antitoneOn_energyScaleFun`:
  $C^1$ derivative of $u \mapsto (\max(|u| - \omega, 0))^2$, KKT characterization of stationary
  points on the unit sphere, and monotonicity of the scale energy
  $y \mapsto y (y^{-1/2} - \omega)^2$.
- `EuclideanSpace.one_sub_mul_sqrt_add_le_inner_sphereSoftThreshold`,
  `EuclideanSpace.exists_fin_two_sphereSoftThreshold_witness`:
  sparsified inner-product lower bound and concrete `Fin 2` witnesses confirming both active and
  deadzone branches as well as sharpness at $\omega = 1 / \sqrt{2}$.
-/

@[expose] public section

open scoped InnerProductSpace

/-! ### 1. Tie-breaking real sign and soft-thresholding factorization -/

namespace Real

/-- Tie-breaking real sign function: $-1$ on negative numbers and $1$ on nonnegative numbers. -/
noncomputable def signOne (r : ℝ) : ℝ := if r < 0 then -1 else 1

/-- Definitional equality for `Real.signOne`. -/
lemma signOne_def (r : ℝ) : signOne r = if r < 0 then -1 else 1 := rfl

/-- `Real.signOne` evaluates to $1$ at $0$. -/
@[simp, grind =] lemma signOne_zero : signOne 0 = 1 := by
  rw [signOne_def, ite_eq_right (lt_irrefl 0)]

/-- For $0 \le r$, `Real.signOne r = 1`. -/
lemma signOne_of_nonneg {r : ℝ} (hr : 0 ≤ r) : signOne r = 1 := by
  rw [signOne_def, ite_eq_right (not_lt.mpr hr)]

/-- For $r < 0$, `Real.signOne r = -1`. -/
lemma signOne_of_neg {r : ℝ} (hr : r < 0) : signOne r = -1 := by rw [signOne_def, ite_eq_left hr]

/-- `Real.signOne` always has unit absolute value. -/
@[simp, grind =] lemma abs_signOne (r : ℝ) : |signOne r| = 1 := by
  rw [signOne_def]; split_ifs <;> norm_num

/-- Multiplying $r$ by `Real.signOne r` recovers $|r|$. -/
@[simp, grind =] lemma signOne_mul_self_eq_abs (r : ℝ) : signOne r * r = |r| := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [signOne_of_neg hr, abs_of_neg hr]; ring
  · rw [signOne_of_nonneg hr, abs_of_nonneg hr, one_mul]

/-- The square of `Real.signOne r` is always $1$. -/
@[simp, grind =] lemma signOne_sq (r : ℝ) : (signOne r) ^ 2 = 1 := by
  rw [signOne_def]; split_ifs <;> norm_num

/-- Sign-magnitude factorization of scalar soft thresholding: for $0 \le \omega$ and
$r \in \mathbb{R}$, $S_\omega(r) = \mathrm{sign}(r) \max(|r| - \omega, 0)$. -/
theorem softThreshold_eq_sign_mul_max {ω : ℝ} (hω : 0 ≤ ω) (r : ℝ) :
    softThreshold ω r = sign r * max (|r| - ω) 0 := by
  rcases le_or_gt |r| ω with habs | habs
  · rw [softThreshold_of_abs_le habs, max_eq_right (by linarith), mul_zero]
  · rcases lt_abs.mp habs with hr | hr
    · rw [softThreshold_of_ge hω hr.le, sign_of_pos (by linarith), one_mul,
        abs_of_pos (by linarith), max_eq_left (by linarith)]
    · rw [softThreshold_of_le_neg hω (by linarith), sign_of_neg (by linarith),
        abs_of_neg (by linarith), max_eq_left (by linarith)]; ring

/-- Derivative of $u \mapsto (\max(|u| - \omega, 0))^2$: for $0 < \omega$ and $t \in \mathbb{R}$,
the derivative equals $2 S_\omega(t)$. -/
theorem hasDerivAt_sq_max_abs_sub {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (max (|u| - ω) 0) ^ 2) (2 * softThreshold ω t) t := by
  set f : ℝ → ℝ := fun u ↦ (max (|u| - ω) 0) ^ 2
  rcases lt_trichotomy |t| ω with hlt | heq | hgt
  · have hzero : f =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with u hu
      change (max (|u| - ω) 0) ^ 2 = 0; rw [max_eq_right (by linarith), sq, mul_zero]
    rw [softThreshold_of_abs_le hlt.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero
  · rw [softThreshold_of_abs_le heq.le, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hf0 : f t = 0 := by
      change (max (|t| - ω) 0) ^ 2 = 0; rw [heq, sub_self, max_self, sq, mul_zero]
    refine squeeze_zero_norm' ?_ (by simpa only [abs_zero] using
      (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [hf0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    have hm2 : max (|t + h| - ω) 0 ≤ |h| := max_le (by linarith [abs_add_le t h]) (abs_nonneg h)
    have hf_le : |f (t + h)| ≤ |h| ^ 2 := by
      change |(max (|t + h| - ω) 0) ^ 2| ≤ |h| ^ 2; rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [le_max_right (|t + h| - ω) 0, abs_nonneg h]) hm2
    calc |h|⁻¹ * |f (t + h)| ≤ |h|⁻¹ * |h| ^ 2 :=
          mul_le_mul_of_nonneg_left hf_le (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by field_simp [abs_ne_zero.mpr hh]
  · rcases lt_abs.mp hgt with ht | ht
    · have hev : f =ᶠ[nhds t] fun u ↦ (u - ω) ^ 2 := by
        filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds ht] with u hu
        have hu' : ω < u := hu
        change (max (|u| - ω) 0) ^ 2 = (u - ω) ^ 2
        rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
      have hd : HasDerivAt (fun u : ℝ ↦ (u - ω) ^ 2) (2 * (t - ω)) t := by
        have h1 : HasDerivAt (fun u : ℝ ↦ u - ω) 1 t := (hasDerivAt_id t).sub_const ω
        convert h1.pow 2 using 1; ring
      rw [softThreshold_of_ge hω.le ht.le]; exact hd.congr_of_eventuallyEq hev
    · have htneg : t < -ω := by linarith
      have hev : f =ᶠ[nhds t] fun u ↦ (-u - ω) ^ 2 := by
        filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds htneg] with u hu
        have hu' : u < -ω := hu
        change (max (|u| - ω) 0) ^ 2 = (-u - ω) ^ 2
        rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      have hd : HasDerivAt (fun u : ℝ ↦ (-u - ω) ^ 2) (2 * (t + ω)) t := by
        have h1 : HasDerivAt (fun u : ℝ ↦ -u - ω) (-1) t := (hasDerivAt_id t).neg.sub_const ω
        convert h1.pow 2 using 1; ring
      rw [softThreshold_of_le_neg hω.le htneg.le]; exact hd.congr_of_eventuallyEq hev

/-- Derivative of $y \mapsto y (y^{-1/2} - \omega)^2$ on $(0, \infty)$:
for any $\omega \in \mathbb{R}$ and $0 < y$, its derivative equals $\omega (\omega - y^{-1/2})$. -/
theorem hasDerivAt_energyScaleFun (ω : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u : ℝ ↦ u * (1 / Real.sqrt u - ω) ^ 2) (ω * (ω - 1 / Real.sqrt y)) y := by
  have hev : (fun u : ℝ ↦ u * (1 / Real.sqrt u - ω) ^ 2) =ᶠ[nhds y]
      fun u ↦ 1 - 2 * ω * Real.sqrt u + ω ^ 2 * u := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hy] with u hu
    have hsq : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    have hsq2 : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu.le
    calc u * (1 / Real.sqrt u - ω) ^ 2
        = (Real.sqrt u) ^ 2 * (1 / Real.sqrt u - ω) ^ 2 := by rw [hsq2]
      _ = (Real.sqrt u * (1 / Real.sqrt u - ω)) ^ 2 := by ring
      _ = (1 - ω * Real.sqrt u) ^ 2 := by congr 1; field_simp [hsq]
      _ = 1 - 2 * ω * Real.sqrt u + ω ^ 2 * (Real.sqrt u) ^ 2 := by ring
      _ = 1 - 2 * ω * Real.sqrt u + ω ^ 2 * u := by rw [hsq2]
  have hd_lin : HasDerivAt (fun u : ℝ ↦ 1 - 2 * ω * Real.sqrt u + ω ^ 2 * u)
      (0 - 2 * ω * (1 / (2 * Real.sqrt y)) + ω ^ 2 * 1) y :=
    ((hasDerivAt_const y (1 : ℝ)).sub ((Real.hasDerivAt_sqrt hy.ne').const_mul (2 * ω))).add
      ((hasDerivAt_id y).const_mul (ω ^ 2))
  refine (hd_lin.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsq : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  field_simp [hsq]; ring

/-- Antitonicity of $y \mapsto y (y^{-1/2} - \omega)^2$ on $[1, n]$ when
$0 \le \omega < 1 / \sqrt{n}$. -/
theorem antitoneOn_energyScaleFun {ω n : ℝ} (hω : 0 ≤ ω) (hω_lt : ω < 1 / Real.sqrt n) :
    AntitoneOn (fun y : ℝ ↦ y * (1 / Real.sqrt y - ω) ^ 2) (Set.Icc 1 n) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun y : ℝ ↦ ω * (ω - 1 / Real.sqrt y)) (convex_Icc 1 n)
    (fun y hy ↦ (hasDerivAt_energyScaleFun ω
      (lt_of_lt_of_le zero_lt_one hy.1)).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hasDerivAt_energyScaleFun ω
      (lt_of_lt_of_le zero_lt_one (interior_subset hy).1)).hasDerivWithinAt)
    fun y hy ↦ ?_
  have hy_mem : y ∈ Set.Icc 1 n := interior_subset hy
  have hinv_le : 1 / Real.sqrt n ≤ 1 / Real.sqrt y :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hy_mem.1))
      (Real.sqrt_le_sqrt hy_mem.2)
  exact mul_nonpos_of_nonneg_of_nonpos hω (by linarith)

end Real

/-! ### 2. Coordinate $\ell_1$, $\ell_0$, and $\ell_\infty$ norms on `EuclideanSpace ℝ ι` -/

namespace EuclideanSpace

section NormsAndSparsity

variable {ι : Type*} [Fintype ι]

/-- Coordinate $\ell_1$ norm $\|x\|_1 = \sum_{i \in \iota} |x_i|$ on `EuclideanSpace ℝ ι`. -/
def l1Norm (x : EuclideanSpace ℝ ι) : ℝ := ∑ i : ι, |x i|

/-- Definitional equality for `EuclideanSpace.l1Norm`. -/
lemma l1Norm_def (x : EuclideanSpace ℝ ι) : l1Norm x = ∑ i : ι, |x i| := rfl

/-- The $\ell_1$ norm of $0$ is $0$. -/
@[simp, grind =] lemma l1Norm_zero : l1Norm (0 : EuclideanSpace ℝ ι) = 0 := by simp [l1Norm_def]

/-- The $\ell_1$ norm is invariant under negation. -/
@[simp, grind =] lemma l1Norm_neg (x : EuclideanSpace ℝ ι) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm_def]

/-- Absolute homogeneity of the $\ell_1$ norm: $\|c x\|_1 = |c| \|x\|_1$. -/
@[simp, grind =] lemma l1Norm_smul (c : ℝ) (x : EuclideanSpace ℝ ι) :
    l1Norm (c • x) = |c| * l1Norm x := by simp [l1Norm_def, abs_mul, Finset.mul_sum]

/-- The $\ell_1$ norm of a single-coordinate basis multiple is $|a|$. -/
@[simp, grind =] lemma l1Norm_single [DecidableEq ι] (i : ι) (a : ℝ) :
    l1Norm (EuclideanSpace.single i a) = |a| := by
  rw [l1Norm_def, Fintype.sum_eq_single i]; · simp
  · intro j hj; simp [hj]

/-- Nonnegativity of `EuclideanSpace.l1Norm`. -/
lemma l1Norm_nonneg (x : EuclideanSpace ℝ ι) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Positive definiteness of `EuclideanSpace.l1Norm`: $\|x\|_1 = 0$ iff $x = 0$. -/
theorem l1Norm_eq_zero_iff (x : EuclideanSpace ℝ ι) : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  exact ⟨fun h ↦ by ext i; exact abs_eq_zero.mp (h i (Finset.mem_univ i)), by rintro rfl i _; simp⟩

/-- Triangle inequality for `EuclideanSpace.l1Norm`. -/
theorem l1Norm_add_le (x y : EuclideanSpace ℝ ι) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

/-- The Euclidean $\ell_2$ norm is bounded above by the $\ell_1$ norm: $\|x\|_2 \le \|x\|_1$. -/
theorem norm_le_l1Norm (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ l1Norm x := by
  rw [← sq_le_sq₀ (norm_nonneg x) (l1Norm_nonneg x), EuclideanSpace.real_norm_sq_eq, l1Norm_def,
    show ∑ i : ι, (x i) ^ 2 = ∑ i : ι, |x i| ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (x i)

/-- Cauchy–Schwarz comparison between $\ell_1$ and $\ell_2$:
$\|x\|_1 \le \sqrt{|\iota|} \|x\|_2$. -/
theorem l1Norm_le_sqrt_card_mul_norm (x : EuclideanSpace ℝ ι) :
    l1Norm x ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
  simpa [l1Norm_def, Real.norm_eq_abs] using PiLp.sum_norm_le_sqrt_card_mul_norm x

/-- Every unit vector satisfies $1 \le \|x\|_1$. -/
theorem one_le_l1Norm_of_norm_eq_one {x : EuclideanSpace ℝ ι} (hx : ‖x‖ = 1) : 1 ≤ l1Norm x := by
  simpa [hx] using norm_le_l1Norm x

/-- Continuity of `EuclideanSpace.l1Norm`. -/
@[continuity, fun_prop]
theorem continuous_l1Norm : Continuous (l1Norm : EuclideanSpace ℝ ι → ℝ) := by
  rw [show (l1Norm : EuclideanSpace ℝ ι → ℝ) = fun x ↦ ∑ i : ι, |x i| from funext l1Norm_def]
  fun_prop

/-- Support cardinality ($\ell_0$ quasi-norm) $\|x\|_0 = |\{i \in \iota : x_i \ne 0\}|$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def l0Norm (x : EuclideanSpace ℝ ι) : ℕ := by
  classical exact (Finset.univ.filter (fun i : ι ↦ x i ≠ 0)).card

/-- Definitional equality for `EuclideanSpace.l0Norm`. -/
lemma l0Norm_def (x : EuclideanSpace ℝ ι) [DecidablePred (fun i : ι ↦ x i ≠ 0)] :
    l0Norm x = (Finset.univ.filter (fun i : ι ↦ x i ≠ 0)).card := by classical simp [l0Norm]

/-- The $\ell_0$ support cardinality of $0$ is $0$. -/
@[simp, grind =] lemma l0Norm_zero : l0Norm (0 : EuclideanSpace ℝ ι) = 0 := by
  classical simp [l0Norm]

/-- The $\ell_0$ support cardinality is invariant under negation. -/
@[simp, grind =] lemma l0Norm_neg (x : EuclideanSpace ℝ ι) : l0Norm (-x) = l0Norm x := by
  classical simp [l0Norm]

/-- A nonzero single-coordinate vector has $\ell_0$ cardinality $1$. -/
@[simp, grind =] lemma l0Norm_single_of_ne_zero [DecidableEq ι] (i : ι) {a : ℝ} (ha : a ≠ 0) :
    l0Norm (EuclideanSpace.single i a) = 1 := by
  classical
  rw [l0Norm_def, show (Finset.univ.filter fun j : ι ↦ (EuclideanSpace.single i a) j ≠ 0) = {i} by
    ext j; simp [PiLp.single_apply, ha], Finset.card_singleton]

/-- The $\ell_0$ cardinality is at most the ambient dimension $|\iota|$. -/
theorem l0Norm_le_card (x : EuclideanSpace ℝ ι) : l0Norm x ≤ Fintype.card ι := by
  classical simpa [l0Norm] using Finset.card_filter_le (Finset.univ : Finset ι) (fun i ↦ x i ≠ 0)

/-- Exact characterization of zero $\ell_0$ cardinality: $\|x\|_0 = 0$ iff $x = 0$. -/
theorem l0Norm_eq_zero_iff (x : EuclideanSpace ℝ ι) : l0Norm x = 0 ↔ x = 0 := by
  classical
  rw [l0Norm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h ↦ by ext i; by_contra hi; exact h (Finset.mem_univ i) hi,
    by rintro rfl i _ hi; exact hi rfl⟩

/-- Any nonzero vector has strictly positive $\ell_0$ cardinality. -/
theorem l0Norm_pos_of_ne_zero {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) : 0 < l0Norm x :=
  Nat.pos_of_ne_zero fun h0 ↦ hx ((l0Norm_eq_zero_iff x).mp h0)

/-- Nonzero scalar multiplication preserves the $\ell_0$ support cardinality. -/
theorem l0Norm_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ ι) :
    l0Norm (c • x) = l0Norm x := by classical simp [l0Norm, hc]

/-- Support-restricted Cauchy–Schwarz bound: $\|x\|_1 \le \sqrt{\|x\|_0} \|x\|_2$. -/
theorem l1Norm_le_sqrt_l0Norm_mul_norm (x : EuclideanSpace ℝ ι) :
    l1Norm x ≤ Real.sqrt (l0Norm x) * ‖x‖ := by
  classical
  set S : Finset ι := Finset.univ.filter (fun i : ι ↦ x i ≠ 0)
  have hl1 : l1Norm x = ∑ i ∈ S, (1 : ℝ) * |x i| := by
    rw [l1Norm_def, ← Finset.sum_subset (Finset.subset_univ S) (fun i _ hiS ↦ by
      simp [show x i = 0 by simpa [S] using hiS])]
    exact Finset.sum_congr rfl fun _ _ ↦ (one_mul _).symm
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ |x i|)
  have hsum2 : ∑ i ∈ S, |x i| ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,
      show ∑ i ∈ S, |x i| ^ 2 = ∑ i ∈ S, (x i) ^ 2 from Finset.sum_congr rfl fun _ _ ↦ sq_abs _]
    exact Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by
      simp [show x i = 0 by simpa [S] using hiS]
  rw [show ∑ _i ∈ S, (1 : ℝ) ^ 2 = (l0Norm x : ℝ) by simp [l0Norm, S], hsum2,
    Real.sqrt_sq (norm_nonneg x)] at hcs
  rwa [hl1]

/-- For $0 \le \omega$, soft thresholding never enlarges the $\ell_0$ support cardinality. -/
theorem l0Norm_softThreshold_le {ω : ℝ} (hω : 0 ≤ ω) (x : EuclideanSpace ℝ ι) :
    l0Norm (softThreshold ω x) ≤ l0Norm x := by
  classical
  rw [l0Norm, l0Norm]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, fun hx0 ↦ hi.2 (by rw [softThreshold_apply, hx0,
    Real.softThreshold_zero_right_of_nonneg hω])⟩

/-- Each coordinate magnitude $|x_i|$ is bounded by the $\ell_\infty$ norm `‖WithLp.ofLp x‖`. -/
theorem abs_apply_le_pi_norm (x : EuclideanSpace ℝ ι) (i : ι) : |x i| ≤ ‖WithLp.ofLp x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp x) i

/-- On a nonempty finite index type, `‖WithLp.ofLp x‖` is attained at some coordinate index. -/
theorem exists_abs_eq_pi_norm [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    ∃ i : ι, |x i| = ‖WithLp.ofLp x‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset ι))
    Finset.univ_nonempty (fun j ↦ ‖x j‖₊)
  exact ⟨i, by rw [Pi.norm_def (WithLp.ofLp x), hi, coe_nnNorm, Real.norm_eq_abs]⟩

/-- The $\ell_2$ norm is bounded by $\sqrt{|\iota|}$ times the $\ell_\infty$ norm. -/
theorem norm_le_sqrt_card_mul_pi_norm (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ Real.sqrt (Fintype.card ι) * ‖WithLp.ofLp x‖ := by
  simpa only [dist_zero_right, WithLp.ofLp_zero] using PiLp.dist_le_sqrt_card_mul_dist_ofLp x 0

/-- The $\ell_\infty$ norm is bounded above by the Euclidean $\ell_2$ norm. -/
theorem pi_norm_le_norm (x : EuclideanSpace ℝ ι) : ‖WithLp.ofLp x‖ ≤ ‖x‖ := by
  simpa only [dist_zero_right, WithLp.ofLp_zero] using PiLp.dist_ofLp_le x 0

/-- On a nonempty finite index type, $\|x\|_2 / \sqrt{|\iota|} \le \|x\|_\infty$. -/
theorem norm_div_sqrt_card_le_pi_norm [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ / Real.sqrt (Fintype.card ι) ≤ ‖WithLp.ofLp x‖ :=
  (div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))).mpr
    (by simpa [mul_comm] using norm_le_sqrt_card_mul_pi_norm x)

/-- Active-regime threshold criterion: if $\|a\|_2 = 1$ and $0 \le \omega < 1 / \sqrt{|\iota|}$,
then $S_\omega(a) \ne 0$. -/
theorem softThreshold_ne_zero_of_lt_inv_sqrt_card [Nonempty ι] {a : EuclideanSpace ℝ ι}
    (ha : ‖a‖ = 1) {ω : ℝ} (hω : 0 ≤ ω) (hω_lt : ω < 1 / Real.sqrt (Fintype.card ι)) :
    softThreshold ω a ≠ 0 := fun h0 ↦ by
  obtain ⟨i, hi⟩ := exists_abs_eq_pi_norm a
  have hlow : 1 / Real.sqrt (Fintype.card ι) ≤ ‖WithLp.ofLp a‖ := by
    simpa [ha] using norm_div_sqrt_card_le_pi_norm a
  linarith [(softThreshold_eq_zero_iff hω a).mp h0 i]

end NormsAndSparsity

/-! ### 3. Two-branch $\ell_1$-regularized unit-sphere maximization -/

section L1SphereMaximization

variable {ι : Type*} [Fintype ι]

/-- The $\ell_1$-regularized linear objective $x \mapsto \langle a, x \rangle - \omega \|x\|_1$
on `EuclideanSpace ℝ ι`. -/
noncomputable def l1SphereObj (a : EuclideanSpace ℝ ι) (ω : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪a, x⟫_ℝ - ω * l1Norm x

/-- Definitional equality for `EuclideanSpace.l1SphereObj`. -/
lemma l1SphereObj_def (a : EuclideanSpace ℝ ι) (ω : ℝ) (x : EuclideanSpace ℝ ι) :
    l1SphereObj a ω x = ⟪a, x⟫_ℝ - ω * l1Norm x := rfl

private lemma coord_obj_le_softThreshold_mul {ω : ℝ} (hω : 0 ≤ ω) (r t : ℝ) :
    r * t - ω * |t| ≤ Real.softThreshold ω r * t := by
  rcases le_or_gt |r| ω with habs | habs
  · rw [Real.softThreshold_of_abs_le habs, zero_mul]
    nlinarith [le_abs_self (r * t), abs_mul r t, abs_nonneg t]
  · rcases lt_abs.mp habs with hr | hr
    · rw [Real.softThreshold_of_ge hω hr.le]; nlinarith [le_abs_self t]
    · rw [Real.softThreshold_of_le_neg hω (by linarith)]; nlinarith [neg_le_abs t]

private lemma l1SphereObj_le_inner_softThreshold {ω : ℝ} (hω : 0 ≤ ω)
    (a x : EuclideanSpace ℝ ι) : l1SphereObj a ω x ≤ ⟪softThreshold ω a, x⟫_ℝ := by
  rw [l1SphereObj_def, PiLp.inner_apply, PiLp.inner_apply, l1Norm_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [mul_comm, softThreshold_apply] using coord_obj_le_softThreshold_mul hω (a i) (x i)

/-- Norm of coordinatewise soft thresholding:
for $0 \le \omega$, $\|S_\omega(a)\|_2 = \sqrt{\sum_i (\max(|a_i| - \omega, 0))^2}$. -/
theorem norm_softThreshold_eq_sqrt_sum_max_sq {ω : ℝ} (hω : 0 ≤ ω) (a : EuclideanSpace ℝ ι) :
    ‖softThreshold ω a‖ = Real.sqrt (∑ i : ι, (max (|a i| - ω) 0) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt <| Finset.sum_congr rfl fun i _ ↦ by
    rw [Real.norm_eq_abs, softThreshold_apply, Real.abs_softThreshold hω]

/-- Global upper bound on the closed unit ball: for $0 \le \omega$ and $\|x\|_2 \le 1$,
$\langle a, x \rangle - \omega \|x\|_1 \le \|S_\omega(a)\|_2$. -/
theorem l1SphereObj_le_norm_softThreshold {ω : ℝ} (hω : 0 ≤ ω)
    (a x : EuclideanSpace ℝ ι) (hx : ‖x‖ ≤ 1) : l1SphereObj a ω x ≤ ‖softThreshold ω a‖ := by
  nlinarith [l1SphereObj_le_inner_softThreshold hω a x,
    real_inner_le_norm (softThreshold ω a) x, norm_nonneg (softThreshold ω a)]

/-- Two-branch closed-form maximizer of $x \mapsto \langle a, x \rangle - \omega \|x\|_1$ on the
unit sphere: $S_\omega(a) / \|S_\omega(a)\|_2$ when $S_\omega(a) \ne 0$, and
$\mathrm{sign}_1(a_{i_0}) e_{i_0}$ at a coordinate $i_0$ achieving $|a_{i_0}| = \|a\|_\infty$
when $S_\omega(a) = 0$. -/
noncomputable def sphereSoftThreshold [Nonempty ι] (a : EuclideanSpace ℝ ι) (ω : ℝ) :
    EuclideanSpace ℝ ι := by
  classical
  exact if softThreshold ω a ≠ 0 then (‖softThreshold ω a‖)⁻¹ • softThreshold ω a
  else
    let i₀ : ι := Classical.choose (exists_abs_eq_pi_norm a)
    Real.signOne (a i₀) • EuclideanSpace.single i₀ (1 : ℝ)

/-- Definitional equality for `EuclideanSpace.sphereSoftThreshold`. -/
lemma sphereSoftThreshold_def [Nonempty ι] [DecidableEq ι] (a : EuclideanSpace ℝ ι) (ω : ℝ) :
    sphereSoftThreshold a ω =
      if softThreshold ω a ≠ 0 then (‖softThreshold ω a‖)⁻¹ • softThreshold ω a
      else
        let i₀ : ι := Classical.choose (exists_abs_eq_pi_norm a)
        Real.signOne (a i₀) • EuclideanSpace.single i₀ (1 : ℝ) := by
  classical
  unfold sphereSoftThreshold; split_ifs with h
  · rfl
  · ext j; simp [PiLp.single_apply]

/-- Active-branch simplification of `EuclideanSpace.sphereSoftThreshold`. -/
theorem sphereSoftThreshold_of_softThreshold_ne_zero [Nonempty ι]
    {a : EuclideanSpace ℝ ι} {ω : ℝ} (h : softThreshold ω a ≠ 0) :
    sphereSoftThreshold a ω = (‖softThreshold ω a‖)⁻¹ • softThreshold ω a := by
  classical rw [sphereSoftThreshold_def, ite_eq_left h]

/-- `EuclideanSpace.sphereSoftThreshold a ω` always lies on the Euclidean unit sphere. -/
@[simp, grind =] theorem norm_sphereSoftThreshold [Nonempty ι] (a : EuclideanSpace ℝ ι) (ω : ℝ) :
    ‖sphereSoftThreshold a ω‖ = 1 := by
  classical
  rw [sphereSoftThreshold_def]; split_ifs with h
  · have hpos : 0 < ‖softThreshold ω a‖ := norm_pos_iff.mpr h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  · simp [norm_smul]

/-- `EuclideanSpace.sphereSoftThreshold a ω` is always nonzero. -/
theorem sphereSoftThreshold_ne_zero [Nonempty ι] (a : EuclideanSpace ℝ ι) (ω : ℝ) :
    sphereSoftThreshold a ω ≠ 0 := fun h0 ↦ by
  have h1 := norm_sphereSoftThreshold a ω; rw [h0, norm_zero] at h1; norm_num at h1

/-- Exact objective identity in the active regime: for $0 \le \omega$ and $S_\omega(a) \ne 0$,
`l1SphereObj a ω (sphereSoftThreshold a ω) = ‖softThreshold ω a‖`. -/
theorem l1SphereObj_sphereSoftThreshold_of_ne_zero [Nonempty ι] {ω : ℝ} (hω : 0 ≤ ω)
    {a : EuclideanSpace ℝ ι} (h : softThreshold ω a ≠ 0) :
    l1SphereObj a ω (sphereSoftThreshold a ω) = ‖softThreshold ω a‖ := by
  have hnorm_pos : 0 < ‖softThreshold ω a‖ := norm_pos_iff.mpr h
  rw [sphereSoftThreshold_of_softThreshold_ne_zero h, l1SphereObj_def, real_inner_smul_right,
    l1Norm_smul, abs_of_pos (inv_pos.mpr hnorm_pos)]
  have hcoord : ⟪a, softThreshold ω a⟫_ℝ - ω * l1Norm (softThreshold ω a) =
      ‖softThreshold ω a‖ ^ 2 := by
    rw [PiLp.inner_apply, l1Norm_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [softThreshold_apply, RCLike.inner_apply, conj_trivial]
    rcases le_or_gt |a i| ω with habs | habs
    · rw [Real.softThreshold_of_abs_le habs]; simp
    · rcases lt_abs.mp habs with hai | hai
      · rw [Real.softThreshold_of_ge hω hai.le, abs_of_nonneg (by linarith)]; ring
      · rw [Real.softThreshold_of_le_neg hω (by linarith), abs_of_nonpos (by linarith)]; ring
  calc (‖softThreshold ω a‖)⁻¹ * ⟪a, softThreshold ω a⟫_ℝ -
        ω * ((‖softThreshold ω a‖)⁻¹ * l1Norm (softThreshold ω a))
      = (‖softThreshold ω a‖)⁻¹ * ‖softThreshold ω a‖ ^ 2 := by rw [← hcoord]; ring
    _ = ‖softThreshold ω a‖ := by field_simp [hnorm_pos.ne']

/-- Unconditional strict inner-product positivity: for every $a \ne 0$ and $\omega \ge 0$,
$\langle a, \mathrm{sphereSoftThreshold}(a, \omega) \rangle > 0$. -/
theorem inner_sphereSoftThreshold_pos [Nonempty ι] {a : EuclideanSpace ℝ ι} (ha : a ≠ 0)
    {ω : ℝ} (hω : 0 ≤ ω) : 0 < ⟪a, sphereSoftThreshold a ω⟫_ℝ := by
  classical
  by_cases hs : softThreshold ω a ≠ 0
  · have hobj := l1SphereObj_sphereSoftThreshold_of_ne_zero hω hs; rw [l1SphereObj_def] at hobj
    linarith [norm_pos_iff.mpr hs, mul_nonneg hω (l1Norm_nonneg (sphereSoftThreshold a ω))]
  · push Not at hs
    rw [sphereSoftThreshold_def, ite_eq_right (not_not.mpr hs), real_inner_smul_right,
      EuclideanSpace.inner_single_right]
    simp only [starRingEnd_apply, star_trivial, one_mul, Real.signOne_mul_self_eq_abs,
      Classical.choose_spec (exists_abs_eq_pi_norm a)]
    exact norm_pos_iff.mpr (by simpa [WithLp.ofLp_eq_zero] using ha)

/-- Active-regime global optimality on the closed unit ball `{x | ‖x‖ ≤ 1}`. -/
theorem isMaxOn_l1SphereObj_closedBall_of_ne_zero [Nonempty ι] {ω : ℝ} (hω : 0 ≤ ω)
    {a : EuclideanSpace ℝ ι} (h : softThreshold ω a ≠ 0) :
    IsMaxOn (l1SphereObj a ω) {x : EuclideanSpace ℝ ι | ‖x‖ ≤ 1} (sphereSoftThreshold a ω) := by
  intro x hx; simp only [Set.mem_ofPred_eq] at hx
  rw [l1SphereObj_sphereSoftThreshold_of_ne_zero hω h]
  exact l1SphereObj_le_norm_softThreshold hω a x hx

/-- Active-regime global optimality on the unit sphere `{x | ‖x‖ = 1}`. -/
theorem isMaxOn_l1SphereObj_sphere_of_ne_zero [Nonempty ι] {ω : ℝ} (hω : 0 ≤ ω)
    {a : EuclideanSpace ℝ ι} (h : softThreshold ω a ≠ 0) :
    IsMaxOn (l1SphereObj a ω) {x : EuclideanSpace ℝ ι | ‖x‖ = 1} (sphereSoftThreshold a ω) := by
  intro x hx; simp only [Set.mem_ofPred_eq] at hx
  rw [l1SphereObj_sphereSoftThreshold_of_ne_zero hω h]
  exact l1SphereObj_le_norm_softThreshold hω a x hx.le

/-- Active-regime uniqueness of the maximizer on the closed unit ball (and unit sphere). -/
theorem eq_sphereSoftThreshold_of_l1SphereObj_eq_norm_softThreshold [Nonempty ι]
    {ω : ℝ} (hω : 0 ≤ ω) {a x : EuclideanSpace ℝ ι} (h : softThreshold ω a ≠ 0)
    (hx : ‖x‖ ≤ 1) (heq : l1SphereObj a ω x = ‖softThreshold ω a‖) :
    x = sphereSoftThreshold a ω := by
  set s := softThreshold ω a
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr h
  have h1 := l1SphereObj_le_inner_softThreshold hω a x
  have hcs := real_inner_le_norm s x
  have hinner_eq : ⟪s, x⟫_ℝ = ‖s‖ := le_antisymm (by nlinarith) (heq ▸ h1)
  have hnorm_x : ‖x‖ = 1 := le_antisymm hx (by nlinarith)
  have hdiff_sq : ‖x - (‖s‖)⁻¹ • s‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs_pos), hnorm_x, real_inner_comm, hinner_eq]
    field_simp [hs_pos.ne']; ring
  rw [sphereSoftThreshold_of_softThreshold_ne_zero h]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

/-- Deadzone upper bound on the unit sphere: if $0 \le \omega$, $S_\omega(a) = 0$, and
$\|x\|_2 = 1$, then $\langle a, x \rangle - \omega \|x\|_1 \le \|a\|_\infty - \omega$. -/
theorem l1SphereObj_le_pi_norm_sub_of_softThreshold_eq_zero {ω : ℝ} (hω : 0 ≤ ω)
    {a x : EuclideanSpace ℝ ι} (h : softThreshold ω a = 0) (hx : ‖x‖ = 1) :
    l1SphereObj a ω x ≤ ‖WithLp.ofLp a‖ - ω := by
  have hpi_le : ‖WithLp.ofLp a‖ ≤ ω := by
    rw [Pi.norm_def]
    exact_mod_cast Finset.sup_le (a := (⟨ω, hω⟩ : NNReal)) fun i _ ↦ by
      change (‖a i‖ : ℝ) ≤ ω
      simpa only [Real.norm_eq_abs] using (softThreshold_eq_zero_iff hω a).mp h i
  have hinner : ⟪a, x⟫_ℝ ≤ ‖WithLp.ofLp a‖ * l1Norm x := by
    rw [PiLp.inner_apply, l1Norm_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc x i * a i ≤ |a i| * |x i| := by rw [mul_comm, ← abs_mul]; exact le_abs_self _
      _ ≤ ‖WithLp.ofLp a‖ * |x i| :=
        mul_le_mul_of_nonneg_right (abs_apply_le_pi_norm a i) (abs_nonneg _)
  rw [l1SphereObj_def]; nlinarith [one_le_l1Norm_of_norm_eq_one hx]

/-- Objective evaluation at any signed coordinate basis vector achieving
$|a_{\hat{\imath}}| = \|a\|_\infty$: its value is $\|a\|_\infty - \omega$. -/
theorem l1SphereObj_single_signOne_of_max_abs [DecidableEq ι] (ω : ℝ)
    {a : EuclideanSpace ℝ ι} {iHat : ι} (hi : |a iHat| = ‖WithLp.ofLp a‖) :
    l1SphereObj a ω (Real.signOne (a iHat) • EuclideanSpace.single iHat (1 : ℝ)) =
      ‖WithLp.ofLp a‖ - ω := by
  rw [l1SphereObj_def, real_inner_smul_right, EuclideanSpace.inner_single_right,
    l1Norm_smul, l1Norm_single]
  simp [Real.signOne_mul_self_eq_abs, hi]

/-- Deadzone global optimality on the unit sphere for any signed coordinate basis vector at a
coordinate achieving $|a_{\hat{\imath}}| = \|a\|_\infty$. -/
theorem isMaxOn_l1SphereObj_single_signOne_of_max_abs [DecidableEq ι] {ω : ℝ} (hω : 0 ≤ ω)
    {a : EuclideanSpace ℝ ι} (h : softThreshold ω a = 0)
    {iHat : ι} (hi : |a iHat| = ‖WithLp.ofLp a‖) :
    IsMaxOn (l1SphereObj a ω) {x : EuclideanSpace ℝ ι | ‖x‖ = 1}
      (Real.signOne (a iHat) • EuclideanSpace.single iHat (1 : ℝ)) := by
  intro x hx; simp only [Set.mem_ofPred_eq] at hx
  rw [l1SphereObj_single_signOne_of_max_abs ω hi]
  exact l1SphereObj_le_pi_norm_sub_of_softThreshold_eq_zero hω h hx

/-- Objective value of `sphereSoftThreshold a ω` in the deadzone regime $S_\omega(a) = 0$. -/
theorem l1SphereObj_sphereSoftThreshold_of_eq_zero [Nonempty ι] {a : EuclideanSpace ℝ ι}
    {ω : ℝ} (h : softThreshold ω a = 0) :
    l1SphereObj a ω (sphereSoftThreshold a ω) = ‖WithLp.ofLp a‖ - ω := by
  classical
  rw [sphereSoftThreshold_def, ite_eq_right (not_not.mpr h)]
  exact l1SphereObj_single_signOne_of_max_abs ω (Classical.choose_spec (exists_abs_eq_pi_norm a))

/-- Unified global optimality of `sphereSoftThreshold a ω` on the Euclidean unit sphere for every
$a \in \mathbb{R}^\iota$ and every $\omega \ge 0$ (Luss–Teboulle). -/
theorem isMaxOn_l1SphereObj_sphereSoftThreshold [Nonempty ι] {ω : ℝ} (hω : 0 ≤ ω)
    (a : EuclideanSpace ℝ ι) :
    IsMaxOn (l1SphereObj a ω) {x : EuclideanSpace ℝ ι | ‖x‖ = 1} (sphereSoftThreshold a ω) := by
  by_cases h : softThreshold ω a ≠ 0
  · exact isMaxOn_l1SphereObj_sphere_of_ne_zero hω h
  · push Not at h; intro x hx; simp only [Set.mem_ofPred_eq] at hx
    rw [l1SphereObj_sphereSoftThreshold_of_eq_zero h]
    exact l1SphereObj_le_pi_norm_sub_of_softThreshold_eq_zero hω h hx

private lemma sSup_image_eq_of_isMaxOn {α : Type*} {f : α → ℝ} {s : Set α} {x₀ : α}
    (hx₀ : x₀ ∈ s) (hmax : IsMaxOn f s x₀) : sSup (f '' s) = f x₀ :=
  le_antisymm
    (csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx))
    (le_csSup ⟨f x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩ ⟨x₀, hx₀, rfl⟩)

/-- Exact closed-form supremum of $x \mapsto \langle a, x \rangle - \omega \|x\|_1$ over the
Euclidean unit sphere for $0 \le \omega$. -/
theorem sSup_l1SphereObj_sphere [Nonempty ι] {ω : ℝ} (hω : 0 ≤ ω) (a : EuclideanSpace ℝ ι) :
    sSup (l1SphereObj a ω '' {x : EuclideanSpace ℝ ι | ‖x‖ = 1}) =
      if softThreshold ω a ≠ 0 then ‖softThreshold ω a‖ else ‖WithLp.ofLp a‖ - ω := by
  rw [sSup_image_eq_of_isMaxOn (norm_sphereSoftThreshold a ω)
    (isMaxOn_l1SphereObj_sphereSoftThreshold hω a)]
  split_ifs with hs
  · exact l1SphereObj_sphereSoftThreshold_of_ne_zero hω hs
  · exact l1SphereObj_sphereSoftThreshold_of_eq_zero (not_not.mp hs)

/-- In the active regime $S_\omega(a) \ne 0$ ($0 \le \omega$), the closed unit ball and the unit
sphere share the same supremum $\|S_\omega(a)\|_2$. -/
theorem sSup_l1SphereObj_closedBall_eq_sphere_of_ne_zero [Nonempty ι] {ω : ℝ} (hω : 0 ≤ ω)
    {a : EuclideanSpace ℝ ι} (h : softThreshold ω a ≠ 0) :
    sSup (l1SphereObj a ω '' {x : EuclideanSpace ℝ ι | ‖x‖ ≤ 1}) =
      sSup (l1SphereObj a ω '' {x : EuclideanSpace ℝ ι | ‖x‖ = 1}) := by
  rw [sSup_image_eq_of_isMaxOn (norm_sphereSoftThreshold a ω).le
    (isMaxOn_l1SphereObj_closedBall_of_ne_zero hω h),
    sSup_l1SphereObj_sphere hω a, ite_eq_left h, l1SphereObj_sphereSoftThreshold_of_ne_zero hω h]

end L1SphereMaximization

/-! ### 4. Unit-sphere soft-thresholding energy $\xi(\iota, \omega)$ and KKT analysis -/

section SoftThresholdEnergy

variable {ι : Type*} [Fintype ι]

/-- Soft-thresholding energy $\sum_{i \in \iota} (\max(|x_i| - \omega, 0))^2$ on
`EuclideanSpace ℝ ι`. -/
def softThresholdEnergy (ω : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, (max (|x i| - ω) 0) ^ 2

/-- Definitional equality for `EuclideanSpace.softThresholdEnergy`. -/
lemma softThresholdEnergy_def (ω : ℝ) (x : EuclideanSpace ℝ ι) :
    softThresholdEnergy ω x = ∑ i : ι, (max (|x i| - ω) 0) ^ 2 := rfl

/-- For $0 \le \omega$, `softThresholdEnergy ω x` equals $\|S_\omega(x)\|_2^2$. -/
theorem softThresholdEnergy_eq_norm_sq {ω : ℝ} (hω : 0 ≤ ω) (x : EuclideanSpace ℝ ι) :
    softThresholdEnergy ω x = ‖softThreshold ω x‖ ^ 2 := by
  rw [softThresholdEnergy_def, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [softThreshold_apply, ← sq_abs (Real.softThreshold ω (x i)), Real.abs_softThreshold hω]

end SoftThresholdEnergy

section SoftThresholdEnergyInf

/-- Minimum soft-thresholding energy $\xi(\iota, \omega)$ over the Euclidean unit sphere. -/
noncomputable def sphereSoftThresholdInf (ι : Type*) [Fintype ι] (ω : ℝ) : ℝ :=
  sInf (softThresholdEnergy ω '' {x : EuclideanSpace ℝ ι | ‖x‖ = 1})

/-- Definitional equality for `EuclideanSpace.sphereSoftThresholdInf`. -/
lemma sphereSoftThresholdInf_def (ι : Type*) [Fintype ι] (ω : ℝ) :
    sphereSoftThresholdInf ι ω =
      sInf (softThresholdEnergy ω '' {x : EuclideanSpace ℝ ι | ‖x‖ = 1}) := rfl

private noncomputable def uniformUnitVec (ι : Type*) [Fintype ι] : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ) / Real.sqrt (Fintype.card ι))

end SoftThresholdEnergyInf

section SoftThresholdEnergyMain

variable {ι : Type*} [Fintype ι]

private lemma norm_uniformUnitVec [Nonempty ι] : ‖uniformUnitVec ι‖ = 1 := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ‖uniformUnitVec ι‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [uniformUnitVec, PiLp.toLp_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      one_div, inv_pow, Real.sq_sqrt hpos.le]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (uniformUnitVec ι)]

private lemma sInf_image_eq_of_isMinOn {α : Type*} {f : α → ℝ} {s : Set α} {x₀ : α}
    (hx₀ : x₀ ∈ s) (hmin : ∀ x ∈ s, f x₀ ≤ f x) : sInf (f '' s) = f x₀ :=
  le_antisymm
    (csInf_le ⟨f x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx⟩ ⟨x₀, hx₀, rfl⟩)
    (le_csInf ⟨_, ⟨x₀, hx₀, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx))

/-- When $\omega \ge 1 / \sqrt{|\iota|}$, the uniform unit vector lies in the deadzone, so
$\xi(\iota, \omega) = 0$. -/
theorem sphereSoftThresholdInf_eq_zero_of_ge [Nonempty ι] {ω : ℝ}
    (hω : 1 / Real.sqrt (Fintype.card ι) ≤ ω) : sphereSoftThresholdInf ι ω = 0 := by
  have hval : softThresholdEnergy ω (uniformUnitVec ι) = 0 := by
    rw [softThresholdEnergy_def]
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
    have hpos : 0 ≤ (1 : ℝ) / Real.sqrt (Fintype.card ι) := by positivity
    rw [show |(uniformUnitVec ι) _| = 1 / Real.sqrt (Fintype.card ι) from abs_of_nonneg hpos,
      max_eq_right (by linarith), sq, mul_zero]
  rw [sphereSoftThresholdInf_def, sInf_image_eq_of_isMinOn norm_uniformUnitVec fun x _ ↦
    hval.symm ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, hval]

/-- Sharp lower bound on the soft-thresholded norm of any unit vector:
for $\|x\|_2 = 1$ and $0 \le \omega$, $1 - \omega \sqrt{|\iota|} \le \|S_\omega(x)\|_2$. -/
theorem one_sub_mul_sqrt_le_norm_softThreshold {x : EuclideanSpace ℝ ι} (hx : ‖x‖ = 1)
    {ω : ℝ} (hω : 0 ≤ ω) : 1 - ω * Real.sqrt (Fintype.card ι) ≤ ‖softThreshold ω x‖ := by
  have hres : ‖x - softThreshold ω x‖ ≤ ω * Real.sqrt (Fintype.card ι) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hω (Real.sqrt_nonneg _)),
      EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : ι, (x i - (softThreshold ω x) i) ^ 2
        ≤ ∑ _i : ι, ω ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [softThreshold_apply]
          have hsub : |x i - Real.softThreshold ω (x i)| ≤ ω := by
            rw [abs_sub_comm]; exact Real.abs_softThreshold_sub_self_le hω (x i)
          exact sq_le_sq' (by linarith [(abs_le.mp hsub).1]) (abs_le.mp hsub).2
      _ = ω ^ 2 * Fintype.card ι := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have htri : ‖x‖ ≤ ‖softThreshold ω x‖ + ‖x - softThreshold ω x‖ := by
    simpa [add_sub_cancel] using norm_add_le (softThreshold ω x) (x - softThreshold ω x)
  linarith

private lemma card_mul_inv_sqrt_sub_sq {n : ℕ} (hn : n ≠ 0) (ω : ℝ) :
    (n : ℝ) * (1 / Real.sqrt n - ω) ^ 2 = (1 - ω * Real.sqrt n) ^ 2 := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hpos
  field_simp [hsqrt_pos.ne']; nlinarith [Real.sq_sqrt hpos.le]

/-- Pointwise unit-sphere energy lower bound: for $\|x\|_2 = 1$ and
$0 \le \omega \le 1 / \sqrt{|\iota|}$,
$|\iota| (1 / \sqrt{|\iota|} - \omega)^2 \le \mathrm{softThresholdEnergy}(\omega, x)$. -/
theorem sq_one_sub_mul_sqrt_le_softThresholdEnergy {x : EuclideanSpace ℝ ι} (hx : ‖x‖ = 1)
    {ω : ℝ} (hω : 0 ≤ ω) (hω_le : ω ≤ 1 / Real.sqrt (Fintype.card ι)) :
    (Fintype.card ι : ℝ) * (1 / Real.sqrt (Fintype.card ι) - ω) ^ 2 ≤
      softThresholdEnergy ω x := by
  by_cases hcard : Fintype.card ι = 0
  · rw [hcard, Nat.cast_zero, zero_mul, softThresholdEnergy_eq_norm_sq hω]; exact sq_nonneg _
  · have hsqrt_pos : 0 < Real.sqrt (Fintype.card ι) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))
    have hnonneg : 0 ≤ 1 - ω * Real.sqrt (Fintype.card ι) := by
      linarith [(le_div_iff₀ hsqrt_pos).mp hω_le]
    rw [card_mul_inv_sqrt_sub_sq hcard ω, softThresholdEnergy_eq_norm_sq hω]
    exact sq_le_sq' (by linarith [norm_nonneg (softThreshold ω x)])
      (one_sub_mul_sqrt_le_norm_softThreshold hx hω)

/-- Exact minimum soft-thresholding energy on the unit sphere in the active regime
$0 \le \omega \le 1 / \sqrt{|\iota|}$, attained at the uniform unit vector. -/
theorem sphereSoftThresholdInf_eq_of_le [Nonempty ι] {ω : ℝ} (hω : 0 ≤ ω)
    (hω_le : ω ≤ 1 / Real.sqrt (Fintype.card ι)) :
    sphereSoftThresholdInf ι ω =
      (Fintype.card ι : ℝ) * (1 / Real.sqrt (Fintype.card ι) - ω) ^ 2 := by
  have hval : softThresholdEnergy ω (uniformUnitVec ι) =
      (Fintype.card ι : ℝ) * (1 / Real.sqrt (Fintype.card ι) - ω) ^ 2 := by
    rw [softThresholdEnergy_def]
    have hpos : 0 ≤ (1 : ℝ) / Real.sqrt (Fintype.card ι) := by positivity
    simp only [uniformUnitVec, PiLp.toLp_apply, abs_of_nonneg hpos,
      max_eq_left (sub_nonneg.mpr hω_le), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sphereSoftThresholdInf_def, sInf_image_eq_of_isMinOn norm_uniformUnitVec fun x hx ↦
    hval.symm ▸ sq_one_sub_mul_sqrt_le_softThresholdEnergy hx hω hω_le, hval]

/-- First-order KKT stationarity condition for the unit-sphere soft-thresholding energy:
$\|x\|_2 = 1$ and $S_\omega(x_i) = \lambda x_i$ for all $i \in \iota$. -/
def IsSphereEnergyKKT (ω lam : ℝ) (x : EuclideanSpace ℝ ι) : Prop :=
  ‖x‖ = 1 ∧ ∀ i : ι, Real.softThreshold ω (x i) = lam * x i

/-- Definitional equality for `EuclideanSpace.IsSphereEnergyKKT`. -/
lemma isSphereEnergyKKT_def (ω lam : ℝ) (x : EuclideanSpace ℝ ι) :
    IsSphereEnergyKKT ω lam x = (‖x‖ = 1 ∧ ∀ i : ι, Real.softThreshold ω (x i) = lam * x i) := rfl

/-- Logical equivalence characterizing `EuclideanSpace.IsSphereEnergyKKT`. -/
@[simp, grind =] lemma isSphereEnergyKKT_iff (ω lam : ℝ) (x : EuclideanSpace ℝ ι) :
    IsSphereEnergyKKT ω lam x ↔ ‖x‖ = 1 ∧ ∀ i : ι, Real.softThreshold ω (x i) = lam * x i :=
  Iff.rfl

private lemma mul_abs_eq_sub_of_softThreshold_eq {ω lam t : ℝ} (hω : 0 ≤ ω) (ht : ω < |t|)
    (heq : Real.softThreshold ω t = lam * t) : lam * |t| = |t| - ω := by
  rcases lt_abs.mp ht with hp | hn
  · rw [Real.softThreshold_of_ge hω hp.le] at heq; rw [abs_of_pos (by linarith)]; linarith
  · rw [Real.softThreshold_of_le_neg hω (by linarith)] at heq
    rw [abs_of_neg (by linarith)]; linarith

/-- Structure theorem for KKT stationary points of the unit-sphere soft-thresholding energy:
if $0 < \omega < 1 / \sqrt{|\iota|}$ and $(x, \lambda)$ satisfies `IsSphereEnergyKKT ω lam x`,
then $0 < \lambda < 1$, every active coordinate has magnitude $\omega / (1 - \lambda) =
1 / \sqrt{\|x\|_0}$, every coordinate with $|x_i| \le \omega$ vanishes, $\|x\|_0 > 0$, and the
energy equals $\|x\|_0 (1 / \sqrt{\|x\|_0} - \omega)^2$. -/
theorem IsSphereEnergyKKT.abs_eq_inv_sqrt_l0Norm [Nonempty ι] {ω lam : ℝ}
    {x : EuclideanSpace ℝ ι} (hω : 0 < ω) (hω_lt : ω < 1 / Real.sqrt (Fintype.card ι))
    (hkkt : IsSphereEnergyKKT ω lam x) :
    0 < lam ∧ lam < 1 ∧ (∀ i : ι, ω < |x i| → |x i| = ω / (1 - lam)) ∧
      (∀ i : ι, |x i| ≤ ω → x i = 0) ∧ 0 < l0Norm x ∧
      (∀ i : ι, x i ≠ 0 → |x i| = 1 / Real.sqrt (l0Norm x)) ∧
      softThresholdEnergy ω x = (l0Norm x : ℝ) * (1 / Real.sqrt (l0Norm x) - ω) ^ 2 := by
  classical
  obtain ⟨hx_norm, hstat⟩ := hkkt
  have hne_st := softThreshold_ne_zero_of_lt_inv_sqrt_card hx_norm hω.le hω_lt
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, ω < |x i₀| := by
    by_contra hall; push Not at hall; exact hne_st ((softThreshold_eq_zero_iff hω.le x).mpr hall)
  have hlam_eq := mul_abs_eq_sub_of_softThreshold_eq hω.le hi₀ (hstat i₀)
  have hxi₀_pos : 0 < |x i₀| := hω.trans hi₀
  have hlam_pos : 0 < lam := by nlinarith
  have hlam_lt : lam < 1 := by nlinarith
  have hactive_abs : ∀ i : ι, ω < |x i| → |x i| = ω / (1 - lam) := fun i hi ↦ by
    have hm := mul_abs_eq_sub_of_softThreshold_eq hω.le hi (hstat i)
    exact eq_div_of_mul_eq (by linarith) (by linarith)
  have hdead_zero : ∀ i : ι, |x i| ≤ ω → x i = 0 := fun i hi ↦ by
    have h0 := hstat i; rw [Real.softThreshold_of_abs_le hi] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hlam_pos.ne'
  have hl0_pos : 0 < l0Norm x := l0Norm_pos_of_ne_zero fun hx0 ↦ by
    rw [hx0, norm_zero] at hx_norm; norm_num at hx_norm
  set c : ℝ := ω / (1 - lam)
  have hnz_gt : ∀ i : ι, x i ≠ 0 → ω < |x i| := fun i hi ↦ by
    by_contra hle; push Not at hle; exact hi (hdead_zero i hle)
  have hnz_abs : ∀ i : ι, x i ≠ 0 → |x i| = c := fun i hi ↦ hactive_abs i (hnz_gt i hi)
  set S : Finset ι := Finset.univ.filter (fun i : ι ↦ x i ≠ 0)
  have hsum_sq : (l0Norm x : ℝ) * c ^ 2 = 1 := by
    have h1 : ∑ i : ι, (x i) ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hx_norm, one_pow]
    have h2 : ∑ i : ι, (x i) ^ 2 = ∑ _i ∈ S, c ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hiS ↦ by
        simp [show x i = 0 by simpa [S] using hiS])]
      exact Finset.sum_congr rfl fun i hiS ↦ by
        rw [← sq_abs (x i), hnz_abs i (Finset.mem_filter.mp hiS).2]
    rw [h2, Finset.sum_const, nsmul_eq_mul] at h1; simpa [l0Norm, S] using h1
  have hl0_real_pos : (0 : ℝ) < l0Norm x := Nat.cast_pos.mpr hl0_pos
  have hc_eq : c = 1 / Real.sqrt (l0Norm x) := by
    have hcsq : c ^ 2 = (1 / Real.sqrt (l0Norm x)) ^ 2 := by
      rw [one_div, inv_pow, Real.sq_sqrt hl0_real_pos.le]
      exact eq_inv_of_mul_eq_one_right (by linarith)
    nlinarith [div_nonneg hω.le (show 0 ≤ 1 - lam by linarith),
      show (0 : ℝ) ≤ 1 / Real.sqrt (l0Norm x) by positivity]
  have henergy : softThresholdEnergy ω x = (l0Norm x : ℝ) * (1 / Real.sqrt (l0Norm x) - ω) ^ 2 := by
    rw [softThresholdEnergy_def, ← Finset.sum_subset (Finset.subset_univ S) (fun i _ hiS ↦ by
      rw [show x i = 0 by simpa [S] using hiS, abs_zero, max_eq_right (by linarith), sq, mul_zero])]
    have hterm : ∑ i ∈ S, (max (|x i| - ω) 0) ^ 2 =
        ∑ _i ∈ S, (1 / Real.sqrt (l0Norm x) - ω) ^ 2 := Finset.sum_congr rfl fun i hiS ↦ by
      have hxi : x i ≠ 0 := (Finset.mem_filter.mp hiS).2
      rw [(hnz_abs i hxi).trans hc_eq,
        max_eq_left (by linarith [hnz_gt i hxi, (hnz_abs i hxi).trans hc_eq])]
    rw [hterm, Finset.sum_const, nsmul_eq_mul]; simp [l0Norm, S]
  exact ⟨hlam_pos, hlam_lt, hactive_abs, hdead_zero, hl0_pos,
    fun i hi ↦ (hnz_abs i hi).trans hc_eq, henergy⟩

/-- Sparsified inner-product lower bound on the unit sphere: for $\|x\|_2 = 1$ and
$0 \le \omega < 1 / \sqrt{|\iota|}$, both $\sqrt{\xi(\iota, \omega)} + \omega$ and
$1 - \omega \sqrt{|\iota|} + \omega$ lower-bound
$\langle x, \mathrm{sphereSoftThreshold}(x, \omega) \rangle$. -/
theorem one_sub_mul_sqrt_add_le_inner_sphereSoftThreshold [Nonempty ι]
    {x : EuclideanSpace ℝ ι} (hx : ‖x‖ = 1) {ω : ℝ} (hω : 0 ≤ ω)
    (hω_lt : ω < 1 / Real.sqrt (Fintype.card ι)) :
    Real.sqrt (sphereSoftThresholdInf ι ω) + ω ≤ ⟪x, sphereSoftThreshold x ω⟫_ℝ ∧
      1 - ω * Real.sqrt (Fintype.card ι) + ω ≤ ⟪x, sphereSoftThreshold x ω⟫_ℝ := by
  have hobj := l1SphereObj_sphereSoftThreshold_of_ne_zero hω
    (softThreshold_ne_zero_of_lt_inv_sqrt_card hx hω hω_lt)
  rw [l1SphereObj_def] at hobj
  have hl1 := one_le_l1Norm_of_norm_eq_one (norm_sphereSoftThreshold x ω)
  have hlow := one_sub_mul_sqrt_le_norm_softThreshold hx hω
  have hnonneg : 0 ≤ 1 - ω * Real.sqrt (Fintype.card ι) := by
    linarith [(le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))).mp hω_lt.le]
  have hinf_sqrt : Real.sqrt (sphereSoftThresholdInf ι ω) = 1 - ω * Real.sqrt (Fintype.card ι) := by
    rw [sphereSoftThresholdInf_eq_of_le hω hω_lt.le,
      card_mul_inv_sqrt_sub_sq Fintype.card_ne_zero ω, Real.sqrt_sq hnonneg]
  have hinner : 1 - ω * Real.sqrt (Fintype.card ι) + ω ≤ ⟪x, sphereSoftThreshold x ω⟫_ℝ := by
    nlinarith
  exact ⟨by rwa [hinf_sqrt], hinner⟩

end SoftThresholdEnergyMain

/-! ### 5. Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Concrete `Fin 2` witnesses confirming both branches of `EuclideanSpace.sphereSoftThreshold`,
positive and negative KKT stationarity instances, and sharpness of the threshold
$\omega = 1 / \sqrt{2}$ for `sphereSoftThresholdInf (Fin 2) ω`. -/
theorem exists_fin_two_sphereSoftThreshold_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (∃ (a : EuclideanSpace ℝ (Fin 2)) (ω : ℝ),
        ‖a‖ = 1 ∧ 0 < ω ∧ softThreshold ω a ≠ 0 ∧
          sphereSoftThreshold a ω = EuclideanSpace.single 0 1 ∧
          sSup (l1SphereObj a ω '' {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1}) = 1 / 2 ∧
          IsSphereEnergyKKT ω (1 / 2) a ∧ ¬ IsSphereEnergyKKT ω 1 a) ∧
      (∃ (a : EuclideanSpace ℝ (Fin 2)) (ω : ℝ),
        ‖a‖ = 1 ∧ 0 < ω ∧ softThreshold ω a = 0 ∧
          0 < ⟪a, sphereSoftThreshold a ω⟫_ℝ ∧
          sSup (l1SphereObj a ω '' {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1}) =
            1 / Real.sqrt 2 - 1) ∧
      sphereSoftThresholdInf (Fin 2) (1 / Real.sqrt 2) = 0 ∧
      0 < sphereSoftThresholdInf (Fin 2) (1 / 2) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · set e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hcoord : ∀ i : Fin 2, Real.softThreshold (1 / 2) (e0 i) = (1 / 2 : ℝ) * e0 i := fun i ↦ by
      fin_cases i
      · change Real.softThreshold (1 / 2) (e0 0) = (1 / 2 : ℝ) * e0 0
        rw [PiLp.single_eq_same, Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num
      · change Real.softThreshold (1 / 2) (e0 1) = (1 / 2 : ℝ) * e0 1
        rw [PiLp.single_eq_of_ne (p := 2) (by decide : (1 : Fin 2) ≠ 0),
          Real.softThreshold_zero_right_of_nonneg (by norm_num), mul_zero]
    have hs : softThreshold (1 / 2) e0 = (1 / 2 : ℝ) • e0 := by ext i; exact hcoord i
    have hs_ne : softThreshold (1 / 2) e0 ≠ 0 := by
      rw [hs]; exact smul_ne_zero (by norm_num) (by simp [e0])
    refine ⟨e0, 1 / 2, by simp [e0], by norm_num, hs_ne, ?_, ?_, ⟨by simp [e0], hcoord⟩, ?_⟩
    · rw [sphereSoftThreshold_of_softThreshold_ne_zero hs_ne, hs, norm_smul, PiLp.norm_single,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.norm_eq_abs,
        abs_one, mul_one, smul_smul]; norm_num
    · rw [sSup_l1SphereObj_sphere (by norm_num), ite_eq_left hs_ne, hs, norm_smul,
        PiLp.norm_single]; norm_num
    · intro hkkt; have h0 := hkkt.2 0; rw [hcoord 0, PiLp.single_eq_same] at h0; norm_num at h0
  · set u : EuclideanSpace ℝ (Fin 2) := uniformUnitVec (Fin 2)
    have hu_norm : ‖u‖ = 1 := norm_uniformUnitVec
    have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have hinv_le : 1 / Real.sqrt 2 ≤ (1 : ℝ) :=
      (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr
        ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
    have hu_coord : ∀ i : Fin 2, |u i| = 1 / Real.sqrt 2 := fun i ↦ by
      change |(1 : ℝ) / Real.sqrt (Fintype.card (Fin 2))| = 1 / Real.sqrt 2
      rw [Fintype.card_fin, Nat.cast_ofNat, abs_of_pos (by positivity)]
    have hst_zero : softThreshold 1 u = 0 :=
      (softThreshold_eq_zero_iff (by norm_num) u).mpr fun i ↦ (hu_coord i).le.trans hinv_le
    have hpi : ‖WithLp.ofLp u‖ = 1 / Real.sqrt 2 := by
      obtain ⟨i, hi⟩ := exists_abs_eq_pi_norm u; rw [← hi, hu_coord i]
    refine ⟨u, 1, hu_norm, by norm_num, hst_zero,
      inner_sphereSoftThreshold_pos hu_ne (by norm_num), ?_⟩
    rw [sSup_l1SphereObj_sphere (by norm_num), ite_eq_right (not_not.mpr hst_zero), hpi]
  · simpa [Fintype.card_fin] using
      sphereSoftThresholdInf_eq_zero_of_ge (ι := Fin 2) (ω := 1 / Real.sqrt 2)
        (by rw [Fintype.card_fin, Nat.cast_ofNat])
  · have hlt : (1 / 2 : ℝ) < 1 / Real.sqrt (Fintype.card (Fin 2)) := by
      rw [Fintype.card_fin, Nat.cast_ofNat, one_div_lt_one_div (by norm_num)
        (Real.sqrt_pos.mpr (by norm_num)), Real.sqrt_lt' (by norm_num)]; norm_num
    rw [sphereSoftThresholdInf_eq_of_le (by norm_num) hlt.le]
    exact mul_pos (by simp : (0 : ℝ) < Fintype.card (Fin 2)) (sq_pos_of_pos (sub_pos.mpr hlt))

end Witnesses

end EuclideanSpace
