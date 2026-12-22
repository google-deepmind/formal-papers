module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Heaviside Step Functions and Real Positive/Negative Part Calculus

Right- and left-continuous Heaviside step functions on $\mathbb{R}$, their distributional
derivative identities against compactly supported $C^1$ test functions, real positive and
negative part calculus (`max x 0` and `max (-x) 0`), almost-everywhere chain rule for
`posPart ∘ u` with $u \in C^1(\mathbb{R})$, and integration by parts via absolute continuity on
compact intervals.

## Main declarations

* `CutoffMollifier.heavisideStep`, `CutoffMollifier.heavisideLeft`: right-continuous and
  left-continuous Heaviside step functions $\mathbf{1}_{[0,\infty)}$ and $\mathbf{1}_{(0,\infty)}$
  with algebraic, order, measurability, one-sided continuity, and jump-discontinuity API.
* `CutoffMollifier.integral_heavisideStep_mul_deriv`,
  `CutoffMollifier.integral_heavisideLeft_mul_deriv`,
  `CutoffMollifier.integral_heavisideStep_sub_mul_deriv`: distributional derivative identities
  $\int_{\mathbb{R}} H(x - a)\,\varphi'(x)\,\mathrm{d}x = -\varphi(a)$ for compactly supported
  $C^1$ test functions $\varphi$.
* `CutoffMollifier.posPart`, `CutoffMollifier.negPart`: real positive and negative parts
  $x_+ = \max(x, 0)$ and $x_- = \max(-x, 0)$ with algebraic decompositions, monotonicity,
  $1$-Lipschitz continuity, measurability, and convexity.
* `CutoffMollifier.hasDerivAt_posPart_of_pos`, `CutoffMollifier.hasDerivAt_posPart_of_neg`,
  `CutoffMollifier.not_differentiableAt_posPart_zero`,
  `CutoffMollifier.deriv_posPart_comp_ae_eq`: pointwise differentiability away from $0$,
  non-differentiability at $0$, and almost-everywhere derivative of $x \mapsto (u(x))_+$ for
  $u \in C^1(\mathbb{R})$.
* `CutoffMollifier.integral_posPart_comp_mul_deriv`,
  `CutoffMollifier.integral_negPart_comp_mul_deriv`,
  `CutoffMollifier.integral_posPart_id_mul_deriv`: integration by parts for $(u)_+$ and $(u)_-$
  against compactly supported $C^1$ test functions.
* `CutoffMollifier.unitTestBump`,
  `CutoffMollifier.integral_heavisideStep_mul_deriv_unitTestBump`,
  `CutoffMollifier.integral_posPart_id_mul_deriv_unitTestBump`,
  `CutoffMollifier.integral_posPart_id_mul_deriv_unitTestBump_lt_zero`: explicit smooth bump
  non-vacuity witnesses.

## References

* Jonas Berx, *Convergence acceleration for the BLUES function method*, arXiv:2207.08632 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace CutoffMollifier

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 1: Heaviside step functions -/

/-- Right-continuous Heaviside step function $\mathbf{1}_{[0, \infty)}$ on $\mathbb{R}$. -/
noncomputable def heavisideStep (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

/-- Left-continuous Heaviside step function $\mathbf{1}_{(0, \infty)}$ on $\mathbb{R}$. -/
noncomputable def heavisideLeft (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

/-- Definitional formula for `heavisideStep` as a function. -/
theorem heavisideStep_def : heavisideStep = fun x ↦ if 0 ≤ x then 1 else 0 := by
  rfl

/-- Definitional formula for `heavisideLeft` as a function. -/
theorem heavisideLeft_def : heavisideLeft = fun x ↦ if 0 < x then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `heavisideStep`. -/
theorem heavisideStep_apply (x : ℝ) : heavisideStep x = if 0 ≤ x then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `heavisideLeft`. -/
theorem heavisideLeft_apply (x : ℝ) : heavisideLeft x = if 0 < x then 1 else 0 := by
  rfl

/-- `heavisideStep x = 1` for $x \ge 0$. -/
@[simp]
theorem heavisideStep_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heavisideStep x = 1 := by
  rw [heavisideStep_apply]
  exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- `heavisideStep x = 1` for $x > 0$. -/
theorem heavisideStep_of_pos {x : ℝ} (hx : 0 < x) : heavisideStep x = 1 :=
  heavisideStep_of_nonneg hx.le

/-- `heavisideStep x = 0` for $x < 0$. -/
@[simp]
theorem heavisideStep_of_neg {x : ℝ} (hx : x < 0) : heavisideStep x = 0 := by
  rw [heavisideStep_apply]
  exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hx h).elim

/-- `heavisideLeft x = 1` for $x > 0$. -/
@[simp]
theorem heavisideLeft_of_pos {x : ℝ} (hx : 0 < x) : heavisideLeft x = 1 := by
  rw [heavisideLeft_apply]
  exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- `heavisideLeft x = 0` for $x \le 0$. -/
@[simp]
theorem heavisideLeft_of_nonpos {x : ℝ} (hx : x ≤ 0) : heavisideLeft x = 0 := by
  rw [heavisideLeft_apply]
  exact ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hx h).elim

/-- `heavisideLeft x = 0` for $x < 0$. -/
theorem heavisideLeft_of_neg {x : ℝ} (hx : x < 0) : heavisideLeft x = 0 :=
  heavisideLeft_of_nonpos hx.le

/-- `heavisideStep 0 = 1`. -/
theorem heavisideStep_zero : heavisideStep 0 = 1 :=
  heavisideStep_of_nonneg le_rfl

/-- `heavisideLeft 0 = 0`. -/
theorem heavisideLeft_zero : heavisideLeft 0 = 0 :=
  heavisideLeft_of_nonpos le_rfl

/-- `heavisideStep` is nonnegative everywhere. -/
theorem heavisideStep_nonneg (x : ℝ) : 0 ≤ heavisideStep x := by
  rw [heavisideStep_apply]
  split_ifs <;> norm_num

/-- `heavisideLeft` is nonnegative everywhere. -/
theorem heavisideLeft_nonneg (x : ℝ) : 0 ≤ heavisideLeft x := by
  rw [heavisideLeft_apply]
  split_ifs <;> norm_num

/-- `heavisideStep` is bounded above by $1$. -/
theorem heavisideStep_le_one (x : ℝ) : heavisideStep x ≤ 1 := by
  rw [heavisideStep_apply]
  split_ifs <;> norm_num

/-- `heavisideLeft` is bounded above by $1$. -/
theorem heavisideLeft_le_one (x : ℝ) : heavisideLeft x ≤ 1 := by
  rw [heavisideLeft_apply]
  split_ifs <;> norm_num

/-- `heavisideStep` takes values in $[0, 1]$. -/
theorem heavisideStep_mem_Icc (x : ℝ) : heavisideStep x ∈ Icc (0 : ℝ) 1 :=
  ⟨heavisideStep_nonneg x, heavisideStep_le_one x⟩

/-- `heavisideLeft` takes values in $[0, 1]$. -/
theorem heavisideLeft_mem_Icc (x : ℝ) : heavisideLeft x ∈ Icc (0 : ℝ) 1 :=
  ⟨heavisideLeft_nonneg x, heavisideLeft_le_one x⟩

/-- `heavisideStep` is idempotent: $H(x)^2 = H(x)$. -/
@[simp]
theorem heavisideStep_sq (x : ℝ) : heavisideStep x ^ 2 = heavisideStep x := by
  rw [heavisideStep_apply]
  split_ifs <;> norm_num

/-- `heavisideLeft` is idempotent: $H_-(x)^2 = H_-(x)$. -/
@[simp]
theorem heavisideLeft_sq (x : ℝ) : heavisideLeft x ^ 2 = heavisideLeft x := by
  rw [heavisideLeft_apply]
  split_ifs <;> norm_num

/-- `heavisideStep` equals the indicator function of $[0, \infty)$. -/
theorem heavisideStep_eq_indicator : heavisideStep = (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) := by
  ext x
  rw [heavisideStep_apply, Set.indicator_apply]
  simp [Set.mem_Ici]

/-- `heavisideLeft` equals the indicator function of $(0, \infty)$. -/
theorem heavisideLeft_eq_indicator : heavisideLeft = (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) := by
  ext x
  rw [heavisideLeft_apply, Set.indicator_apply]
  simp [Set.mem_Ioi]

/-- Pointwise dominance `heavisideLeft x ≤ heavisideStep x`. -/
theorem heavisideLeft_le_heavisideStep (x : ℝ) : heavisideLeft x ≤ heavisideStep x := by
  rw [heavisideLeft_apply, heavisideStep_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 h1.le).elim
  · norm_num
  · exact le_rfl

/-- Reflection identity $H(x) + H_-(-x) = 1$. -/
@[simp]
theorem heavisideStep_add_heavisideLeft_neg (x : ℝ) :
    heavisideStep x + heavisideLeft (-x) = 1 := by
  rw [heavisideStep_apply, heavisideLeft_apply]
  by_cases hx : 0 ≤ x
  · have hneg : ¬ 0 < -x := by linarith
    simp [hx, hneg]
  · have hpos : 0 < -x := by linarith
    simp [hx, hpos]

/-- `heavisideStep` and `heavisideLeft` agree Lebesgue-almost everywhere on $\mathbb{R}$. -/
theorem heavisideStep_ae_eq_heavisideLeft : heavisideStep =ᵐ[volume] heavisideLeft := by
  have hne : ∀ᵐ x : ℝ, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [heavisideStep_of_neg hlt, heavisideLeft_of_neg hlt]
  · rw [heavisideStep_of_pos hgt, heavisideLeft_of_pos hgt]

/-- `heavisideStep` is Borel measurable. -/
theorem measurable_heavisideStep : Measurable heavisideStep := by
  rw [heavisideStep_eq_indicator]
  exact measurable_const.indicator measurableSet_Ici

/-- `heavisideLeft` is Borel measurable. -/
theorem measurable_heavisideLeft : Measurable heavisideLeft := by
  rw [heavisideLeft_eq_indicator]
  exact measurable_const.indicator measurableSet_Ioi

/-- `heavisideStep` is monotone increasing. -/
theorem monotone_heavisideStep : Monotone heavisideStep := by
  intro x y hxy
  rw [heavisideStep_apply, heavisideStep_apply]
  split_ifs with hx hy
  · exact le_rfl
  · exact (hy (hx.trans hxy)).elim
  · norm_num
  · exact le_rfl

/-- `heavisideLeft` is monotone increasing. -/
theorem monotone_heavisideLeft : Monotone heavisideLeft := by
  intro x y hxy
  rw [heavisideLeft_apply, heavisideLeft_apply]
  split_ifs with hx hy
  · exact le_rfl
  · exact (hy (lt_of_lt_of_le hx hxy)).elim
  · norm_num
  · exact le_rfl

/-- `heavisideStep` is right-continuous at every point $x \in \mathbb{R}$. -/
theorem continuousWithinAt_heavisideStep_Ici (x : ℝ) :
    ContinuousWithinAt heavisideStep (Ici x) x := by
  by_cases hx : 0 ≤ x
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (heavisideStep_of_nonneg hx)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact heavisideStep_of_nonneg (hx.trans hy)
  · push Not at hx
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (heavisideStep_of_neg hx)
    have hmem : Iio (0 : ℝ) ∈ 𝓝[Ici x] x := nhdsWithin_le_nhds (Iio_mem_nhds hx)
    filter_upwards [hmem] with y hy
    exact heavisideStep_of_neg hy

/-- `heavisideLeft` is left-continuous at every point $x \in \mathbb{R}$. -/
theorem continuousWithinAt_heavisideLeft_Iic (x : ℝ) :
    ContinuousWithinAt heavisideLeft (Iic x) x := by
  by_cases hx : x ≤ 0
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (heavisideLeft_of_nonpos hx)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact heavisideLeft_of_nonpos (hy.trans hx)
  · push Not at hx
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (heavisideLeft_of_pos hx)
    have hmem : Ioi (0 : ℝ) ∈ 𝓝[Iic x] x := nhdsWithin_le_nhds (Ioi_mem_nhds hx)
    filter_upwards [hmem] with y hy
    exact heavisideLeft_of_pos hy

/-- `heavisideStep` is discontinuous at $0$. -/
theorem not_continuousAt_heavisideStep_zero : ¬ ContinuousAt heavisideStep 0 := by
  intro hcont
  have htend : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hval : Tendsto (fun n : ℕ ↦ heavisideStep (-((n : ℝ) + 1)⁻¹)) atTop (𝓝 1) := by
    simpa [Function.comp_def, heavisideStep_zero] using hcont.tendsto.comp htend
  have hzero : (fun n : ℕ ↦ heavisideStep (-((n : ℝ) + 1)⁻¹)) = fun _ ↦ (0 : ℝ) := by
    ext n
    apply heavisideStep_of_neg
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith [inv_pos.mpr hpos]
  rw [hzero] at hval
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hval
  norm_num at h01

/-- `heavisideLeft` is discontinuous at $0$. -/
theorem not_continuousAt_heavisideLeft_zero : ¬ ContinuousAt heavisideLeft 0 := by
  intro hcont
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hval : Tendsto (fun n : ℕ ↦ heavisideLeft (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def, heavisideLeft_zero] using hcont.tendsto.comp htend
  have hone : (fun n : ℕ ↦ heavisideLeft (((n : ℝ) + 1)⁻¹)) = fun _ ↦ (1 : ℝ) := by
    ext n
    apply heavisideLeft_of_pos
    positivity
  rw [hone] at hval
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hval
  norm_num at h10

/-! ### Section 2: Distributional derivative of the Heaviside function -/

/-- Helper: a compactly supported function on $\mathbb{R}$ has `tsupport` contained in an open
interval $(a, b)$ with $a < 0 < b$. -/
private lemma exists_Ioo_superset_tsupport {φ : ℝ → ℝ} (hc : HasCompactSupport φ) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ tsupport φ ⊆ Ioo a b := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨-(max R 0 + 1), max R 0 + 1, by linarith [le_max_right R 0],
    by linarith [le_max_right R 0], ?_⟩
  intro x hx
  have hdist : |x| ≤ R := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx
  have hle : |x| ≤ max R 0 := hdist.trans (le_max_left R 0)
  rw [abs_le] at hle
  exact ⟨by linarith, by linarith⟩

/-- Distributional derivative of `heavisideStep`: for any compactly supported $C^1$ test function
$\varphi \colon \mathbb{R} \to \mathbb{R}$,
$\int_{\mathbb{R}} H(x)\,\varphi'(x)\,\mathrm{d}x = -\varphi(0)$. -/
theorem integral_heavisideStep_mul_deriv {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x, heavisideStep x * deriv φ x = -φ 0 := by
  obtain ⟨a, b, _, hb0, hsub⟩ := exists_Ioo_superset_tsupport hc
  have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport fun hb ↦ (hsub hb).2.ne rfl
  have hderiv_zero : ∀ x, b < x → deriv φ x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact not_lt_of_ge (hsub (tsupport_deriv_subset (𝕜 := ℝ) hmem)).2.le hx
  have hpoint : (fun x ↦ heavisideStep x * deriv φ x) = (Ici (0 : ℝ)).indicator (deriv φ) := by
    ext x
    by_cases hx : 0 ≤ x
    · simp [heavisideStep_of_nonneg hx, Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx)]
    · push Not at hx
      simp [heavisideStep_of_neg hx,
        Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from not_le_of_gt hx)]
  have hae : (Ici (0 : ℝ)).indicator (deriv φ) =ᵐ[volume] (Ioc (0 : ℝ) b).indicator (deriv φ) := by
    have hne : ∀ᵐ x : ℝ, x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hx
    by_cases hpos : 0 < x
    · by_cases hxb : x ≤ b
      · rw [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hpos.le),
          Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) b from ⟨hpos, hxb⟩)]
      · push Not at hxb
        rw [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hpos.le),
          Set.indicator_of_notMem (show x ∉ Ioc (0 : ℝ) b from fun h ↦ not_le_of_gt hxb h.2),
          hderiv_zero x hxb]
    · have hlt : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
      rw [Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from not_le_of_gt hlt),
        Set.indicator_of_notMem (show x ∉ Ioc (0 : ℝ) b from fun h ↦ not_lt_of_gt hlt h.1)]
  calc
    ∫ x, heavisideStep x * deriv φ x
        = ∫ x, (Ici (0 : ℝ)).indicator (deriv φ) x := by rw [hpoint]
    _ = ∫ x, (Ioc (0 : ℝ) b).indicator (deriv φ) x := integral_congr_ae hae
    _ = ∫ x in Ioc (0 : ℝ) b, deriv φ x := integral_indicator measurableSet_Ioc
    _ = ∫ x in (0 : ℝ)..b, deriv φ x := (intervalIntegral.integral_of_le hb0.le).symm
    _ = φ b - φ 0 := hφ.contDiffOn.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    _ = -φ 0 := by rw [hφb, zero_sub]

/-- Distributional derivative of `heavisideLeft`: for any compactly supported $C^1$ test function
$\varphi \colon \mathbb{R} \to \mathbb{R}$,
$\int_{\mathbb{R}} H_-(x)\,\varphi'(x)\,\mathrm{d}x = -\varphi(0)$. -/
theorem integral_heavisideLeft_mul_deriv {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x, heavisideLeft x * deriv φ x = -φ 0 := by
  have hae : (fun x ↦ heavisideLeft x * deriv φ x) =ᵐ[volume]
      (fun x ↦ heavisideStep x * deriv φ x) := by
    filter_upwards [heavisideStep_ae_eq_heavisideLeft] with x hx
    rw [hx]
  rw [integral_congr_ae hae, integral_heavisideStep_mul_deriv hφ hc]

/-- Shifted distributional derivative identity: for any $a \in \mathbb{R}$ and any compactly
supported $C^1$ test function $\varphi \colon \mathbb{R} \to \mathbb{R}$,
$\int_{\mathbb{R}} H(x - a)\,\varphi'(x)\,\mathrm{d}x = -\varphi(a)$. -/
theorem integral_heavisideStep_sub_mul_deriv (a : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x, heavisideStep (x - a) * deriv φ x = -φ a := by
  let ψ : ℝ → ℝ := fun y ↦ φ (y + a)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_id.add contDiff_const)
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.addRight a)
  have hderiv : ∀ y, deriv ψ y = deriv φ (y + a) := fun y ↦ deriv_comp_add_const φ a y
  have hshift : ∫ x, heavisideStep (x - a) * deriv φ x = ∫ y, heavisideStep y * deriv ψ y := by
    rw [← integral_add_right_eq_self (fun x ↦ heavisideStep (x - a) * deriv φ x) a]
    congr 1
    ext y
    simp [hderiv y]
  rw [hshift, integral_heavisideStep_mul_deriv hψ hψc]
  simp [ψ]

/-! ### Section 3: Real positive and negative part calculus -/

/-- Positive part $x_+ = \max(x, 0)$ of a real number. -/
def posPart (x : ℝ) : ℝ :=
  max x 0

/-- Negative part $x_- = \max(-x, 0)$ of a real number. -/
def negPart (x : ℝ) : ℝ :=
  max (-x) 0

/-- Definitional formula for `posPart` as a function. -/
theorem posPart_def : posPart = fun x ↦ max x 0 := by
  rfl

/-- Definitional formula for `negPart` as a function. -/
theorem negPart_def : negPart = fun x ↦ max (-x) 0 := by
  rfl

/-- Pointwise evaluation of `posPart`. -/
theorem posPart_apply (x : ℝ) : posPart x = max x 0 := by
  rfl

/-- Pointwise evaluation of `negPart`. -/
theorem negPart_apply (x : ℝ) : negPart x = max (-x) 0 := by
  rfl

/-- `posPart x ≥ 0` for all $x \in \mathbb{R}$. -/
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := by
  rw [posPart_apply]
  exact le_max_right x 0

/-- `negPart x ≥ 0` for all $x \in \mathbb{R}$. -/
theorem negPart_nonneg (x : ℝ) : 0 ≤ negPart x := by
  rw [negPart_apply]
  exact le_max_right (-x) 0

/-- `posPart x = x` for $x \ge 0$. -/
@[simp]
theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := by
  rw [posPart_apply]
  exact max_eq_left hx

/-- `posPart x = 0` for $x \le 0$. -/
@[simp]
theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := by
  rw [posPart_apply]
  exact max_eq_right hx

/-- `negPart x = -x` for $x \le 0$. -/
@[simp]
theorem negPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : negPart x = -x := by
  rw [negPart_apply]
  exact max_eq_left (neg_nonneg.mpr hx)

/-- `negPart x = 0` for $x \ge 0$. -/
@[simp]
theorem negPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : negPart x = 0 := by
  rw [negPart_apply]
  exact max_eq_right (neg_nonpos.mpr hx)

/-- `posPart 0 = 0`. -/
theorem posPart_zero : posPart 0 = 0 :=
  posPart_of_nonneg le_rfl

/-- `negPart 0 = 0`. -/
theorem negPart_zero : negPart 0 = 0 :=
  negPart_of_nonneg le_rfl

/-- Negation swaps `posPart` to `negPart`. -/
@[simp]
theorem posPart_neg (x : ℝ) : posPart (-x) = negPart x := by
  rfl

/-- Negation swaps `negPart` to `posPart`. -/
@[simp]
theorem negPart_neg (x : ℝ) : negPart (-x) = posPart x := by
  rw [negPart_apply, neg_neg, posPart_apply]

/-- Jordan decomposition $x_+ - x_- = x$. -/
@[simp]
theorem posPart_sub_negPart (x : ℝ) : posPart x - negPart x = x := by
  rcases le_total 0 x with hx | hx <;> simp [hx]

/-- Absolute value decomposition $x_+ + x_- = |x|$. -/
@[simp]
theorem posPart_add_negPart (x : ℝ) : posPart x + negPart x = |x| := by
  rcases le_total 0 x with hx | hx
  · simp [hx, abs_of_nonneg hx]
  · simp [hx, abs_of_nonpos hx]

/-- Orthogonality $x_+ \cdot x_- = 0$. -/
@[simp]
theorem posPart_mul_negPart (x : ℝ) : posPart x * negPart x = 0 := by
  rcases le_total 0 x with hx | hx <;> simp [hx]

/-- Representation $x_+ = H(x)\, x$ via `heavisideStep`. -/
theorem posPart_eq_heavisideStep_mul (x : ℝ) : posPart x = heavisideStep x * x := by
  rcases le_or_gt 0 x with hx | hx
  · simp [hx]
  · simp [hx, hx.le]

/-- Representation $x_+ = H_-(x)\, x$ via `heavisideLeft`. -/
theorem posPart_eq_heavisideLeft_mul (x : ℝ) : posPart x = heavisideLeft x * x := by
  rcases lt_or_ge 0 x with hx | hx
  · simp [hx, hx.le]
  · simp [hx]

/-- Strict positivity characterization `0 < posPart x ↔ 0 < x`. -/
@[simp]
theorem posPart_pos_iff {x : ℝ} : 0 < posPart x ↔ 0 < x := by
  rw [posPart_apply]
  simp

/-- Strict positivity characterization `0 < negPart x ↔ x < 0`. -/
@[simp]
theorem negPart_pos_iff {x : ℝ} : 0 < negPart x ↔ x < 0 := by
  rw [negPart_apply]
  simp

/-- Positive homogeneity of `posPart`. -/
theorem posPart_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : posPart (c * x) = c * posPart x := by
  rw [posPart_apply, posPart_apply, mul_max_of_nonneg _ _ hc, mul_zero]

/-- Positive homogeneity of `negPart`. -/
theorem negPart_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : negPart (c * x) = c * negPart x := by
  rw [← posPart_neg, ← mul_neg, posPart_mul_of_nonneg hc, posPart_neg]

/-- Subadditivity of `posPart`. -/
theorem posPart_add_le (x y : ℝ) : posPart (x + y) ≤ posPart x + posPart y := by
  rw [posPart_apply]
  exact max_le (add_le_add (by rw [posPart_apply]; exact le_max_left x 0)
      (by rw [posPart_apply]; exact le_max_left y 0))
    (add_nonneg (posPart_nonneg x) (posPart_nonneg y))

/-- Subadditivity of `negPart`. -/
theorem negPart_add_le (x y : ℝ) : negPart (x + y) ≤ negPart x + negPart y := by
  rw [← posPart_neg, neg_add]
  exact posPart_add_le (-x) (-y)

/-- `posPart` is monotone increasing. -/
theorem monotone_posPart : Monotone posPart := fun _ _ hxy ↦ by
  rw [posPart_apply, posPart_apply]
  exact max_le_max_right 0 hxy

/-- `negPart` is antitone (monotone decreasing). -/
theorem antitone_negPart : Antitone negPart := fun _ _ hxy ↦ by
  rw [negPart_apply, negPart_apply]
  exact max_le_max_right 0 (neg_le_neg hxy)

/-- `posPart` is $1$-Lipschitz. -/
theorem lipschitzWith_posPart : LipschitzWith 1 posPart := by
  rw [posPart_def]
  exact LipschitzWith.id.max_const 0

/-- `negPart` is $1$-Lipschitz. -/
theorem lipschitzWith_negPart : LipschitzWith 1 negPart := by
  rw [negPart_def]
  have hneg : LipschitzWith 1 (fun x : ℝ ↦ -x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp [Real.dist_eq]
  exact hneg.max_const 0

/-- Explicit $1$-Lipschitz inequality for `posPart`. -/
theorem abs_posPart_sub_le (x y : ℝ) : |posPart x - posPart y| ≤ |x - y| := by
  simpa [Real.dist_eq] using lipschitzWith_posPart.dist_le_mul x y

/-- Explicit $1$-Lipschitz inequality for `negPart`. -/
theorem abs_negPart_sub_le (x y : ℝ) : |negPart x - negPart y| ≤ |x - y| := by
  simpa [Real.dist_eq] using lipschitzWith_negPart.dist_le_mul x y

/-- `posPart` is continuous on $\mathbb{R}$. -/
theorem continuous_posPart : Continuous posPart :=
  lipschitzWith_posPart.continuous

/-- `negPart` is continuous on $\mathbb{R}$. -/
theorem continuous_negPart : Continuous negPart :=
  lipschitzWith_negPart.continuous

/-- `posPart` is Borel measurable. -/
theorem measurable_posPart : Measurable posPart :=
  continuous_posPart.measurable

/-- `negPart` is Borel measurable. -/
theorem measurable_negPart : Measurable negPart :=
  continuous_negPart.measurable

/-- `posPart` is convex on $\mathbb{R}$. -/
theorem convexOn_posPart : ConvexOn ℝ Set.univ posPart := by
  rw [posPart_def]
  exact (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)

/-- `negPart` is convex on $\mathbb{R}$. -/
theorem convexOn_negPart : ConvexOn ℝ Set.univ negPart := by
  rw [negPart_def]
  have hneg : ConvexOn ℝ Set.univ (fun x : ℝ ↦ -x) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith
  exact hneg.sup (convexOn_const 0 convex_univ)

/-! ### Section 4: Differentiability and integration by parts for positive/negative parts -/

/-- `posPart` has derivative $1$ at every $x > 0$. -/
theorem hasDerivAt_posPart_of_pos {x : ℝ} (hx : 0 < x) : HasDerivAt posPart 1 x := by
  refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact posPart_of_nonneg hy.le

/-- `posPart` has derivative $0$ at every $x < 0$. -/
theorem hasDerivAt_posPart_of_neg {x : ℝ} (hx : x < 0) : HasDerivAt posPart 0 x := by
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact posPart_of_nonpos hy.le

/-- `posPart` is not differentiable at $0$. -/
theorem not_differentiableAt_posPart_zero : ¬ DifferentiableAt ℝ posPart 0 := by
  intro hdiff
  have hf' := hdiff.hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hf'
  have hpos : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · exact Eventually.of_forall fun n ↦ ne_of_gt (by positivity)
  have hneg : Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    · refine Eventually.of_forall fun n ↦ ne_of_lt ?_
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (deriv posPart 0)) := by
    refine (hslope.comp hpos).congr fun n ↦ ?_
    have hgt : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp [posPart_of_nonneg hgt.le, mul_inv_cancel₀ hne]
  have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (deriv posPart 0)) := by
    refine (hslope.comp hneg).congr fun n ↦ ?_
    have hlt : -(((n : ℝ) + 1)⁻¹ : ℝ) < 0 := by
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    simp [posPart_of_nonpos hlt.le]
  have hf1 : deriv posPart 0 = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have hf0 : deriv posPart 0 = 0 := tendsto_nhds_unique h0 tendsto_const_nhds
  linarith

/-- Helper: the non-degenerate zero set $\{x \in \mathbb{R} \mid u(x) = 0 \wedge u'(x) \neq 0\}$ of
a $C^1$ function is countable because every point is isolated. -/
private lemma countable_zero_and_deriv_ne_zero {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    ({x : ℝ | u x = 0 ∧ deriv u x ≠ 0}).Countable := by
  let S : Set ℝ := {x : ℝ | u x = 0 ∧ deriv u x ≠ 0}
  have hisol : ∀ x ∈ S, ∃ p q : ℚ, (p : ℝ) < x ∧ x < (q : ℝ) ∧
      ∀ y ∈ S, (p : ℝ) < y → y < (q : ℝ) → y = x := by
    intro x ⟨hux, hdux⟩
    have hderiv : HasDerivAt u (deriv u x) x := (hu.differentiable (by simp) x).hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
    have hne : ∀ᶠ y in 𝓝[≠] x, slope u x y ≠ 0 :=
      hslope.eventually (isOpen_ne.mem_nhds hdux)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
    obtain ⟨ε, hε, hball⟩ := hne
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self x hε)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
    refine ⟨p, q, hp2, hq1, fun y hy hpy hyq ↦ ?_⟩
    by_contra hyx
    have hdist : dist y x < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hsl : slope u x y ≠ 0 := hball hdist hyx
    rw [slope_def_field, hy.1, hux, sub_self, zero_div] at hsl
    exact hsl rfl
  choose p q hp hq huniq using hisol
  have hinj : Function.Injective (fun x : S ↦ (p x.val x.property, q x.val x.property)) := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hp_eq : p x hx = p y hy := congrArg Prod.fst hxy
    have hq_eq : q x hx = q y hy := congrArg Prod.snd hxy
    apply Subtype.ext
    exact (huniq x hx y hy (hp_eq ▸ hp y hy) (hq_eq ▸ hq y hy)).symm
  have : Countable S := hinj.countable
  exact Set.to_countable S

/-- Almost-everywhere chain rule for `posPart ∘ u`: for any $u \in C^1(\mathbb{R})$,
$\frac{\mathrm{d}}{\mathrm{d}x}(u(x))_+ = \mathbf{1}_{\{u > 0\}}(x)\, u'(x)$ almost everywhere. -/
theorem deriv_posPart_comp_ae_eq {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    deriv (fun x ↦ posPart (u x)) =ᵐ[volume] {x | 0 < u x}.indicator (deriv u) := by
  have hS : volume {x : ℝ | u x = 0 ∧ deriv u x ≠ 0} = 0 :=
    (countable_zero_and_deriv_ne_zero hu).measure_zero volume
  have hae : ∀ᵐ x : ℝ, ¬ (u x = 0 ∧ deriv u x ≠ 0) := by
    rw [ae_iff]
    simpa using hS
  filter_upwards [hae] with x hx
  rcases lt_trichotomy (u x) 0 with hlt | heq | hgt
  · have hev : (fun y ↦ posPart (u y)) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hu.continuous.continuousAt.eventually (Iio_mem_nhds hlt)] with y hy
      exact posPart_of_nonpos hy.le
    rw [hev.deriv_eq, deriv_const, Set.indicator_of_notMem (not_lt_of_gt hlt)]
  · have hdu : deriv u x = 0 := by
      by_contra hne
      exact hx ⟨heq, hne⟩
    have hderiv_u : HasDerivAt u 0 x := hdu ▸ (hu.differentiable (by simp) x).hasDerivAt
    have ho_u := hasDerivAt_iff_isLittleO.mp hderiv_u
    have hderiv_pos : HasDerivAt (fun y ↦ posPart (u y)) 0 x := by
      rw [hasDerivAt_iff_isLittleO]
      refine Asymptotics.IsBigO.trans_isLittleO ?_ ho_u
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y ↦ ?_)
      simp only [heq, posPart_zero, sub_zero, smul_zero, one_mul, Real.norm_eq_abs]
      rcases le_total 0 (u y) with huy | huy
      · rw [posPart_of_nonneg huy, abs_of_nonneg huy]
      · rw [posPart_of_nonpos huy, abs_zero]
        exact abs_nonneg (u y)
    rw [hderiv_pos.deriv, Set.indicator_of_notMem (by simp [heq])]
  · have hev : (fun y ↦ posPart (u y)) =ᶠ[𝓝 x] u := by
      filter_upwards [hu.continuous.continuousAt.eventually (Ioi_mem_nhds hgt)] with y hy
      exact posPart_of_nonneg hy.le
    rw [hev.deriv_eq, Set.indicator_of_mem hgt]

/-- Integration by parts for `posPart ∘ u`: for any $u \in C^1(\mathbb{R})$ and any compactly
supported $\varphi \in C^1(\mathbb{R})$,
$\int_{\mathbb{R}} (u(x))_+\,\varphi'(x)\,\mathrm{d}x
  = -\int_{\{u > 0\}} u'(x)\,\varphi(x)\,\mathrm{d}x$. -/
theorem integral_posPart_comp_mul_deriv {u φ : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x, posPart (u x) * deriv φ x = -∫ x in {x | 0 < u x}, deriv u x * φ x := by
  obtain ⟨a, b, ha0, hb0, hsub⟩ := exists_Ioo_superset_tsupport hc
  have hab : a ≤ b := (ha0.trans hb0).le
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport fun ha ↦ (hsub ha).1.ne rfl
  have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport fun hb ↦ (hsub hb).2.ne rfl
  have hφ_out : ∀ x ∉ Ioc a b, φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ⟨(hsub hmem).1, (hsub hmem).2.le⟩
  have hdφ_out : ∀ x ∉ Ioc a b, deriv φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      hx ⟨(hsub (tsupport_deriv_subset (𝕜 := ℝ) hmem)).1,
        (hsub (tsupport_deriv_subset (𝕜 := ℝ) hmem)).2.le⟩
  have hac_pos : AbsolutelyContinuousOnInterval (posPart ∘ u) a b :=
    lipschitzWith_posPart.comp_absolutelyContinuousOnInterval
      hu.contDiffOn.absolutelyContinuousOnInterval
  have hac_φ : AbsolutelyContinuousOnInterval φ a b :=
    hφ.contDiffOn.absolutelyContinuousOnInterval
  have hibp := hac_pos.integral_mul_deriv_eq_deriv_mul hac_φ
  rw [hφa, hφb, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hlhs : ∫ x, posPart (u x) * deriv φ x = ∫ x in a..b, posPart (u x) * deriv φ x := by
    rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
    congr 1
    ext x
    by_cases hx : x ∈ Ioc a b
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hdφ_out x hx]
  have hae_rhs : (fun x ↦ deriv (posPart ∘ u) x * φ x) =ᵐ[volume.restrict (Ioc a b)]
      (fun x ↦ ({x | 0 < u x}.indicator (fun y ↦ deriv u y * φ y)) x) := by
    filter_upwards [ae_restrict_of_ae (deriv_posPart_comp_ae_eq hu)] with x hx
    change deriv (fun y ↦ posPart (u y)) x * φ x = _
    rw [hx, Set.indicator_mul_left]
  have hrhs : ∫ x in a..b, deriv (posPart ∘ u) x * φ x =
      ∫ x in {x | 0 < u x}, deriv u x * φ x := by
    rw [intervalIntegral.integral_of_le hab, integral_congr_ae hae_rhs,
      ← integral_indicator measurableSet_Ioc]
    have hmeas : MeasurableSet {x : ℝ | 0 < u x} :=
      (isOpen_lt continuous_const hu.continuous).measurableSet
    rw [← integral_indicator hmeas]
    congr 1
    ext x
    by_cases hx : x ∈ Ioc a b
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, Set.indicator_apply, hφ_out x hx]
  calc
    ∫ x, posPart (u x) * deriv φ x = ∫ x in a..b, posPart (u x) * deriv φ x := hlhs
    _ = -∫ x in a..b, deriv (posPart ∘ u) x * φ x := hibp
    _ = -∫ x in {x | 0 < u x}, deriv u x * φ x := by rw [hrhs]

/-- Integration by parts for `negPart ∘ u`: for any $u \in C^1(\mathbb{R})$ and any compactly
supported $\varphi \in C^1(\mathbb{R})$,
$\int_{\mathbb{R}} (u(x))_-\,\varphi'(x)\,\mathrm{d}x
  = \int_{\{u < 0\}} u'(x)\,\varphi(x)\,\mathrm{d}x$. -/
theorem integral_negPart_comp_mul_deriv {u φ : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x, negPart (u x) * deriv φ x = ∫ x in {x | u x < 0}, deriv u x * φ x := by
  have hneg : ContDiff ℝ 1 (fun x ↦ -u x) := hu.neg
  have h := integral_posPart_comp_mul_deriv hneg hφ hc
  have hset : {x : ℝ | 0 < -u x} = {x : ℝ | u x < 0} := by
    ext x
    simp
  have hderiv : ∀ x, deriv (fun y ↦ -u y) x = -deriv u x := fun x ↦ deriv.neg
  simp only [posPart_neg, hset, hderiv, neg_mul, integral_neg, neg_neg] at h
  exact h

/-- Specialization of `integral_posPart_comp_mul_deriv` to $u = \mathrm{id}$:
$\int_{\mathbb{R}} x_+\,\varphi'(x)\,\mathrm{d}x = -\int_{(0, \infty)} \varphi(x)\,\mathrm{d}x$. -/
theorem integral_posPart_id_mul_deriv {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x, posPart x * deriv φ x = -∫ x in Ioi (0 : ℝ), φ x := by
  simpa [Set.Ioi] using integral_posPart_comp_mul_deriv (u := id) contDiff_id hφ hc

/-! ### Section 5: Concrete non-vacuity witnesses -/

/-- Explicit smooth compactly supported bump function on $\mathbb{R}$ centered at $0$ with inner
radius $1$ and outer radius $2$. -/
def unitTestBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

/-- Non-vacuity witness for `integral_heavisideStep_mul_deriv` on `unitTestBump`: the integral
evaluates to $-1$. -/
theorem integral_heavisideStep_mul_deriv_unitTestBump :
    ∫ x, heavisideStep x * deriv (unitTestBump : ℝ → ℝ) x = -1 := by
  have h0 : (unitTestBump : ℝ → ℝ) 0 = 1 :=
    unitTestBump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  rw [integral_heavisideStep_mul_deriv unitTestBump.contDiff unitTestBump.hasCompactSupport, h0]

/-- Non-vacuity witness for `integral_posPart_comp_mul_deriv` on `unitTestBump` with
$u = \mathrm{id}$. -/
theorem integral_posPart_id_mul_deriv_unitTestBump :
    ∫ x, posPart x * deriv (unitTestBump : ℝ → ℝ) x =
      -∫ x in Ioi (0 : ℝ), (unitTestBump : ℝ → ℝ) x :=
  integral_posPart_id_mul_deriv unitTestBump.contDiff unitTestBump.hasCompactSupport

/-- The non-vacuity witness integral for `posPart` against `deriv unitTestBump` is strictly
negative (at most $-1$). -/
theorem integral_posPart_id_mul_deriv_unitTestBump_lt_zero :
    ∫ x, posPart x * deriv (unitTestBump : ℝ → ℝ) x < 0 := by
  rw [integral_posPart_id_mul_deriv_unitTestBump, neg_lt_zero]
  have hint : IntegrableOn (unitTestBump : ℝ → ℝ) (Ioi (0 : ℝ)) volume :=
    (unitTestBump.continuous.integrable_of_hasCompactSupport
      unitTestBump.hasCompactSupport).integrableOn
  have hle : ∫ x in Ioc (0 : ℝ) 1, (unitTestBump : ℝ → ℝ) x ≤
      ∫ x in Ioi (0 : ℝ), (unitTestBump : ℝ → ℝ) x :=
    setIntegral_mono_set hint (Eventually.of_forall unitTestBump.nonneg')
      (Eventually.of_forall fun _ hx ↦ hx.1)
  have h1 : ∫ x in Ioc (0 : ℝ) 1, (unitTestBump : ℝ → ℝ) x = 1 := by
    have heq : EqOn (unitTestBump : ℝ → ℝ) (fun _ ↦ (1 : ℝ)) (Ioc (0 : ℝ) 1) := by
      intro x hx
      apply unitTestBump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2
    rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const]
    simp
  linarith

end CutoffMollifier

end
