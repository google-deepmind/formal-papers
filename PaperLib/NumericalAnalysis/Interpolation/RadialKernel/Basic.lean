module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Compactly Supported Radial Mollifiers, Smoothed Volume Fractions, and Radial Gradients

This module develops the measure-theoretic and differential-calculus theory of compactly supported
$C^1$ radial mollifiers $W : \mathbb{R} \to \mathbb{R}$ of cutoff radius $h > 0$ on Euclidean space
$\mathbb{R}^d$:

1. **Radial mollifiers (`PaperLib.RadialBasis.IsRadialMollifier`)**: symmetry, nonnegativity, upper
   bound at the origin, exact support characterizations ($W(r) > 0 \iff |r| < h$ and
   $W(r) = 0 \iff |r| \ge h$), oddness and boundary vanishing of $W'$, nonpositivity of $W'$ on
   $[0, \infty)$, and translation-invariant Lebesgue integrability and unit-mass identities on
   $\mathbb{R}^d$.
2. **Smoothed domain volume fraction (`PaperLib.RadialBasis.domainVolumeFraction`)**: localization
   to $B(x, h) \cap D$, unit-interval bounds $0 \le \Phi_{W, D}(x) \le 1$, interior saturation
   $\Phi_{W, D}(x) = 1 \iff B(x, h) \subseteq D$ on closed sets, exterior vanishing
   $\Phi_{W, D}(x) = 0 \iff B(x, h) \cap D = \emptyset$ on regular-closed sets, and the singleton
   counterexample showing regular-closedness is sharp.
3. **One-dimensional normalized companion (`PaperLib.RadialBasis.oneDimCompanion`)**: positivity of
   the slice integral $\int_{-h}^h W(t)\,dt$, preservation of symmetry, $C^1$ regularity,
   positivity, and cutoff vanishing, and the exact normalizations $\int_{-h}^h W_1(r)\,dr = 1$ and
   $\int_0^h W_1(r)\,dr = 1 / 2$.
4. **Everywhere Euclidean radial gradients (`PaperLib.RadialBasis.unitPairDir`,
   `PaperLib.RadialBasis.hasGradientAt_norm_sub`)**: pairwise unit direction vector and global
   Fréchet / Euclidean gradient of $z \mapsto W(\|z - y\|)$ and $z \mapsto W(\|x - z\|)$ across the
   diagonal $x = y$ and cutoff sphere $\|x - y\| = h$, together with the tent-profile
   counterexample showing $W'(0) = 0$ is sharp for differentiability at the origin.

## Main declarations

* `PaperLib.RadialBasis.IsRadialMollifier`: compactly supported $C^1$ radial mollifier mixin for
  $(d, h, W)$.
* `PaperLib.RadialBasis.IsRadialMollifier.pos_iff`,
  `PaperLib.RadialBasis.IsRadialMollifier.eq_zero_iff`,
  `PaperLib.RadialBasis.IsRadialMollifier.deriv_zero`,
  `PaperLib.RadialBasis.IsRadialMollifier.deriv_eq_zero_of_le`,
  `PaperLib.RadialBasis.IsRadialMollifier.integrable_norm`,
  `PaperLib.RadialBasis.IsRadialMollifier.integral_sub_norm_eq_one`: pointwise, derivative, and
  integral identities.
* `PaperLib.RadialBasis.domainVolumeFraction`,
  `PaperLib.RadialBasis.domainVolumeFraction_eq_setIntegral_ball_inter`,
  `PaperLib.RadialBasis.domainVolumeFraction_nonneg`,
  `PaperLib.RadialBasis.domainVolumeFraction_le_one`,
  `PaperLib.RadialBasis.domainVolumeFraction_eq_one_iff`,
  `PaperLib.RadialBasis.domainVolumeFraction_eq_zero_iff`,
  `PaperLib.RadialBasis.singleton_domainVolumeFraction_zero_counterexample`: smoothed domain volume
  fraction and sharp topological characterizations.
* `PaperLib.RadialBasis.oneDimCompanion`, `PaperLib.RadialBasis.intervalIntegral_pos`,
  `PaperLib.RadialBasis.intervalIntegral_oneDimCompanion_eq_one`,
  `PaperLib.RadialBasis.intervalIntegral_zero_cutoff_oneDimCompanion`: one-dimensional normalized
  companion.
* `PaperLib.RadialBasis.unitPairDir`, `PaperLib.RadialBasis.hasGradientAt_norm_sub`,
  `PaperLib.RadialBasis.gradient_norm_sub`, `PaperLib.RadialBasis.hasGradientAt_sub_norm`,
  `PaperLib.RadialBasis.not_differentiableAt_tentNorm_zero`: everywhere Euclidean gradient calculus
  and origin sharpness counterexample.

## References

* Yu Fan, Xiaoliang Li, Shuoguo Zhang, Xiangyu Hu, Nikolaus A. Adams, *Analysis of the particle
  relaxation method for generating uniform particle distributions in smoothed particle
  hydrodynamics*, arXiv:2403.00623 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter Metric ContinuousLinearMap InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

namespace PaperLib.RadialBasis

/-! ### 1. Compactly supported $C^1$ radial mollifiers -/

/-- A scalar profile $W : \mathbb{R} \to \mathbb{R}$ is a $d$-dimensional compactly supported $C^1$
radial mollifier of cutoff radius $h$ if $h > 0$, $W$ is even and $C^1$ on $\mathbb{R}$, $W$ is
strictly positive on $[0, h)$ and vanishes on $[h, \infty)$, $W$ is nonincreasing on $[0, \infty)$,
and $x \mapsto W(\|x\|)$ integrates to $1$ on $\mathbb{R}^d$. -/
class IsRadialMollifier (d : ℕ) (h : ℝ) (W : ℝ → ℝ) : Prop where
  /-- The interaction cutoff radius $h$ is strictly positive. -/
  cutoff_pos : 0 < h
  /-- Even radial symmetry $W(-r) = W(r)$ on $\mathbb{R}$. -/
  even : ∀ r : ℝ, W (-r) = W r
  /-- Global $C^1(\mathbb{R})$ regularity of the radial profile $W$. -/
  contDiff : ContDiff ℝ 1 W
  /-- Strict positivity of $W$ on the half-open interval $[0, h)$. -/
  pos_of_lt : ∀ {r : ℝ}, 0 ≤ r → r < h → 0 < W r
  /-- Compact cutoff: $W(r) = 0$ for all $r \ge h$. -/
  eq_zero_of_le : ∀ {r : ℝ}, h ≤ r → W r = 0
  /-- Radial monotonicity: $W$ is nonincreasing on $[0, \infty)$. -/
  antitoneOn_nonneg : AntitoneOn W (Set.Ici 0)
  /-- Unit Euclidean integral $\int_{\mathbb{R}^d} W(\|x\|)\,dx = 1$. -/
  integral_euclidean_eq_one : ∫ x : EuclideanSpace ℝ (Fin d), W ‖x‖ = 1

namespace IsRadialMollifier

/-- A radial mollifier profile is continuous on $\mathbb{R}$. -/
theorem continuous {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] : Continuous W :=
  (contDiff (d := d) (h := h) (W := W)).continuous

/-- A radial mollifier profile is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiable {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] :
    Differentiable ℝ W :=
  (contDiff (d := d) (h := h) (W := W)).differentiable one_ne_zero

/-- Evenness identifies $W(|r|) = W(r)$ for every $r \in \mathbb{R}$. -/
theorem apply_abs {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] (r : ℝ) :
    W |r| = W r := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_neg hr, even (d := d) (h := h) (W := W)]

/-- Every radial mollifier profile is nonnegative everywhere on $\mathbb{R}$. -/
theorem nonneg {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] (r : ℝ) : 0 ≤ W r := by
  rw [← apply_abs (d := d) (h := h) (W := W)]
  rcases lt_or_ge |r| h with hlt | hge
  · exact (pos_of_lt (d := d) (h := h) (W := W) (abs_nonneg r) hlt).le
  · rw [eq_zero_of_le (d := d) (h := h) (W := W) hge]

/-- A radial mollifier is strictly positive at the origin. -/
theorem zero_pos {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] : 0 < W 0 :=
  pos_of_lt (d := d) (h := h) (W := W) le_rfl (cutoff_pos (d := d) (h := h) (W := W))

/-- A radial mollifier attains its global maximum at the origin: $W(r) \le W(0)$. -/
theorem le_zero {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] (r : ℝ) : W r ≤ W 0 := by
  rw [← apply_abs (d := d) (h := h) (W := W)]
  exact antitoneOn_nonneg (d := d) (h := h) (W := W) (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
    (abs_nonneg r) (abs_nonneg r)

/-- Exact strict-positivity characterization: $W(r) > 0$ if and only if $|r| < h$. -/
theorem pos_iff {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] {r : ℝ} :
    0 < W r ↔ |r| < h := by
  rw [← apply_abs (d := d) (h := h) (W := W)]
  refine ⟨fun hpos ↦ ?_, pos_of_lt (d := d) (h := h) (W := W) (abs_nonneg r)⟩
  by_contra hge
  rw [eq_zero_of_le (d := d) (h := h) (W := W) (not_lt.mp hge)] at hpos
  exact lt_irrefl 0 hpos

/-- Exact vanishing characterization: $W(r) = 0$ if and only if $h \le |r|$. -/
theorem eq_zero_iff {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] {r : ℝ} :
    W r = 0 ↔ h ≤ |r| := by
  rw [← not_lt, ← pos_iff (d := d) (h := h) (W := W)]
  exact ⟨fun h0 hpos ↦ hpos.ne' h0,
    fun hn ↦ le_antisymm (not_lt.mp hn) (nonneg (d := d) (h := h) (W := W) r)⟩

/-- Oddness of the first derivative of an even radial mollifier: $W'(-r) = -W'(r)$. -/
theorem deriv_neg {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] (r : ℝ) :
    deriv W (-r) = -deriv W r := by
  have hd := ((differentiable (d := d) (h := h) (W := W) (-r)).hasDerivAt.comp r
    (hasDerivAt_neg r)).deriv
  have heq : W ∘ Neg.neg = W := funext (even (d := d) (h := h) (W := W))
  rw [heq] at hd
  linarith

/-- The derivative of a radial mollifier vanishes at the origin: $W'(0) = 0$. -/
theorem deriv_zero {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] : deriv W 0 = 0 := by
  have h0 := deriv_neg (d := d) (h := h) (W := W) 0
  rw [neg_zero] at h0
  linarith

/-- The derivative of a radial mollifier vanishes on $[h, \infty)$. -/
theorem deriv_eq_zero_of_le {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] {r : ℝ}
    (hr : h ≤ r) : deriv W r = 0 := by
  have h1 : HasDerivWithinAt W (deriv W r) (Set.Ici r) r :=
    (differentiable (d := d) (h := h) (W := W) r).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt W 0 (Set.Ici r) r :=
    (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt.congr
      (fun s hs ↦ eq_zero_of_le (d := d) (h := h) (W := W) (hr.trans hs))
      (eq_zero_of_le (d := d) (h := h) (W := W) hr)
  exact (h1.derivWithin (uniqueDiffWithinAt_Ici r)).symm.trans
    (h2.derivWithin (uniqueDiffWithinAt_Ici r))

/-- On $[0, \infty)$, the derivative of a radial mollifier is nonpositive. -/
theorem deriv_nonpos_of_nonneg {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] {r : ℝ}
    (hr : 0 ≤ r) : deriv W r ≤ 0 := by
  have h1 : HasDerivWithinAt W (deriv W r) (Set.Ici r) r :=
    (differentiable (d := d) (h := h) (W := W) r).hasDerivAt.hasDerivWithinAt
  rw [← h1.derivWithin (uniqueDiffWithinAt_Ici r)]
  exact ((antitoneOn_nonneg (d := d) (h := h) (W := W)).mono
    (Ici_subset_Ici.mpr hr)).derivWithin_nonpos

/-- The radial kernel $x \mapsto W(\|x\|)$ is Lebesgue integrable on $\mathbb{R}^d$. -/
theorem integrable_norm {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ W ‖x‖) := by
  by_contra hni
  have h0 : ∫ x : EuclideanSpace ℝ (Fin d), W ‖x‖ = 0 := integral_undef hni
  rw [integral_euclidean_eq_one (d := d) (h := h) (W := W)] at h0
  exact one_ne_zero h0

/-- For every center $c \in \mathbb{R}^d$, $x \mapsto W(\|x - c\|)$ is integrable on
$\mathbb{R}^d$. -/
theorem integrable_norm_sub {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W]
    (c : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ W ‖x - c‖) := by
  have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) (-c)
  have hint := (hmp.integrable_comp_emb (measurableEmbedding_addRight (-c))).mpr
    (integrable_norm (d := d) (h := h) (W := W))
  simpa only [Function.comp_def, ← sub_eq_add_neg] using hint

/-- For every evaluation point $x \in \mathbb{R}^d$, $y \mapsto W(\|x - y\|)$ is integrable on
$\mathbb{R}^d$. -/
theorem integrable_sub_norm {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W]
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ W ‖x - y‖) := by
  simpa only [norm_sub_rev x] using integrable_norm_sub (d := d) (h := h) (W := W) x

/-- Translation-invariant unit mass: $\int_{\mathbb{R}^d} W(\|x - c\|)\,dx = 1$. -/
theorem integral_norm_sub_eq_one {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W]
    (c : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), W ‖x - c‖ = 1 := by
  have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) (-c)
  simp_rw [sub_eq_add_neg]
  rw [hmp.integral_comp (measurableEmbedding_addRight (-c))
    (fun x : EuclideanSpace ℝ (Fin d) ↦ W ‖x‖),
    integral_euclidean_eq_one (d := d) (h := h) (W := W)]

/-- Symmetry and translation-invariant unit mass: $\int_{\mathbb{R}^d} W(\|x - y\|)\,dy = 1$. -/
theorem integral_sub_norm_eq_one {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W]
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d), W ‖x - y‖ = 1 := by
  simp_rw [norm_sub_rev x]
  exact integral_norm_sub_eq_one (d := d) (h := h) (W := W) x

end IsRadialMollifier

/-! ### 2. Smoothed domain volume fraction -/

/-- Smoothed domain volume fraction $\Phi_{W, D}(x) = \int_D W(\|x - y\|)\,dy$ of a subset
$D \subseteq \mathbb{R}^d$ with respect to a radial profile $W$. -/
noncomputable def domainVolumeFraction {d : ℕ} (W : ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y in D, W ‖x - y‖

/-- Definitional unfolding of `PaperLib.RadialBasis.domainVolumeFraction`. -/
theorem domainVolumeFraction_def {d : ℕ} (W : ℝ → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    domainVolumeFraction W D x = ∫ y in D, W ‖x - y‖ := by
  rfl

@[simp, grind =]
theorem domainVolumeFraction_empty {d : ℕ} (W : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    domainVolumeFraction W ∅ x = 0 := by
  simp [domainVolumeFraction]

/-- Localization of `domainVolumeFraction` to the open interaction ball $B(x, h) \cap D$. -/
theorem domainVolumeFraction_eq_setIntegral_ball_inter {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [IsRadialMollifier d h W] (D : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    domainVolumeFraction W D x = ∫ y in Metric.ball x h ∩ D, W ‖x - y‖ := by
  have hind : (fun y : EuclideanSpace ℝ (Fin d) ↦ W ‖x - y‖) =
      (Metric.ball x h).indicator (fun y ↦ W ‖x - y‖) := by
    ext y
    by_cases hy : y ∈ Metric.ball x h
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, IsRadialMollifier.eq_zero_of_le (d := d) (h := h) (W := W)]
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
  rw [domainVolumeFraction, ← Measure.restrict_restrict measurableSet_ball,
    ← integral_indicator measurableSet_ball, ← hind]

/-- Nonnegativity of the smoothed domain volume fraction $\Phi_{W, D}(x) \ge 0$. -/
theorem domainVolumeFraction_nonneg {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W]
    (D : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ domainVolumeFraction W D x :=
  integral_nonneg fun y ↦ IsRadialMollifier.nonneg (d := d) (h := h) (W := W) ‖x - y‖

/-- Partition of unity $\Phi_{W, D}(x) + \Phi_{W, D^c}(x) = 1$ for measurable $D$. -/
theorem domainVolumeFraction_add_compl {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D)
    (x : EuclideanSpace ℝ (Fin d)) :
    domainVolumeFraction W D x + domainVolumeFraction W Dᶜ x = 1 := by
  rw [domainVolumeFraction, domainVolumeFraction,
    integral_add_compl hD (IsRadialMollifier.integrable_sub_norm (d := d) (h := h) (W := W) x),
    IsRadialMollifier.integral_sub_norm_eq_one (d := d) (h := h) (W := W)]

/-- Upper bound $\Phi_{W, D}(x) \le 1$ on any measurable domain $D \subseteq \mathbb{R}^d$. -/
theorem domainVolumeFraction_le_one {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D)
    (x : EuclideanSpace ℝ (Fin d)) :
    domainVolumeFraction W D x ≤ 1 := by
  linarith [domainVolumeFraction_add_compl (h := h) (W := W) hD x,
    domainVolumeFraction_nonneg (h := h) (W := W) Dᶜ x]

private lemma setIntegral_isOpen_eq_zero_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hcont : Continuous f)
    (hnn : ∀ y, 0 ≤ f y) (hint : IntegrableOn f U) :
    ∫ y in U, f y = 0 ↔ ∀ y ∈ U, f y = 0 := by
  refine ⟨fun h0 y hy ↦ ?_, fun hall ↦ setIntegral_eq_zero_of_forall_eq_zero hall⟩
  have hae : ∀ᵐ z ∂volume, z ∈ U → f z = 0 :=
    (ae_restrict_iff' hU.measurableSet).mp
      ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn) hint).mp h0)
  by_contra hne
  have hV : IsOpen (U ∩ {z | f z ≠ 0}) := hU.inter (isOpen_ne_fun hcont continuous_const)
  have hpos : 0 < volume (U ∩ {z | f z ≠ 0}) := hV.measure_pos volume ⟨y, hy, hne⟩
  have hzero : volume (U ∩ {z | f z ≠ 0}) = 0 :=
    measure_mono_null (fun z hz ↦ fun h ↦ hz.2 (h hz.1)) (ae_iff.mp hae)
  exact hpos.ne' hzero

/-- For a closed set $D \subseteq \mathbb{R}^d$, $\Phi_{W, D}(x) = 1$ if and only if the open
cutoff ball $B(x, h)$ is contained in $D$. -/
theorem domainVolumeFraction_eq_one_iff {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsClosed D)
    (x : EuclideanSpace ℝ (Fin d)) :
    domainVolumeFraction W D x = 1 ↔ Metric.ball x h ⊆ D := by
  have hsum := domainVolumeFraction_add_compl (h := h) (W := W) hD.measurableSet x
  have hiff0 : domainVolumeFraction W D x = 1 ↔ domainVolumeFraction W Dᶜ x = 0 :=
    ⟨fun h1 ↦ by linarith, fun h0 ↦ by linarith⟩
  have hf_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ W ‖x - y‖) :=
    (IsRadialMollifier.continuous (d := d) (h := h) (W := W)).comp
      (continuous_const.sub continuous_id).norm
  rw [hiff0, domainVolumeFraction, setIntegral_isOpen_eq_zero_iff hD.isOpen_compl hf_cont
    (fun y ↦ IsRadialMollifier.nonneg (d := d) (h := h) (W := W) ‖x - y‖)
    (IsRadialMollifier.integrable_sub_norm (d := d) (h := h) (W := W) x).integrableOn]
  refine ⟨fun hall y hy ↦ ?_, fun hsub y hy ↦ ?_⟩
  · by_contra hyD
    have h0 := hall y hyD
    rw [IsRadialMollifier.eq_zero_iff (d := d) (h := h) (W := W),
      abs_of_nonneg (norm_nonneg _)] at h0
    have hlt : ‖x - y‖ < h := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
    linarith
  · rw [IsRadialMollifier.eq_zero_iff (d := d) (h := h) (W := W), abs_of_nonneg (norm_nonneg _)]
    by_contra hlt
    exact hy (hsub (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using not_le.mp hlt))

/-- For a regular-closed set $D \subseteq \mathbb{R}^d$ ($D$ closed and
$\overline{\mathrm{int}(D)} = D$), $\Phi_{W, D}(x) = 0$ if and only if
$B(x, h) \cap D = \emptyset$. -/
theorem domainVolumeFraction_eq_zero_iff {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsClosed D) (hreg : closure (interior D) = D)
    (x : EuclideanSpace ℝ (Fin d)) :
    domainVolumeFraction W D x = 0 ↔ Metric.ball x h ∩ D = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun hemp ↦ ?_⟩
  · have hint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ W ‖x - y‖) D :=
      (IsRadialMollifier.integrable_sub_norm (d := d) (h := h) (W := W) x).integrableOn
    have hae : ∀ᵐ y ∂volume, y ∈ D → W ‖x - y‖ = 0 :=
      (ae_restrict_iff' hD.measurableSet).mp
        ((integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun y ↦ IsRadialMollifier.nonneg (d := d) (h := h) (W := W) _)
          hint).mp h0)
    rw [eq_empty_iff_forall_notMem]
    rintro y₀ ⟨hy₀B, hy₀D⟩
    have hy₀_cl : y₀ ∈ closure (interior D) := hreg.symm ▸ hy₀D
    obtain ⟨z, hzB, hzI⟩ : (Metric.ball x h ∩ interior D).Nonempty :=
      mem_closure_iff.mp hy₀_cl (Metric.ball x h) isOpen_ball hy₀B
    have hU_open : IsOpen (Metric.ball x h ∩ interior D) := isOpen_ball.inter isOpen_interior
    have hU_pos : 0 < volume (Metric.ball x h ∩ interior D) :=
      hU_open.measure_pos volume ⟨z, hzB, hzI⟩
    have hsub : Metric.ball x h ∩ interior D ⊆ {w | ¬(w ∈ D → W ‖x - w‖ = 0)} := by
      intro w hw hmem
      have hw0 := hmem (interior_subset hw.2)
      have hw_pos : 0 < W ‖x - w‖ := by
        rw [IsRadialMollifier.pos_iff (d := d) (h := h) (W := W), abs_of_nonneg (norm_nonneg _)]
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hw.1
      exact hw_pos.ne' hw0
    exact hU_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))
  · rw [domainVolumeFraction_eq_setIntegral_ball_inter (h := h), hemp, setIntegral_empty]

/-- Sharpness of regular-closedness in `domainVolumeFraction_eq_zero_iff`: on $\mathbb{R}^1$, the
singleton $D = \{0\}$ is closed and meets $B(0, h)$ at $0$, yet $\overline{\mathrm{int}(D)} \ne D$
and $\Phi_{W, \{0\}}(0) = 0$. -/
theorem singleton_domainVolumeFraction_zero_counterexample {h : ℝ} {W : ℝ → ℝ}
    [IsRadialMollifier 1 h W] :
    IsClosed ({0} : Set (EuclideanSpace ℝ (Fin 1))) ∧
      closure (interior ({0} : Set (EuclideanSpace ℝ (Fin 1)))) ≠ {0} ∧
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) h ∩ {0} ≠ ∅ ∧
      domainVolumeFraction W ({0} : Set (EuclideanSpace ℝ (Fin 1))) 0 = 0 := by
  refine ⟨isClosed_singleton, ?_, ?_, ?_⟩
  · rw [interior_singleton, closure_empty]
    exact (singleton_nonempty 0).ne_empty.symm
  · refine Nonempty.ne_empty ⟨0, ?_⟩
    simp [IsRadialMollifier.cutoff_pos (d := 1) (h := h) (W := W)]
  · rw [domainVolumeFraction, Measure.restrict_eq_zero.mpr (measure_singleton 0),
      integral_zero_measure]

/-! ### 3. One-dimensional normalized companion profile -/

/-- One-dimensional normalized companion profile $W_1(r) = W(r) / \int_{-h}^h W(t)\,dt$. -/
noncomputable def oneDimCompanion (h : ℝ) (W : ℝ → ℝ) (r : ℝ) : ℝ :=
  W r / ∫ t in (-h)..h, W t

/-- Definitional unfolding of `PaperLib.RadialBasis.oneDimCompanion`. -/
theorem oneDimCompanion_def (h : ℝ) (W : ℝ → ℝ) (r : ℝ) :
    oneDimCompanion h W r = W r / ∫ t in (-h)..h, W t := by
  rfl

/-- Strict positivity of the slice integral $\int_{-h}^h W(t)\,dt > 0$ of a radial mollifier. -/
theorem intervalIntegral_pos {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] :
    0 < ∫ t in (-h)..h, W t := by
  have hh : 0 < h := IsRadialMollifier.cutoff_pos (d := d) (h := h) (W := W)
  refine intervalIntegral.integral_pos (by linarith)
    (IsRadialMollifier.continuous (d := d) (h := h) (W := W)).continuousOn
    (fun t _ ↦ IsRadialMollifier.nonneg (d := d) (h := h) (W := W) t)
    ⟨0, ⟨by linarith, hh.le⟩, IsRadialMollifier.zero_pos (d := d) (h := h) (W := W)⟩

private lemma intervalIntegral_neg_to_pos_eq_two_mul {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [IsRadialMollifier d h W] :
    (∫ t in (-h)..h, W t) = 2 * ∫ t in (0 : ℝ)..h, W t := by
  have hcont : Continuous W := IsRadialMollifier.continuous (d := d) (h := h) (W := W)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-h) 0) (hcont.intervalIntegrable 0 h)]
  have hneg : (∫ t in (-h)..(0 : ℝ), W t) = ∫ t in (0 : ℝ)..h, W t := by
    have hc := intervalIntegral.integral_comp_neg (f := W) (a := 0) (b := h)
    simpa only [neg_zero, IsRadialMollifier.even (d := d) (h := h) (W := W)] using hc.symm
  linarith

/-- Even symmetry of the one-dimensional companion profile: $W_1(-r) = W_1(r)$. -/
theorem oneDimCompanion_even {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] (r : ℝ) :
    oneDimCompanion h W (-r) = oneDimCompanion h W r := by
  rw [oneDimCompanion, oneDimCompanion, IsRadialMollifier.even (d := d) (h := h) (W := W)]

/-- Global $C^1(\mathbb{R})$ regularity of `oneDimCompanion h W`. -/
theorem contDiff_oneDimCompanion {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] :
    ContDiff ℝ 1 (oneDimCompanion h W) :=
  (IsRadialMollifier.contDiff (d := d) (h := h) (W := W)).div_const _

/-- Nonnegativity of `oneDimCompanion h W` everywhere on $\mathbb{R}$. -/
theorem oneDimCompanion_nonneg {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] (r : ℝ) :
    0 ≤ oneDimCompanion h W r :=
  div_nonneg (IsRadialMollifier.nonneg (d := d) (h := h) (W := W) r)
    (intervalIntegral_pos (d := d) (h := h) (W := W)).le

/-- Strict positivity of `oneDimCompanion h W` at the origin. -/
theorem oneDimCompanion_zero_pos {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] :
    0 < oneDimCompanion h W 0 :=
  div_pos (IsRadialMollifier.zero_pos (d := d) (h := h) (W := W))
    (intervalIntegral_pos (d := d) (h := h) (W := W))

/-- Upper bound `oneDimCompanion h W r ≤ oneDimCompanion h W 0` for all $r \in \mathbb{R}$. -/
theorem oneDimCompanion_le_zero {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] (r : ℝ) :
    oneDimCompanion h W r ≤ oneDimCompanion h W 0 :=
  div_le_div_of_nonneg_right (IsRadialMollifier.le_zero (d := d) (h := h) (W := W) r)
    (intervalIntegral_pos (d := d) (h := h) (W := W)).le

/-- Strict positivity of `oneDimCompanion h W` on $[0, h)$. -/
theorem oneDimCompanion_pos_of_lt {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W] {r : ℝ}
    (hr0 : 0 ≤ r) (hrh : r < h) :
    0 < oneDimCompanion h W r :=
  div_pos (IsRadialMollifier.pos_of_lt (d := d) (h := h) (W := W) hr0 hrh)
    (intervalIntegral_pos (d := d) (h := h) (W := W))

/-- Cutoff vanishing of `oneDimCompanion h W` on $[h, \infty)$. -/
theorem oneDimCompanion_eq_zero_of_le {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W]
    {r : ℝ} (hr : h ≤ r) :
    oneDimCompanion h W r = 0 := by
  rw [oneDimCompanion, IsRadialMollifier.eq_zero_of_le (d := d) (h := h) (W := W) hr, zero_div]

/-- Cutoff vanishing of the derivative of `oneDimCompanion h W` on $[h, \infty)$. -/
theorem deriv_oneDimCompanion_eq_zero_of_le {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [IsRadialMollifier d h W] {r : ℝ} (hr : h ≤ r) :
    deriv (oneDimCompanion h W) r = 0 := by
  change deriv (fun s : ℝ ↦ W s / ∫ t in (-h)..h, W t) r = 0
  rw [deriv_div_const, IsRadialMollifier.deriv_eq_zero_of_le (d := d) (h := h) (W := W) hr,
    zero_div]

/-- Unit normalization $\int_{-h}^h W_1(r)\,dr = 1$ of the one-dimensional companion. -/
theorem intervalIntegral_oneDimCompanion_eq_one {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [IsRadialMollifier d h W] :
    ∫ r in (-h)..h, oneDimCompanion h W r = 1 := by
  have hpos : (∫ t in (-h)..h, W t) ≠ 0 :=
    (intervalIntegral_pos (d := d) (h := h) (W := W)).ne'
  simp only [oneDimCompanion, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, mul_inv_cancel₀ hpos]

/-- Half-interval normalization $\int_0^h W_1(r)\,dr = 1 / 2$ of the one-dimensional companion. -/
theorem intervalIntegral_zero_cutoff_oneDimCompanion {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [IsRadialMollifier d h W] :
    ∫ r in (0 : ℝ)..h, oneDimCompanion h W r = 1 / 2 := by
  have hpos : (∫ t in (-h)..h, W t) ≠ 0 :=
    (intervalIntegral_pos (d := d) (h := h) (W := W)).ne'
  have htwo := intervalIntegral_neg_to_pos_eq_two_mul (d := d) (h := h) (W := W)
  simp only [oneDimCompanion, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  have hhalf : ∫ r in (0 : ℝ)..h, W r = (1 / 2 : ℝ) * ∫ t in (-h)..h, W t := by linarith
  rw [hhalf, mul_assoc, mul_inv_cancel₀ hpos]
  norm_num

/-! ### 4. Pairwise unit direction and everywhere Euclidean gradients -/

/-- Pairwise unit direction vector $\mathbf{e}(x, y) = \|y - x\|^{-1}(y - x)$ from $x$ toward $y$
in $\mathbb{R}^d$, vanishing on the diagonal $x = y$. -/
noncomputable def unitPairDir {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ‖y - x‖⁻¹ • (y - x)

/-- Definitional unfolding of `PaperLib.RadialBasis.unitPairDir`. -/
theorem unitPairDir_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    unitPairDir x y = ‖y - x‖⁻¹ • (y - x) := by
  rfl

/-- Diagonal vanishing `unitPairDir x x = 0`. -/
@[simp, grind =]
theorem unitPairDir_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    unitPairDir x x = 0 := by
  simp [unitPairDir]

/-- Antisymmetry `unitPairDir y x = -unitPairDir x y`. -/
theorem unitPairDir_symm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    unitPairDir y x = -unitPairDir x y := by
  rw [unitPairDir, unitPairDir, norm_sub_rev x y, ← smul_neg, neg_sub]

/-- Off the diagonal $x \ne y$, `unitPairDir x y` has Euclidean norm $1$. -/
theorem norm_unitPairDir_of_ne {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    ‖unitPairDir x y‖ = 1 := by
  have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
  rw [unitPairDir, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hne]

private lemma hasFDerivAt_norm_sub_of_ne {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - y‖)
      (‖x - y‖⁻¹ • innerSL ℝ (x - y)) x := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - y‖ ^ 2)
      (2 • innerSL ℝ (x - y)) x := by
    have h1 := (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) x).sub_const y)
    refine h1.congr_fderiv ?_
    ext v
    simp
  have hsqrt : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ √(‖z - y‖ ^ 2))
      ((1 / (2 * √(‖x - y‖ ^ 2))) • (2 • innerSL ℝ (x - y))) x :=
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt x hsq
  rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ √(‖z - y‖ ^ 2)) = fun z ↦ ‖z - y‖ from
    funext fun z ↦ Real.sqrt_sq (norm_nonneg _)] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Real.sqrt_sq hpos.le]
  field_simp [hpos.ne']

/-- Everywhere Euclidean gradient of the shifted radial mollifier $z \mapsto W(\|z - y\|)$ at any
$x \in \mathbb{R}^d$ (including the diagonal $x = y$ and the cutoff sphere $\|x - y\| = h$). -/
theorem hasGradientAt_norm_sub {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W]
    (y x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ W ‖z - y‖)
      (-deriv W ‖x - y‖ • unitPairDir x y) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  by_cases hxy : x = y
  · subst hxy
    have hzero : -deriv W ‖x - x‖ • unitPairDir x x = 0 := by
      simp [IsRadialMollifier.deriv_zero (d := d) (h := h) (W := W)]
    rw [hzero, map_zero, hasFDerivAt_iff_isLittleO]
    have hd0 : HasDerivAt W 0 0 := by
      simpa [IsRadialMollifier.deriv_zero (d := d) (h := h) (W := W)] using
        (IsRadialMollifier.differentiable (d := d) (h := h) (W := W) 0).hasDerivAt
    have ho : (fun r : ℝ ↦ W r - W 0) =o[𝓝 0] (fun r : ℝ ↦ r) := by
      simpa using hd0.isLittleO
    have htend : Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x‖) (𝓝 x) (𝓝 0) := by
      have hc : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x‖) := by fun_prop
      simpa using hc.tendsto x
    have hcomp := ho.comp_tendsto htend
    have hbigO : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x‖) =O[𝓝 x] (fun z ↦ z - x) :=
      Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun z ↦ by simp⟩
    simpa [Function.comp_def] using hcomp.trans_isBigO hbigO
  · have hnorm_sub := hasFDerivAt_norm_sub_of_ne hxy
    have hW : HasDerivAt W (deriv W ‖x - y‖) ‖x - y‖ :=
      (IsRadialMollifier.differentiable (d := d) (h := h) (W := W) ‖x - y‖).hasDerivAt
    have hchain := hW.comp_hasFDerivAt x hnorm_sub
    refine hchain.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, toDual_apply_apply, unitPairDir,
      norm_sub_rev y x, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
    ring

/-- Explicit formula for `gradient (fun z ↦ W ‖z - y‖) x` at every $x, y \in \mathbb{R}^d$. -/
theorem gradient_norm_sub {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W]
    (y x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ W ‖z - y‖) x =
      -deriv W ‖x - y‖ • unitPairDir x y :=
  (hasGradientAt_norm_sub (h := h) y x).gradient

/-- Everywhere Euclidean gradient of $z \mapsto W(\|x - z\|)$ in the second argument at any
$y \in \mathbb{R}^d$. -/
theorem hasGradientAt_sub_norm {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W]
    (x y : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ W ‖x - z‖)
      (deriv W ‖x - y‖ • unitPairDir x y) y := by
  have h1 : HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ W ‖z - x‖)
      (-deriv W ‖y - x‖ • unitPairDir y x) y :=
    hasGradientAt_norm_sub (h := h) x y
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ W ‖z - x‖) = fun z ↦ W ‖x - z‖ :=
    funext fun z ↦ by rw [norm_sub_rev]
  have hvec : -deriv W ‖y - x‖ • unitPairDir y x = deriv W ‖x - y‖ • unitPairDir x y := by
    simp [norm_sub_rev y x, unitPairDir_symm y x]
  rwa [hfun, hvec] at h1

/-- Explicit formula for `gradient (fun z ↦ W ‖x - z‖) y` at every $x, y \in \mathbb{R}^d$. -/
theorem gradient_sub_norm {d : ℕ} {h : ℝ} {W : ℝ → ℝ} [IsRadialMollifier d h W]
    (x y : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ W ‖x - z‖) y =
      deriv W ‖x - y‖ • unitPairDir x y :=
  (hasGradientAt_sub_norm (h := h) x y).gradient

/-- Sharpness of $W'(0) = 0$ for origin differentiability: the radial tent kernel
$x \mapsto \max(1 - \|x\|, 0)$ on $\mathbb{R}^1$ is not Fréchet differentiable at $0$. -/
theorem not_differentiableAt_tentNorm_zero :
    ¬ DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ max (1 - ‖x‖) 0) 0 := by
  intro hd
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ max (1 - |t|) 0) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const e₀
    have hd0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ max (1 - ‖x‖) 0)
        (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ max (1 - ‖x‖) 0) 0) ((0 : ℝ) • e₀) := by
      simpa using hd.hasFDerivAt
    have hc := hd0.comp_hasDerivAt 0 h0
    have hfun : ((fun x : EuclideanSpace ℝ (Fin 1) ↦ max (1 - ‖x‖) 0) ∘ fun t : ℝ ↦ t • e₀) =
        fun t : ℝ ↦ max (1 - |t|) 0 := by
      ext t
      simp [norm_smul, he₀]
    rw [hfun] at hc
    exact hc.differentiableAt
  have hright : HasDerivWithinAt (fun t : ℝ ↦ max (1 - |t|) 0) (-1) (Set.Ici 0) 0 := by
    have hp : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Set.Ici 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_sub 1).hasDerivWithinAt
    refine hp.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with t ht1 ht0
    rw [abs_of_nonneg ht0, max_eq_left (sub_nonneg.mpr ht1.le)]
  have hleft : HasDerivWithinAt (fun t : ℝ ↦ max (1 - |t|) 0) 1 (Set.Iic 0) 0 := by
    have hp : HasDerivWithinAt (fun t : ℝ ↦ 1 + t) 1 (Set.Iic 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).hasDerivWithinAt
    refine hp.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr zero_lt_one)),
      self_mem_nhdsWithin] with t ht1 ht0
    have ht1' : -1 < t := ht1
    rw [abs_of_nonpos ht0, sub_neg_eq_add, max_eq_left (by linarith)]
  have hdr : HasDerivWithinAt (fun t : ℝ ↦ max (1 - |t|) 0)
      (deriv (fun t : ℝ ↦ max (1 - |t|) 0) 0) (Set.Ici 0) 0 :=
    hline.hasDerivAt.hasDerivWithinAt
  have hdl : HasDerivWithinAt (fun t : ℝ ↦ max (1 - |t|) 0)
      (deriv (fun t : ℝ ↦ max (1 - |t|) 0) 0) (Set.Iic 0) 0 :=
    hline.hasDerivAt.hasDerivWithinAt
  have hd_right := (hdr.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hright.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hd_left := (hdl.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
    (hleft.derivWithin (uniqueDiffWithinAt_Iic 0))
  linarith

end PaperLib.RadialBasis

end
