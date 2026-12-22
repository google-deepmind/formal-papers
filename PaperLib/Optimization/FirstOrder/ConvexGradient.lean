/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import PaperLib.Analysis.Variational.MoreauDecomposition
import TauCeti.Analysis.Convex.ContinuousFDeriv
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Convexity, Gradients, Local Smoothness, and Global Minimizers

This module bridges Mathlib's `ConvexOn`, `StrictConvexOn`, `StrongConvexOn`, and `HasGradientAt`
with the first-order Fréchet-derivative and Bregman-divergence infrastructure of
`PaperLib.Analysis.FormalizedPaper.BregmanDivergence` on real inner product spaces. All results
are proved under standard Lean axioms. It covers first-order gradient characterizations and
Baillon–Haddad cocoercivity, 1D `ℝ` derivative criteria, automatic continuity of convex gradients
in Hilbert spaces and compact-ball local cocoercivity in finite dimension, coercivity, compact
sublevels, global existence and uniqueness of strongly convex minimizers in Hilbert spaces
(`[CompleteSpace H]`) as well as finite-dimensional spaces, gradient error bounds, and
critical-point uniqueness.

## Main declarations

* `PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL`,
  `PaperLib.Optimization.FirstOrder.strongConvexOn_iff_tangent_le_of_hasGradientAt`,
  `PaperLib.Optimization.FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt`,
  `PaperLib.Optimization.FirstOrder.convexOn_iff_tangent_le_of_hasGradientAt`,
  `PaperLib.Optimization.FirstOrder.convexOn_iff_inner_sub_nonneg_of_hasGradientAt`,
  `PaperLib.Optimization.FirstOrder.strictConvexOn_iff_tangent_lt_of_hasGradientAt`,
  `PaperLib.Optimization.FirstOrder.strictConvexOn_iff_inner_sub_pos_of_hasGradientAt`,
  `PaperLib.Optimization.FirstOrder.baillon_haddad_of_hasGradientAt`,
  `PaperLib.Optimization.FirstOrder.baillon_haddad_isCocoercive_iff_of_hasGradientAt`.
* `PaperLib.Optimization.FirstOrder.strongConvexOn_iff_monotoneOn_deriv_sub`,
  `PaperLib.Optimization.FirstOrder.strictConvexOn_iff_strictMonoOn_deriv`,
  `PaperLib.Optimization.FirstOrder.strictConvexOn_iff_strictMono_deriv`,
  `PaperLib.Optimization.FirstOrder.strongConvexOn_of_deriv2_ge`.
* `PaperLib.Optimization.FirstOrder.continuous_of_convexOn_of_hasGradientAt`,
  `PaperLib.Optimization.FirstOrder.exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact`,
  `PaperLib.Optimization.FirstOrder.exists_ball_cocoercive_of_locallyLipschitz`.
* `PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn`,
  `PaperLib.Optimization.FirstOrder.isCompact_sublevel_of_strongConvexOn`,
  `PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn_of_lowerSemicontinuous`,
  `PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn_of_hasGradientAt`,
  `PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn`,
  `PaperLib.Optimization.FirstOrder.mul_norm_sub_le_norm_of_strongConvexOn_of_isMinOn`,
  `PaperLib.Optimization.FirstOrder.norm_sub_le_div_of_strongConvexOn_of_isMinOn`,
  `PaperLib.Optimization.FirstOrder.subsingleton_critical_of_strictConvexOn`.

## References

* Yurii E. Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Springer
  (2014), ISBN 978-1-4419-8853-9.
* Amir Beck, *First-Order Methods in Optimization*, SIAM (2017),
  https://doi.org/10.1137/1.9781611974997.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., Springer (2017), https://doi.org/10.1007/978-3-319-48311-5.
* Stephen Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  https://doi.org/10.1017/CBO9780511804441.
* Jean-Bernard Baillon and Georges Haddad, *Quelques propriétés des opérateurs angle-bornés et
  n-cycliquement monotones*, Israel Journal of Mathematics 26 (1977), 137–150,
  https://doi.org/10.1007/BF03007664.
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.Optimization.FirstOrder

private lemma innerSL_sub_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v w : H) : (innerSL ℝ u - innerSL ℝ v) w = ⟪u - v, w⟫_ℝ := by
  simp [inner_sub_left]

section HilbertBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toDual_eq_innerSL (v : H) :
    InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w; simp

/-- Equivalence between `HasGradientAt f v x` and `HasFDerivAt f (innerSL ℝ v) x` on a real
Hilbert space. -/
theorem hasGradientAt_iff_hasFDerivAt_innerSL {f : H → ℝ} {v x : H} :
    HasGradientAt f v x ↔ HasFDerivAt f (innerSL ℝ v) x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]

/-- **First-order quadratic tangent characterization of strong convexity** via `HasGradientAt`. -/
theorem strongConvexOn_iff_tangent_le_of_hasGradientAt {s : Set H} (hs : Convex ℝ s) {m : ℝ}
    {f : H → ℝ} {g : H → H} (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    StrongConvexOn s m f ↔
      ∀ x ∈ s, ∀ y ∈ s, f x + ⟪g x, y - x⟫_ℝ + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt hs (f' := fun x ↦ innerSL ℝ (g x))
    (fun x hx ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x hx)).hasFDerivWithinAt)]
  simp only [innerSL_apply_apply]
  exact ⟨fun h x hx y hy ↦ h y hy x hx, fun h x hx y hy ↦ h y hy x hx⟩

/-- **First-order gradient monotonicity characterization of strong convexity** via
`HasGradientAt`. -/
theorem strongConvexOn_iff_inner_sub_le_of_hasGradientAt {s : Set H} (hs : Convex ℝ s) {m : ℝ}
    {f : H → ℝ} {g : H → H} (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    StrongConvexOn s m f ↔
      ∀ x ∈ s, ∀ y ∈ s, m * ‖y - x‖ ^ 2 ≤ ⟪g y - g x, y - x⟫_ℝ := by
  rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt hs (f' := fun x ↦ innerSL ℝ (g x))
    (fun x hx ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x hx)).hasFDerivWithinAt)]
  simp only [innerSL_sub_apply]
  exact ⟨fun h x hx y hy ↦ h y hy x hx, fun h x hx y hy ↦ h y hy x hx⟩

/-- **First-order tangent hyperplane characterization of convexity** via `HasGradientAt`. -/
theorem convexOn_iff_tangent_le_of_hasGradientAt {s : Set H} (hs : Convex ℝ s)
    {f : H → ℝ} {g : H → H} (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + ⟪g x, y - x⟫_ℝ ≤ f y := by
  simpa [strongConvexOn_zero] using strongConvexOn_iff_tangent_le_of_hasGradientAt hs (m := 0) hg

/-- **First-order gradient monotonicity characterization of convexity** via `HasGradientAt`. -/
theorem convexOn_iff_inner_sub_nonneg_of_hasGradientAt {s : Set H} (hs : Convex ℝ s)
    {f : H → ℝ} {g : H → H} (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ ⟪g y - g x, y - x⟫_ℝ := by
  simpa [strongConvexOn_zero] using strongConvexOn_iff_inner_sub_le_of_hasGradientAt hs (m := 0) hg

/-- **First-order strict tangent inequality for strict convexity** via `HasGradientAt`. -/
theorem strictConvexOn_iff_tangent_lt_of_hasGradientAt {s : Set H} (hs : Convex ℝ s)
    {f : H → ℝ} {g : H → H} (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    StrictConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x + ⟪g x, y - x⟫_ℝ < f y := by
  rw [strictConvexOn_iff_tangent_lt_of_hasFDerivWithinAt hs (f' := fun x ↦ innerSL ℝ (g x))
    (fun x hx ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x hx)).hasFDerivWithinAt)]
  simp only [innerSL_apply_apply]
  exact ⟨fun h x hx y hy hxy ↦ h y hy x hx hxy.symm,
    fun h x hx y hy hxy ↦ h y hy x hx hxy.symm⟩

/-- **First-order strict gradient monotonicity characterization of strict convexity** via
`HasGradientAt`. -/
theorem strictConvexOn_iff_inner_sub_pos_of_hasGradientAt {s : Set H} (hs : Convex ℝ s)
    {f : H → ℝ} {g : H → H} (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    StrictConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < ⟪g y - g x, y - x⟫_ℝ := by
  rw [strictConvexOn_iff_fderiv_strictMono_of_hasFDerivWithinAt hs (f' := fun x ↦ innerSL ℝ (g x))
    (fun x hx ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x hx)).hasFDerivWithinAt)]
  simp only [innerSL_sub_apply]
  exact ⟨fun h x hx y hy hxy ↦ h y hy x hx hxy.symm,
    fun h x hx y hy hxy ↦ h y hy x hx hxy.symm⟩

/-- **Baillon–Haddad inequality** in `HasGradientAt` form (including `M = 0`): for a convex
function `f : H → ℝ` with `M`-Lipschitz gradient `g`,
`‖g y - g x‖ ^ 2 ≤ (M : ℝ) * ⟪g y - g x, y - x⟫_ℝ` for all `x, y : H`. -/
theorem baillon_haddad_of_hasGradientAt {f : H → ℝ} {g : H → H} {M : ℝ≥0}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x) (hM : LipschitzWith M g)
    (x y : H) : ‖g y - g x‖ ^ 2 ≤ (M : ℝ) * ⟪g y - g x, y - x⟫_ℝ := by
  by_cases h0 : M = 0
  · subst h0
    have hdist := hM.dist_le_mul y x
    simp only [NNReal.coe_zero, zero_mul, dist_eq_norm] at hdist
    simp [le_antisymm hdist (norm_nonneg _)]
  · have hpos : 0 < M := pos_iff_ne_zero.mpr h0
    have hcoco : IsCocoercive (1 / (M : ℝ)) g :=
      (baillon_haddad_lipschitzWith_isCocoercive_iff hpos
        (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg z))).mp ⟨hf, hM⟩
    have hineq := (isCocoercive_iff.mp hcoco) y x
    have hMpos : (0 : ℝ) < (M : ℝ) := NNReal.coe_pos.mpr hpos
    have hmul := mul_le_mul_of_nonneg_left hineq hMpos.le
    rwa [← mul_assoc, mul_one_div_cancel hMpos.ne', one_mul] at hmul

/-- **`IsCocoercive` equivalence form of Baillon–Haddad characterization** for `HasGradientAt` and
`0 < M`. -/
theorem baillon_haddad_isCocoercive_iff_of_hasGradientAt {M : ℝ} (hM : 0 < M)
    {f : H → ℝ} {g : H → H} (hg : ∀ x, HasGradientAt f (g x) x) :
    (ConvexOn ℝ univ f ∧ ∀ x y : H, ‖g x - g y‖ ≤ M * ‖x - y‖) ↔ IsCocoercive (1 / M) g :=
  baillon_haddad_isCocoercive_iff hM (fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x))

end HilbertBridges

section ScalarRealCriteria

/-- A real function `f : ℝ → ℝ` differentiable on a convex set `s : Set ℝ` is `m`-strongly convex
on `s` if and only if `x ↦ g x - m * x` is monotone on `s`. -/
theorem strongConvexOn_iff_monotoneOn_deriv_sub {s : Set ℝ} (hs : Convex ℝ s) {m : ℝ}
    {f g : ℝ → ℝ} (hg : ∀ x ∈ s, HasDerivAt f (g x) x) :
    StrongConvexOn s m f ↔ MonotoneOn (fun x ↦ g x - m * x) s := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt hs
    (fun x hx ↦ (hg x hx).hasGradientAt')]
  simp only [Real.norm_eq_abs, sq_abs, Real.inner_apply]
  constructor
  · intro h x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · rfl
    · have hle := h x hx y hy
      have hdiff : 0 ≤ ((g y - m * y) - (g x - m * x)) * (y - x) := by nlinarith
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hdiff (sub_pos.mpr hlt))
  · intro hmono x hx y hy
    rcases le_total x y with hxy | hyx
    · have hmul := mul_nonneg (sub_nonneg.mpr (hmono hx hy hxy)) (sub_nonneg.mpr hxy)
      nlinarith
    · have hmul := mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hmono hy hx hyx)) (sub_nonpos.mpr hyx)
      nlinarith

/-- A real function `f : ℝ → ℝ` differentiable on a convex set `s : Set ℝ` is strictly convex on
`s` if and only if its derivative `g` is strictly monotone on `s`. -/
theorem strictConvexOn_iff_strictMonoOn_deriv {s : Set ℝ} (hs : Convex ℝ s)
    {f g : ℝ → ℝ} (hg : ∀ x ∈ s, HasDerivAt f (g x) x) :
    StrictConvexOn ℝ s f ↔ StrictMonoOn g s := by
  rw [strictConvexOn_iff_inner_sub_pos_of_hasGradientAt hs
    (fun x hx ↦ (hg x hx).hasGradientAt')]
  simp only [Real.inner_apply]
  constructor
  · intro h x hx y hy hlt
    exact sub_pos.mp (pos_of_mul_pos_left (h x hx y hy hlt.ne) (sub_pos.mpr hlt).le)
  · intro hmono x hx y hy hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos (sub_pos.mpr (hmono hx hy hlt)) (sub_pos.mpr hlt)
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hmono hy hx hgt)) (sub_neg.mpr hgt)

/-- A globally differentiable real function `f : ℝ → ℝ` is strictly convex on `Set.univ` if and
only if its derivative `g` is strictly monotone. -/
theorem strictConvexOn_iff_strictMono_deriv {f g : ℝ → ℝ} (hg : ∀ x, HasDerivAt f (g x) x) :
    StrictConvexOn ℝ univ f ↔ StrictMono g := by
  simpa [strictMonoOn_univ] using strictConvexOn_iff_strictMonoOn_deriv convex_univ (fun x _ ↦ hg x)

/-- **Second-derivative test for strong convexity on `ℝ`**: if `s : Set ℝ` is convex, `f` has
derivative `g` on `s`, `g` has derivative `g'` on `s`, and `m ≤ g' x` for all `x ∈ s`, then `f`
is `m`-strongly convex on `s`. -/
theorem strongConvexOn_of_deriv2_ge {s : Set ℝ} (hs : Convex ℝ s) {m : ℝ} {f g g' : ℝ → ℝ}
    (hg : ∀ x ∈ s, HasDerivAt f (g x) x) (hg' : ∀ x ∈ s, HasDerivAt g (g' x) x)
    (hm : ∀ x ∈ s, m ≤ g' x) : StrongConvexOn s m f := by
  rw [strongConvexOn_iff_monotoneOn_deriv_sub hs hg]
  have hshift : ∀ x ∈ s, HasDerivAt (fun t ↦ g t - m * t) (g' x - m) x := fun x hx ↦ by
    simpa using (hg' x hx).fun_sub ((hasDerivAt_id' x).const_mul m)
  refine monotoneOn_of_deriv_nonneg hs
    (fun x hx ↦ (hshift x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hshift x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ ?_)
  rw [(hshift x (interior_subset hx)).deriv]
  exact sub_nonneg.mpr (hm x (interior_subset hx))

end ScalarRealCriteria

section AutomaticContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Automatic continuity of convex gradients**: if `f : H → ℝ` is convex on `Set.univ` and admits
a gradient `g x` at every point of a real Hilbert space `H`, then `g` is continuous everywhere. -/
theorem continuous_of_convexOn_of_hasGradientAt {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x) : Continuous g := by
  have hfd : Continuous (fderiv ℝ f) :=
    continuousOn_univ.mp (hf.continuousOn_fderiv isOpen_univ fun x _ ↦
      (hg x).differentiableAt.differentiableWithinAt)
  have heq : g = fun x ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f x) := by
    ext x
    rw [(hasGradientAt_iff_hasFDerivAt.mp (hg x)).fderiv, LinearIsometryEquiv.symm_apply_apply]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp hfd

end AutomaticContinuity

section CompactLocalLipschitz

/-- A locally Lipschitz map `g` on a pseudo-metric space admits a strictly positive Lipschitz
constant `M : ℝ≥0` on any compact set `K`. -/
theorem exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact {H₁ H₂ : Type*}
    [PseudoMetricSpace H₁] [PseudoMetricSpace H₂] {g : H₁ → H₂} {K : Set H₁}
    (hg : LocallyLipschitz g) (hK : IsCompact K) :
    ∃ M : ℝ≥0, 0 < (M : ℝ) ∧ LipschitzOnWith M g K := by
  obtain ⟨L, hL⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  exact ⟨max L 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hL.weaken (le_max_left _ _)⟩

private lemma bregman_half_cocoercive_on_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H} {K : Set H} {M : ℝ≥0}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hK : Convex ℝ K) (hMpos : 0 < (M : ℝ)) (hMK : LipschitzOnWith M g K)
    {u v : H} (hu : u ∈ K) (hz : u - (M : ℝ)⁻¹ • (g u - g v) ∈ K) :
    (2 * (M : ℝ))⁻¹ * ‖g u - g v‖ ^ 2 ≤ f u - f v - ⟪g v, u - v⟫_ℝ := by
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun z _ ↦ hg z)).mp hf
  let φ : H → ℝ := fun z ↦ f z - f v - ⟪g v, z - v⟫_ℝ
  have hφ_nonneg : ∀ z : H, 0 ≤ φ z := fun z ↦ by
    have := htan v (mem_univ v) z (mem_univ z); dsimp only [φ]; linarith
  have hφ_deriv : ∀ z ∈ K, HasFDerivWithinAt φ (innerSL ℝ (g z - g v)) K z := fun z _ ↦ by
    have hfd : HasFDerivAt φ (innerSL ℝ (g z - g v)) z := by
      have h0 := ((hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg z)).sub
        (innerSL ℝ (g v)).hasFDerivAt).add_const (-f v + ⟪g v, v⟫_ℝ)
      convert h0 using 1
      · ext w; simp only [Pi.sub_apply, innerSL_apply_apply, inner_sub_right, φ]; ring
      · ext w; simp
    exact hfd.hasFDerivWithinAt
  have hφ_lip : LipschitzOnWith M (fun z ↦ innerSL ℝ (g z - g v)) K := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    rw [dist_eq_norm, dist_eq_norm, show innerSL ℝ (g a - g v) - innerSL ℝ (g b - g v) =
        innerSL ℝ (g a - g b) by ext w; simp [sub_sub_sub_cancel_right]]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [innerSL_apply_apply, Real.norm_eq_abs]
    have hdist : ‖g a - g b‖ ≤ (M : ℝ) * ‖a - b‖ := by
      simpa [dist_eq_norm] using hMK.dist_le_mul a ha b hb
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hdist (norm_nonneg w))
  set zPlus : H := u - (M : ℝ)⁻¹ • (g u - g v)
  have hdesc := le_add_fderiv_add_div_two_of_lipschitzOnWith hK hφ_deriv hφ_lip hz hu
  have hz_diff : zPlus - u = -((M : ℝ)⁻¹ • (g u - g v)) := by simp [zPlus]
  have hinter : (innerSL ℝ (g u - g v)) (zPlus - u) = -(M : ℝ)⁻¹ * ‖g u - g v‖ ^ 2 := by
    rw [hz_diff, map_neg, map_smul, innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
    ring
  have hznorm : ‖zPlus - u‖ ^ 2 = ((M : ℝ)⁻¹) ^ 2 * ‖g u - g v‖ ^ 2 := by
    rw [hz_diff, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [hinter, hznorm, add_assoc] at hdesc
  have hzero : 0 ≤ φ zPlus := hφ_nonneg zPlus
  have hM0 : (M : ℝ) ≠ 0 := hMpos.ne'
  have hcoef : -(M : ℝ)⁻¹ * ‖g u - g v‖ ^ 2 + (M : ℝ) / 2 * (((M : ℝ)⁻¹) ^ 2 * ‖g u - g v‖ ^ 2) =
      -((2 * (M : ℝ))⁻¹ * ‖g u - g v‖ ^ 2) := by field_simp; ring
  rw [hcoef] at hdesc
  dsimp only [φ] at hdesc hzero
  linarith

/-- **Local Baillon–Haddad cocoercivity on closed balls**: on a finite-dimensional real inner
product space `H`, if `f : H → ℝ` is convex with locally Lipschitz gradient `g`, then on any
closed ball `Metric.closedBall x₀ R`, there exists `M > 0` such that for all
`x, y ∈ Metric.closedBall x₀ R`, `‖g x - g y‖ ^ 2 ≤ M * ⟪g x - g y, x - y⟫_ℝ` and
`‖g x - g y‖ ≤ M * ‖x - y‖`. -/
theorem exists_ball_cocoercive_of_locallyLipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hlip : LocallyLipschitz g) (x₀ : H) (R : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Metric.closedBall x₀ R, ∀ y ∈ Metric.closedBall x₀ R,
      ‖g x - g y‖ ^ 2 ≤ M * ⟪g x - g y, x - y⟫_ℝ ∧ ‖g x - g y‖ ≤ M * ‖x - y‖ := by
  let R' : ℝ := max R 0
  have hR'0 : 0 ≤ R' := le_max_right _ _
  let K : Set H := Metric.closedBall x₀ (3 * R' + 1)
  obtain ⟨M, hMpos, hMK⟩ := exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact hlip
    (isCompact_closedBall x₀ (3 * R' + 1))
  refine ⟨(M : ℝ), hMpos, fun x hx y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hy
  have hxR' : ‖x - x₀‖ ≤ R' := hx.trans (le_max_left _ _)
  have hyR' : ‖y - x₀‖ ≤ R' := hy.trans (le_max_left _ _)
  have hxK : x ∈ K := by rw [Metric.mem_closedBall, dist_eq_norm]; linarith
  have hyK : y ∈ K := by rw [Metric.mem_closedBall, dist_eq_norm]; linarith
  have hxy_norm : ‖x - y‖ ≤ 2 * R' := by
    calc ‖x - y‖ = ‖(x - x₀) - (y - x₀)‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
      _ ≤ 2 * R' := by linarith
  have hgxy : ‖g x - g y‖ ≤ (M : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hMK.dist_le_mul x hxK y hyK
  have hstep : (M : ℝ)⁻¹ * ‖g x - g y‖ ≤ ‖x - y‖ := by
    rw [← one_mul ‖x - y‖, ← inv_mul_cancel₀ hMpos.ne', mul_assoc]; gcongr
  have hz1 : x - (M : ℝ)⁻¹ • (g x - g y) ∈ K := by
    rw [Metric.mem_closedBall, dist_eq_norm, show x - (M : ℝ)⁻¹ • (g x - g y) - x₀ =
      (x - x₀) - (M : ℝ)⁻¹ • (g x - g y) by abel]
    have hnorm := (norm_sub_le (x - x₀) ((M : ℝ)⁻¹ • (g x - g y))).trans_eq (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)])
    linarith
  have hz2 : y - (M : ℝ)⁻¹ • (g y - g x) ∈ K := by
    rw [Metric.mem_closedBall, dist_eq_norm, show y - (M : ℝ)⁻¹ • (g y - g x) - x₀ =
      (y - x₀) - (M : ℝ)⁻¹ • (g y - g x) by abel]
    have hnorm := (norm_sub_le (y - x₀) ((M : ℝ)⁻¹ • (g y - g x))).trans_eq (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev (g y) (g x)])
    linarith
  have hb1 := bregman_half_cocoercive_on_ball hf hg (convex_closedBall x₀ _) hMpos hMK hxK hz1
  have hb2 := bregman_half_cocoercive_on_ball hf hg (convex_closedBall x₀ _) hMpos hMK hyK hz2
  rw [norm_sub_rev (g y) (g x)] at hb2
  have hsum : (M : ℝ)⁻¹ * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by
    have hinner : -⟪g y, x - y⟫_ℝ - ⟪g x, y - x⟫_ℝ = ⟪g x - g y, x - y⟫_ℝ := by
      rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
    have hadd : (2 * (M : ℝ))⁻¹ * ‖g x - g y‖ ^ 2 + (2 * (M : ℝ))⁻¹ * ‖g x - g y‖ ^ 2 =
        (M : ℝ)⁻¹ * ‖g x - g y‖ ^ 2 := by
      have hM0 : (M : ℝ) ≠ 0 := hMpos.ne'; field_simp; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum hMpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul] at hmul
  exact ⟨hmul, hgxy⟩

end CompactLocalLipschitz

section CoercivityAndOptimizers

private lemma continuous_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ} {m : ℝ}
    (hf : StrongConvexOn univ m f) : Continuous f := by
  have hφ := (strongConvexOn_iff_convex.mp hf).continuousOn isOpen_univ
  have heq : f = fun x ↦ (f x - m / 2 * ‖x‖ ^ 2) + m / 2 * ‖x‖ ^ 2 := by ext x; ring
  rw [heq]
  exact (continuousOn_univ.mp hφ).add (continuous_const.mul (continuous_norm.pow 2))

/-- **Fermat optimality equivalence for convex functions**: if `f : H → ℝ` is convex on `Set.univ`
and has gradient `g x` everywhere, then `x` globally minimizes `f` if and only if `g x = 0`. -/
theorem isMinOn_iff_gradient_eq_zero_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x) (x : H) :
    IsMinOn f univ x ↔ g x = 0 := by
  constructor
  · intro hmin
    have hloc : IsLocalMin f x := Filter.Eventually.of_forall fun y ↦ hmin (mem_univ y)
    have hf0 := hloc.hasFDerivAt_eq_zero (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x))
    exact innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)
  · intro hgx y _
    have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hg z)).mp hf x (mem_univ x) y (mem_univ y)
    simpa [hgx] using htan

/-- **Coercivity and compact sublevels of strongly convex functions**: on a finite-dimensional real
inner product space `H`, every sublevel set `{x | f x ≤ c}` of an `m`-strongly convex potential
with `0 < m` is compact. -/
theorem isCompact_sublevel_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ} {m : ℝ}
    (hm : 0 < m) (hf : StrongConvexOn univ m f) (c : ℝ) :
    IsCompact {x : H | f x ≤ c} := by
  let φ : H → ℝ := fun x ↦ f x - m / 2 * ‖x‖ ^ 2
  have hφ : ConvexOn ℝ univ φ := strongConvexOn_iff_convex.mp hf
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : H) 1).bddAbove_image
    (continuous_abs.comp hφ_cont).continuousOn
  have hB0 : 0 ≤ B := (abs_nonneg (φ 0)).trans
    (hB (mem_image_of_mem _ (Metric.mem_closedBall_self zero_le_one)))
  let a : ℝ := B + |φ 0|
  have ha0 : 0 ≤ a := by positivity
  have hlin : ∀ x : H, φ 0 - a * (‖x‖ + 1) ≤ φ x := fun x ↦ by
    by_cases hx : ‖x‖ ≤ 1
    · have hxb : |φ x| ≤ B := hB (mem_image_of_mem _ (by simpa [dist_zero_right] using hx))
      linarith [mul_nonneg ha0 (norm_nonneg x), (abs_le.mp hxb).1, le_abs_self (φ 0)]
    · push Not at hx
      have hxpos : 0 < ‖x‖ := zero_lt_one.trans hx
      let t : ℝ := ‖x‖⁻¹
      have huK : t • x ∈ Metric.closedBall (0 : H) 1 := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ t), t, inv_mul_cancel₀ hxpos.ne', le_refl]
      have hconv := hφ.2 (mem_univ (0 : H)) (mem_univ x)
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx.le)) (by positivity : 0 ≤ t) (by ring)
      rw [smul_zero, zero_add] at hconv
      change φ (t • x) ≤ (1 - t) * φ 0 + t * φ x at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv hxpos.le
      have hrhs : ‖x‖ * ((1 - t) * φ 0 + t * φ x) = (‖x‖ - 1) * φ 0 + φ x := by
        dsimp [t]; field_simp
      rw [hrhs] at hmul
      have hub : |φ (t • x)| ≤ B := hB (mem_image_of_mem _ huK)
      have h1 : -(B * ‖x‖) ≤ ‖x‖ * φ (t • x) := by nlinarith [(abs_le.mp hub).1]
      have h2 : ‖x‖ * φ 0 ≤ |φ 0| * ‖x‖ := by nlinarith [le_abs_self (φ 0)]
      linarith
  let K0 : ℝ := max (c - φ 0 + a + a ^ 2 / m) 0
  let R : ℝ := 1 + K0 / (m / 4)
  have hsub : {x : H | f x ≤ c} ⊆ Metric.closedBall (0 : H) R := fun x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcomp : a * ‖x‖ ≤ m / 4 * ‖x‖ ^ 2 + a ^ 2 / m := by
      have hnn : 0 ≤ m / 4 * (‖x‖ - 2 * a / m) ^ 2 := by positivity
      have hsq : m / 4 * (‖x‖ - 2 * a / m) ^ 2 = m / 4 * ‖x‖ ^ 2 - a * ‖x‖ + a ^ 2 / m := by
        field_simp; ring
      linarith
    have hf_eq : f x = φ x + m / 2 * ‖x‖ ^ 2 := by simp [φ]
    have hq : m / 4 * ‖x‖ ^ 2 ≤ K0 :=
      (by linarith [hlin x] : m / 4 * ‖x‖ ^ 2 ≤ c - φ 0 + a + a ^ 2 / m).trans (le_max_left _ _)
    have hnorm_sq : ‖x‖ ^ 2 ≤ K0 / (m / 4) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hnorm_le : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by
      rcases le_or_gt ‖x‖ 1 with h1 | h1 <;> [linarith [sq_nonneg ‖x‖]; nlinarith]
    dsimp only [R]; linarith
  exact (isCompact_closedBall (0 : H) R).of_isClosed_subset
    (isClosed_le (continuous_of_strongConvexOn hf) continuous_const) hsub

/-- **Existence and uniqueness of the global minimizer** for a lower semicontinuous
`m`-strongly convex function (`0 < m`) on a real Hilbert space `H`. -/
theorem existsUnique_isMinOn_of_strongConvexOn_of_lowerSemicontinuous {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {m : ℝ}
    (hm : 0 < m) (hf : StrongConvexOn univ m f) (hlsc : LowerSemicontinuous f) :
    ∃! xstar : H, IsMinOn f univ xstar := by
  let g : H → ℝ := fun x ↦ f x - m / 2 * ‖x‖ ^ 2
  let φ : H → EReal := fun x ↦ (g x : EReal)
  let τ : ℝ≥0 := Real.toNNReal m⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.2 (inv_pos.2 hm)
  have hφ_prop : TauCeti.IsProper φ := TauCeti.isProper_coe g
  have hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} :=
    (strongConvexOn_iff_convex.1 hf).convex_epigraph_coe
  have hg_lsc : LowerSemicontinuous g :=
    hlsc.add (continuous_const.mul (continuous_norm.pow 2)).neg.lowerSemicontinuous
  have hφ_lsc : LowerSemicontinuous φ := fun x a ha ↦ by
    rcases EReal.lt_iff_exists_real_btwn.1 ha with ⟨r, har, hrg⟩
    filter_upwards [hg_lsc x r (EReal.coe_lt_coe_iff.1 hrg)] with y hy
    exact har.trans (EReal.coe_lt_coe_iff.2 hy)
  have hpen_eq (y : H) :
      φ y + (((edist (0 : H) y ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal)) = (f y : EReal) := by
    dsimp only [φ, g]
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_zero_left,
      Real.coe_toNNReal _ (inv_nonneg.2 hm.le), ← EReal.coe_add, EReal.coe_eq_coe_iff]
    field_simp; ring
  have hmem_iff (y : H) : y ∈ TauCeti.moreauYosidaResolvent φ τ 0 ↔ IsMinOn f univ y := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff, isMinOn_univ_iff]
    simp only [ne_eq, edist_ne_top, not_false_eq_true, forall_const, true_and, hpen_eq,
      EReal.coe_le_coe_iff]
  obtain ⟨xstar, hxstar, huniq⟩ :=
    TauCeti.existsUnique_mem_moreauYosidaResolvent hφ_prop hφ_conv hφ_lsc hτ 0
  exact ⟨xstar, (hmem_iff xstar).1 hxstar, fun y hy ↦ huniq y ((hmem_iff y).2 hy)⟩

/-- **Existence and uniqueness of the global minimizer** for a differentiable `m`-strongly convex
function (`0 < m`) on a real Hilbert space `H`. -/
theorem existsUnique_isMinOn_of_strongConvexOn_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H} {m : ℝ}
    (hm : 0 < m) (hf : StrongConvexOn univ m f) (hg : ∀ x, HasGradientAt f (g x) x) :
    ∃! xstar : H, IsMinOn f univ xstar :=
  existsUnique_isMinOn_of_strongConvexOn_of_lowerSemicontinuous hm hf
    (continuous_iff_continuousAt.mpr fun x ↦ (hg x).continuousAt).lowerSemicontinuous

/-- **Existence and uniqueness of the global minimizer** for an `m`-strongly convex function
(`0 < m`) on a finite-dimensional real inner product space `H`. -/
theorem existsUnique_isMinOn_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → ℝ} {m : ℝ}
    (hm : 0 < m) (hf : StrongConvexOn univ m f) : ∃! xstar : H, IsMinOn f univ xstar :=
  existsUnique_isMinOn_of_strongConvexOn_of_lowerSemicontinuous hm hf
    (continuous_of_strongConvexOn hf).lowerSemicontinuous

/-- **Gradient error bound for strongly convex functions**: if `f : H → ℝ` is `m`-strongly convex
with gradient `g` and `xstar` minimizes `f`, then `m * ‖x - xstar‖ ≤ ‖g x‖` for every `x : H`. -/
theorem mul_norm_sub_le_norm_of_strongConvexOn_of_isMinOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H} {m : ℝ}
    (hf : StrongConvexOn univ m f) (hg : ∀ x, HasGradientAt f (g x) x)
    {xstar : H} (hxstar : IsMinOn f univ xstar) (x : H) : m * ‖x - xstar‖ ≤ ‖g x‖ := by
  have hloc : IsLocalMin f xstar := Filter.Eventually.of_forall fun y ↦ hxstar (mem_univ y)
  have hf0 := hloc.hasFDerivAt_eq_zero (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg xstar))
  have hg0 : g xstar = 0 := innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)
  have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hg z)).mp hf xstar (mem_univ _) x (mem_univ _)
  rw [hg0, sub_zero] at hmono
  by_cases h0 : ‖x - xstar‖ = 0
  · simp [h0]
  · have hpos : 0 < ‖x - xstar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hcs : m * ‖x - xstar‖ ^ 2 ≤ ‖g x‖ * ‖x - xstar‖ :=
      hmono.trans (real_inner_le_norm (g x) (x - xstar))
    exact le_of_mul_le_mul_right
      (by nlinarith : (m * ‖x - xstar‖) * ‖x - xstar‖ ≤ ‖g x‖ * ‖x - xstar‖) hpos

/-- Division form of `mul_norm_sub_le_norm_of_strongConvexOn_of_isMinOn` for `0 < m`:
`‖x - xstar‖ ≤ ‖g x‖ / m`. -/
theorem norm_sub_le_div_of_strongConvexOn_of_isMinOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H} {m : ℝ}
    (hm : 0 < m) (hf : StrongConvexOn univ m f) (hg : ∀ x, HasGradientAt f (g x) x)
    {xstar : H} (hxstar : IsMinOn f univ xstar) (x : H) : ‖x - xstar‖ ≤ ‖g x‖ / m :=
  (le_div_iff₀ hm).mpr (by simpa [mul_comm] using
    mul_norm_sub_le_norm_of_strongConvexOn_of_isMinOn hf hg hxstar x)

/-- Any strictly convex differentiable potential `f : H → ℝ` on `Set.univ` has at most one
critical point `g x = 0`. -/
theorem subsingleton_critical_of_strictConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H}
    (hf : StrictConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    {x y : H} (hx : g x = 0) (hy : g y = 0) : x = y := by
  by_contra hne
  have hpos := (strictConvexOn_iff_inner_sub_pos_of_hasGradientAt convex_univ
    (fun z _ ↦ hg z)).mp hf x (mem_univ x) y (mem_univ y) hne
  simp [hx, hy] at hpos

end CoercivityAndOptimizers

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ∃! xstar : H, IsMinOn (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) univ xstar := by
  have hg : ∀ z : H, HasGradientAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) z z := fun z ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_half_norm_sq z)
  have hsc : StrongConvexOn univ (1 : ℝ) (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ (fun z _ ↦ hg z)).mpr
      fun x _ y _ ↦ by rw [one_mul, real_inner_self_eq_norm_sq]
  exact existsUnique_isMinOn_of_strongConvexOn_of_hasGradientAt one_pos hsc hg

end PaperLib.Optimization.FirstOrder
