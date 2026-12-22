module

public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Piecewise-Linear Scalar Maps, Zone Flow Gluing, and Canonical Affine Invariant Lines

This module develops the foundational analytic and dynamical building blocks for continuous
piecewise-linear (PWL) differential systems on real Banach and Euclidean spaces:

1. **Two-zone and three-zone continuous scalar PWL functions** (`Dynamics.twoZoneLinear`,
   `Dynamics.threeZoneSlope`, `Dynamics.threeZoneIntercept`, `Dynamics.threeZoneLinear`),
   including switching-point matching, open-zone differentiability, convex weighted-mean bounds
   for origin-anchored central slopes, and sharp global Lipschitz constants across zones.
2. **Local-to-global zone flow agreement** (`Dynamics.eq_flowOfLipschitz_of_mem_zone`), showing
   that any curve remaining inside a spatial zone $Z \subseteq E$ on the undirected time interval
   $[\min(0, T), \max(0, T)]$ and solving a local vector field $w$ agreeing with a globally
   Lipschitz field $v$ on $Z$ coincides with the global Cauchy--Lipschitz orbit
   `TauCeti.flowOfLipschitz v hv`.
3. **Canonical one-dimensional affine invariant lines** (`Dynamics.affineInvariantLine`), together
   with closed-form integral curves and flow-invariance theorems in both the constant-drift
   kernel regime (`Dynamics.affineDriftCurve`) and the Prohens--Teruel--Vich slow-eigenvector
   regime (`Dynamics.affineEigenCurve`).
4. **Euclidean positive and negative witnesses** on `EuclideanSpace ℝ (Fin 2)` and
   `EuclideanSpace ℝ (Fin 3)` illustrating constant-drift slow rays, contracting slow-eigenvector
   rays, and failure of affine-line invariance when tangency is violated.

## Main declarations

- `Dynamics.twoZoneLinear`: continuous two-zone scalar PWL map with switching point $c$ and value
  $y_0$, together with `Dynamics.continuous_twoZoneLinear`, `Dynamics.lipschitzWith_twoZoneLinear`,
  `Dynamics.lipschitzWith_twoZoneLinear_iff`, `Dynamics.hasDerivAt_twoZoneLinear_of_lt`, and
  `Dynamics.hasDerivAt_twoZoneLinear_of_gt`.
- `Dynamics.threeZoneSlope`, `Dynamics.threeZoneIntercept`, `Dynamics.threeZoneLinear`: continuous
  three-zone scalar PWL map on $(-\infty, \rho] \cup [\rho, \mu] \cup [\mu, \infty)$ ($\rho < \mu$),
  together with `Dynamics.continuous_threeZoneLinear`, `Dynamics.lipschitzWith_threeZoneLinear`,
  and the origin-anchored specializations `Dynamics.threeZoneSlope_origin`,
  `Dynamics.threeZoneIntercept_origin`, `Dynamics.neg_lt_threeZoneSlope_origin`,
  `Dynamics.threeZoneSlope_origin_lt`, and `Dynamics.threeZoneSlope_origin_centered`.
- `Dynamics.eq_flowOfLipschitz_of_mem_zone`,
  `Dynamics.eq_flowOfLipschitz_of_hasDerivAt_of_mem_zone`:
  zone-wise local-to-global agreement with `TauCeti.flowOfLipschitz`.
- `Dynamics.affineInvariantLine`, `Dynamics.affineDriftCurve`, `Dynamics.affineEigenCurve`:
  canonical affine lines and closed-form trajectories with
  `Dynamics.flowOfLipschitz_eq_affineDriftCurve`, `Dynamics.flowOfLipschitz_eq_affineEigenCurve`,
  and `Dynamics.tendsto_affineEigenCurve_atTop`.
- `Dynamics.pwlDriftWitnessVec`, `Dynamics.pwlEigenWitnessVec`, `Dynamics.planarRotationVec`:
  concrete Euclidean witnesses in $\mathbb{R}^3$ and $\mathbb{R}^2$.

## References

* Jordi Penalva, Mathieu Desroches, Antonio E. Teruel, Catalina Vich, *Slow passage through a
  Hopf-like bifurcation in piecewise linear systems: application to elliptic bursting*,
  arXiv:2111.12416 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped NNReal Topology

namespace Dynamics

/-! ### Two-zone continuous piecewise-linear scalar maps -/

section TwoZone

/-- Continuous two-zone scalar piecewise-linear function with switching threshold `c`, switching
value `y₀`, left slope `sL` on `(-∞, c]`, and right slope `sR` on `[c, ∞)`. -/
noncomputable def twoZoneLinear (sL sR c y₀ x : ℝ) : ℝ :=
  y₀ + if x ≤ c then sL * (x - c) else sR * (x - c)

/-- Definitional expansion of `Dynamics.twoZoneLinear`. -/
theorem twoZoneLinear_def (sL sR c y₀ x : ℝ) :
    twoZoneLinear sL sR c y₀ x = y₀ + if x ≤ c then sL * (x - c) else sR * (x - c) := rfl

/-- At the switching threshold `x = c`, `Dynamics.twoZoneLinear` evaluates to `y₀`. -/
@[simp, grind =]
theorem twoZoneLinear_self (sL sR c y₀ : ℝ) : twoZoneLinear sL sR c y₀ c = y₀ := by
  simp [twoZoneLinear]

/-- Evaluation of `Dynamics.twoZoneLinear` on the closed left zone `x ≤ c`. -/
@[simp, grind =]
theorem twoZoneLinear_of_le {sL sR c y₀ x : ℝ} (hx : x ≤ c) :
    twoZoneLinear sL sR c y₀ x = y₀ + sL * (x - c) := by simp [twoZoneLinear, hx]

/-- Evaluation of `Dynamics.twoZoneLinear` on the closed right zone `c ≤ x`. -/
@[simp, grind =]
theorem twoZoneLinear_of_ge {sL sR c y₀ x : ℝ} (hx : c ≤ x) :
    twoZoneLinear sL sR c y₀ x = y₀ + sR * (x - c) := by
  by_cases hxc : x ≤ c
  · obtain rfl := le_antisymm hxc hx; simp [twoZoneLinear]
  · simp [twoZoneLinear, hxc]

/-- Evaluation of `Dynamics.twoZoneLinear` on the open left zone `x < c`. -/
theorem twoZoneLinear_of_lt {sL sR c y₀ x : ℝ} (hx : x < c) :
    twoZoneLinear sL sR c y₀ x = y₀ + sL * (x - c) := twoZoneLinear_of_le hx.le

/-- Evaluation of `Dynamics.twoZoneLinear` on the open right zone `c < x`. -/
theorem twoZoneLinear_of_gt {sL sR c y₀ x : ℝ} (hx : c < x) :
    twoZoneLinear sL sR c y₀ x = y₀ + sR * (x - c) := twoZoneLinear_of_ge hx.le

/-- Positive-homogeneity scaling of the origin-anchored two-zone PWL map for `0 ≤ a`. -/
theorem twoZoneLinear_mul_of_nonneg {sL sR a x : ℝ} (ha : 0 ≤ a) :
    twoZoneLinear sL sR 0 0 (a * x) = a * twoZoneLinear sL sR 0 0 x := by
  rcases le_total x 0 with hx | hx
  · have hax : a * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hx
    rw [twoZoneLinear_of_le hax, twoZoneLinear_of_le hx]
    ring
  · have hax : 0 ≤ a * x := mul_nonneg ha hx
    rw [twoZoneLinear_of_ge hax, twoZoneLinear_of_ge hx]
    ring

/-- Reflection identity for `Dynamics.twoZoneLinear` under `x ↦ -x`, negating and swapping the
left and right slopes and negating the switching threshold. -/
theorem twoZoneLinear_neg (sL sR c y₀ x : ℝ) :
    twoZoneLinear sL sR c y₀ (-x) = twoZoneLinear (-sR) (-sL) (-c) y₀ x := by
  rcases le_total (-x) c with h | h
  · have hc : -c ≤ x := by linarith
    rw [twoZoneLinear_of_le h, twoZoneLinear_of_ge hc]
    ring
  · have hc : x ≤ -c := by linarith
    rw [twoZoneLinear_of_ge h, twoZoneLinear_of_le hc]
    ring

/-- Origin-anchored reflection identity `f_{s_L, s_R}(-x) = f_{-s_R, -s_L}(x)`. -/
@[simp, grind =]
theorem twoZoneLinear_origin_neg (sL sR x : ℝ) :
    twoZoneLinear sL sR 0 0 (-x) = twoZoneLinear (-sR) (-sL) 0 0 x := by
  simpa using twoZoneLinear_neg sL sR 0 0 x

/-- Continuity of `Dynamics.twoZoneLinear` across the switching threshold `c`. -/
@[fun_prop]
theorem continuous_twoZoneLinear (sL sR c y₀ : ℝ) :
    Continuous (twoZoneLinear sL sR c y₀) := by
  refine continuous_const.add (Continuous.if_le ?_ ?_ continuous_id continuous_const ?_)
  · fun_prop
  · fun_prop
  · intro x hx
    simp [hx]

private lemma abs_twoZoneLinear_sub_le_of_le {sL sR c y₀ x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) :
    |twoZoneLinear sL sR c y₀ x₂ - twoZoneLinear sL sR c y₀ x₁| ≤
      max |sL| |sR| * (x₂ - x₁) := by
  set M := max |sL| |sR|
  have hsL : |sL| ≤ M := le_max_left _ _
  have hsR : |sR| ≤ M := le_max_right _ _
  have hdx : 0 ≤ x₂ - x₁ := sub_nonneg.mpr h12
  by_cases h2 : x₂ ≤ c
  · have h1 : x₁ ≤ c := h12.trans h2
    rw [twoZoneLinear_of_le h2, twoZoneLinear_of_le h1]
    calc
      |y₀ + sL * (x₂ - c) - (y₀ + sL * (x₁ - c))| = |sL * (x₂ - x₁)| := by ring_nf
      _ = |sL| * (x₂ - x₁) := by rw [abs_mul, abs_of_nonneg hdx]
      _ ≤ M * (x₂ - x₁) := mul_le_mul_of_nonneg_right hsL hdx
  · push Not at h2
    by_cases h1 : c ≤ x₁
    · rw [twoZoneLinear_of_ge h2.le, twoZoneLinear_of_ge h1]
      calc
        |y₀ + sR * (x₂ - c) - (y₀ + sR * (x₁ - c))| = |sR * (x₂ - x₁)| := by ring_nf
        _ = |sR| * (x₂ - x₁) := by rw [abs_mul, abs_of_nonneg hdx]
        _ ≤ M * (x₂ - x₁) := mul_le_mul_of_nonneg_right hsR hdx
    · push Not at h1
      have h1c : 0 ≤ c - x₁ := sub_nonneg.mpr h1.le
      have hc2 : 0 ≤ x₂ - c := sub_nonneg.mpr h2.le
      rw [twoZoneLinear_of_ge h2.le, twoZoneLinear_of_le h1.le]
      calc
        |y₀ + sR * (x₂ - c) - (y₀ + sL * (x₁ - c))|
            = |sR * (x₂ - c) + sL * (c - x₁)| := by ring_nf
        _ ≤ |sR * (x₂ - c)| + |sL * (c - x₁)| := abs_add_le _ _
        _ = |sR| * (x₂ - c) + |sL| * (c - x₁) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hc2, abs_of_nonneg h1c]
        _ ≤ M * (x₂ - c) + M * (c - x₁) :=
            add_le_add (mul_le_mul_of_nonneg_right hsR hc2)
              (mul_le_mul_of_nonneg_right hsL h1c)
        _ = M * (x₂ - x₁) := by ring

/-- Pointwise Lipschitz distance bound for `Dynamics.twoZoneLinear`. -/
theorem abs_twoZoneLinear_sub_le (sL sR c y₀ x₁ x₂ : ℝ) :
    |twoZoneLinear sL sR c y₀ x₁ - twoZoneLinear sL sR c y₀ x₂| ≤
      max |sL| |sR| * |x₁ - x₂| := by
  rcases le_total x₁ x₂ with h | h
  · rw [abs_sub_comm, abs_sub_comm x₁ x₂, abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_twoZoneLinear_sub_le_of_le h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_twoZoneLinear_sub_le_of_le h

/-- Global Lipschitz bound `max |sL| |sR|` for `Dynamics.twoZoneLinear`. -/
theorem lipschitzWith_twoZoneLinear (sL sR c y₀ : ℝ) :
    LipschitzWith (Real.toNNReal (max |sL| |sR|)) (twoZoneLinear sL sR c y₀) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  have hM : 0 ≤ max |sL| |sR| := le_trans (abs_nonneg sL) (le_max_left _ _)
  rw [Real.coe_toNNReal _ hM, Real.dist_eq, Real.dist_eq]
  exact abs_twoZoneLinear_sub_le sL sR c y₀ x₁ x₂

/-- Sharpness characterization of Lipschitz constants for `Dynamics.twoZoneLinear`: `K` is a
global Lipschitz constant if and only if `max |sL| |sR| ≤ K`. -/
theorem lipschitzWith_twoZoneLinear_iff {sL sR c y₀ : ℝ} {K : ℝ≥0} :
    LipschitzWith K (twoZoneLinear sL sR c y₀) ↔ max |sL| |sR| ≤ K := by
  refine ⟨fun hK ↦ max_le ?_ ?_, fun hK ↦ (lipschitzWith_twoZoneLinear sL sR c y₀).weaken ?_⟩
  · have h := hK.dist_le_mul (c - 1) c
    have hc1 : c - 1 ≤ c := by linarith
    rw [Real.dist_eq, Real.dist_eq, twoZoneLinear_of_le hc1, twoZoneLinear_self] at h
    simpa [sub_eq_add_neg, add_assoc] using h
  · have h := hK.dist_le_mul (c + 1) c
    have hc1 : c ≤ c + 1 := by linarith
    rw [Real.dist_eq, Real.dist_eq, twoZoneLinear_of_ge hc1, twoZoneLinear_self] at h
    simpa using h
  · exact Real.toNNReal_le_iff_le_coe.mpr hK

/-- Differentiability of `Dynamics.twoZoneLinear` on the open left zone `(-∞, c)` with derivative
`sL`. -/
theorem hasDerivAt_twoZoneLinear_of_lt {sL sR c y₀ x : ℝ} (hx : x < c) :
    HasDerivAt (twoZoneLinear sL sR c y₀) sL x := by
  have hAff := (((hasDerivAt_id' x).sub_const c).const_mul sL).const_add y₀
  rw [mul_one] at hAff
  refine hAff.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with z hz
  exact twoZoneLinear_of_lt hz

/-- Differentiability of `Dynamics.twoZoneLinear` on the open right zone `(c, ∞)` with derivative
`sR`. -/
theorem hasDerivAt_twoZoneLinear_of_gt {sL sR c y₀ x : ℝ} (hx : c < x) :
    HasDerivAt (twoZoneLinear sL sR c y₀) sR x := by
  have hAff := (((hasDerivAt_id' x).sub_const c).const_mul sR).const_add y₀
  rw [mul_one] at hAff
  refine hAff.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with z hz
  exact twoZoneLinear_of_gt hz

end TwoZone

/-! ### Three-zone continuous piecewise-linear scalar maps -/

section ThreeZone

/-- Central affine slope `(yR - yL) / (μ - ρ)` connecting `(ρ, yL)` to `(μ, yR)`. -/
noncomputable def threeZoneSlope (yL yR ρ μ : ℝ) : ℝ := (yR - yL) / (μ - ρ)

/-- Definitional expansion of `Dynamics.threeZoneSlope`. -/
theorem threeZoneSlope_def (yL yR ρ μ : ℝ) : threeZoneSlope yL yR ρ μ = (yR - yL) / (μ - ρ) := rfl

/-- Central affine intercept `(μ * yL - ρ * yR) / (μ - ρ)` connecting `(ρ, yL)` to `(μ, yR)`. -/
noncomputable def threeZoneIntercept (yL yR ρ μ : ℝ) : ℝ := (μ * yL - ρ * yR) / (μ - ρ)

/-- Definitional expansion of `Dynamics.threeZoneIntercept`. -/
theorem threeZoneIntercept_def (yL yR ρ μ : ℝ) :
    threeZoneIntercept yL yR ρ μ = (μ * yL - ρ * yR) / (μ - ρ) := rfl

/-- Continuous three-zone scalar piecewise-linear function on `(-∞, ρ] ∪ [ρ, μ] ∪ [μ, ∞)` with
outer slopes `sL`, `sR` and switching values `(ρ, yL)` and `(μ, yR)`. -/
noncomputable def threeZoneLinear (sL sR yL yR ρ μ x : ℝ) : ℝ :=
  if x < ρ then yL + sL * (x - ρ)
  else if x < μ then threeZoneSlope yL yR ρ μ * x + threeZoneIntercept yL yR ρ μ
  else yR + sR * (x - μ)

/-- Definitional expansion of `Dynamics.threeZoneLinear`. -/
theorem threeZoneLinear_def (sL sR yL yR ρ μ x : ℝ) :
    threeZoneLinear sL sR yL yR ρ μ x =
      if x < ρ then yL + sL * (x - ρ)
      else if x < μ then threeZoneSlope yL yR ρ μ * x + threeZoneIntercept yL yR ρ μ
      else yR + sR * (x - μ) := rfl

/-- The central affine segment matches `yL` at the left switching point `ρ` whenever `ρ < μ`. -/
theorem threeZoneSlope_mul_left_add_intercept {yL yR ρ μ : ℝ} (hρμ : ρ < μ) :
    threeZoneSlope yL yR ρ μ * ρ + threeZoneIntercept yL yR ρ μ = yL := by
  have hne : μ - ρ ≠ 0 := sub_ne_zero.mpr hρμ.ne'
  rw [threeZoneSlope_def, threeZoneIntercept_def]; field_simp [hne]; ring

/-- The central affine segment matches `yR` at the right switching point `μ` whenever `ρ < μ`. -/
theorem threeZoneSlope_mul_right_add_intercept {yL yR ρ μ : ℝ} (hρμ : ρ < μ) :
    threeZoneSlope yL yR ρ μ * μ + threeZoneIntercept yL yR ρ μ = yR := by
  have hne : μ - ρ ≠ 0 := sub_ne_zero.mpr hρμ.ne'
  rw [threeZoneSlope_def, threeZoneIntercept_def]; field_simp [hne]; ring

/-- Evaluation of `Dynamics.threeZoneLinear` on the open left zone `x < ρ`. -/
@[simp, grind =]
theorem threeZoneLinear_of_lt_left {sL sR yL yR ρ μ x : ℝ} (hx : x < ρ) :
    threeZoneLinear sL sR yL yR ρ μ x = yL + sL * (x - ρ) := by simp [threeZoneLinear, hx]

/-- Exact matching of `Dynamics.threeZoneLinear` at `x = ρ` when `ρ < μ`. -/
@[simp, grind =]
theorem threeZoneLinear_left {sL sR yL yR ρ μ : ℝ} (hρμ : ρ < μ) :
    threeZoneLinear sL sR yL yR ρ μ ρ = yL := by
  simp [threeZoneLinear, hρμ, threeZoneSlope_mul_left_add_intercept hρμ]

/-- Evaluation of `Dynamics.threeZoneLinear` on the closed left zone `x ≤ ρ` when `ρ < μ`. -/
theorem threeZoneLinear_of_le_left {sL sR yL yR ρ μ x : ℝ} (hρμ : ρ < μ) (hx : x ≤ ρ) :
    threeZoneLinear sL sR yL yR ρ μ x = yL + sL * (x - ρ) := by
  rcases hx.lt_or_eq with hlt | rfl
  · exact threeZoneLinear_of_lt_left hlt
  · simp [threeZoneLinear_left hρμ]

/-- Evaluation of `Dynamics.threeZoneLinear` on the half-open central zone `ρ ≤ x < μ`. -/
@[simp, grind =]
theorem threeZoneLinear_of_ge_of_lt {sL sR yL yR ρ μ x : ℝ} (hρ : ρ ≤ x) (hμ : x < μ) :
    threeZoneLinear sL sR yL yR ρ μ x =
      threeZoneSlope yL yR ρ μ * x + threeZoneIntercept yL yR ρ μ := by
  simp [threeZoneLinear, not_lt.mpr hρ, hμ]

/-- Exact matching of `Dynamics.threeZoneLinear` at `x = μ` when `ρ < μ`. -/
@[simp, grind =]
theorem threeZoneLinear_right {sL sR yL yR ρ μ : ℝ} (hρμ : ρ < μ) :
    threeZoneLinear sL sR yL yR ρ μ μ = yR := by simp [threeZoneLinear, not_lt.mpr hρμ.le]

/-- Evaluation of `Dynamics.threeZoneLinear` on the closed central zone `[ρ, μ]` when `ρ < μ`. -/
theorem threeZoneLinear_of_mem_Icc {sL sR yL yR ρ μ x : ℝ} (hρμ : ρ < μ) (hx : x ∈ Icc ρ μ) :
    threeZoneLinear sL sR yL yR ρ μ x =
      threeZoneSlope yL yR ρ μ * x + threeZoneIntercept yL yR ρ μ := by
  rcases hx.2.lt_or_eq with hlt | hxeq
  · exact threeZoneLinear_of_ge_of_lt hx.1 hlt
  · subst hxeq; rw [threeZoneLinear_right hρμ, threeZoneSlope_mul_right_add_intercept hρμ]

/-- Evaluation of `Dynamics.threeZoneLinear` on the closed right zone `μ ≤ x` when `ρ < μ`. -/
@[simp, grind =]
theorem threeZoneLinear_of_ge_right {sL sR yL yR ρ μ x : ℝ} (hρμ : ρ < μ) (hx : μ ≤ x) :
    threeZoneLinear sL sR yL yR ρ μ x = yR + sR * (x - μ) := by
  simp [threeZoneLinear, not_lt.mpr (hρμ.le.trans hx), not_lt.mpr hx]

/-- Continuity of `Dynamics.threeZoneLinear` on `ℝ` when `ρ < μ`. -/
theorem continuous_threeZoneLinear {sL sR yL yR ρ μ : ℝ} (hρμ : ρ < μ) :
    Continuous (threeZoneLinear sL sR yL yR ρ μ) := by
  have hmid_cont : Continuous fun x : ℝ ↦
      if x < μ then threeZoneSlope yL yR ρ μ * x + threeZoneIntercept yL yR ρ μ
      else yR + sR * (x - μ) := by
    refine Continuous.if ?_ (by fun_prop) (by fun_prop)
    intro x hx
    change x ∈ frontier (Iio μ) at hx
    rw [frontier_Iio, mem_singleton_iff] at hx
    subst hx
    simp [threeZoneSlope_mul_right_add_intercept hρμ]
  refine Continuous.if ?_ (by fun_prop) hmid_cont
  intro x hx
  change x ∈ frontier (Iio ρ) at hx
  rw [frontier_Iio, mem_singleton_iff] at hx
  subst hx
  simp [hρμ, threeZoneSlope_mul_left_add_intercept hρμ]

/-- On `(-∞, μ]`, `Dynamics.threeZoneLinear` coincides with `Dynamics.twoZoneLinear` having slopes
`sL` and `threeZoneSlope yL yR ρ μ` switched at `(ρ, yL)`. -/
theorem threeZoneLinear_eq_twoZoneLinear_of_le_right {sL sR yL yR ρ μ x : ℝ}
    (hρμ : ρ < μ) (hx : x ≤ μ) :
    threeZoneLinear sL sR yL yR ρ μ x =
      twoZoneLinear sL (threeZoneSlope yL yR ρ μ) ρ yL x := by
  rcases le_or_gt x ρ with hxρ | hxρ
  · rw [threeZoneLinear_of_le_left hρμ hxρ, twoZoneLinear_of_le hxρ]
  · rw [threeZoneLinear_of_mem_Icc hρμ ⟨hxρ.le, hx⟩, twoZoneLinear_of_ge hxρ.le]
    have hyL := threeZoneSlope_mul_left_add_intercept (yL := yL) (yR := yR) hρμ
    linarith

private lemma abs_threeZoneLinear_sub_le_of_le {sL sR yL yR ρ μ x₁ x₂ : ℝ}
    (hρμ : ρ < μ) (h12 : x₁ ≤ x₂) :
    |threeZoneLinear sL sR yL yR ρ μ x₂ - threeZoneLinear sL sR yL yR ρ μ x₁| ≤
      max |sL| (max |threeZoneSlope yL yR ρ μ| |sR|) * (x₂ - x₁) := by
  let g := threeZoneLinear sL sR yL yR ρ μ
  let l := threeZoneSlope yL yR ρ μ
  set M := max |sL| (max |l| |sR|)
  have hML : max |sL| |l| ≤ M :=
    max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have hsR : |sR| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hLeft : ∀ a b, a ≤ b → b ≤ μ → |g b - g a| ≤ M * (b - a) := fun a b hab hb ↦ by
    rw [show g b = twoZoneLinear sL l ρ yL b from
          threeZoneLinear_eq_twoZoneLinear_of_le_right hρμ hb,
      show g a = twoZoneLinear sL l ρ yL a from
          threeZoneLinear_eq_twoZoneLinear_of_le_right hρμ (hab.trans hb)]
    exact (abs_twoZoneLinear_sub_le_of_le hab).trans
      (mul_le_mul_of_nonneg_right hML (sub_nonneg.mpr hab))
  have hRight : ∀ a b, μ ≤ a → a ≤ b → |g b - g a| ≤ M * (b - a) := fun a b ha hab ↦ by
    rw [show g b = yR + sR * (b - μ) from threeZoneLinear_of_ge_right hρμ (ha.trans hab),
      show g a = yR + sR * (a - μ) from threeZoneLinear_of_ge_right hρμ ha]
    calc
      |yR + sR * (b - μ) - (yR + sR * (a - μ))| = |sR * (b - a)| := by ring_nf
      _ = |sR| * (b - a) := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
      _ ≤ M * (b - a) := mul_le_mul_of_nonneg_right hsR (sub_nonneg.mpr hab)
  by_cases h2μ : x₂ ≤ μ
  · exact hLeft x₁ x₂ h12 h2μ
  · push Not at h2μ
    by_cases h1μ : μ ≤ x₁
    · exact hRight x₁ x₂ h1μ h12
    · push Not at h1μ
      calc
        |g x₂ - g x₁| = |(g x₂ - g μ) + (g μ - g x₁)| := by ring_nf
        _ ≤ |g x₂ - g μ| + |g μ - g x₁| := abs_add_le _ _
        _ ≤ M * (x₂ - μ) + M * (μ - x₁) :=
            add_le_add (hRight μ x₂ le_rfl h2μ.le) (hLeft x₁ μ h1μ.le le_rfl)
        _ = M * (x₂ - x₁) := by ring

/-- Global Lipschitz bound `max |sL| (max |threeZoneSlope yL yR ρ μ| |sR|)` for
`Dynamics.threeZoneLinear` when `ρ < μ`. -/
theorem lipschitzWith_threeZoneLinear {sL sR yL yR ρ μ : ℝ} (hρμ : ρ < μ) :
    LipschitzWith
      (Real.toNNReal (max |sL| (max |threeZoneSlope yL yR ρ μ| |sR|)))
      (threeZoneLinear sL sR yL yR ρ μ) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  have hM : 0 ≤ max |sL| (max |threeZoneSlope yL yR ρ μ| |sR|) :=
    le_trans (abs_nonneg sL) (le_max_left _ _)
  rw [Real.coe_toNNReal _ hM, Real.dist_eq, Real.dist_eq]
  rcases le_total x₁ x₂ with h | h
  · rw [abs_sub_comm, abs_sub_comm x₁ x₂, abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_threeZoneLinear_sub_le_of_le hρμ h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_threeZoneLinear_sub_le_of_le hρμ h

/-- Sharpness characterization of global Lipschitz constants for `Dynamics.threeZoneLinear`
when `ρ < μ`. -/
theorem lipschitzWith_threeZoneLinear_iff {sL sR yL yR ρ μ : ℝ} {K : ℝ≥0} (hρμ : ρ < μ) :
    LipschitzWith K (threeZoneLinear sL sR yL yR ρ μ) ↔
      max |sL| (max |threeZoneSlope yL yR ρ μ| |sR|) ≤ K := by
  refine ⟨fun hK ↦ max_le ?_ (max_le ?_ ?_),
    fun hK ↦ (lipschitzWith_threeZoneLinear hρμ).weaken (Real.toNNReal_le_iff_le_coe.mpr hK)⟩
  · have h := hK.dist_le_mul (ρ - 1) ρ
    have hlt : ρ - 1 < ρ := by linarith
    rw [Real.dist_eq, Real.dist_eq, threeZoneLinear_of_lt_left hlt, threeZoneLinear_left hρμ] at h
    simpa [sub_eq_add_neg, add_assoc] using h
  · have h := hK.dist_le_mul μ ρ
    have hd : 0 < μ - ρ := sub_pos.mpr hρμ
    rw [Real.dist_eq, Real.dist_eq, threeZoneLinear_right hρμ, threeZoneLinear_left hρμ,
      abs_of_pos hd] at h
    rw [threeZoneSlope_def, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact h
  · have h := hK.dist_le_mul (μ + 1) μ
    have hge : μ ≤ μ + 1 := by linarith
    rw [Real.dist_eq, Real.dist_eq, threeZoneLinear_of_ge_right hρμ hge,
      threeZoneLinear_right hρμ] at h
    simpa using h

/-- Differentiability of `Dynamics.threeZoneLinear` on the open left zone `(-∞, ρ)` with
derivative `sL`. -/
theorem hasDerivAt_threeZoneLinear_of_lt_left {sL sR yL yR ρ μ x : ℝ} (hx : x < ρ) :
    HasDerivAt (threeZoneLinear sL sR yL yR ρ μ) sL x := by
  have hAff := (((hasDerivAt_id' x).sub_const ρ).const_mul sL).const_add yL
  rw [mul_one] at hAff
  refine hAff.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with z hz
  exact threeZoneLinear_of_lt_left hz

/-- Differentiability of `Dynamics.threeZoneLinear` on the open central zone `(ρ, μ)` with
derivative `threeZoneSlope yL yR ρ μ`. -/
theorem hasDerivAt_threeZoneLinear_of_gt_of_lt {sL sR yL yR ρ μ x : ℝ}
    (hρ : ρ < x) (hμ : x < μ) :
    HasDerivAt (threeZoneLinear sL sR yL yR ρ μ) (threeZoneSlope yL yR ρ μ) x := by
  have hAff :=
    ((hasDerivAt_id' x).const_mul (threeZoneSlope yL yR ρ μ)).add_const
      (threeZoneIntercept yL yR ρ μ)
  rw [mul_one] at hAff
  refine hAff.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hρ hμ] with z hz
  exact threeZoneLinear_of_ge_of_lt hz.1.le hz.2

/-- Set-membership variant of `Dynamics.hasDerivAt_threeZoneLinear_of_gt_of_lt` on `Set.Ioo ρ μ`. -/
theorem hasDerivAt_threeZoneLinear_of_mem_Ioo {sL sR yL yR ρ μ x : ℝ} (hx : x ∈ Ioo ρ μ) :
    HasDerivAt (threeZoneLinear sL sR yL yR ρ μ) (threeZoneSlope yL yR ρ μ) x :=
  hasDerivAt_threeZoneLinear_of_gt_of_lt hx.1 hx.2

/-- Differentiability of `Dynamics.threeZoneLinear` on the open right zone `(μ, ∞)` with
derivative `sR` when `ρ < μ`. -/
theorem hasDerivAt_threeZoneLinear_of_gt_right {sL sR yL yR ρ μ x : ℝ}
    (hρμ : ρ < μ) (hx : μ < x) :
    HasDerivAt (threeZoneLinear sL sR yL yR ρ μ) sR x := by
  have hAff := (((hasDerivAt_id' x).sub_const μ).const_mul sR).const_add yR
  rw [mul_one] at hAff
  refine hAff.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with z hz
  exact threeZoneLinear_of_ge_right hρμ hz.le

/-! #### Origin-anchored three-zone specialization and weighted-mean slope bounds -/

/-- Origin-anchored central slope formula `l = (m * ρ + k * μ) / (μ - ρ)` for `yL = -m * ρ` and
`yR = k * μ`. -/
@[grind =]
theorem threeZoneSlope_origin (m k ρ μ : ℝ) :
    threeZoneSlope (-m * ρ) (k * μ) ρ μ = (m * ρ + k * μ) / (μ - ρ) := by
  rw [threeZoneSlope_def]; congr 1; ring

/-- Origin-anchored central intercept formula `n = -ρ * μ * (k + m) / (μ - ρ)` for `yL = -m * ρ`
and `yR = k * μ`. -/
@[grind =]
theorem threeZoneIntercept_origin (m k ρ μ : ℝ) :
    threeZoneIntercept (-m * ρ) (k * μ) ρ μ = -ρ * μ * (k + m) / (μ - ρ) := by
  rw [threeZoneIntercept_def]; congr 1; ring

/-- Convex-combination lower bound `min sL sR ≤ l` for the origin-anchored central slope when
`ρ < 0 < μ`. -/
theorem min_le_threeZoneSlope_mul {sL sR ρ μ : ℝ} (hρ : ρ < 0) (hμ : 0 < μ) :
    min sL sR ≤ threeZoneSlope (sL * ρ) (sR * μ) ρ μ := by
  rw [threeZoneSlope_def, le_div_iff₀ (by linarith : 0 < μ - ρ)]
  have h1 := mul_le_mul_of_nonneg_right (min_le_left sL sR) (by linarith : 0 ≤ -ρ)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right sL sR) hμ.le
  linarith

/-- Convex-combination upper bound `l ≤ max sL sR` for the origin-anchored central slope when
`ρ < 0 < μ`. -/
theorem threeZoneSlope_mul_le_max {sL sR ρ μ : ℝ} (hρ : ρ < 0) (hμ : 0 < μ) :
    threeZoneSlope (sL * ρ) (sR * μ) ρ μ ≤ max sL sR := by
  rw [threeZoneSlope_def, div_le_iff₀ (by linarith : 0 < μ - ρ)]
  have h1 := mul_le_mul_of_nonneg_right (le_max_left sL sR) (by linarith : 0 ≤ -ρ)
  have h2 := mul_le_mul_of_nonneg_right (le_max_right sL sR) hμ.le
  linarith

/-- Absolute-value bound `|l| ≤ max |sL| |sR|` for the origin-anchored central slope when
`ρ < 0 < μ`. -/
theorem abs_threeZoneSlope_mul_le_max {sL sR ρ μ : ℝ} (hρ : ρ < 0) (hμ : 0 < μ) :
    |threeZoneSlope (sL * ρ) (sR * μ) ρ μ| ≤ max |sL| |sR| := by
  rw [abs_le]
  refine ⟨?_,
    (threeZoneSlope_mul_le_max hρ hμ).trans (max_le_max (le_abs_self sL) (le_abs_self sR))⟩
  calc
    -max |sL| |sR| = min (-|sL|) (-|sR|) := by simp [min_neg_neg]
    _ ≤ min sL sR := min_le_min (neg_abs_le sL) (neg_abs_le sR)
    _ ≤ threeZoneSlope (sL * ρ) (sR * μ) ρ μ := min_le_threeZoneSlope_mul hρ hμ

/-- Simplified global Lipschitz constant `max |sL| |sR|` for the origin-anchored three-zone PWL
map when `ρ < 0 < μ`. -/
theorem lipschitzWith_threeZoneLinear_origin {sL sR ρ μ : ℝ} (hρ : ρ < 0) (hμ : 0 < μ) :
    LipschitzWith (Real.toNNReal (max |sL| |sR|))
      (threeZoneLinear sL sR (sL * ρ) (sR * μ) ρ μ) := by
  have hρμ : ρ < μ := hρ.trans hμ
  have hmax : max |sL| (max |threeZoneSlope (sL * ρ) (sR * μ) ρ μ| |sR|) = max |sL| |sR| :=
    le_antisymm
      (max_le (le_max_left _ _) (max_le (abs_threeZoneSlope_mul_le_max hρ hμ) (le_max_right _ _)))
      (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))
  simpa only [hmax] using
    lipschitzWith_threeZoneLinear (sL := sL) (sR := sR) (yL := sL * ρ) (yR := sR * μ) hρμ

/-- Strict lower weighted-mean bound `-m < (m * ρ + k * μ) / (μ - ρ)` when `-m < k` and
`ρ < 0 < μ`. -/
theorem neg_lt_threeZoneSlope_origin {m k ρ μ : ℝ} (hmk : -m < k) (hρ : ρ < 0) (hμ : 0 < μ) :
    -m < (m * ρ + k * μ) / (μ - ρ) := by
  rw [lt_div_iff₀ (by linarith : 0 < μ - ρ)]
  linarith [mul_lt_mul_of_pos_right hmk hμ]

/-- Strict upper weighted-mean bound `(m * ρ + k * μ) / (μ - ρ) < k` when `-m < k` and
`ρ < 0 < μ`. -/
theorem threeZoneSlope_origin_lt {m k ρ μ : ℝ} (hmk : -m < k) (hρ : ρ < 0) (hμ : 0 < μ) :
    (m * ρ + k * μ) / (μ - ρ) < k := by
  rw [div_lt_iff₀ (by linarith : 0 < μ - ρ)]
  linarith [mul_lt_mul_of_pos_right hmk (by linarith : 0 < -ρ)]

/-- Arithmetic-mean specialization `(m * ρ + k * μ) / (μ - ρ) = (k - m) / 2` in the centered case
`μ = -ρ` with `ρ ≠ 0`. -/
theorem threeZoneSlope_origin_centered {m k ρ μ : ℝ} (hρ : ρ ≠ 0) (hμ : μ = -ρ) :
    (m * ρ + k * μ) / (μ - ρ) = (k - m) / 2 := by
  subst hμ
  have hne : -ρ - ρ ≠ 0 := fun h ↦ hρ (by linarith)
  field_simp [hne]; ring

end ThreeZone

/-! ### Local-to-global zone agreement for globally Lipschitz flows -/

section ZoneFlowAgreement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Local-to-global zone flow agreement.** If `w` agrees with a globally Lipschitz vector field
`v` on a zone `Z ⊆ E`, and `γ : ℝ → E` remains inside `Z` and has derivative within `Set.uIcc 0 T`
equal to `w (γ t)` at every `t ∈ Set.uIcc 0 T`, then `γ` coincides with the global
`TauCeti.flowOfLipschitz` orbit of `γ 0` across all of `Set.uIcc 0 T`. -/
theorem eq_flowOfLipschitz_of_mem_zone {v w : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    {Z : Set E} (hwv : EqOn w v Z) {γ : ℝ → E} {T : ℝ}
    (hγ : ∀ t ∈ uIcc 0 T, HasDerivWithinAt γ (w (γ t)) (uIcc 0 T) t)
    (hZ : ∀ t ∈ uIcc 0 T, γ t ∈ Z) :
    ∀ t ∈ uIcc 0 T, γ t = TauCeti.flowOfLipschitz v hv t (γ 0) := by
  have hInt : IsIntegralCurveOn γ (fun _ y ↦ v y) (uIcc 0 T) := fun t ht ↦ by
    simpa only [hwv (hZ t ht)] using hγ t ht
  intro t ht
  exact TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hv hInt
    (uIcc_subset_uIcc left_mem_uIcc ht)

/-- Endpoint evaluation form of `Dynamics.eq_flowOfLipschitz_of_mem_zone` at time `T`. -/
theorem eq_flowOfLipschitz_apply_of_mem_zone {v w : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    {Z : Set E} (hwv : EqOn w v Z) {γ : ℝ → E} {T : ℝ}
    (hγ : ∀ t ∈ uIcc 0 T, HasDerivWithinAt γ (w (γ t)) (uIcc 0 T) t)
    (hZ : ∀ t ∈ uIcc 0 T, γ t ∈ Z) :
    γ T = TauCeti.flowOfLipschitz v hv T (γ 0) :=
  eq_flowOfLipschitz_of_mem_zone hv hwv hγ hZ T right_mem_uIcc

/-- Convenience overload of `Dynamics.eq_flowOfLipschitz_of_mem_zone` for curves satisfying
unrestricted `HasDerivAt` at each point of `Set.uIcc 0 T`. -/
theorem eq_flowOfLipschitz_of_hasDerivAt_of_mem_zone {v w : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) {Z : Set E} (hwv : EqOn w v Z) {γ : ℝ → E} {T : ℝ}
    (hγ : ∀ t ∈ uIcc 0 T, HasDerivAt γ (w (γ t)) t)
    (hZ : ∀ t ∈ uIcc 0 T, γ t ∈ Z) :
    ∀ t ∈ uIcc 0 T, γ t = TauCeti.flowOfLipschitz v hv t (γ 0) :=
  eq_flowOfLipschitz_of_mem_zone hv hwv (fun t ht ↦ (hγ t ht).hasDerivWithinAt) hZ

/-- Endpoint evaluation form of `Dynamics.eq_flowOfLipschitz_of_hasDerivAt_of_mem_zone` at `T`. -/
theorem eq_flowOfLipschitz_apply_of_hasDerivAt_of_mem_zone {v w : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) {Z : Set E} (hwv : EqOn w v Z) {γ : ℝ → E} {T : ℝ}
    (hγ : ∀ t ∈ uIcc 0 T, HasDerivAt γ (w (γ t)) t)
    (hZ : ∀ t ∈ uIcc 0 T, γ t ∈ Z) :
    γ T = TauCeti.flowOfLipschitz v hv T (γ 0) :=
  eq_flowOfLipschitz_of_hasDerivAt_of_mem_zone hv hwv hγ hZ T right_mem_uIcc

end ZoneFlowAgreement

/-! ### Canonical one-dimensional affine invariant lines -/

section AffineLinesAlgebra

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Canonical one-dimensional affine line `{u₀ + r • d | r ∈ ℝ}` through `u₀` in direction `d`. -/
def affineInvariantLine (u₀ d : E) : Set E :=
  { u | ∃ r : ℝ, u = u₀ + r • d }

/-- Definitional expansion of `Dynamics.affineInvariantLine`. -/
theorem affineInvariantLine_def (u₀ d : E) :
    affineInvariantLine u₀ d = { u | ∃ r : ℝ, u = u₀ + r • d } := rfl

/-- Membership characterization for `Dynamics.affineInvariantLine`. -/
@[simp, grind =]
theorem mem_affineInvariantLine_iff {u₀ d u : E} :
    u ∈ affineInvariantLine u₀ d ↔ ∃ r : ℝ, u = u₀ + r • d := Iff.rfl

/-- The base point `u₀` belongs to `Dynamics.affineInvariantLine u₀ d` (at parameter `r = 0`). -/
theorem self_mem_affineInvariantLine (u₀ d : E) : u₀ ∈ affineInvariantLine u₀ d := ⟨0, by simp⟩

/-- Every affine combination `u₀ + r • d` belongs to `Dynamics.affineInvariantLine u₀ d`. -/
theorem add_smul_mem_affineInvariantLine (u₀ d : E) (r : ℝ) :
    u₀ + r • d ∈ affineInvariantLine u₀ d := ⟨r, rfl⟩

/-- Constant-drift affine trajectory `t ↦ u₀ + (r + ε * t) • d` along `affineInvariantLine u₀ d`. -/
def affineDriftCurve (u₀ d : E) (ε r t : ℝ) : E := u₀ + (r + ε * t) • d

/-- Definitional expansion of `Dynamics.affineDriftCurve`. -/
theorem affineDriftCurve_def (u₀ d : E) (ε r t : ℝ) :
    affineDriftCurve u₀ d ε r t = u₀ + (r + ε * t) • d := rfl

/-- Initial value of `Dynamics.affineDriftCurve` at `t = 0`. -/
@[simp, grind =]
theorem affineDriftCurve_zero (u₀ d : E) (ε r : ℝ) :
    affineDriftCurve u₀ d ε r 0 = u₀ + r • d := by simp [affineDriftCurve]

/-- Every point on `Dynamics.affineDriftCurve u₀ d ε r` lies on `affineInvariantLine u₀ d`. -/
theorem affineDriftCurve_mem_affineInvariantLine (u₀ d : E) (ε r t : ℝ) :
    affineDriftCurve u₀ d ε r t ∈ affineInvariantLine u₀ d := ⟨r + ε * t, rfl⟩

/-- Exponential slow-eigenvector trajectory `t ↦ uEq + (r * exp (lam * t)) • d` along
`affineInvariantLine uEq d`. -/
noncomputable def affineEigenCurve (uEq d : E) (lam r t : ℝ) : E :=
  uEq + (r * Real.exp (lam * t)) • d

/-- Definitional expansion of `Dynamics.affineEigenCurve`. -/
theorem affineEigenCurve_def (uEq d : E) (lam r t : ℝ) :
    affineEigenCurve uEq d lam r t = uEq + (r * Real.exp (lam * t)) • d := rfl

/-- Initial value of `Dynamics.affineEigenCurve` at `t = 0`. -/
@[simp, grind =]
theorem affineEigenCurve_zero (uEq d : E) (lam r : ℝ) :
    affineEigenCurve uEq d lam r 0 = uEq + r • d := by simp [affineEigenCurve]

/-- Every point on `Dynamics.affineEigenCurve uEq d lam r` lies on `affineInvariantLine uEq d`. -/
theorem affineEigenCurve_mem_affineInvariantLine (uEq d : E) (lam r t : ℝ) :
    affineEigenCurve uEq d lam r t ∈ affineInvariantLine uEq d :=
  ⟨r * Real.exp (lam * t), rfl⟩

end AffineLinesAlgebra

section AffineLinesCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time derivative of `Dynamics.affineDriftCurve`: `d/dt (u₀ + (r + ε t) • d) = ε • d`. -/
theorem hasDerivAt_affineDriftCurve (u₀ d : E) (ε r t : ℝ) :
    HasDerivAt (affineDriftCurve u₀ d ε r) (ε • d) t := by
  have hsc := ((hasDerivAt_id' t).const_mul ε).const_add r
  rw [mul_one] at hsc
  exact (hsc.smul_const d).const_add u₀

/-- Exact ODE satisfaction of `Dynamics.affineDriftCurve` for an affine vector field `u ↦ A u + b`
when `A d = 0` and `A u₀ + b = ε • d`. -/
theorem hasDerivAt_affineDriftCurve_eq_affine {A : E →L[ℝ] E} {b u₀ d : E} {ε : ℝ}
    (hd : A d = 0) (hu₀ : A u₀ + b = ε • d) (r t : ℝ) :
    HasDerivAt (affineDriftCurve u₀ d ε r) (A (affineDriftCurve u₀ d ε r t) + b) t := by
  have hval : A (affineDriftCurve u₀ d ε r t) + b = ε • d := by
    rw [affineDriftCurve_def, map_add, map_smul, hd, smul_zero, add_zero, hu₀]
  rw [hval]
  exact hasDerivAt_affineDriftCurve u₀ d ε r t

/-- Time derivative of `Dynamics.affineEigenCurve`:
`d/dt (uEq + (r * exp (lam * t)) • d) = (r * lam * exp (lam * t)) • d`. -/
theorem hasDerivAt_affineEigenCurve (uEq d : E) (lam r t : ℝ) :
    HasDerivAt (affineEigenCurve uEq d lam r) ((r * lam * Real.exp (lam * t)) • d) t := by
  have hlin := (hasDerivAt_id' t).const_mul lam
  rw [mul_one] at hlin
  have hsc : HasDerivAt (fun s : ℝ ↦ r * Real.exp (lam * s)) (r * lam * Real.exp (lam * t)) t := by
    convert hlin.exp.const_mul r using 1
    ring
  exact (hsc.smul_const d).const_add uEq

/-- Exact ODE satisfaction of `Dynamics.affineEigenCurve` for an affine vector field `u ↦ A u + b`
when `A uEq + b = 0` and `A d = lam • d`. -/
theorem hasDerivAt_affineEigenCurve_eq_affine {A : E →L[ℝ] E} {b uEq d : E} {lam : ℝ}
    (huEq : A uEq + b = 0) (hd : A d = lam • d) (r t : ℝ) :
    HasDerivAt (affineEigenCurve uEq d lam r) (A (affineEigenCurve uEq d lam r t) + b) t := by
  have hval : A (affineEigenCurve uEq d lam r t) + b = (r * lam * Real.exp (lam * t)) • d := by
    rw [affineEigenCurve_def, map_add, map_smul, hd, smul_smul, add_right_comm, huEq, zero_add]
    congr 1
    ring
  rw [hval]
  exact hasDerivAt_affineEigenCurve uEq d lam r t

/-- When `lam < 0`, `Dynamics.affineEigenCurve uEq d lam r` converges to the equilibrium `uEq` as
`t → +∞`. -/
theorem tendsto_affineEigenCurve_atTop {uEq d : E} {lam : ℝ} (hlam : lam < 0) (r : ℝ) :
    Tendsto (affineEigenCurve uEq d lam r) atTop (𝓝 uEq) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (lam * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hlam)
  have hsc : Tendsto (fun t : ℝ ↦ r * Real.exp (lam * t)) atTop (𝓝 0) := by
    simpa using hexp.const_mul r
  have hsmul : Tendsto (fun t : ℝ ↦ (r * Real.exp (lam * t)) • d) atTop (𝓝 0) := by
    simpa using hsc.smul_const d
  change Tendsto (fun t : ℝ ↦ uEq + (r * Real.exp (lam * t)) • d) atTop (𝓝 uEq)
  simpa only [add_zero] using tendsto_const_nhds.add hsmul

end AffineLinesCalculus

section AffineLinesFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Constant-drift affine invariance under `TauCeti.flowOfLipschitz`.** If `v` agrees with
`u ↦ A u + b` on a zone `Z`, `A d = 0`, `A u₀ + b = ε • d`, and `affineDriftCurve u₀ d ε r` stays
in `Z` across `Set.uIcc 0 t`, then the global flow carries `u₀ + r • d` to
`affineDriftCurve u₀ d ε r t`. -/
theorem flowOfLipschitz_eq_affineDriftCurve {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    {A : E →L[ℝ] E} {b u₀ d : E} {ε r t : ℝ} {Z : Set E}
    (hvZ : EqOn v (fun u ↦ A u + b) Z) (hd : A d = 0) (hu₀ : A u₀ + b = ε • d)
    (hZ : ∀ s ∈ uIcc 0 t, affineDriftCurve u₀ d ε r s ∈ Z) :
    TauCeti.flowOfLipschitz v hv t (u₀ + r • d) = affineDriftCurve u₀ d ε r t := by
  have h := eq_flowOfLipschitz_apply_of_hasDerivAt_of_mem_zone hv hvZ.symm
    (fun s _ ↦ hasDerivAt_affineDriftCurve_eq_affine hd hu₀ r s) hZ
  simpa only [affineDriftCurve_zero] using h.symm

/-- Zone-local invariance of `Dynamics.affineInvariantLine u₀ d` in the constant-drift regime. -/
theorem flowOfLipschitz_mem_affineInvariantLine_of_drift {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) {A : E →L[ℝ] E} {b u₀ d : E} {ε r t : ℝ} {Z : Set E}
    (hvZ : EqOn v (fun u ↦ A u + b) Z) (hd : A d = 0) (hu₀ : A u₀ + b = ε • d)
    (hZ : ∀ s ∈ uIcc 0 t, affineDriftCurve u₀ d ε r s ∈ Z) :
    TauCeti.flowOfLipschitz v hv t (u₀ + r • d) ∈ affineInvariantLine u₀ d := by
  rw [flowOfLipschitz_eq_affineDriftCurve hv hvZ hd hu₀ hZ]
  exact affineDriftCurve_mem_affineInvariantLine u₀ d ε r t

/-- **Slow-eigenvector affine invariance under `TauCeti.flowOfLipschitz`.** If `v` agrees with
`u ↦ A u + b` on `Z`, `A uEq + b = 0`, `A d = lam • d`, and `affineEigenCurve uEq d lam r` stays
in `Z` across `Set.uIcc 0 t`, then the global flow carries `uEq + r • d` to
`affineEigenCurve uEq d lam r t`. -/
theorem flowOfLipschitz_eq_affineEigenCurve {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    {A : E →L[ℝ] E} {b uEq d : E} {lam r t : ℝ} {Z : Set E}
    (hvZ : EqOn v (fun u ↦ A u + b) Z) (huEq : A uEq + b = 0) (hd : A d = lam • d)
    (hZ : ∀ s ∈ uIcc 0 t, affineEigenCurve uEq d lam r s ∈ Z) :
    TauCeti.flowOfLipschitz v hv t (uEq + r • d) = affineEigenCurve uEq d lam r t := by
  have h := eq_flowOfLipschitz_apply_of_hasDerivAt_of_mem_zone hv hvZ.symm
    (fun s _ ↦ hasDerivAt_affineEigenCurve_eq_affine huEq hd r s) hZ
  simpa only [affineEigenCurve_zero] using h.symm

/-- Zone-local invariance of `Dynamics.affineInvariantLine uEq d` in the slow-eigenvector regime. -/
theorem flowOfLipschitz_mem_affineInvariantLine_of_eigen {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) {A : E →L[ℝ] E} {b uEq d : E} {lam r t : ℝ} {Z : Set E}
    (hvZ : EqOn v (fun u ↦ A u + b) Z) (huEq : A uEq + b = 0) (hd : A d = lam • d)
    (hZ : ∀ s ∈ uIcc 0 t, affineEigenCurve uEq d lam r s ∈ Z) :
    TauCeti.flowOfLipschitz v hv t (uEq + r • d) ∈ affineInvariantLine uEq d := by
  rw [flowOfLipschitz_eq_affineEigenCurve hv hvZ huEq hd hZ]
  exact affineEigenCurve_mem_affineInvariantLine uEq d lam r t

end AffineLinesFlow

/-! ### Concrete Euclidean positive and negative witnesses -/

section EuclideanWitnesses

/-- Three-dimensional PWL slow-fast Liénard drift witness vector field
`(x, y, z) ↦ (f_{-1, 1}(x) - y, x - z, ε)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def pwlDriftWitnessVec (ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![twoZoneLinear (-1) 1 0 0 (u 0) - u 1, u 0 - u 2, ε]

/-- Definitional expansion of `Dynamics.pwlDriftWitnessVec`. -/
theorem pwlDriftWitnessVec_def (ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    pwlDriftWitnessVec ε u =
      WithLp.toLp 2 ![twoZoneLinear (-1) 1 0 0 (u 0) - u 1, u 0 - u 2, ε] := rfl

/-- Global Lipschitz bound `4` for `Dynamics.pwlDriftWitnessVec ε` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem lipschitzWith_pwlDriftWitnessVec (ε : ℝ) :
    LipschitzWith 4 (pwlDriftWitnessVec ε) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hf : |twoZoneLinear (-1) 1 0 0 (u 0) - twoZoneLinear (-1) 1 0 0 (v 0)| ≤ |u 0 - v 0| := by
    have hlip := abs_twoZoneLinear_sub_le (-1) 1 0 0 (u 0) (v 0)
    have hmax : max |(-1 : ℝ)| |(1 : ℝ)| = 1 := by norm_num
    rwa [hmax, one_mul] at hlip
  have hsqf : (twoZoneLinear (-1) 1 0 0 (u 0) - twoZoneLinear (-1) 1 0 0 (v 0)) ^ 2 ≤
      (u 0 - v 0) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hf 2
  have hd : 0 ≤ dist u v := dist_nonneg
  have hrhs : 0 ≤ (4 : ℝ) * dist u v := by positivity
  rw [NNReal.coe_ofNat, dist_eq_norm (pwlDriftWitnessVec ε u), EuclideanSpace.norm_eq,
    Fin.sum_univ_three]
  refine Real.sqrt_le_iff.mpr ⟨hrhs, ?_⟩
  rw [mul_pow, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three,
    Real.sq_sqrt (by positivity)]
  simp only [pwlDriftWitnessVec, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs, sub_self]
  nlinarith [sq_nonneg (twoZoneLinear (-1) 1 0 0 (u 0) - twoZoneLinear (-1) 1 0 0 (v 0) +
      (u 1 - v 1)),
    sq_nonneg ((u 0 - v 0) + (u 2 - v 2)),
    sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]

/-- Positive 3D constant-drift witness on `EuclideanSpace ℝ (Fin 3)`: on `{x ≤ 0}`, for `0 < ε`
and `t ∈ [0, -r / ε]` (which implies `r ≤ 0`), the global PWL flow starting at
`(r, -r - ε, r + ε)` moves along the canonical slow line `u₀ + (r + ε t) • d` with
`u₀ = (0, -ε, ε)` and `d = (1, -1, 1)`. -/
theorem flowOfLipschitz_pwlDriftWitnessVec_eq {ε r t : ℝ} (hε : 0 < ε)
    (ht : t ∈ Icc 0 (-r / ε)) :
    TauCeti.flowOfLipschitz (pwlDriftWitnessVec ε) (lipschitzWith_pwlDriftWitnessVec ε) t
        (WithLp.toLp 2 ![r, -r - ε, r + ε]) =
      WithLp.toLp 2 ![r + ε * t, -(r + ε * t) - ε, r + ε * t + ε] := by
  let u₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -ε, ε]
  let d : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 1]
  let Alin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun u := WithLp.toLp 2 ![-u 0 - u 1, u 0 - u 2, 0]
      map_add' u v := by ext i; fin_cases i <;> (dsimp; ring)
      map_smul' c u := by ext i; fin_cases i <;> (dsimp; ring) }
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := Alin.toContinuousLinearMap
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, ε]
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := { u | u 0 ≤ 0 }
  have hvZ : EqOn (pwlDriftWitnessVec ε) (fun u ↦ A u + b) Z := fun u hu ↦ by
    ext i; fin_cases i <;> simp [pwlDriftWitnessVec, A, Alin, b, twoZoneLinear_of_le hu]
  have hd : A d = 0 := by ext i; fin_cases i <;> simp [A, Alin, d]
  have hu₀ : A u₀ + b = ε • d := by ext i; fin_cases i <;> simp [A, Alin, u₀, b, d]
  have hZ : ∀ s ∈ uIcc 0 t, affineDriftCurve u₀ d ε r s ∈ Z := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    change (affineDriftCurve u₀ d ε r s) 0 ≤ 0
    simp only [affineDriftCurve, u₀, d, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, mul_one, zero_add]
    have h1 : ε * s ≤ ε * (-r / ε) := mul_le_mul_of_nonneg_left (hs.2.trans ht.2) hε.le
    have h2 : ε * (-r / ε) = -r := mul_div_cancel₀ (-r) hε.ne'
    linarith
  have hinit : u₀ + r • d = WithLp.toLp 2 ![r, -r - ε, r + ε] := by
    ext i; fin_cases i <;> (dsimp [u₀, d]; ring)
  have htarget : affineDriftCurve u₀ d ε r t =
      WithLp.toLp 2 ![r + ε * t, -(r + ε * t) - ε, r + ε * t + ε] := by
    ext i; fin_cases i <;> (dsimp [affineDriftCurve, u₀, d]; ring)
  rw [← hinit, ← htarget]
  exact flowOfLipschitz_eq_affineDriftCurve (lipschitzWith_pwlDriftWitnessVec ε) hvZ hd hu₀ hZ

/-- Planar PWL vector field `(x, y) ↦ (f_{-1, 1}(x), -2 y)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pwlEigenWitnessVec (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![twoZoneLinear (-1) 1 0 0 (u 0), -2 * u 1]

/-- Definitional expansion of `Dynamics.pwlEigenWitnessVec`. -/
theorem pwlEigenWitnessVec_def (u : EuclideanSpace ℝ (Fin 2)) :
    pwlEigenWitnessVec u = WithLp.toLp 2 ![twoZoneLinear (-1) 1 0 0 (u 0), -2 * u 1] := rfl

/-- Global Lipschitz bound `3` for `Dynamics.pwlEigenWitnessVec` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_pwlEigenWitnessVec : LipschitzWith 3 pwlEigenWitnessVec := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hf : |twoZoneLinear (-1) 1 0 0 (u 0) - twoZoneLinear (-1) 1 0 0 (v 0)| ≤ |u 0 - v 0| := by
    have hlip := abs_twoZoneLinear_sub_le (-1) 1 0 0 (u 0) (v 0)
    have hmax : max |(-1 : ℝ)| |(1 : ℝ)| = 1 := by norm_num
    rwa [hmax, one_mul] at hlip
  have hsqf : (twoZoneLinear (-1) 1 0 0 (u 0) - twoZoneLinear (-1) 1 0 0 (v 0)) ^ 2 ≤
      (u 0 - v 0) ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hf 2
  have hd : 0 ≤ dist u v := dist_nonneg
  have hrhs : 0 ≤ (3 : ℝ) * dist u v := by positivity
  rw [NNReal.coe_ofNat, dist_eq_norm (pwlEigenWitnessVec u), EuclideanSpace.norm_eq,
    Fin.sum_univ_two]
  refine Real.sqrt_le_iff.mpr ⟨hrhs, ?_⟩
  rw [mul_pow, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.sq_sqrt (by positivity)]
  simp only [pwlEigenWitnessVec, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]

/-- Positive 2D slow-eigenvector witness on `EuclideanSpace ℝ (Fin 2)`: for `r ≤ 0` and all
`t ∈ ℝ`, the global PWL flow carries `(r, 0)` along the ray `(r * exp (-t), 0)` in `{x ≤ 0}`. -/
theorem flowOfLipschitz_pwlEigenWitnessVec_eq {r : ℝ} (hr : r ≤ 0) (t : ℝ) :
    TauCeti.flowOfLipschitz pwlEigenWitnessVec lipschitzWith_pwlEigenWitnessVec t
        (WithLp.toLp 2 ![r, 0]) =
      WithLp.toLp 2 ![r * Real.exp (-t), 0] := by
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let Alin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun u := WithLp.toLp 2 ![-u 0, -2 * u 1]
      map_add' u v := by ext i; fin_cases i <;> (dsimp; ring)
      map_smul' c u := by ext i; fin_cases i <;> (dsimp; ring) }
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := Alin.toContinuousLinearMap
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := { u | u 0 ≤ 0 }
  have hvZ : EqOn pwlEigenWitnessVec (fun u ↦ A u + 0) Z := fun u hu ↦ by
    ext i; fin_cases i <;> simp [pwlEigenWitnessVec, A, Alin, twoZoneLinear_of_le hu]
  have huEq : A 0 + (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by simp
  have hd : A d = (-1 : ℝ) • d := by ext i; fin_cases i <;> simp [A, Alin, d]
  have hZ : ∀ s ∈ uIcc 0 t, affineEigenCurve 0 d (-1) r s ∈ Z := fun s _ ↦ by
    change (affineEigenCurve 0 d (-1) r s) 0 ≤ 0
    simp only [affineEigenCurve, d, zero_add, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, mul_one]
    exact mul_nonpos_of_nonpos_of_nonneg hr (Real.exp_pos _).le
  have hinit : (0 : EuclideanSpace ℝ (Fin 2)) + r • d = WithLp.toLp 2 ![r, 0] := by
    ext i; fin_cases i <;> simp [d]
  have htarget : affineEigenCurve 0 d (-1) r t = WithLp.toLp 2 ![r * Real.exp (-t), 0] := by
    ext i; fin_cases i <;> simp [affineEigenCurve, d]
  rw [← hinit, ← htarget]
  exact flowOfLipschitz_eq_affineEigenCurve lipschitzWith_pwlEigenWitnessVec hvZ huEq hd hZ

/-- Asymptotic convergence to `0` as `t → +∞` along the contracting ray in
`Dynamics.flowOfLipschitz_pwlEigenWitnessVec_eq`. -/
theorem tendsto_flowOfLipschitz_pwlEigenWitnessVec_atTop {r : ℝ} (hr : r ≤ 0) :
    Tendsto
      (fun t ↦ TauCeti.flowOfLipschitz pwlEigenWitnessVec lipschitzWith_pwlEigenWitnessVec t
        (WithLp.toLp 2 ![r, 0]))
      atTop (𝓝 0) := by
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hcurve : (fun t ↦ TauCeti.flowOfLipschitz pwlEigenWitnessVec
      lipschitzWith_pwlEigenWitnessVec t (WithLp.toLp 2 ![r, 0])) =
      affineEigenCurve 0 d (-1) r := by
    funext t
    rw [flowOfLipschitz_pwlEigenWitnessVec_eq hr t]
    ext i
    fin_cases i <;> simp [affineEigenCurve, d]
  rw [hcurve]
  exact tendsto_affineEigenCurve_atTop (by norm_num) r

/-- Planar rotation vector field `(x, y) ↦ (-y, x)` on `EuclideanSpace ℝ (Fin 2)`, used as a
negative witness where tangency to the horizontal line fails. -/
def planarRotationVec (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-u 1, u 0]

/-- Definitional expansion of `Dynamics.planarRotationVec`. -/
theorem planarRotationVec_def (u : EuclideanSpace ℝ (Fin 2)) :
    planarRotationVec u = WithLp.toLp 2 ![-u 1, u 0] := rfl

/-- `Dynamics.planarRotationVec` is an isometry, hence globally `1`-Lipschitz on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_planarRotationVec :
    LipschitzWith 1 planarRotationVec := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  refine le_of_eq (congrArg Real.sqrt ?_)
  simp only [planarRotationVec, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  ring

/-- Negative 2D witness: the horizontal line `affineInvariantLine 0 (1, 0)` contains `(1, 0)`,
but `planarRotationVec (1, 0) = (0, 1)` violates tangency and the global flow carries `(1, 0)` at
time `π / 2` to `(0, 1) ∉ affineInvariantLine 0 (1, 0)`. -/
theorem not_mem_horizontalLine_flowOfLipschitz_planarRotationVec :
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    d ∈ affineInvariantLine 0 d ∧
      planarRotationVec d ∉ affineInvariantLine 0 d ∧
      TauCeti.flowOfLipschitz planarRotationVec lipschitzWith_planarRotationVec (Real.pi / 2) d ∉
        affineInvariantLine 0 d := by
  intro d
  have hd_mem : d ∈ affineInvariantLine 0 d := ⟨1, by simp⟩
  have hrot_not_mem : planarRotationVec d ∉ affineInvariantLine 0 d := by
    rintro ⟨r, hr⟩
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hr
    simp [planarRotationVec, d] at h1
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.cos t • d + Real.sin t • e₁
  have hγ0 : γ 0 = d := by simp [γ]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (planarRotationVec (γ t)) t := fun t ↦ by
    have hraw : HasDerivAt γ ((-Real.sin t) • d + Real.cos t • e₁) t :=
      ((Real.hasDerivAt_cos t).smul_const d).add ((Real.hasDerivAt_sin t).smul_const e₁)
    convert hraw using 1
    ext i; fin_cases i <;> simp [γ, planarRotationVec, d, e₁]
  have hflow : TauCeti.flowOfLipschitz planarRotationVec lipschitzWith_planarRotationVec
      (Real.pi / 2) d = γ (Real.pi / 2) := by
    simpa [hγ0] using
      (TauCeti.eq_flowOfLipschitz lipschitzWith_planarRotationVec hγ_deriv (Real.pi / 2)).symm
  have hγ_pi : γ (Real.pi / 2) = planarRotationVec d := by
    ext i; fin_cases i <;> simp [γ, planarRotationVec, d, e₁]
  exact ⟨hd_mem, hrot_not_mem, hflow.symm ▸ hγ_pi.symm ▸ hrot_not_mem⟩

end EuclideanWitnesses

end Dynamics
