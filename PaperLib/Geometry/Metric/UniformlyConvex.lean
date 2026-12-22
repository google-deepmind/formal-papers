module

public import PaperLib.Geometry.Horofunction.Visual
public import TauCeti.Data.EReal.Operations

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Uniquely Geodesic and $p$-Uniformly Convex Metric Spaces

Reusable geometric and variational infrastructure for uniquely geodesic metric spaces
(`Metric.IsUniquelyGeodesicSpace`, reused from `PaperLib.Geometry.Horofunction.Visual`),
canonical geodesic maps (`Metric.uniqueGeodesic`), $p$-uniformly convex metric spaces
(`Metric.IsPUniformlyConvexMetricSpace`), joint continuity of the geodesic bicombing, canonical
models on $\mathrm{CAT}(0)$ and inner product spaces, the centered geodesic space
`(Metric.CenteredGeodesic X x)`, the geodesic interior (`Metric.geodesicInterior`), and
extended-real domain, level sets, properness, level-boundedness, and geodesic/strong geodesic
convexity of functions `X → WithTop ℝ`, proved under standard Lean axioms.

## Main declarations

- **Canonical unique geodesics** (`Metric.IsUniquelyGeodesicSpace`, `Metric.uniqueGeodesic`):
  `Metric.IsUniquelyGeodesicSpace.eqOn_of_isGeodesicSegment`,
  `Metric.IsUniquelyGeodesicSpace.of_eqOn`, `Metric.uniqueGeodesic`, `Metric.uniqueGeodesic_def`,
  `Metric.isGeodesicSegment_uniqueGeodesic`, `Metric.uniqueGeodesic_zero`,
  `Metric.uniqueGeodesic_one`, `Metric.eqOn_uniqueGeodesic_of_isGeodesicSegment`,
  `Metric.uniqueGeodesic_self`, `Metric.dist_uniqueGeodesic`, `Metric.dist_left_uniqueGeodesic`,
  `Metric.dist_uniqueGeodesic_right`, `Metric.continuousOn_uniqueGeodesic_param`,
  `Metric.uniqueGeodesic_symm`, `Metric.uniqueGeodesic_subsegment`, `Metric.uniqueGeodesic_trunc`,
  `Metric.uniqueGeodesic_suffix`, `Metric.isGeodesicallyConvex_iff_uniqueGeodesic`.
- **$p$-Uniformly convex metric spaces** (`Metric.IsPUniformlyConvexMetricSpace`):
  `Metric.IsPUniformlyConvexMetricSpace`,
  `Metric.IsPUniformlyConvexMetricSpace.continuous_uniqueGeodesic_prod`,
  `Metric.IsPUniformlyConvexMetricSpace.continuous_uniqueGeodesic_right`,
  `Metric.IsPUniformlyConvexMetricSpace.continuous_uniqueGeodesic_left`,
  `Metric.IsPUniformlyConvexMetricSpace.continuousOn_uniqueGeodesic_uncurry`.
- **Canonical models & examples**:
  `Metric.instIsUniquelyGeodesicSpaceOfIsCATZeroSpace`,
  `Metric.instIsPUniformlyConvexMetricSpaceOfIsCATZeroSpace`, `Metric.uniqueGeodesic_eq_lineMap`,
  `Metric.isPUniformlyConvexMetricSpace_real`, `Metric.isPUniformlyConvexMetricSpace_euclideanTwo`,
  `Metric.not_isUniquelyGeodesicSpace_l1Prod` (from `PaperLib.Geometry.Horofunction.Visual`),
  `Metric.not_isPUniformlyConvexMetricSpace_l1Prod`,
  `Metric.not_isPUniformlyConvexMetricSpace_real_two`,
  `Metric.not_isPUniformlyConvexMetricSpace_real_two_three`.
- **Centered geodesic space** (`Metric.CenteredGeodesic`):
  `Metric.CenteredGeodesic`, `Metric.CenteredGeodesic.trivial`,
  `Metric.CenteredGeodesic.ofEndpoint`, `Metric.CenteredGeodesic.ext_iff_eqOn`,
  `Metric.CenteredGeodesic.dist_eq_dist_one`, `Metric.CenteredGeodesic.endpointIsometryEquiv`,
  `Metric.CenteredGeodesic.instCompleteSpace`, `Metric.CenteredGeodesic.instProperSpace`,
  `Metric.CenteredGeodesic.instIsUniquelyGeodesicSpace`,
  `Metric.CenteredGeodesic.uniqueGeodesic_apply_endpoint`,
  `Metric.CenteredGeodesic.instIsPUniformlyConvexMetricSpace`,
  `Metric.CenteredGeodesic.nontrivialSet`, `Metric.CenteredGeodesic.geodesicSphere`,
  `Metric.CenteredGeodesic.geodesicSphere_eq_sphere`,
  `Metric.CenteredGeodesic.isCompact_geodesicSphere`.
- **Geodesic interior** (`Metric.geodesicInterior`):
  `Metric.geodesicInterior`, `Metric.geodesicInterior_def`, `Metric.mem_geodesicInterior_iff`,
  `Metric.geodesicInterior_subset`, `Metric.exists_extension_of_mem_geodesicInterior`,
  `Metric.geodesicInterior_Icc_real`, `Metric.geodesicInterior_univ_of_innerProductSpace`,
  `Metric.isOpen_subset_geodesicInterior_innerProductSpace`.
- **Extended-real functions & geodesic convexity**:
  `Metric.effDom`, `Metric.lowerLevelSet`, `Metric.IsProperFn`, `Metric.IsLevelBounded`,
  `Metric.IsGeodesicallyConvexOn`, `Metric.IsStronglyGeodesicallyConvexOn`,
  `Metric.IsStronglyGeodesicallyConvexOn.isGeodesicallyConvexOn`,
  `Metric.isGeodesicallyConvexOn_ofReal_iff`, `Metric.isStronglyGeodesicallyConvexOn_ofReal_iff`,
  `Metric.IsPUniformlyConvexMetricSpace.isStronglyGeodesicallyConvexOn_dist_rpow`,
  `Metric.IsGeodesicallyConvexOn.lowerLevelSet_isGeodesicallyConvex`.

## References

* D. Russell Luke, Titus Pinta, Qinyu Yan, *First-Order Analysis of Optimization in Uniformly
  Convex Metric Spaces: Directional Subderivatives and Basic Descent*, arXiv:2607.20677 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Metric

/-! ### 1. Canonical Geodesic API on Uniquely Geodesic Metric Spaces -/

section UniquelyGeodesic

/-- Construct an `IsUniquelyGeodesicSpace` instance from a geodesic space satisfying `Set.EqOn`
uniqueness on `[0, 1]`. -/
theorem IsUniquelyGeodesicSpace.of_eqOn {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    (h : ∀ {x y : X} {γ₁ γ₂ : ℝ → X},
      TauCeti.IsGeodesicSegment γ₁ x y → TauCeti.IsGeodesicSegment γ₂ x y →
      EqOn γ₁ γ₂ (Icc 0 1)) :
    IsUniquelyGeodesicSpace X where
  unique_geodesic h₁ h₂ _ ht := h h₁ h₂ ht

variable {X : Type*} [MetricSpace X] [IsUniquelyGeodesicSpace X]

/-- Any two constant-speed minimizing geodesic segments with the same endpoints coincide on
`[0, 1]`. -/
theorem IsUniquelyGeodesicSpace.eqOn_of_isGeodesicSegment {x y : X} {γ₁ γ₂ : ℝ → X}
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x y) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x y) :
    EqOn γ₁ γ₂ (Icc 0 1) :=
  fun t ht ↦ IsUniquelyGeodesicSpace.unique_geodesic hγ₁ hγ₂ t ht

/-- Transport of `Metric.IsUniquelyGeodesicSpace` along an isometric equivalence. -/
theorem IsUniquelyGeodesicSpace.of_isometryEquiv {Y : Type*} [MetricSpace Y] (e : X ≃ᵢ Y) :
    IsUniquelyGeodesicSpace Y :=
  let : TauCeti.IsGeodesicSpace Y := TauCeti.IsGeodesicSpace.of_isometryEquiv e
  IsUniquelyGeodesicSpace.of_eqOn fun h₁ h₂ _ ht ↦
    e.symm.injective <| IsUniquelyGeodesicSpace.unique_geodesic
      (h₁.comp_isometry e.symm.isometry) (h₂.comp_isometry e.symm.isometry) _ ht

/-- Canonical constant-speed minimizing geodesic segment from `x` to `y` in a uniquely geodesic
metric space. -/
noncomputable def uniqueGeodesic (x y : X) : ℝ → X :=
  Classical.choose (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y)

/-- Definitional equality for `Metric.uniqueGeodesic`. -/
theorem uniqueGeodesic_def (x y : X) :
    uniqueGeodesic x y =
      Classical.choose (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y) := by rfl

/-- `Metric.uniqueGeodesic x y` is a constant-speed minimizing geodesic segment from `x` to `y`. -/
theorem isGeodesicSegment_uniqueGeodesic (x y : X) :
    TauCeti.IsGeodesicSegment (uniqueGeodesic x y) x y :=
  Classical.choose_spec (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y)

@[simp, grind =] theorem uniqueGeodesic_zero (x y : X) : uniqueGeodesic x y 0 = x :=
  (isGeodesicSegment_uniqueGeodesic x y).source

@[simp, grind =] theorem uniqueGeodesic_one (x y : X) : uniqueGeodesic x y 1 = y :=
  (isGeodesicSegment_uniqueGeodesic x y).target

/-- Every constant-speed minimizing geodesic segment from `x` to `y` agrees with
`Metric.uniqueGeodesic x y` on `[0, 1]`. -/
theorem eqOn_uniqueGeodesic_of_isGeodesicSegment {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) : EqOn γ (uniqueGeodesic x y) (Icc 0 1) :=
  IsUniquelyGeodesicSpace.eqOn_of_isGeodesicSegment hγ (isGeodesicSegment_uniqueGeodesic x y)

@[simp, grind =] theorem uniqueGeodesic_self (x : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    uniqueGeodesic x x t = x :=
  (eqOn_uniqueGeodesic_of_isGeodesicSegment (TauCeti.isGeodesicSegment_const x) ht).symm

/-- Distance along `Metric.uniqueGeodesic x y` at parameters in `[0, 1]`. -/
theorem dist_uniqueGeodesic (x y : X) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (uniqueGeodesic x y s) (uniqueGeodesic x y t) = |s - t| * dist x y :=
  (isGeodesicSegment_uniqueGeodesic x y).dist_eq s hs t ht

/-- Distance from the initial endpoint `x` to `Metric.uniqueGeodesic x y t` for `t ∈ [0, 1]`. -/
theorem dist_left_uniqueGeodesic (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (uniqueGeodesic x y t) = t * dist x y :=
  (isGeodesicSegment_uniqueGeodesic x y).dist_source_apply ht

/-- Distance from `Metric.uniqueGeodesic x y t` to the terminal endpoint `y` for `t ∈ [0, 1]`. -/
theorem dist_uniqueGeodesic_right (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (uniqueGeodesic x y t) y = (1 - t) * dist x y :=
  (isGeodesicSegment_uniqueGeodesic x y).dist_apply_target ht

/-- Continuity of `Metric.uniqueGeodesic x y` in the parameter on `[0, 1]`. -/
theorem continuousOn_uniqueGeodesic_param (x y : X) :
    ContinuousOn (uniqueGeodesic x y) (Icc 0 1) :=
  (isGeodesicSegment_uniqueGeodesic x y).continuousOn

/-- Geodesic reversal: `uniqueGeodesic y x t = uniqueGeodesic x y (1 - t)` for `t ∈ [0, 1]`. -/
theorem uniqueGeodesic_symm (x y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    uniqueGeodesic y x t = uniqueGeodesic x y (1 - t) :=
  (eqOn_uniqueGeodesic_of_isGeodesicSegment
    (isGeodesicSegment_uniqueGeodesic x y).reverse ht).symm

/-- Subsegment reparametrization: for `0 ≤ a ≤ b ≤ 1` and `t ∈ [0, 1]`, the geodesic between
`uniqueGeodesic x y a` and `uniqueGeodesic x y b` at `t` equals
`uniqueGeodesic x y ((1 - t) * a + t * b)`. -/
theorem uniqueGeodesic_subsegment (x y : X) {a b t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (ht : t ∈ Icc (0 : ℝ) 1) :
    uniqueGeodesic (uniqueGeodesic x y a) (uniqueGeodesic x y b) t =
      uniqueGeodesic x y ((1 - t) * a + t * b) := by
  let σ : ℝ → X := fun s ↦ uniqueGeodesic x y ((1 - s) * a + s * b)
  have hmem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) * a + s * b ∈ Icc (0 : ℝ) 1 := by
    have h1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    exact ⟨by nlinarith [ha.1, hb.1, hs.1], by nlinarith [ha.2, hb.2, hs.1]⟩
  have hseg : TauCeti.IsGeodesicSegment σ (uniqueGeodesic x y a) (uniqueGeodesic x y b) := by
    refine ⟨by simp [σ], by simp [σ], fun s hs r hr ↦ ?_⟩
    dsimp only [σ]
    rw [dist_uniqueGeodesic x y (hmem hs) (hmem hr), dist_uniqueGeodesic x y ha hb,
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 hab)]
    rw [show (1 - s) * a + s * b - ((1 - r) * a + r * b) = (s - r) * (b - a) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.2 hab), mul_assoc]
  exact (eqOn_uniqueGeodesic_of_isGeodesicSegment hseg ht).symm

/-- Prefix truncation of `Metric.uniqueGeodesic`: for `lam, t ∈ [0, 1]`,
`uniqueGeodesic x (uniqueGeodesic x y lam) t = uniqueGeodesic x y (lam * t)`. -/
theorem uniqueGeodesic_trunc (x y : X) {lam t : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    uniqueGeodesic x (uniqueGeodesic x y lam) t = uniqueGeodesic x y (lam * t) := by
  have h := uniqueGeodesic_subsegment x y (left_mem_Icc.2 zero_le_one) hlam hlam.1 ht
  simpa only [uniqueGeodesic_zero, mul_zero, zero_add, mul_comm t lam] using h

/-- Suffix restriction of `Metric.uniqueGeodesic`: for `lam, t ∈ [0, 1]`,
`uniqueGeodesic (uniqueGeodesic x y lam) y t = uniqueGeodesic x y (lam + (1 - lam) * t)`. -/
theorem uniqueGeodesic_suffix (x y : X) {lam t : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    uniqueGeodesic (uniqueGeodesic x y lam) y t = uniqueGeodesic x y (lam + (1 - lam) * t) := by
  have h := uniqueGeodesic_subsegment x y hlam (right_mem_Icc.2 zero_le_one) hlam.2 ht
  simpa only [uniqueGeodesic_one, mul_one, show (1 - t) * lam + t = lam + (1 - lam) * t by ring]
    using h

/-- In a uniquely geodesic metric space, geodesic convexity of `C` is equivalent to closure under
`Metric.uniqueGeodesic`. -/
theorem isGeodesicallyConvex_iff_uniqueGeodesic {C : Set X} :
    IsGeodesicallyConvex C ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ Icc (0 : ℝ) 1, uniqueGeodesic x y t ∈ C := by
  refine ⟨fun hC x hx y hy t ht ↦
    isGeodesicallyConvex_iff.1 hC (isGeodesicSegment_uniqueGeodesic x y) hx hy t ht, ?_⟩
  intro h; rw [isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht
  rw [eqOn_uniqueGeodesic_of_isGeodesicSegment hγ ht]; exact h x hx y hy t ht

end UniquelyGeodesic

/-! ### 2. $p$-Uniformly Convex Metric Spaces and Continuity of Unique Geodesics -/

/-- A metric space `(X, d)` is *$p$-uniformly convex* with exponent `p > 1` and constant `c > 0`
if it is uniquely geodesic and along every geodesic `uniqueGeodesic x₀ x₁` and for every `y : X`
and `t ∈ [0, 1]`,
`d(uniqueGeodesic x₀ x₁ t, y)^p ≤
  (1 - t) d(x₀, y)^p + t d(x₁, y)^p - (c/2) t (1 - t) d(x₀, x₁)^p`. -/
class IsPUniformlyConvexMetricSpace (X : Type*) [MetricSpace X] (p c : ℝ) : Prop
    extends IsUniquelyGeodesicSpace X where
  /-- Uniform convexity exponent strictly greater than `1`. -/
  one_lt_p : 1 < p
  /-- Uniform convexity constant strictly greater than `0`. -/
  c_pos : 0 < c
  /-- Quantitative `p`-uniform convexity inequality along `uniqueGeodesic`. -/
  dist_rpow_le : ∀ (x₀ x₁ y : X) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
    dist (uniqueGeodesic x₀ x₁ t) y ^ p ≤
      (1 - t) * dist x₀ y ^ p + t * dist x₁ y ^ p - c / 2 * t * (1 - t) * dist x₀ x₁ ^ p

section PUniformlyConvexContinuity

variable {X : Type*} [MetricSpace X] {p c : ℝ} [IsPUniformlyConvexMetricSpace X p c]

private lemma dist_rpow_le_of_triangle_midpoint {a b t p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 < t) (ht1 : t < 1) (hp : 1 < p) {d : ℝ} (hd : 0 ≤ d) (hd_le : d ≤ a + b) :
    d ^ p ≤ t ^ (1 - p) * a ^ p + (1 - t) ^ (1 - p) * b ^ p := by
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hu : 0 ≤ a / t := div_nonneg ha ht0.le
  have hv : 0 ≤ b / (1 - t) := div_nonneg hb h1t.le
  have hcomb : d ≤ t * (a / t) + (1 - t) * (b / (1 - t)) := by
    rw [mul_div_cancel₀ _ ht0.ne', mul_div_cancel₀ _ h1t.ne']
    exact hd_le
  have hpow : d ^ p ≤ (t * (a / t) + (1 - t) * (b / (1 - t))) ^ p :=
    Real.rpow_le_rpow hd hcomb (zero_lt_one.trans hp).le
  have hconv := (convexOn_rpow hp.le).2 (mem_Ici.2 hu) (mem_Ici.2 hv) ht0.le h1t.le
    (add_sub_cancel t 1)
  simp only [smul_eq_mul] at hconv
  have hleft : t * (a / t) ^ p = t ^ (1 - p) * a ^ p := by
    rw [Real.div_rpow ha ht0.le, Real.rpow_sub ht0 1 p, Real.rpow_one]
    ring
  have hright : (1 - t) * (b / (1 - t)) ^ p = (1 - t) ^ (1 - p) * b ^ p := by
    rw [Real.div_rpow hb h1t.le, Real.rpow_sub h1t 1 p, Real.rpow_one]
    ring
  linarith

/-- Joint continuity of `(x, y) ↦ uniqueGeodesic x y t` for fixed `t ∈ [0, 1]` in a
$p$-uniformly convex metric space. -/
theorem IsPUniformlyConvexMetricSpace.continuous_uniqueGeodesic_prod {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Continuous (fun q : X × X ↦ uniqueGeodesic q.1 q.2 t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa only [uniqueGeodesic_zero] using continuous_fst
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simpa only [uniqueGeodesic_one] using continuous_snd
  have hp : 1 < p := IsPUniformlyConvexMetricSpace.one_lt_p (X := X) (p := p) (c := c)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc : 0 < c := IsPUniformlyConvexMetricSpace.c_pos (X := X) (p := p) (c := c)
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have htp_pos : 0 < t ^ (1 - p) := Real.rpow_pos_of_pos ht0 _
  have h1tp_pos : 0 < (1 - t) ^ (1 - p) := Real.rpow_pos_of_pos h1t _
  set K : ℝ := (c / 8) * (t ^ (1 - p) + (1 - t) ^ (1 - p))
  have hK : 0 < K := by positivity
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  set z : X := uniqueGeodesic x₀ y₀ t
  have hdzx : dist z x₀ = t * dist x₀ y₀ := by
    rw [dist_comm, dist_left_uniqueGeodesic x₀ y₀ ht]
  have hdzy : dist z y₀ = (1 - t) * dist x₀ y₀ :=
    dist_uniqueGeodesic_right x₀ y₀ ht
  let bound (q : X × X) : ℝ :=
    (1 / (2 * K)) *
      (t ^ (1 - p) * ((t * dist q.1 q.2 + dist q.1 x₀) ^ p - (t * dist x₀ y₀) ^ p) +
        (1 - t) ^ (1 - p) * (((1 - t) * dist q.1 q.2 + dist q.2 y₀) ^ p -
          ((1 - t) * dist x₀ y₀) ^ p))
  have hbound_cont : Continuous bound := by
    refine Continuous.mul continuous_const ?_
    refine Continuous.add ?_ ?_
    · refine Continuous.mul continuous_const (Continuous.sub ?_ continuous_const)
      exact (Real.continuous_rpow_const hp0.le).comp <|
        (continuous_const.mul (continuous_fst.dist continuous_snd)).add
          (continuous_fst.dist continuous_const)
    · refine Continuous.mul continuous_const (Continuous.sub ?_ continuous_const)
      exact (Real.continuous_rpow_const hp0.le).comp <|
        (continuous_const.mul (continuous_fst.dist continuous_snd)).add
          (continuous_snd.dist continuous_const)
  have hbound_zero : bound (x₀, y₀) = 0 := by simp [bound]
  have hbound_tendsto : Tendsto bound (𝓝 (x₀, y₀)) (𝓝 0) :=
    hbound_zero ▸ hbound_cont.continuousAt.tendsto
  have hpow_le (q : X × X) : dist (uniqueGeodesic q.1 q.2 t) z ^ p ≤ bound q := by
    set z' : X := uniqueGeodesic q.1 q.2 t
    set m : X := uniqueGeodesic z' z (1 / 2)
    have htri : dist x₀ y₀ ≤ dist m x₀ + dist m y₀ := by
      simpa only [dist_comm m x₀] using dist_triangle x₀ m y₀
    have hconv := dist_rpow_le_of_triangle_midpoint dist_nonneg dist_nonneg ht0 ht1 hp
      dist_nonneg htri
    have hmx := IsPUniformlyConvexMetricSpace.dist_rpow_le (p := p) (c := c) z' z x₀ hhalf
    have hmy := IsPUniformlyConvexMetricSpace.dist_rpow_le (p := p) (c := c) z' z y₀ hhalf
    change dist m x₀ ^ p ≤ _ at hmx
    change dist m y₀ ^ p ≤ _ at hmy
    have hzx_pow : t ^ (1 - p) * dist z x₀ ^ p = t * dist x₀ y₀ ^ p := by
      rw [hdzx, Real.mul_rpow ht0.le dist_nonneg, ← mul_assoc, ← Real.rpow_add ht0]
      simp only [sub_add_cancel, Real.rpow_one]
    have hzy_pow : (1 - t) ^ (1 - p) * dist z y₀ ^ p = (1 - t) * dist x₀ y₀ ^ p := by
      rw [hdzy, Real.mul_rpow h1t.le dist_nonneg, ← mul_assoc, ← Real.rpow_add h1t]
      simp only [sub_add_cancel, Real.rpow_one]
    have hz'x_le : dist z' x₀ ≤ t * dist q.1 q.2 + dist q.1 x₀ := by
      have htri1 := dist_triangle z' q.1 x₀
      rw [dist_comm z' q.1, dist_left_uniqueGeodesic q.1 q.2 ht] at htri1
      exact htri1
    have hz'y_le : dist z' y₀ ≤ (1 - t) * dist q.1 q.2 + dist q.2 y₀ := by
      have htri2 := dist_triangle z' q.2 y₀
      rw [dist_uniqueGeodesic_right q.1 q.2 ht] at htri2
      exact htri2
    have hz'x_pow : dist z' x₀ ^ p ≤ (t * dist q.1 q.2 + dist q.1 x₀) ^ p :=
      Real.rpow_le_rpow dist_nonneg hz'x_le hp0.le
    have hz'y_pow : dist z' y₀ ^ p ≤ ((1 - t) * dist q.1 q.2 + dist q.2 y₀) ^ p :=
      Real.rpow_le_rpow dist_nonneg hz'y_le hp0.le
    have hcomb1 : dist x₀ y₀ ^ p ≤
        t ^ (1 - p) * ((1 - 1 / 2) * dist z' x₀ ^ p + (1 / 2) * dist z x₀ ^ p -
          c / 2 * (1 / 2) * (1 - 1 / 2) * dist z' z ^ p) +
        (1 - t) ^ (1 - p) * ((1 - 1 / 2) * dist z' y₀ ^ p + (1 / 2) * dist z y₀ ^ p -
          c / 2 * (1 / 2) * (1 - 1 / 2) * dist z' z ^ p) :=
      hconv.trans (add_le_add (mul_le_mul_of_nonneg_left hmx htp_pos.le)
        (mul_le_mul_of_nonneg_left hmy h1tp_pos.le))
    have hcomb2 : K * dist z' z ^ p ≤
        (1 / 2) * (t ^ (1 - p) * dist z' x₀ ^ p + (1 - t) ^ (1 - p) * dist z' y₀ ^ p -
          dist x₀ y₀ ^ p) := by
      have hstep :
          t ^ (1 - p) * ((1 - 1 / 2) * dist z' x₀ ^ p + (1 / 2) * dist z x₀ ^ p -
            c / 2 * (1 / 2) * (1 - 1 / 2) * dist z' z ^ p) +
          (1 - t) ^ (1 - p) * ((1 - 1 / 2) * dist z' y₀ ^ p + (1 / 2) * dist z y₀ ^ p -
            c / 2 * (1 / 2) * (1 - 1 / 2) * dist z' z ^ p) =
          (1 / 2) * (t ^ (1 - p) * dist z' x₀ ^ p + (1 - t) ^ (1 - p) * dist z' y₀ ^ p) +
            (1 / 2) * (t ^ (1 - p) * dist z x₀ ^ p + (1 - t) ^ (1 - p) * dist z y₀ ^ p) -
            K * dist z' z ^ p := by
        simp only [K]
        ring
      rw [hstep, hzx_pow, hzy_pow,
        show t * dist x₀ y₀ ^ p + (1 - t) * dist x₀ y₀ ^ p = dist x₀ y₀ ^ p by ring] at hcomb1
      linarith
    have hcomb3 : dist x₀ y₀ ^ p =
        t ^ (1 - p) * (t * dist x₀ y₀) ^ p + (1 - t) ^ (1 - p) * ((1 - t) * dist x₀ y₀) ^ p := by
      rw [← hdzx, ← hdzy, hzx_pow, hzy_pow]
      ring
    have hcomb4 : K * dist z' z ^ p ≤
        (1 / 2) * (t ^ (1 - p) * ((t * dist q.1 q.2 + dist q.1 x₀) ^ p - (t * dist x₀ y₀) ^ p) +
          (1 - t) ^ (1 - p) * (((1 - t) * dist q.1 q.2 + dist q.2 y₀) ^ p -
            ((1 - t) * dist x₀ y₀) ^ p)) := by
      refine hcomb2.trans ?_
      rw [hcomb3]
      nlinarith [mul_le_mul_of_nonneg_left hz'x_pow htp_pos.le,
        mul_le_mul_of_nonneg_left hz'y_pow h1tp_pos.le]
    have hdiv := div_le_div_of_nonneg_right hcomb4 hK.le
    rw [mul_div_cancel_left₀ _ hK.ne'] at hdiv
    refine hdiv.trans_eq ?_
    dsimp only [bound]
    rw [div_eq_mul_inv, mul_comm _ K⁻¹, ← mul_assoc, one_div, one_div, mul_comm K⁻¹,
      ← mul_inv_rev, mul_comm K 2]
  have hpow_tendsto :
      Tendsto (fun q : X × X ↦ dist (uniqueGeodesic q.1 q.2 t) z ^ p) (𝓝 (x₀, y₀)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tendsto
      (fun _ ↦ Real.rpow_nonneg dist_nonneg p) hpow_le
  have hinv_pos : 0 < p⁻¹ := inv_pos.2 hp0
  have hdist_tendsto :
      Tendsto (fun q : X × X ↦ dist (uniqueGeodesic q.1 q.2 t) z) (𝓝 (x₀, y₀)) (𝓝 0) := by
    have hcont_inv := ((Real.continuous_rpow_const hinv_pos.le).continuousAt.tendsto.comp
      hpow_tendsto)
    rw [Real.zero_rpow hinv_pos.ne'] at hcont_inv
    refine hcont_inv.congr fun q ↦ ?_
    exact Real.rpow_rpow_inv dist_nonneg hp0.ne'
  exact Metric.tendsto_nhds.2 fun ε hε ↦ by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using
      Metric.tendsto_nhds.1 hdist_tendsto ε hε

/-- Continuity of `y ↦ uniqueGeodesic x y t` for fixed `x : X` and `t ∈ [0, 1]` in a
$p$-uniformly convex metric space. -/
theorem IsPUniformlyConvexMetricSpace.continuous_uniqueGeodesic_right (x : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Continuous (fun y ↦ uniqueGeodesic x y t) :=
  (IsPUniformlyConvexMetricSpace.continuous_uniqueGeodesic_prod (X := X) (p := p) (c := c) ht).comp
    (continuous_const.prodMk continuous_id)

/-- Continuity of `x ↦ uniqueGeodesic x y t` for fixed `y : X` and `t ∈ [0, 1]` in a
$p$-uniformly convex metric space. -/
theorem IsPUniformlyConvexMetricSpace.continuous_uniqueGeodesic_left (y : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Continuous (fun x ↦ uniqueGeodesic x y t) :=
  (IsPUniformlyConvexMetricSpace.continuous_uniqueGeodesic_prod (X := X) (p := p) (c := c) ht).comp
    (continuous_id.prodMk continuous_const)

/-- Joint continuity of `(x, y, t) ↦ uniqueGeodesic x y t` on `X × X × [0, 1]` in a $p$-uniformly
convex metric space. -/
theorem IsPUniformlyConvexMetricSpace.continuousOn_uniqueGeodesic_uncurry :
    ContinuousOn (fun q : X × X × ℝ ↦ uniqueGeodesic q.1 q.2.1 q.2.2)
      (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨x₀, y₀, t₀⟩ ⟨_, _, ht₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hprod : Continuous (fun q : X × X ↦ uniqueGeodesic q.1 q.2 t₀) :=
    IsPUniformlyConvexMetricSpace.continuous_uniqueGeodesic_prod (X := X) (p := p) (c := c) ht₀
  have hprod_at := (hprod.continuousAt (x := (x₀, y₀)))
  rw [Metric.continuousAt_iff] at hprod_at
  obtain ⟨δ₁, hδ₁, h1⟩ := hprod_at (ε / 2) (half_pos hε)
  set M : ℝ := dist x₀ y₀ + 2 * δ₁ + 1
  have hM : 0 < M := by positivity
  set δ : ℝ := min δ₁ (ε / (2 * M))
  refine ⟨δ, lt_min hδ₁ (div_pos hε (by positivity)), ?_⟩
  rintro ⟨x, y, t⟩ ⟨_, _, ht⟩ hdist
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hdist
  obtain ⟨hxx₀, hyy₀, htt₀⟩ := hdist
  have hxy_prod : dist (x, y) (x₀, y₀) < δ₁ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hxx₀.trans_le (min_le_left _ _), hyy₀.trans_le (min_le_left _ _)⟩
  have hterm1 : dist (uniqueGeodesic x y t₀) (uniqueGeodesic x₀ y₀ t₀) < ε / 2 := h1 hxy_prod
  have hxy_bound : dist x y ≤ M := by
    have htri := dist_triangle4 x x₀ y₀ y
    rw [dist_comm y₀ y] at htri
    have hx' : dist x x₀ ≤ δ₁ := hxx₀.le.trans (min_le_left _ _)
    have hy' : dist y y₀ ≤ δ₁ := hyy₀.le.trans (min_le_left _ _)
    dsimp only [M]
    linarith
  have hterm2 : dist (uniqueGeodesic x y t) (uniqueGeodesic x y t₀) < ε / 2 := by
    rw [dist_uniqueGeodesic x y ht ht₀]
    have htd : |t - t₀| < ε / (2 * M) := by
      simpa only [Real.dist_eq] using htt₀.trans_le (min_le_right _ _)
    calc |t - t₀| * dist x y ≤ |t - t₀| * M := mul_le_mul_of_nonneg_left hxy_bound (abs_nonneg _)
      _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right htd hM
      _ = ε / 2 := by field_simp
  exact (dist_triangle (uniqueGeodesic x y t) (uniqueGeodesic x y t₀)
    (uniqueGeodesic x₀ y₀ t₀)).trans_lt (by linarith)

end PUniformlyConvexContinuity

/-! ### 3. Canonical Models and Examples -/

/-- Every $\mathrm{CAT}(0)$ metric space is uniquely geodesic. -/
instance (priority := 100) instIsUniquelyGeodesicSpaceOfIsCATZeroSpace
    {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] : IsUniquelyGeodesicSpace X :=
  IsUniquelyGeodesicSpace.of_eqOn fun h₁ h₂ ↦ h₁.eqOn h₂

/-- Every $\mathrm{CAT}(0)$ metric space is $2$-uniformly convex with constant $c = 2$. -/
instance (priority := 100) instIsPUniformlyConvexMetricSpaceOfIsCATZeroSpace
    {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] :
    IsPUniformlyConvexMetricSpace X 2 2 where
  toIsUniquelyGeodesicSpace := instIsUniquelyGeodesicSpaceOfIsCATZeroSpace
  one_lt_p := one_lt_two
  c_pos := two_pos
  dist_rpow_le x₀ x₁ y {t} ht := by
    have hcat := (isGeodesicSegment_uniqueGeodesic x₀ x₁).dist_sq_le y ht
    rw [dist_comm y, dist_comm y x₀, dist_comm y x₁] at hcat
    simpa only [Real.rpow_two, div_self (two_ne_zero (α := ℝ)), one_mul] using hcat

/-- In any strictly convex real normed space (in particular any real inner product space),
`Metric.uniqueGeodesic x y t = (1 - t) • x + t • y` for `t ∈ [0, 1]`. -/
theorem uniqueGeodesic_eq_lineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] (x y : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    uniqueGeodesic x y t = (1 - t) • x + t • y := by
  have h := (isGeodesicSegment_uniqueGeodesic x y).eq_lineMap ht
  rw [AffineMap.lineMap_apply_module] at h
  rw [h]

/-- `ℝ` is $2$-uniformly convex with constant $c = 2$. -/
theorem isPUniformlyConvexMetricSpace_real : IsPUniformlyConvexMetricSpace ℝ 2 2 :=
  inferInstance

/-- `EuclideanSpace ℝ (Fin 2)` is $2$-uniformly convex with constant `c = 2`. -/
theorem isPUniformlyConvexMetricSpace_euclideanTwo :
    IsPUniformlyConvexMetricSpace (EuclideanSpace ℝ (Fin 2)) 2 2 :=
  inferInstance

/-- The $\ell^1$ plane `WithLp 1 (ℝ × ℝ)` is not $p$-uniformly convex for any `p, c : ℝ`. -/
theorem not_isPUniformlyConvexMetricSpace_l1Prod (p c : ℝ) :
    ¬ IsPUniformlyConvexMetricSpace (WithLp 1 (ℝ × ℝ)) p c :=
  fun h ↦ not_isUniquelyGeodesicSpace_l1Prod h.toIsUniquelyGeodesicSpace

/-- `ℝ` is not $2$-uniformly convex with any constant `c > 2` (showing `c ≤ 2` is sharp in
Euclidean space). -/
theorem not_isPUniformlyConvexMetricSpace_real_two {c : ℝ} (hc : 2 < c) :
    ¬ IsPUniformlyConvexMetricSpace ℝ 2 c := by
  intro h
  have hle := h.dist_rpow_le (0 : ℝ) 2 0 (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [uniqueGeodesic_eq_lineMap 0 2 ⟨by norm_num, by norm_num⟩] at hle
  norm_num [Real.dist_eq] at hle
  linarith

/-- `ℝ` is not $2$-uniformly convex with constant `c = 3`. -/
theorem not_isPUniformlyConvexMetricSpace_real_two_three :
    ¬ IsPUniformlyConvexMetricSpace ℝ 2 3 :=
  not_isPUniformlyConvexMetricSpace_real_two (by norm_num)

/-! ### 4. Centered Geodesic Space `(CenteredGeodesic X x)` -/

/-- The space of canonical geodesics in `X` starting at a fixed basepoint `x : X`, parameterized by
their terminal endpoints. -/
@[ext]
structure CenteredGeodesic (X : Type*) [MetricSpace X] [IsUniquelyGeodesicSpace X] (x : X) where
  /-- Terminal endpoint of the centered geodesic starting at `x`. -/
  endpoint : X

namespace CenteredGeodesic

section Basic

variable {X : Type*} [MetricSpace X] [IsUniquelyGeodesicSpace X] {x : X}

/-- Interpret a centered geodesic `γ : CenteredGeodesic X x` as its canonical curve `ℝ → X`. -/
noncomputable instance instCoeFun : CoeFun (CenteredGeodesic X x) (fun _ ↦ ℝ → X) where
  coe γ := uniqueGeodesic x γ.endpoint

/-- The trivial constant geodesic at `x`. -/
def trivial (x : X) : CenteredGeodesic X x := ⟨x⟩

/-- The canonical geodesic starting at `x` with terminal endpoint `y`. -/
def ofEndpoint (x y : X) : CenteredGeodesic X x := ⟨y⟩

@[simp] theorem endpoint_trivial (x : X) : (trivial x).endpoint = x := by rfl

@[simp] theorem endpoint_ofEndpoint (x y : X) : (ofEndpoint x y).endpoint = y := by rfl

/-- Evaluation of `CenteredGeodesic.ofEndpoint x y` at parameter `t : ℝ`. -/
theorem ofEndpoint_apply (x y : X) (t : ℝ) :
    (ofEndpoint x y) t = uniqueGeodesic x y t := by rfl

/-- Evaluation of `γ : CenteredGeodesic X x` at `t = 0` is the basepoint `x`. -/
theorem apply_zero (γ : CenteredGeodesic X x) : γ 0 = x :=
  uniqueGeodesic_zero x γ.endpoint

/-- Evaluation of `γ : CenteredGeodesic X x` at `t = 1` is `γ.endpoint`. -/
theorem apply_one (γ : CenteredGeodesic X x) : γ 1 = γ.endpoint :=
  uniqueGeodesic_one x γ.endpoint

/-- The trivial geodesic at `x` is constant equal to `x` on `[0, 1]`. -/
theorem trivial_apply (x : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (trivial x) t = x :=
  uniqueGeodesic_self x ht

/-- Two centered geodesics at `x` are equal if and only if they agree on `[0, 1]`. -/
theorem ext_iff_eqOn {γ₁ γ₂ : CenteredGeodesic X x} :
    γ₁ = γ₂ ↔ EqOn γ₁ γ₂ (Icc 0 1) := by
  refine ⟨fun h ↦ h ▸ eqOn_refl _ _, fun h ↦ ?_⟩
  have h1 := h (right_mem_Icc.2 zero_le_one)
  rw [apply_one, apply_one] at h1
  exact CenteredGeodesic.ext h1

/-- Endpoint metric on `CenteredGeodesic X x`. -/
instance instMetricSpace : MetricSpace (CenteredGeodesic X x) :=
  MetricSpace.induced CenteredGeodesic.endpoint (fun _ _ h ↦ CenteredGeodesic.ext h) inferInstance

/-- Definitional distance formula on `CenteredGeodesic X x`. -/
theorem dist_def (γ₁ γ₂ : CenteredGeodesic X x) :
    dist γ₁ γ₂ = dist γ₁.endpoint γ₂.endpoint := by rfl

/-- The metric `d_x` on `CenteredGeodesic X x` equals the endpoint distance at `t = 1`. -/
theorem dist_eq_dist_one (γ₁ γ₂ : CenteredGeodesic X x) : dist γ₁ γ₂ = dist (γ₁ 1) (γ₂ 1) := by
  simp only [apply_one, dist_def]

/-- The canonical isometric equivalence `CenteredGeodesic X x ≃ᵢ X` sending a centered geodesic to
its terminal endpoint `γ 1`. -/
def endpointIsometryEquiv (x : X) : CenteredGeodesic X x ≃ᵢ X where
  toFun := CenteredGeodesic.endpoint
  invFun := CenteredGeodesic.ofEndpoint x
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := isometry_iff_dist_eq.2 fun _ _ ↦ rfl

@[simp] theorem endpointIsometryEquiv_apply (γ : CenteredGeodesic X x) :
    endpointIsometryEquiv x γ = γ.endpoint := by rfl

@[simp] theorem endpointIsometryEquiv_symm_apply (y : X) :
    (endpointIsometryEquiv x).symm y = ofEndpoint x y := by rfl

/-- Completeness of `CenteredGeodesic X x` inherited from `X`. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (CenteredGeodesic X x) :=
  (endpointIsometryEquiv x).completeSpace_iff.2 inferInstance

/-- Properness of `CenteredGeodesic X x` inherited from `X`. -/
instance instProperSpace [ProperSpace X] : ProperSpace (CenteredGeodesic X x) where
  isCompact_closedBall γ r := by
    have heq : closedBall γ r = (endpointIsometryEquiv x).symm '' closedBall γ.endpoint r :=
      ((endpointIsometryEquiv x).symm.image_closedBall γ.endpoint r).symm
    rw [heq]
    exact (isCompact_closedBall γ.endpoint r).image (endpointIsometryEquiv x).symm.continuous

/-- Unique geodesicity of `CenteredGeodesic X x` inherited from `X`. -/
instance instIsUniquelyGeodesicSpace : IsUniquelyGeodesicSpace (CenteredGeodesic X x) :=
  IsUniquelyGeodesicSpace.of_isometryEquiv (endpointIsometryEquiv x).symm

/-- The endpoint of the unique geodesic in `CenteredGeodesic X x` at `t ∈ [0, 1]` equals the
unique geodesic between the endpoints in `X`. -/
theorem uniqueGeodesic_apply_endpoint (γ₀ γ₁ : CenteredGeodesic X x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (uniqueGeodesic γ₀ γ₁ t).endpoint = uniqueGeodesic γ₀.endpoint γ₁.endpoint t :=
  eqOn_uniqueGeodesic_of_isGeodesicSegment
    ((isGeodesicSegment_uniqueGeodesic γ₀ γ₁).comp_isometry (endpointIsometryEquiv x).isometry) ht

/-- The set of nontrivial centered geodesics `G_x^\circ = G_x \setminus \{\gamma_{[x,x]}\}`. -/
def nontrivialSet (x : X) : Set (CenteredGeodesic X x) := {γ | γ ≠ trivial x}

/-- Definitional equality for `CenteredGeodesic.nontrivialSet`. -/
theorem nontrivialSet_def (x : X) : nontrivialSet x = {γ | γ ≠ trivial x} := by rfl

@[simp, grind =] theorem mem_nontrivialSet_iff {γ : CenteredGeodesic X x} :
    γ ∈ nontrivialSet x ↔ γ ≠ trivial x := by rfl

/-- The geodesic sphere of radius `ρ` in `CenteredGeodesic X x`. -/
def geodesicSphere (x : X) (ρ : ℝ) : Set (CenteredGeodesic X x) := {γ | dist (γ 0) (γ 1) = ρ}

/-- Definitional equality for `CenteredGeodesic.geodesicSphere`. -/
theorem geodesicSphere_def (x : X) (ρ : ℝ) :
    geodesicSphere x ρ = {γ | dist (γ 0) (γ 1) = ρ} := by rfl

@[simp, grind =] theorem mem_geodesicSphere_iff {ρ : ℝ} {γ : CenteredGeodesic X x} :
    γ ∈ geodesicSphere x ρ ↔ dist (γ 0) (γ 1) = ρ := by rfl

/-- The geodesic sphere `geodesicSphere x ρ` coincides with `Metric.sphere (trivial x) ρ`. -/
theorem geodesicSphere_eq_sphere (x : X) (ρ : ℝ) :
    geodesicSphere x ρ = sphere (trivial x) ρ := by
  ext γ
  simp only [mem_geodesicSphere_iff, apply_zero, apply_one, mem_sphere, dist_def, endpoint_trivial,
    dist_comm γ.endpoint x]

/-- In a proper uniquely geodesic space, every geodesic sphere `geodesicSphere x ρ` is compact. -/
theorem isCompact_geodesicSphere [ProperSpace X] (x : X) (ρ : ℝ) :
    IsCompact (geodesicSphere x ρ) := by
  rw [geodesicSphere_eq_sphere]; exact isCompact_sphere (trivial x) ρ

end Basic

/-- $p$-Uniform convexity of `CenteredGeodesic X x` inherited from `X`. -/
instance instIsPUniformlyConvexMetricSpace {X : Type*} [MetricSpace X] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace X p c] (x : X) :
    IsPUniformlyConvexMetricSpace (CenteredGeodesic X x) p c where
  toIsUniquelyGeodesicSpace := CenteredGeodesic.instIsUniquelyGeodesicSpace
  one_lt_p := IsPUniformlyConvexMetricSpace.one_lt_p (X := X) (p := p) (c := c)
  c_pos := IsPUniformlyConvexMetricSpace.c_pos (X := X) (p := p) (c := c)
  dist_rpow_le γ₀ γ₁ η {t} ht := by
    simp only [dist_def, uniqueGeodesic_apply_endpoint γ₀ γ₁ ht]
    exact IsPUniformlyConvexMetricSpace.dist_rpow_le γ₀.endpoint γ₁.endpoint η.endpoint ht

end CenteredGeodesic

/-! ### 5. Geodesic Interior `Metric.geodesicInterior` -/

section GeodesicInterior

variable {X : Type*} [MetricSpace X] [IsUniquelyGeodesicSpace X]

/-- The *geodesic interior* of a subset `V ⊆ X`: the set of points `x ∈ V` such that every
geodesic from `y ∈ V \ {x}` to `x` can be extended inside `V` past `x`. -/
def geodesicInterior (V : Set X) : Set X :=
  {x ∈ V | ∀ y ∈ V, y ≠ x → ∃ z ∈ V, ∃ t ∈ Ioo (0 : ℝ) 1, uniqueGeodesic y z t = x}

/-- Definitional equality for `Metric.geodesicInterior`. -/
theorem geodesicInterior_def (V : Set X) :
    geodesicInterior V =
      {x ∈ V | ∀ y ∈ V, y ≠ x → ∃ z ∈ V, ∃ t ∈ Ioo (0 : ℝ) 1, uniqueGeodesic y z t = x} := by rfl

theorem mem_geodesicInterior_iff {V : Set X} {x : X} :
    x ∈ geodesicInterior V ↔
      x ∈ V ∧ ∀ y ∈ V, y ≠ x → ∃ z ∈ V, ∃ t ∈ Ioo (0 : ℝ) 1, uniqueGeodesic y z t = x := by rfl

/-- Every point of `geodesicInterior V` lies in `V`. -/
theorem geodesicInterior_subset (V : Set X) : geodesicInterior V ⊆ V := fun _ hx ↦ hx.1

@[simp] theorem geodesicInterior_empty : geodesicInterior (∅ : Set X) = ∅ :=
  Set.eq_empty_of_subset (geodesicInterior_subset ∅) rfl

@[simp] theorem geodesicInterior_singleton (x : X) : geodesicInterior ({x} : Set X) = {x} := by
  ext a; simp only [mem_geodesicInterior_iff, mem_singleton_iff, ne_eq, forall_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hne ↦ absurd h.symm hne⟩⟩

/-- Extending a geodesic segment through a point in `geodesicInterior V`: given
`x ∈ geodesicInterior V` and `y ∈ V` with `y ≠ x`, there exist `z ∈ V` and `t₀ ∈ (0, 1)` with
`z ≠ x`, `z ≠ y`, and `uniqueGeodesic z y t₀ = x`. -/
theorem exists_extension_of_mem_geodesicInterior {V : Set X} {x y : X}
    (hx : x ∈ geodesicInterior V) (hy : y ∈ V) (hyx : y ≠ x) :
    ∃ z ∈ V, ∃ t₀ ∈ Ioo (0 : ℝ) 1, z ≠ x ∧ z ≠ y ∧ uniqueGeodesic z y t₀ = x := by
  obtain ⟨z, hzV, t, ht, hxt⟩ := hx.2 y hy hyx
  have ht0 : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 ht.2, sub_lt_self 1 ht.1⟩
  have hzyt : uniqueGeodesic z y (1 - t) = x := by
    rw [uniqueGeodesic_symm y z ⟨ht0.1.le, ht0.2.le⟩, sub_sub_cancel, hxt]
  have hzx : z ≠ x := by
    rintro rfl
    have hd := dist_uniqueGeodesic_right y z ⟨ht.1.le, ht.2.le⟩
    rw [hxt] at hd; rw [dist_self] at hd
    exact hyx (dist_eq_zero.1 ((mul_eq_zero.1 hd.symm).resolve_left (sub_pos.2 ht.2).ne'))
  have hzy : z ≠ y := by
    rintro rfl; rw [uniqueGeodesic_self z ⟨ht.1.le, ht.2.le⟩] at hxt; exact hyx hxt
  exact ⟨z, hzV, 1 - t, ht0, hzx, hzy, hzyt⟩

end GeodesicInterior

/-- For `a < b` in `ℝ`, `geodesicInterior (Set.Icc a b) = Set.Ioo a b`. (Note that when `a = b`,
`Set.Icc a a = {a}` has `geodesicInterior {a} = {a} ≠ ∅ = Set.Ioo a a`.) -/
theorem geodesicInterior_Icc_real {a b : ℝ} (hab : a < b) :
    geodesicInterior (Icc a b) = Ioo a b := by
  ext x; rw [mem_geodesicInterior_iff]
  refine ⟨fun ⟨hx, hext⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hax : a < x := lt_of_le_of_ne hx.1 fun hxa ↦ by
      subst hxa; obtain ⟨z, hz, t, ht, hxz⟩ := hext b (right_mem_Icc.2 hab.le) hab.ne'
      rw [uniqueGeodesic_eq_lineMap b z ⟨ht.1.le, ht.2.le⟩, smul_eq_mul, smul_eq_mul] at hxz
      nlinarith [ht.1, ht.2, hz.1]
    have hxb : x < b := lt_of_le_of_ne hx.2 fun hxb ↦ by
      subst hxb; obtain ⟨z, hz, t, ht, hxz⟩ := hext a (left_mem_Icc.2 hab.le) hab.ne
      rw [uniqueGeodesic_eq_lineMap a z ⟨ht.1.le, ht.2.le⟩, smul_eq_mul, smul_eq_mul] at hxz
      nlinarith [ht.1, ht.2, hz.2]
    exact ⟨hax, hxb⟩
  · refine ⟨⟨hx.1.le, hx.2.le⟩, fun y hy hyx ↦ ?_⟩
    rcases lt_or_gt_of_ne hyx with hyx_lt | hxy_lt
    · refine ⟨b, right_mem_Icc.2 hab.le, (x - y) / (b - y),
        ⟨div_pos (sub_pos.2 hyx_lt) (sub_pos.2 (hyx_lt.trans hx.2)),
          (div_lt_one (sub_pos.2 (hyx_lt.trans hx.2))).2 (sub_lt_sub_right hx.2 y)⟩, ?_⟩
      have hby : b - y ≠ 0 := (sub_pos.2 (hyx_lt.trans hx.2)).ne'
      rw [uniqueGeodesic_eq_lineMap _ _
          ⟨div_nonneg (sub_nonneg.2 hyx_lt.le) (sub_nonneg.2 (hyx_lt.le.trans hx.2.le)),
            (div_le_one (sub_pos.2 (hyx_lt.trans hx.2))).2 (sub_le_sub_right hx.2.le y)⟩,
        smul_eq_mul, smul_eq_mul]
      field_simp; ring
    · refine ⟨a, left_mem_Icc.2 hab.le, (y - x) / (y - a),
        ⟨div_pos (sub_pos.2 hxy_lt) (sub_pos.2 (hx.1.trans hxy_lt)),
          (div_lt_one (sub_pos.2 (hx.1.trans hxy_lt))).2 (sub_lt_sub_left hx.1 y)⟩, ?_⟩
      have hya : y - a ≠ 0 := (sub_pos.2 (hx.1.trans hxy_lt)).ne'
      rw [uniqueGeodesic_eq_lineMap _ _
          ⟨div_nonneg (sub_nonneg.2 hxy_lt.le) (sub_nonneg.2 (hx.1.le.trans hxy_lt.le)),
            (div_le_one (sub_pos.2 (hx.1.trans hxy_lt))).2 (sub_le_sub_left hx.1.le y)⟩,
        smul_eq_mul, smul_eq_mul]
      field_simp; ring

section InnerProductInterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In any real inner product space, `geodesicInterior Set.univ = Set.univ`. -/
theorem geodesicInterior_univ_of_innerProductSpace :
    geodesicInterior (univ : Set E) = univ := by
  refine eq_univ_iff_forall.2 fun x ↦ ⟨mem_univ x, fun y _ _ ↦ ?_⟩
  refine ⟨(2 : ℝ) • x - y, mem_univ _, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [uniqueGeodesic_eq_lineMap y ((2 : ℝ) • x - y) ⟨by norm_num, by norm_num⟩, smul_sub]
  module

/-- In any real inner product space, every open subset coincides with its geodesic interior. -/
theorem isOpen_subset_geodesicInterior_innerProductSpace {U : Set E} (hU : IsOpen U) :
    geodesicInterior U = U := by
  refine subset_antisymm (geodesicInterior_subset U) fun x hx ↦ ⟨hx, fun y _ hyx ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := isOpen_iff.1 hU x hx
  have hd : 0 < dist x y := dist_pos.2 hyx.symm
  set s : ℝ := r / (2 * dist x y); have hs : 0 < s := div_pos hr (by positivity)
  set z : E := x + s • (x - y)
  have hz_ball : z ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le,
      ← dist_eq_norm', dist_comm y x]
    calc s * dist x y = r / 2 := by dsimp only [s]; field_simp [hd.ne']
      _ < r := half_lt_self hr
  set t : ℝ := 1 / (1 + s)
  have ht0 : 0 < t := div_pos zero_lt_one (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
  refine ⟨z, hball hz_ball, t, ⟨ht0, ht1⟩, ?_⟩
  rw [uniqueGeodesic_eq_lineMap y z ⟨ht0.le, ht1.le⟩]
  have h1s : 1 + s ≠ 0 := by linarith
  have h1t : 1 - t = s / (1 + s) := by dsimp only [t]; field_simp; ring
  have hc1 : s / (1 + s) - t * s = 0 := by dsimp only [t]; field_simp; ring
  have hc2 : t + t * s = 1 := by dsimp only [t]; field_simp
  rw [h1t, show z = x + s • (x - y) from rfl, smul_add, smul_sub, smul_sub, smul_smul, smul_smul]
  calc (s / (1 + s)) • y + (t • x + ((t * s) • x - (t * s) • y))
      = (s / (1 + s) - t * s) • y + (t + t * s) • x := by module
    _ = x := by rw [hc1, hc2, zero_smul, one_smul, zero_add]

end InnerProductInterior

/-! ### 6. Extended-Real Domains, Level Sets, Properness, and Geodesic Convexity -/

section ExtendedRealFunctions

section DomainsAndLevels

variable {X : Type*}

/-- The effective domain `{x | f x ≠ ⊤}` of a function `f : X → WithTop ℝ`. -/
def effDom (f : X → WithTop ℝ) : Set X := {x | f x ≠ ⊤}

/-- Definitional equality for `Metric.effDom`. -/
theorem effDom_def (f : X → WithTop ℝ) : effDom f = {x | f x ≠ ⊤} := by rfl

@[simp, grind =] theorem mem_effDom_iff {f : X → WithTop ℝ} {x : X} :
    x ∈ effDom f ↔ f x < ⊤ := by exact lt_top_iff_ne_top.symm

/-- The lower level set `{x | f x ≤ (α : WithTop ℝ)}` of `f : X → WithTop ℝ` at level `α : ℝ`. -/
def lowerLevelSet (f : X → WithTop ℝ) (α : ℝ) : Set X := {x | f x ≤ (α : WithTop ℝ)}

/-- Definitional equality for `Metric.lowerLevelSet`. -/
theorem lowerLevelSet_def (f : X → WithTop ℝ) (α : ℝ) :
    lowerLevelSet f α = {x | f x ≤ (α : WithTop ℝ)} := by rfl

@[simp, grind =] theorem mem_lowerLevelSet_iff {f : X → WithTop ℝ} {α : ℝ} {x : X} :
    x ∈ lowerLevelSet f α ↔ f x ≤ (α : WithTop ℝ) := by rfl

/-- Every lower level set of `f : X → WithTop ℝ` is contained in its effective domain. -/
theorem lowerLevelSet_subset_effDom (f : X → WithTop ℝ) (α : ℝ) :
    lowerLevelSet f α ⊆ effDom f := fun _ hx ↦
  mem_effDom_iff.2 ((mem_lowerLevelSet_iff.1 hx).trans_lt (WithTop.coe_lt_top α))

/-- Monotonicity of lower level sets in the level parameter. -/
theorem lowerLevelSet_mono {f : X → WithTop ℝ} {α β : ℝ} (h : α ≤ β) :
    lowerLevelSet f α ⊆ lowerLevelSet f β := fun _ hx ↦
  (mem_lowerLevelSet_iff.1 hx).trans (WithTop.coe_le_coe.2 h)

/-- A function `f : X → WithTop ℝ` is *proper* if its effective domain is nonempty. -/
def IsProperFn (f : X → WithTop ℝ) : Prop := (effDom f).Nonempty

/-- Definitional equality for `Metric.IsProperFn`. -/
theorem isProperFn_def (f : X → WithTop ℝ) : IsProperFn f = (effDom f).Nonempty := by rfl

@[simp, grind =] theorem isProperFn_iff {f : X → WithTop ℝ} :
    IsProperFn f ↔ (effDom f).Nonempty := by rfl

/-- A function `f : X → WithTop ℝ` is proper if and only if it has a nonempty lower level set. -/
theorem isProperFn_iff_exists_nonempty_lowerLevelSet {f : X → WithTop ℝ} :
    IsProperFn f ↔ ∃ α : ℝ, (lowerLevelSet f α).Nonempty := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨α, x, hx⟩ ↦ ⟨x, lowerLevelSet_subset_effDom f α hx⟩⟩
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (lt_top_iff_ne_top.1 (mem_effDom_iff.1 hx))
  exact ⟨r, x, mem_lowerLevelSet_iff.2 (hr ▸ le_rfl)⟩

end DomainsAndLevels

variable {X : Type*} [MetricSpace X]

/-- A function `f : X → WithTop ℝ` is *level-bounded* if all of its lower level sets are bounded. -/
def IsLevelBounded (f : X → WithTop ℝ) : Prop :=
  ∀ α : ℝ, Bornology.IsBounded (lowerLevelSet f α)

/-- Definitional equality for `Metric.IsLevelBounded`. -/
theorem isLevelBounded_def (f : X → WithTop ℝ) :
    IsLevelBounded f = (∀ α : ℝ, Bornology.IsBounded (lowerLevelSet f α)) := by rfl

theorem isLevelBounded_iff {f : X → WithTop ℝ} :
    IsLevelBounded f ↔ ∀ α : ℝ, Bornology.IsBounded (lowerLevelSet f α) := by rfl

section GeodesicConvexity

variable [IsUniquelyGeodesicSpace X]

/-- A function `f : X → WithTop ℝ` is *geodesically convex on `U`* if along every geodesic segment
between `x₀, x₁ ∈ U` it satisfies the extended-real convexity inequality
`(f (uniqueGeodesic x₀ x₁ t)).toEReal ≤ (1 - t) * (f x₀).toEReal + t * (f x₁).toEReal`. -/
def IsGeodesicallyConvexOn (U : Set X) (f : X → WithTop ℝ) : Prop :=
  ∀ x₀ ∈ U, ∀ x₁ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
    (f (uniqueGeodesic x₀ x₁ t)).toEReal ≤
      ((1 - t : ℝ) : EReal) * (f x₀).toEReal + (t : EReal) * (f x₁).toEReal

/-- Definitional equality for `Metric.IsGeodesicallyConvexOn`. -/
theorem isGeodesicallyConvexOn_def (U : Set X) (f : X → WithTop ℝ) :
    IsGeodesicallyConvexOn U f =
      (∀ x₀ ∈ U, ∀ x₁ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        (f (uniqueGeodesic x₀ x₁ t)).toEReal ≤
          ((1 - t : ℝ) : EReal) * (f x₀).toEReal + (t : EReal) * (f x₁).toEReal) := by rfl

theorem isGeodesicallyConvexOn_iff {U : Set X} {f : X → WithTop ℝ} :
    IsGeodesicallyConvexOn U f ↔
      ∀ x₀ ∈ U, ∀ x₁ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        (f (uniqueGeodesic x₀ x₁ t)).toEReal ≤
          ((1 - t : ℝ) : EReal) * (f x₀).toEReal + (t : EReal) * (f x₁).toEReal := by rfl

/-- A function `f : X → WithTop ℝ` is *strongly geodesically convex on `U`* with exponent `p` and
modulus `μ` if along every geodesic segment between `x₀, x₁ ∈ U`,
`(f (uniqueGeodesic x₀ x₁ t)).toEReal ≤
  (1 - t) * (f x₀).toEReal + t * (f x₁).toEReal - (μ/2) t (1 - t) d(x₀, x₁)^p`. -/
def IsStronglyGeodesicallyConvexOn (U : Set X) (p μ : ℝ) (f : X → WithTop ℝ) : Prop :=
  ∀ x₀ ∈ U, ∀ x₁ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
    (f (uniqueGeodesic x₀ x₁ t)).toEReal ≤
      ((1 - t : ℝ) : EReal) * (f x₀).toEReal + (t : EReal) * (f x₁).toEReal -
        ((μ / 2 * t * (1 - t) * dist x₀ x₁ ^ p : ℝ) : EReal)

/-- Definitional equality for `Metric.IsStronglyGeodesicallyConvexOn`. -/
theorem isStronglyGeodesicallyConvexOn_def (U : Set X) (p μ : ℝ) (f : X → WithTop ℝ) :
    IsStronglyGeodesicallyConvexOn U p μ f =
      (∀ x₀ ∈ U, ∀ x₁ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        (f (uniqueGeodesic x₀ x₁ t)).toEReal ≤
          ((1 - t : ℝ) : EReal) * (f x₀).toEReal + (t : EReal) * (f x₁).toEReal -
            ((μ / 2 * t * (1 - t) * dist x₀ x₁ ^ p : ℝ) : EReal)) := by rfl

theorem isStronglyGeodesicallyConvexOn_iff {U : Set X} {p μ : ℝ}
    {f : X → WithTop ℝ} :
    IsStronglyGeodesicallyConvexOn U p μ f ↔
      ∀ x₀ ∈ U, ∀ x₁ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        (f (uniqueGeodesic x₀ x₁ t)).toEReal ≤
          ((1 - t : ℝ) : EReal) * (f x₀).toEReal + (t : EReal) * (f x₁).toEReal -
            ((μ / 2 * t * (1 - t) * dist x₀ x₁ ^ p : ℝ) : EReal) := by rfl

/-- Every strongly geodesically convex function with nonnegative modulus `0 ≤ μ` is geodesically
convex. -/
theorem IsStronglyGeodesicallyConvexOn.isGeodesicallyConvexOn {U : Set X} {p μ : ℝ}
    {f : X → WithTop ℝ} (hf : IsStronglyGeodesicallyConvexOn U p μ f) (hμ : 0 ≤ μ) :
    IsGeodesicallyConvexOn U f := by
  intro x₀ hx₀ x₁ hx₁ t ht
  have hnonneg : 0 ≤ μ / 2 * t * (1 - t) * dist x₀ x₁ ^ p := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have hrpow : 0 ≤ dist x₀ x₁ ^ p := Real.rpow_nonneg dist_nonneg p
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hμ zero_le_two) ht.1) h1t) hrpow
  have hsub := EReal.sub_le_sub (le_refl (((1 - t : ℝ) : EReal) * (f x₀).toEReal +
    (t : EReal) * (f x₁).toEReal)) (EReal.coe_nonneg.2 hnonneg)
  rw [sub_zero] at hsub
  exact (hf x₀ hx₀ x₁ hx₁ t ht).trans hsub

/-- Real-valued characterization of `Metric.IsGeodesicallyConvexOn` for `f : X → ℝ`. -/
theorem isGeodesicallyConvexOn_ofReal_iff {U : Set X} {f : X → ℝ} :
    IsGeodesicallyConvexOn U (fun x ↦ (f x : WithTop ℝ)) ↔
      ∀ x₀ ∈ U, ∀ x₁ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        f (uniqueGeodesic x₀ x₁ t) ≤ (1 - t) * f x₀ + t * f x₁ := by
  simp only [isGeodesicallyConvexOn_iff, WithTop.toEReal_coe, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff]

/-- Real-valued characterization of `Metric.IsStronglyGeodesicallyConvexOn` for `f : X → ℝ`. -/
theorem isStronglyGeodesicallyConvexOn_ofReal_iff {U : Set X} {p μ : ℝ} {f : X → ℝ} :
    IsStronglyGeodesicallyConvexOn U p μ (fun x ↦ (f x : WithTop ℝ)) ↔
      ∀ x₀ ∈ U, ∀ x₁ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        f (uniqueGeodesic x₀ x₁ t) ≤
          (1 - t) * f x₀ + t * f x₁ - μ / 2 * t * (1 - t) * dist x₀ x₁ ^ p := by
  simp only [isStronglyGeodesicallyConvexOn_iff, WithTop.toEReal_coe, ← EReal.coe_mul,
    ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]

/-- Every lower level set restricted to `U` of a geodesically convex function on a geodesically
convex set `U` is geodesically convex. -/
theorem IsGeodesicallyConvexOn.lowerLevelSet_isGeodesicallyConvex {U : Set X}
    {f : X → WithTop ℝ} (hU : IsGeodesicallyConvex U) (hf : IsGeodesicallyConvexOn U f)
    (α : ℝ) : IsGeodesicallyConvex (U ∩ lowerLevelSet f α) := by
  rw [isGeodesicallyConvex_iff_uniqueGeodesic]
  intro x₀ hx₀ x₁ hx₁ t ht
  refine ⟨(isGeodesicallyConvex_iff_uniqueGeodesic.1 hU) x₀ hx₀.1 x₁ hx₁.1 t ht, ?_⟩
  rw [mem_lowerLevelSet_iff, ← WithTop.toEReal_le_toEReal_iff, WithTop.toEReal_coe]
  have h0 : (f x₀).toEReal ≤ (α : EReal) := by
    rw [← WithTop.toEReal_coe α, WithTop.toEReal_le_toEReal_iff]; exact hx₀.2
  have h1 : (f x₁).toEReal ≤ (α : EReal) := by
    rw [← WithTop.toEReal_coe α, WithTop.toEReal_le_toEReal_iff]; exact hx₁.2
  have hcomb := (hf x₀ hx₀.1 x₁ hx₁.1 t ht).trans
    (add_le_add
      (mul_le_mul_of_nonneg_left h0 (EReal.coe_nonneg.2 (sub_nonneg.2 ht.2)))
      (mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.2 ht.1)))
  refine hcomb.trans_eq ?_
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring

end GeodesicConvexity

/-- In a $p$-uniformly convex metric space with constant `c`, the `p`-th power distance function
`x ↦ dist x a ^ p` is strongly geodesically convex on `Set.univ` with exponent `p` and modulus
`c`. -/
theorem IsPUniformlyConvexMetricSpace.isStronglyGeodesicallyConvexOn_dist_rpow {p c : ℝ}
    [IsPUniformlyConvexMetricSpace X p c] (a : X) :
    IsStronglyGeodesicallyConvexOn (univ : Set X) p c (fun x ↦ ((dist x a ^ p : ℝ) : WithTop ℝ)) :=
  isStronglyGeodesicallyConvexOn_ofReal_iff.2 fun x₀ _ x₁ _ _ ht ↦
    IsPUniformlyConvexMetricSpace.dist_rpow_le x₀ x₁ a ht

end ExtendedRealFunctions

end Metric
