module

public import PaperLib.Analysis.NormedSpace.LumerGiles
public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lumer Semi-Inner Products, Isosceles Inner-Product Characterizations, and Birkhoff Thales Circles

Lumer semi-inner products on real seminormed spaces (factored onto `IsSemiInnerProduct ℝ` from
`PaperLib.Analysis.NormedSpace.LumerGiles`), sphere-tangent Birkhoff--James orthogonality, the James
(1945) and Alonso--Martini--Wu (2012) characterizations of real inner product spaces via isosceles
and Birkhoff--James orthogonality, and Birkhoff Thales circles and star-convex domains.

## Main declarations

* `lumerSemiInnerProduct`, `isLumerSemiInnerProduct_def`, `isLumerSemiInnerProduct_iff`,
  `isLumerSemiInnerProduct_lumerSemiInnerProduct`,
  `IsLumerSemiInnerProduct.eq_lumerSemiInnerProduct`,
  `isBirkhoffOrthogonal_iff_lumerSemiInnerProduct_eq_zero` (using `IsLumerSemiInnerProduct` and
  `isSemiInnerProduct_real_iff` from `PaperLib.Analysis.NormedSpace.LumerGiles`).
* `isBirkhoffOrthogonal_of_hasDerivAt_sphere`, `isBirkhoffOrthogonal_of_hasDerivAt_norm_eq`.
* `exists_isIsoscelesOrthogonal_add_smul`,
  `parallelogram_law_of_forall_sphere_isBirkhoffOrthogonal_add_sub`,
  `innerProductSpaceOfBirkhoffAddSub`, `innerProductSpaceOfIsoscelesImpBirkhoff`,
  `innerProductSpaceOfBirkhoffImpIsosceles`, `james_innerProductSpace_tfae`.
* `birkhoffThalesCircle`, `birkhoffThalesDomain`, `isClosed_birkhoffThalesCircle`,
  `isBounded_birkhoffThalesCircle`, `isCompact_birkhoffThalesCircle`,
  `birkhoffThalesCircle_convex_on_ray`, `ray_mem_birkhoffThalesCircle_iff_of_isSmoothNorm`,
  `starConvex_birkhoffThalesDomain`, `birkhoffThalesCircle_eq_sphere`,
  `forall_birkhoffThalesCircle_eq_sphere_iff_nonempty_innerProductSpace`.
* Positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` and `Fin 2 → ℝ`.
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace NormedSpace

section
variable {E : Type*} [SeminormedAddCommGroup E]
private lemma norm_add_eq_of_norm_eq_zero {x y : E} (hx : ‖x‖ = 0) : ‖x + y‖ = ‖y‖ :=
  le_antisymm ((norm_add_le x y).trans (by rw [hx, zero_add]))
    (by simpa [hx] using norm_sub_le (x + y) x)

private lemma norm_sub_eq_of_norm_eq_zero {x y : E} (hx : ‖x‖ = 0) : ‖x - y‖ = ‖y‖ :=
  le_antisymm ((norm_sub_le x y).trans (by rw [hx, zero_add]))
    (by simpa [hx] using norm_sub_le x (x - y))
variable [NormedSpace ℝ E]
private lemma norm_inv_smul_eq_one {x : E} (hx : ‖x‖ ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hx]

private lemma norm_nonneg_comb_le {a b : E} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ‖α • a + β • b‖ ≤ α * ‖a‖ + β * ‖b‖ :=
  (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ])
end

/-! ### Lumer semi-inner products -/

section LumerSemiInnerProduct
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Defining characterization of `IsLumerSemiInnerProduct`. -/
theorem isLumerSemiInnerProduct_def {s : E → E → ℝ} :
    IsLumerSemiInnerProduct s ↔
      (∀ x₁ x₂ y : E, s (x₁ + x₂) y = s x₁ y + s x₂ y) ∧
      (∀ (c : ℝ) (x y : E), s (c • x) y = c * s x y) ∧
      (∀ x : E, s x x = ‖x‖ ^ 2) ∧ (∀ x y : E, |s x y| ≤ ‖x‖ * ‖y‖) ∧
      (∀ (c : ℝ) (x y : E), s x (c • y) = c * s x y) := by
  rw [← isSemiInnerProduct_real_iff, isSemiInnerProduct_iff]
  simp only [star_trivial, Real.norm_eq_abs]
  tauto

@[grind =] theorem isLumerSemiInnerProduct_iff {s : E → E → ℝ} :
    IsLumerSemiInnerProduct s ↔
      (∀ x₁ x₂ y : E, s (x₁ + x₂) y = s x₁ y + s x₂ y) ∧
      (∀ (c : ℝ) (x y : E), s (c • x) y = c * s x y) ∧
      (∀ x : E, s x x = ‖x‖ ^ 2) ∧ (∀ x y : E, |s x y| ≤ ‖x‖ * ‖y‖) ∧
      (∀ (c : ℝ) (x y : E), s x (c • y) = c * s x y) :=
  isLumerSemiInnerProduct_def

namespace IsLumerSemiInnerProduct
variable {s : E → E → ℝ}
theorem add_left (h : IsLumerSemiInnerProduct s) (x₁ x₂ y) : s (x₁ + x₂) y = s x₁ y + s x₂ y :=
  IsSemiInnerProduct.add_left h x₁ x₂ y

theorem smul_left (h : IsLumerSemiInnerProduct s) (c : ℝ) (x y) : s (c • x) y = c * s x y :=
  IsSemiInnerProduct.smul_left h c x y

theorem apply_self (h : IsLumerSemiInnerProduct s) (x) : s x x = ‖x‖ ^ 2 :=
  IsSemiInnerProduct.apply_self h x

theorem abs_le (h : IsLumerSemiInnerProduct s) (x y) : |s x y| ≤ ‖x‖ * ‖y‖ := by
  simpa [Real.norm_eq_abs] using IsSemiInnerProduct.norm_le h x y

theorem smul_right (h : IsLumerSemiInnerProduct s) (c : ℝ) (x y) : s x (c • y) = c * s x y := by
  simpa using IsSemiInnerProduct.smul_right h c x y

/-- Vanishing of a Lumer semi-inner product `s y x = 0` implies `IsBirkhoffOrthogonal ℝ x y`. -/
theorem isBirkhoffOrthogonal (hs : IsLumerSemiInnerProduct s) {x y : E} (h : s y x = 0) :
    IsBirkhoffOrthogonal ℝ x y :=
  IsSemiInnerProduct.isBirkhoffOrthogonal hs h
end IsLumerSemiInnerProduct

/-- The **canonical Lumer semi-inner product** on a smooth real seminormed space `E`, defined by
`lumerSemiInnerProduct x y = dualityMap ℝ y x` (factored onto `smoothSemiInnerProduct ℝ`). -/
noncomputable abbrev lumerSemiInnerProduct [IsSmoothNorm E] (x y : E) : ℝ :=
  smoothSemiInnerProduct ℝ x y

theorem lumerSemiInnerProduct_def [IsSmoothNorm E] (x y : E) :
    lumerSemiInnerProduct x y = dualityMap ℝ y x := by rfl

section SmoothLumerAPI
variable [IsSmoothNorm E]

@[grind =] theorem lumerSemiInnerProduct_self (x : E) :
    lumerSemiInnerProduct x x = ‖x‖ ^ 2 :=
  isSemiInnerProduct_smoothSemiInnerProduct.apply_self x

@[grind =] theorem lumerSemiInnerProduct_zero_left (y : E) :
    lumerSemiInnerProduct (0 : E) y = 0 :=
  isSemiInnerProduct_smoothSemiInnerProduct.zero_left y

@[grind =] theorem lumerSemiInnerProduct_zero_right (x : E) :
    lumerSemiInnerProduct x (0 : E) = 0 :=
  isSemiInnerProduct_smoothSemiInnerProduct.zero_right x

@[grind =] theorem lumerSemiInnerProduct_add_left (x₁ x₂ y : E) :
    lumerSemiInnerProduct (x₁ + x₂) y = lumerSemiInnerProduct x₁ y + lumerSemiInnerProduct x₂ y :=
  isSemiInnerProduct_smoothSemiInnerProduct.add_left x₁ x₂ y

@[grind =] theorem lumerSemiInnerProduct_sub_left (x₁ x₂ y : E) :
    lumerSemiInnerProduct (x₁ - x₂) y = lumerSemiInnerProduct x₁ y - lumerSemiInnerProduct x₂ y :=
  isSemiInnerProduct_smoothSemiInnerProduct.sub_left x₁ x₂ y

@[grind =] theorem lumerSemiInnerProduct_neg_left (x y : E) :
    lumerSemiInnerProduct (-x) y = -lumerSemiInnerProduct x y :=
  isSemiInnerProduct_smoothSemiInnerProduct.neg_left x y

@[grind =] theorem lumerSemiInnerProduct_smul_left (c : ℝ) (x y : E) :
    lumerSemiInnerProduct (c • x) y = c * lumerSemiInnerProduct x y :=
  isSemiInnerProduct_smoothSemiInnerProduct.smul_left c x y

@[grind =] theorem lumerSemiInnerProduct_smul_right (c : ℝ) (x y : E) :
    lumerSemiInnerProduct x (c • y) = c * lumerSemiInnerProduct x y := by
  have h := (isSemiInnerProduct_smoothSemiInnerProduct (𝕜 := ℝ) (E := E)).smul_right c x y
  simpa only [star_trivial] using h

/-- Cauchy--Schwarz inequality for `lumerSemiInnerProduct`. -/
theorem abs_lumerSemiInnerProduct_le (x y : E) : |lumerSemiInnerProduct x y| ≤ ‖x‖ * ‖y‖ := by
  have h := (isSemiInnerProduct_smoothSemiInnerProduct (𝕜 := ℝ) (E := E)).norm_le x y
  simpa only [Real.norm_eq_abs] using h

/-- On a smooth real seminormed space, `lumerSemiInnerProduct` is a Lumer semi-inner product. -/
theorem isLumerSemiInnerProduct_lumerSemiInnerProduct :
    IsLumerSemiInnerProduct (lumerSemiInnerProduct (E := E)) :=
  isSemiInnerProduct_smoothSemiInnerProduct

/-- **Uniqueness of Lumer semi-inner products on smooth spaces**: every Lumer semi-inner product
on a smooth real seminormed space coincides with `lumerSemiInnerProduct`. -/
theorem IsLumerSemiInnerProduct.eq_lumerSemiInnerProduct {s : E → E → ℝ}
    (hs : IsLumerSemiInnerProduct s) (x y : E) : s x y = lumerSemiInnerProduct x y :=
  hs.eq_smoothSemiInnerProduct x y

/-- On a smooth real seminormed space, `IsBirkhoffOrthogonal ℝ x y` holds if and only if
`lumerSemiInnerProduct y x = 0`. -/
theorem isBirkhoffOrthogonal_iff_lumerSemiInnerProduct_eq_zero {x y : E} :
    IsBirkhoffOrthogonal ℝ x y ↔ lumerSemiInnerProduct y x = 0 :=
  isBirkhoffOrthogonal_iff_smoothSemiInnerProduct_eq_zero
end SmoothLumerAPI
end LumerSemiInnerProduct

section InnerProductLumer
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a real inner product space, the inner product is a Lumer semi-inner product. -/
theorem isLumerSemiInnerProduct_inner : IsLumerSemiInnerProduct (inner ℝ : E → E → ℝ) := by
  simpa only [real_inner_comm] using (isSemiInnerProduct_inner (𝕜 := ℝ) (E := E))

/-- On a real inner product space, `lumerSemiInnerProduct` coincides with the inner product. -/
@[grind =] theorem lumerSemiInnerProduct_eq_inner (x y : E) :
    lumerSemiInnerProduct x y = ⟪x, y⟫_ℝ :=
  (isLumerSemiInnerProduct_inner.eq_lumerSemiInnerProduct x y).symm
end InnerProductLumer

/-! ### Sphere-tangent Birkhoff--James orthogonality -/

section SphereTangent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Sphere-tangent Birkhoff--James orthogonality**: if `γ : ℝ → E` has derivative `v` at `t₀` and
stays on the norm sphere of radius `‖γ t₀‖` near `t₀`, then `IsBirkhoffOrthogonal ℝ (γ t₀) v`. -/
theorem isBirkhoffOrthogonal_of_hasDerivAt_sphere {γ : ℝ → E} {v : E} {t₀ : ℝ}
    (hd : HasDerivAt γ v t₀) (hnorm : ∀ᶠ t in 𝓝 t₀, ‖γ t‖ = ‖γ t₀‖) :
    IsBirkhoffOrthogonal ℝ (γ t₀) v := by
  refine isBirkhoffOrthogonal_def.mpr fun μ ↦ ?_
  let g : ℝ → E := fun t ↦ γ (t₀ + t * μ)
  have hg_deriv : HasDerivAt g (μ • v) 0 :=
    HasDerivAt.scomp (0 : ℝ) (by simpa using hd : HasDerivAt γ v (t₀ + (0 : ℝ) * μ))
      (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const μ).const_add t₀)
  refine ge_of_tendsto ((by simpa [g, zero_add] using hg_deriv.tendsto_slope_zero_right :
      Tendsto (fun t : ℝ ↦ t⁻¹ • (g t - γ t₀)) (𝓝[>] 0) (𝓝 (μ • v))).const_add (γ t₀)).norm ?_
  have hev_norm : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖g t‖ = ‖γ t₀‖ :=
    eventually_nhdsWithin_of_eventually_nhds
      (((by fun_prop : Continuous fun t : ℝ ↦ t₀ + t * μ).tendsto' 0 t₀ (by ring)).eventually hnorm)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one), hev_norm] with t (ht0 : 0 < t) ht1 hgt
  have htri : ‖g t‖ ≤ (1 - t) * ‖γ t₀‖ + t * ‖γ t₀ + t⁻¹ • (g t - γ t₀)‖ :=
    (congrArg norm (by rw [smul_add, smul_inv_smul₀ ht0.ne', sub_smul, one_smul]; abel)).trans_le
      (norm_nonneg_comb_le (by linarith) ht0.le)
  rw [hgt] at htri
  exact le_of_mul_le_mul_left (by linarith : t * ‖γ t₀‖ ≤ t * ‖γ t₀ + t⁻¹ • (g t - γ t₀)‖) ht0

/-- Global corollary of `isBirkhoffOrthogonal_of_hasDerivAt_sphere` for a curve of constant norm
`∀ t, ‖γ t‖ = r`. -/
theorem isBirkhoffOrthogonal_of_hasDerivAt_norm_eq {γ : ℝ → E} {v : E} {t₀ r : ℝ}
    (hd : HasDerivAt γ v t₀) (hnorm : ∀ t : ℝ, ‖γ t‖ = r) :
    IsBirkhoffOrthogonal ℝ (γ t₀) v :=
  isBirkhoffOrthogonal_of_hasDerivAt_sphere hd
    (Eventually.of_forall fun t ↦ (hnorm t).trans (hnorm t₀).symm)
end SphereTangent

/-! ### James (1945) and Alonso--Martini--Wu (2012) inner-product characterizations -/

section SeminormedJames
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Existence of isosceles directional projections**: for any `x, y` in a real seminormed space
`E`, there exists `a : ℝ` such that `IsIsoscelesOrthogonal x (a • x + y)`. -/
theorem exists_isIsoscelesOrthogonal_add_smul (x y : E) :
    ∃ a : ℝ, IsIsoscelesOrthogonal x (a • x + y) := by
  obtain ⟨a₀, ha₀⟩ := exists_add_smul_isBirkhoffOrthogonal x y
  let φ : ℝ → ℝ := fun a ↦ ‖x + (a • x + y)‖ - ‖x - (a • x + y)‖
  have hlo : φ (a₀ - 1) ≤ 0 := by
    have hmin := isBirkhoffOrthogonal_def.mp ha₀ (-2)
    dsimp [φ]; rw [show x + ((a₀ - 1) • x + y) = a₀ • x + y by module,
      show x - ((a₀ - 1) • x + y) = -((a₀ • x + y) + (-2 : ℝ) • x) by module, norm_neg]; linarith
  have hhi : 0 ≤ φ (a₀ + 1) := by
    have hmin := isBirkhoffOrthogonal_def.mp ha₀ 2
    dsimp [φ]; rw [show x + ((a₀ + 1) • x + y) = (a₀ • x + y) + (2 : ℝ) • x by module,
      show x - ((a₀ + 1) • x + y) = -(a₀ • x + y) by module, norm_neg]; linarith
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc (by linarith : a₀ - 1 ≤ a₀ + 1)
    (by fun_prop : Continuous φ).continuousOn ⟨hlo, hhi⟩
  exact ⟨a, isIsoscelesOrthogonal_def.mpr (sub_eq_zero.mp ha)⟩

private lemma isBirkhoffOrthogonal_add_sub_of_norm_eq
    (h : ∀ u ∈ Metric.sphere (0 : E) 1, ∀ v ∈ Metric.sphere (0 : E) 1,
      IsBirkhoffOrthogonal ℝ (u + v) (u - v)) {x y : E} (hxy : ‖x‖ = ‖y‖) :
    IsBirkhoffOrthogonal ℝ (x + y) (x - y) := by
  rcases eq_or_ne ‖x‖ 0 with hx | hx
  · exact isBirkhoffOrthogonal_of_norm_eq_zero (by rw [norm_add_eq_of_norm_eq_zero hx, ← hxy, hx]) _
  · have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_one hx)
    have hv : ‖x‖⁻¹ • y ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, hxy]; exact norm_inv_smul_eq_one (hxy ▸ hx)
    have huv := (h _ hu _ hv).smul ‖x‖ ‖x‖
    rwa [← smul_add, ← smul_sub, smul_inv_smul₀ hx, smul_inv_smul₀ hx] at huv

private lemma forall_isIsosceles_imp_birkhoff_iff_sphere_add_sub :
    (∀ x y : E, IsIsoscelesOrthogonal x y → IsBirkhoffOrthogonal ℝ x y) ↔
      (∀ u ∈ Metric.sphere (0 : E) 1, ∀ v ∈ Metric.sphere (0 : E) 1,
        IsBirkhoffOrthogonal ℝ (u + v) (u - v)) := by
  refine ⟨fun h u hu v hv ↦ h (u + v) (u - v) ?_, fun h x y hxy ↦ ?_⟩
  · rw [isIsoscelesOrthogonal_def, show u + v + (u - v) = (2 : ℝ) • u by module,
      show u + v - (u - v) = (2 : ℝ) • v by module, norm_smul, norm_smul,
      mem_sphere_zero_iff_norm.mp hu, mem_sphere_zero_iff_norm.mp hv]
  · have hadd := isBirkhoffOrthogonal_add_sub_of_norm_eq h (isIsoscelesOrthogonal_def.mp hxy)
    rwa [show x + y + (x - y) = (2 : ℝ) • x by module,
      show x + y - (x - y) = (2 : ℝ) • y by module,
      isBirkhoffOrthogonal_smul_left_iff two_ne_zero,
      isBirkhoffOrthogonal_smul_right_iff two_ne_zero] at hadd

private lemma isSmoothNorm_of_sphere_add_sub
    (h : ∀ u ∈ Metric.sphere (0 : E) 1, ∀ v ∈ Metric.sphere (0 : E) 1,
      IsBirkhoffOrthogonal ℝ (u + v) (u - v)) : IsSmoothNorm E := by
  have heven {u w : E} (hu : ‖u‖ = 1) (hneg : normTangentNeg u w < 0)
      (hpos : 0 < normTangentPos u w) (t : ℝ) (ht : 0 < t) : ‖u + t • w‖ = ‖u - t • w‖ := by
    have hw_pos : 0 < ‖w‖ := hpos.trans_le (normTangentPos_le_norm u w)
    have hgt1 (r : ℝ) (hr : r ≠ 0) : 1 < ‖u + r • w‖ := by
      rcases lt_or_gt_of_ne hr with hr | hr
      · have hle := div_le_normTangentNeg u w (neg_pos.mpr hr)
        rw [hu, neg_smul, sub_neg_eq_add] at hle
        linarith [(div_lt_iff₀ (neg_pos.mpr hr)).mp (hle.trans_lt hneg)]
      · have hle := normTangentPos_le_div u w hr; rw [hu] at hle
        linarith [(lt_div_iff₀ hr).mp (hpos.trans_le hle)]
    let R := (‖u + t • w‖ + 1) / ‖w‖; have hR_pos : 0 < R := by positivity
    obtain ⟨s, ⟨hs0, _⟩, hs_eq⟩ := intermediate_value_Icc hR_pos.le
      (by fun_prop : Continuous fun s : ℝ ↦ ‖u - s • w‖).continuousOn
      ⟨by simpa [hu] using (hgt1 t ht.ne').le, by
        have htri : ‖R • w‖ ≤ ‖u‖ + ‖u - R • w‖ := by
          simpa [sub_sub_cancel] using norm_sub_le u (u - R • w)
        rw [norm_smul, Real.norm_of_nonneg hR_pos.le, hu] at htri
        linarith [div_mul_cancel₀ (‖u + t • w‖ + 1) hw_pos.ne']⟩
    have hs_pos : 0 < s := hs0.lt_of_ne' fun h0 ↦ by
      subst h0; simp only [zero_smul, sub_zero, hu] at hs_eq; linarith [hgt1 t ht.ne']
    have horth := isBirkhoffOrthogonal_add_sub_of_norm_eq h hs_eq.symm
    rw [show (u + t • w) + (u - s • w) = (2 : ℝ) • (u + ((t - s) / 2) • w) by module,
      show (u + t • w) - (u - s • w) = (t + s) • w by module,
      isBirkhoffOrthogonal_smul_left_iff two_ne_zero,
      isBirkhoffOrthogonal_smul_right_iff (add_pos ht hs_pos).ne'] at horth
    have hle1 : ‖u + ((t - s) / 2) • w‖ ≤ 1 := by
      simpa [show u + ((t - s) / 2) • w + (-((t - s) / 2)) • w = u by module, hu] using
        isBirkhoffOrthogonal_def.mp horth (-((t - s) / 2))
    have hst : s = t := by_contra fun hne ↦
      not_lt.mpr hle1 (hgt1 ((t - s) / 2) fun h0 ↦ hne (by linarith))
    simpa [hst] using hs_eq.symm
  rw [isSmoothNorm_iff]; intro x
  rcases eq_or_ne ‖x‖ 0 with hx | hx
  · intro f₁ hf₁ f₂ hf₂; ext w
    have hz (f : StrongDual ℝ E) (hf : f ∈ TauCeti.dualitySet ℝ x) : f w = 0 :=
      norm_le_zero_iff.mp (by simpa [(TauCeti.mem_dualitySet_iff.mp hf).2, hx] using f.le_opNorm w)
    rw [hz f₁ hf₁, hz f₂ hf₂]
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    rw [dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos hx_pos]; intro y
    let u : E := ‖x‖⁻¹ • x; have hu : ‖u‖ = 1 := norm_inv_smul_eq_one hx
    by_contra hne
    have hlt : normTangentNeg u y < normTangentPos u y := by
      rw [normTangentNeg_eq_neg_normTangentPos_neg,
        normTangentPos_smul_left_of_pos x (-y) (inv_pos.mpr hx_pos),
        ← normTangentNeg_eq_neg_normTangentPos_neg,
        normTangentPos_smul_left_of_pos x y (inv_pos.mpr hx_pos)]
      exact lt_of_le_of_ne (normTangentNeg_le_normTangentPos x y) hne
    let δ := (normTangentPos u y - normTangentNeg u y) / 2
    let w : E := (-(normTangentPos u y + normTangentNeg u y) / 2 + δ / 2) • u + y
    have hw_pos : normTangentPos u w = 3 / 2 * δ := by
      rw [normTangentPos_add_smul_self, hu, mul_one]; dsimp [δ]; ring
    have hw_neg : normTangentNeg u w = -(1 / 2) * δ := by
      rw [normTangentNeg_add_smul_self, hu, mul_one]; dsimp [δ]; ring
    have hlim_eq : normTangentPos u w = -normTangentNeg u w :=
      tendsto_nhds_unique (tendsto_norm_sub_div_nhdsGT_zero u w)
        ((tendsto_norm_sub_norm_sub_div_nhdsGT_zero u w).neg.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          rw [heven hu (by dsimp [δ] at *; linarith) (by dsimp [δ] at *; linarith) t ht]; ring))
    dsimp [δ] at *; linarith

private lemma forall_isBirkhoff_imp_isosceles_of_sphere_add_sub
    (h : ∀ u ∈ Metric.sphere (0 : E) 1, ∀ v ∈ Metric.sphere (0 : E) 1,
      IsBirkhoffOrthogonal ℝ (u + v) (u - v)) :
    ∀ x y : E, IsBirkhoffOrthogonal ℝ x y → IsIsoscelesOrthogonal x y := by
  have : IsSmoothNorm E := isSmoothNorm_of_sphere_add_sub h
  have hIB := forall_isIsosceles_imp_birkhoff_iff_sphere_add_sub.mpr h
  intro x y hxy
  rcases eq_or_ne ‖x‖ 0 with hx | hx
  · rw [isIsoscelesOrthogonal_def, norm_add_eq_of_norm_eq_zero hx, norm_sub_eq_of_norm_eq_zero hx]
  · obtain ⟨a, ha⟩ := exists_isIsoscelesOrthogonal_add_smul x y
    have h3 : IsBirkhoffOrthogonal ℝ x (a • x) := by
      simpa [add_sub_cancel_right] using
        (hIB x (a • x + y) ha).add_right (isBirkhoffOrthogonal_neg_right.mpr hxy)
    have ha0 : a = 0 := by_contra fun hne ↦
      hx (by rwa [isBirkhoffOrthogonal_smul_right_iff hne, isBirkhoffOrthogonal_self_iff] at h3)
    simpa [ha0] using ha

private lemma forall_isIsosceles_imp_roberts_of_birkhoff_imp_isosceles
    (h : ∀ x y : E, IsBirkhoffOrthogonal ℝ x y → IsIsoscelesOrthogonal x y) :
    ∀ x y : E, IsIsoscelesOrthogonal x y → IsRobertsOrthogonal ℝ x y := by
  have hBR (x y : E) (hxy : IsBirkhoffOrthogonal ℝ x y) : IsRobertsOrthogonal ℝ x y :=
    isRobertsOrthogonal_def.mpr fun c ↦
      isIsoscelesOrthogonal_def.mp (h x (c • y) (hxy.smul_right c))
  suffices hpos : ∀ x y : E, IsIsoscelesOrthogonal x y →
      ∀ a : ℝ, 0 ≤ a → IsBirkhoffOrthogonal ℝ x (a • x + y) → IsBirkhoffOrthogonal ℝ x y by
    refine fun x y hxy ↦ hBR x y ?_
    obtain ⟨a, ha⟩ := exists_isBirkhoffOrthogonal_add_smul (𝕜 := ℝ) x y
    rcases le_or_gt 0 a with ha0 | ha0
    · exact hpos x y hxy a ha0 ha
    · exact isBirkhoffOrthogonal_neg_left.mp (hpos (-x) y (by
        rw [isIsoscelesOrthogonal_def, show -x + y = -(x - y) by abel,
          show -x - y = -(x + y) by abel, norm_neg, norm_neg]
        exact (isIsoscelesOrthogonal_def.mp hxy).symm) (-a) (by linarith)
        (by rwa [isBirkhoffOrthogonal_neg_left, neg_smul_neg]))
  intro x y hxy a ha0 ha
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simpa using ha
  · have hrob : IsRobertsOrthogonal ℝ (a • x + y) x := (hBR x (a • x + y) ha).symm
    let g : ℝ → ℝ := fun t ↦ ‖(a + t) • x + y‖
    have hg_even (t : ℝ) : g (-t) = g t := by
      have h1 := isRobertsOrthogonal_def.mp hrob t
      rw [show a • x + y + t • x = (a + t) • x + y by module,
        show a • x + y - t • x = (a + (-t)) • x + y by module] at h1; exact h1.symm
    have hg_min (t : ℝ) : g 0 ≤ g t := by
      simpa [g, show a • x + y + t • x = (a + t) • x + y by module] using
        isBirkhoffOrthogonal_def.mp hrob.isBirkhoffOrthogonal t
    have hg_conv {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
        g (α * (1 + a)) ≤ (1 - α) * g 0 + α * g (1 + a) := by
      dsimp only [g]; rw [show (a + α * (1 + a)) • x + y =
        (1 - α) • ((a + 0) • x + y) + α • ((a + (1 + a)) • x + y) by module]
      exact norm_nonneg_comb_le (sub_nonneg.mpr hα1) hα0
    have h1a_eq : g |1 - a| = g (1 + a) := by
      have h3 : g (1 - a) = g (1 + a) := by
        rw [show g (1 - a) = ‖x + y‖ by dsimp [g]; rw [show (a + (1 - a)) • x + y = x + y by
              module], isIsoscelesOrthogonal_def.mp hxy, ← hg_even]
        dsimp [g]; rw [show (a + -(1 + a)) • x + y = -(x - y) by module, norm_neg]
      rcases le_total 0 (1 - a) with hle | hle
      · rwa [abs_of_nonneg hle]
      · rw [abs_of_nonpos hle, hg_even, h3]
    have hconv1 := hg_conv (α := |1 - a| / (1 + a)) (div_nonneg (abs_nonneg _) (by linarith))
      ((div_le_one (by linarith)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩))
    rw [div_mul_cancel₀ _ (by linarith), h1a_eq] at hconv1
    have hlt1 : |1 - a| / (1 + a) < 1 :=
      (div_lt_one (by linarith)).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hconv2 := hg_conv (α := a / (1 + a)) (div_nonneg ha_pos.le (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith))
    rw [div_mul_cancel₀ _ (by linarith)] at hconv2
    have hga_le : g a ≤ g 0 := by
      have : g (1 + a) ≤ g 0 := by nlinarith
      nlinarith [div_nonneg ha_pos.le (by linarith : (0 : ℝ) ≤ 1 + a)]
    have hyx : IsBirkhoffOrthogonal ℝ y x := isBirkhoffOrthogonal_def.mpr fun c ↦ by
      rw [show ‖y‖ = g (-a) by simp [g], hg_even]
      exact (hga_le.trans (hg_min (c - a))).trans_eq (by
        dsimp [g]; rw [show (a + (c - a)) • x + y = y + c • x by module])
    exact (hBR y x hyx).symm.isBirkhoffOrthogonal

private lemma norm_add_smul_sq_of_roberts
    (hR : ∀ x y : E, IsIsoscelesOrthogonal x y → IsRobertsOrthogonal ℝ x y)
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : IsRobertsOrthogonal ℝ x y) :
    ∀ a b : ℝ, ‖a • x + b • y‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hsymm_lin {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (α β : ℝ) :
      ‖α • u + β • v‖ = ‖β • u + α • v‖ := by
    have hrob := hR (u + v) (u - v) (by
      rw [isIsoscelesOrthogonal_def, show u + v + (u - v) = (2 : ℝ) • u by module,
        show u + v - (u - v) = (2 : ℝ) • v by module, norm_smul, norm_smul, hu, hv])
    rcases eq_or_ne (α + β) 0 with h0 | hne
    · rw [show β = -α by linarith, show α • u + (-α) • v = -((-α) • u + α • v) by module, norm_neg]
    · have hm : (α + β) / 2 * ((α - β) / (α + β)) = (α - β) / 2 := by field_simp [hne]
      rw [← show ((α + β) / 2) • ((u + v) + ((α - β) / (α + β)) • (u - v)) = α • u + β • v by
          rw [smul_add, smul_smul, hm]; module,
        ← show ((α + β) / 2) • ((u + v) - ((α - β) / (α + β)) • (u - v)) = β • u + α • v by
          rw [smul_sub, smul_smul, hm]; module,
        norm_smul, norm_smul, isRobertsOrthogonal_def.mp hrob ((α - β) / (α + β))]
  let N : ℝ → ℝ → ℝ := fun a b ↦ ‖a • x + b • y‖
  have hN_comm (a b : ℝ) : N a b = N b a := hsymm_lin hx hy a b
  have hN_neg_right (a b : ℝ) : N a (-b) = N a b := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp [N, neg_smul]
    · dsimp [N]
      rw [← show a • (x + (b / a) • y) = a • x + b • y by
          rw [smul_add, smul_smul, mul_div_cancel₀ _ ha],
        ← show a • (x - (b / a) • y) = a • x + (-b) • y by
          rw [smul_sub, smul_smul, mul_div_cancel₀ _ ha, sub_eq_add_neg, neg_smul],
        norm_smul, norm_smul, isRobertsOrthogonal_def.mp hxy (b / a)]
  have hN_abs (a b : ℝ) : N a b = N |a| |b| := by
    have hnl (u v) : N (-u) v = N u v := by rw [hN_comm, hN_neg_right, hN_comm]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp [abs_of_nonneg, abs_of_nonpos, ha, hb, hN_neg_right, hnl]
  have hN_ge_left (a b : ℝ) : |a| ≤ N a b := by
    simpa [N, norm_smul, Real.norm_eq_abs, hx] using
      isBirkhoffOrthogonal_def.mp (hxy.isBirkhoffOrthogonal.smul_left a) b
  have hN_key {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : N ((N a b ^ 2 - a ^ 2) / b) a = N b a := by
    set r := N a b
    have hr_pos : 0 < r := ha.trans_le (by simpa [abs_of_pos ha] using hN_ge_left a b)
    let q : E := r⁻¹ • (a • x + b • y)
    have heq := hsymm_lin hx (norm_inv_smul_eq_one hr_pos.ne' : ‖q‖ = 1) (-a) r
    rw [show (-a) • x + r • q = b • y by dsimp [q]; rw [smul_inv_smul₀ hr_pos.ne']; module,
      show r • x + (-a) • q = (b / r) • (((r ^ 2 - a ^ 2) / b) • x + (-a) • y) by
        dsimp [q]; rw [smul_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          ← add_assoc, ← add_smul]
        refine congrArg₂ (· + ·) (congrArg (· • x) ?_) (congrArg (· • y) ?_)
        · field_simp [hr_pos.ne', hb.ne']; ring
        · field_simp [hr_pos.ne', hb.ne'],
      norm_smul, Real.norm_of_nonneg hb.le, hy, mul_one, norm_smul,
      Real.norm_of_nonneg (div_nonneg hb.le hr_pos.le)] at heq
    have h2 : r / b * b = r / b * (b / r * N ((r ^ 2 - a ^ 2) / b) (-a)) :=
      congrArg (fun z : ℝ ↦ r / b * z) heq
    rw [← mul_assoc, show r / b * (b / r) = 1 by field_simp [hr_pos.ne', hb.ne'], one_mul,
      div_mul_cancel₀ _ hb.ne', hN_neg_right] at h2
    rw [← h2, hN_comm]
  have hN_ne_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : N a b ^ 2 = a ^ 2 + b ^ 2 := by
    have htrich {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : N u v ^ 2 = u ^ 2 + v ^ 2 ∨ N u v = u := by
      set r := N u v; have hru : u ≤ r := by simpa [abs_of_pos hu] using hN_ge_left u v
      by_cases heq : (r ^ 2 - u ^ 2) / v = v
      · left; linarith [(div_eq_iff hv.ne').mp heq]
      · right; have hstep {m M : ℝ} (hm0 : 0 ≤ m) (hmM : m < M) (hNm : N m u = r)
            (hNM : N M u = r) : r = u := by
          have hM_pos : 0 < M := hm0.trans_lt hmM
          let t := m / M; have ht0 : 0 ≤ t := div_nonneg hm0 hM_pos.le
          have ht1 : t < 1 := (div_lt_one hM_pos).mpr hmM
          have htri : r ≤ (1 - t) * u + t * r := by
            calc r = ‖(1 - t) • (u • y) + t • (M • x + u • y)‖ := hNm.symm.trans (congrArg norm (by
                  rw [smul_add, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hM_pos.ne']
                  module))
              _ ≤ (1 - t) * ‖u • y‖ + t * ‖M • x + u • y‖ := norm_nonneg_comb_le (by linarith) ht0
              _ = (1 - t) * u + t * r := by
                rw [norm_smul, Real.norm_of_nonneg hu.le, hy, mul_one]
                exact congrArg (fun z ↦ (1 - t) * u + t * z) hNM
          nlinarith
        rcases lt_or_gt_of_ne heq with hlt | hlt
        · exact hstep (div_nonneg (by nlinarith) hv.le) hlt
            ((hN_key hu hv).trans (hN_comm v u)) (hN_comm v u)
        · exact hstep hv.le hlt (hN_comm v u) ((hN_key hu hv).trans (hN_comm v u))
    rcases htrich ha hb with hsq | hra
    · exact hsq
    · rcases htrich hb ha with hsq | hrb
      · rw [hN_comm] at hsq; linarith
      · rw [hN_comm] at hrb; exact absurd (hra.symm.trans hrb) hab
  intro a b
  rw [show ‖a • x + b • y‖ = N a b from rfl, hN_abs, ← sq_abs a, ← sq_abs b]
  set p := |a|; set q := |b|
  have hp : 0 ≤ p := abs_nonneg a; have hq : 0 ≤ q := abs_nonneg b
  rcases eq_or_lt_of_le hp with hp0 | hp_pos
  · simp [N, ← hp0, norm_smul, hy]
  · rcases eq_or_lt_of_le hq with hq0 | hq_pos
    · simp [N, ← hq0, norm_smul, hx]
    · rcases eq_or_ne p q with hpq | hne
      · rw [← hpq]
        have htend : Tendsto (fun n : ℕ ↦ p + (1 : ℝ) / (n + 1)) atTop (𝓝 p) := by
          simpa using (tendsto_const_nhds (x := p)).add tendsto_one_div_add_atTop_nhds_zero_nat
        exact tendsto_nhds_unique
          (((by dsimp [N]; fun_prop : Continuous fun t : ℝ ↦ N p t ^ 2).tendsto p).comp htend)
          ((((by fun_prop : Continuous fun t : ℝ ↦ p ^ 2 + t ^ 2).tendsto p).comp htend).congr
            fun n ↦ (hN_ne_eq hp_pos (by positivity)
              (ne_of_lt (lt_add_of_pos_right p (by positivity)))).symm)
      · exact hN_ne_eq hp_pos hq_pos hne

private lemma parallelogram_law_of_roberts
    (hR : ∀ x y : E, IsIsoscelesOrthogonal x y → IsRobertsOrthogonal ℝ x y) :
    ∀ u v : E, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := fun u v ↦ by
  rcases eq_or_ne ‖u‖ 0 with hu | hu
  · rw [hu, norm_add_eq_of_norm_eq_zero hu, norm_sub_eq_of_norm_eq_zero hu]; ring
  · let x : E := ‖u‖⁻¹ • u; have hx : ‖x‖ = 1 := norm_inv_smul_eq_one hu
    have hu_eq : u = ‖u‖ • x := by dsimp [x]; rw [smul_inv_smul₀ hu]
    obtain ⟨c, hc⟩ := exists_isIsoscelesOrthogonal_add_smul x v
    have hrob : IsRobertsOrthogonal ℝ x (c • x + v) := hR x (c • x + v) hc
    set w := c • x + v; have hv_eq : v = (-c) • x + w := by dsimp [w]; module
    rcases eq_or_ne ‖w‖ 0 with hw | hw
    · have hadd (z : E) : ‖z + w‖ = ‖z‖ := by rw [add_comm, norm_add_eq_of_norm_eq_zero hw]
      have hsub (z : E) : ‖z - w‖ = ‖z‖ := by rw [norm_sub_rev, norm_sub_eq_of_norm_eq_zero hw]
      have hsc (a : ℝ) : ‖a • x‖ = |a| := by rw [norm_smul, Real.norm_eq_abs, hx, mul_one]
      rw [show u + v = (‖u‖ - c) • x + w by nth_rw 1 [hu_eq, hv_eq]; module,
        show u - v = (‖u‖ + c) • x - w by nth_rw 1 [hu_eq, hv_eq]; module,
        show ‖v‖ = ‖(-c) • x + w‖ by rw [← hv_eq], hadd, hsub, hadd, hsc, hsc, hsc,
        sq_abs, sq_abs, sq_abs]; ring
    · let y : E := ‖w‖⁻¹ • w
      have hxy : IsRobertsOrthogonal ℝ x y := isRobertsOrthogonal_def.mpr fun t ↦ by
        simpa [y, smul_smul] using isRobertsOrthogonal_def.mp hrob (t * ‖w‖⁻¹)
      have hpyth := norm_add_smul_sq_of_roberts hR hx (norm_inv_smul_eq_one hw) hxy
      have hw_eq : w = ‖w‖ • y := by dsimp [y]; rw [smul_inv_smul₀ hw]
      have h1 : ‖v‖ ^ 2 = (-c) ^ 2 + ‖w‖ ^ 2 := by
        rw [show v = (-c) • x + ‖w‖ • y by nth_rw 1 [hv_eq, hw_eq]]; exact hpyth (-c) ‖w‖
      have h2 : ‖u + v‖ ^ 2 = (‖u‖ - c) ^ 2 + ‖w‖ ^ 2 := by
        rw [show u + v = (‖u‖ - c) • x + ‖w‖ • y by nth_rw 1 [hu_eq, hv_eq, hw_eq]; module]
        exact hpyth (‖u‖ - c) ‖w‖
      have h3 : ‖u - v‖ ^ 2 = (‖u‖ + c) ^ 2 + (-‖w‖) ^ 2 := by
        rw [show u - v = (‖u‖ + c) • x + (-‖w‖) • y by nth_rw 1 [hu_eq, hv_eq, hw_eq]; module]
        exact hpyth (‖u‖ + c) (-‖w‖)
      linarith

/-- **James (1945) / Alonso--Martini--Wu (2012) parallelogram law**: if `(u + v) ⊥_BJ (u - v)` for
all `u, v ∈ Metric.sphere 0 1`, then the norm satisfies the parallelogram identity. -/
theorem parallelogram_law_of_forall_sphere_isBirkhoffOrthogonal_add_sub
    (h : ∀ u ∈ Metric.sphere (0 : E) 1, ∀ v ∈ Metric.sphere (0 : E) 1,
      IsBirkhoffOrthogonal ℝ (u + v) (u - v)) :
    ∀ x y : E, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  parallelogram_law_of_roberts (forall_isIsosceles_imp_roberts_of_birkhoff_imp_isosceles
    (forall_isBirkhoff_imp_isosceles_of_sphere_add_sub h))
end SeminormedJames

section NormedJames
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Construct a real `InnerProductSpace ℝ E` from unit-sphere `(u + v) ⊥_BJ (u - v)`. -/
@[instance_reducible] noncomputable def innerProductSpaceOfBirkhoffAddSub
    (h : ∀ u ∈ Metric.sphere (0 : E) 1, ∀ v ∈ Metric.sphere (0 : E) 1,
      IsBirkhoffOrthogonal ℝ (u + v) (u - v)) : InnerProductSpace ℝ E :=
  InnerProductSpace.ofNorm ℝ fun x y ↦ by
    simpa [sq] using parallelogram_law_of_forall_sphere_isBirkhoffOrthogonal_add_sub h x y

/-- Polarization identity for `innerProductSpaceOfBirkhoffAddSub`. -/
theorem innerProductSpaceOfBirkhoffAddSub_eq_inner
    (h : ∀ u ∈ Metric.sphere (0 : E) 1, ∀ v ∈ Metric.sphere (0 : E) 1,
      IsBirkhoffOrthogonal ℝ (u + v) (u - v)) (x y : E) :
    @Inner.inner ℝ E (innerProductSpaceOfBirkhoffAddSub h).toInner x y =
      (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4 := by
  let inst : InnerProductSpace ℝ E := innerProductSpaceOfBirkhoffAddSub h
  have h1 := @norm_add_sq_real E _ inst x y
  have h2 := @norm_sub_sq_real E _ inst x y
  linarith

/-- Construct a real `InnerProductSpace ℝ E` from `IsIsoscelesOrthogonal → IsBirkhoffOrthogonal`. -/
@[instance_reducible] noncomputable def innerProductSpaceOfIsoscelesImpBirkhoff
    (h : ∀ x y : E, IsIsoscelesOrthogonal x y → IsBirkhoffOrthogonal ℝ x y) :
    InnerProductSpace ℝ E :=
  innerProductSpaceOfBirkhoffAddSub (forall_isIsosceles_imp_birkhoff_iff_sphere_add_sub.mp h)

/-- Polarization identity for `innerProductSpaceOfIsoscelesImpBirkhoff`. -/
theorem innerProductSpaceOfIsoscelesImpBirkhoff_eq_inner
    (h : ∀ x y : E, IsIsoscelesOrthogonal x y → IsBirkhoffOrthogonal ℝ x y) (x y : E) :
    @Inner.inner ℝ E (innerProductSpaceOfIsoscelesImpBirkhoff h).toInner x y =
      (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4 := by
  let inst : InnerProductSpace ℝ E := innerProductSpaceOfIsoscelesImpBirkhoff h
  have h1 := @norm_add_sq_real E _ inst x y
  have h2 := @norm_sub_sq_real E _ inst x y
  linarith

/-- Construct a real `InnerProductSpace ℝ E` from `IsBirkhoffOrthogonal → IsIsoscelesOrthogonal`. -/
@[instance_reducible] noncomputable def innerProductSpaceOfBirkhoffImpIsosceles
    (h : ∀ x y : E, IsBirkhoffOrthogonal ℝ x y → IsIsoscelesOrthogonal x y) :
    InnerProductSpace ℝ E :=
  InnerProductSpace.ofNorm ℝ fun x y ↦ by
    simpa [sq] using parallelogram_law_of_roberts
      (forall_isIsosceles_imp_roberts_of_birkhoff_imp_isosceles h) x y

/-- Polarization identity for `innerProductSpaceOfBirkhoffImpIsosceles`. -/
theorem innerProductSpaceOfBirkhoffImpIsosceles_eq_inner
    (h : ∀ x y : E, IsBirkhoffOrthogonal ℝ x y → IsIsoscelesOrthogonal x y) (x y : E) :
    @Inner.inner ℝ E (innerProductSpaceOfBirkhoffImpIsosceles h).toInner x y =
      (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4 := by
  let inst : InnerProductSpace ℝ E := innerProductSpaceOfBirkhoffImpIsosceles h
  have h1 := @norm_add_sq_real E _ inst x y
  have h2 := @norm_sub_sq_real E _ inst x y
  linarith
end NormedJames

/-- **James (1945) and Alonso--Martini--Wu (2012) TFAE characterization of real inner product
spaces**: compatibility with an inner product, the parallelogram law,
`IsIsoscelesOrthogonal → IsBirkhoffOrthogonal ℝ`, `IsBirkhoffOrthogonal ℝ → IsIsoscelesOrthogonal`,
and `∀ u v ∈ Metric.sphere 0 1, IsBirkhoffOrthogonal ℝ (u + v) (u - v)` are pairwise equivalent. -/
theorem james_innerProductSpace_tfae (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List.TFAE [
      Nonempty (InnerProductSpace ℝ E),
      ∀ x y : E, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2),
      ∀ x y : E, IsIsoscelesOrthogonal x y → IsBirkhoffOrthogonal ℝ x y,
      ∀ x y : E, IsBirkhoffOrthogonal ℝ x y → IsIsoscelesOrthogonal x y,
      ∀ u ∈ Metric.sphere (0 : E) 1, ∀ v ∈ Metric.sphere (0 : E) 1,
        IsBirkhoffOrthogonal ℝ (u + v) (u - v)] := by
  tfae_have 1 → 2 := fun ⟨inst⟩ x y ↦ by
    simpa [sq] using @parallelogram_law_with_norm_mul ℝ E _ _ inst x y
  tfae_have 2 → 1 := fun h ↦ ⟨InnerProductSpace.ofNorm ℝ fun x y ↦ by simpa [sq] using h x y⟩
  tfae_have 2 → 3 := fun h x y hxy ↦ by
    let : InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ fun a b ↦ by simpa [sq] using h a b
    exact isBirkhoffOrthogonal_iff_inner_eq_zero.mpr
      (isIsoscelesOrthogonal_iff_inner_eq_zero.mp hxy)
  tfae_have 3 → 5 := forall_isIsosceles_imp_birkhoff_iff_sphere_add_sub.mp
  tfae_have 5 → 4 := forall_isBirkhoff_imp_isosceles_of_sphere_add_sub
  tfae_have 4 → 1 := fun h ↦ ⟨innerProductSpaceOfBirkhoffImpIsosceles h⟩
  tfae_finish

/-! ### Birkhoff Thales circles and starlike domains -/

section GeneralThales
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Birkhoff Thales circle** (inflection curve) of `(K, L)` in a real seminormed space `E`,
consisting of all `P` such that `IsBirkhoffOrthogonal ℝ (P - K) (P - L)`. -/
def birkhoffThalesCircle (K L : E) : Set E := {P : E | IsBirkhoffOrthogonal ℝ (P - K) (P - L)}

theorem birkhoffThalesCircle_def (K L : E) :
    birkhoffThalesCircle K L = {P : E | IsBirkhoffOrthogonal ℝ (P - K) (P - L)} := by rfl

@[simp, grind =] theorem mem_birkhoffThalesCircle_iff {K L P : E} :
    P ∈ birkhoffThalesCircle K L ↔ IsBirkhoffOrthogonal ℝ (P - K) (P - L) := by rfl

theorem left_mem_birkhoffThalesCircle (K L : E) : K ∈ birkhoffThalesCircle K L := by simp

theorem right_mem_birkhoffThalesCircle (K L : E) : L ∈ birkhoffThalesCircle K L := by simp

/-- Every `P ∈ birkhoffThalesCircle K L` satisfies `‖P - K‖ ≤ ‖L - K‖`. -/
theorem norm_sub_le_of_mem_birkhoffThalesCircle {K L P : E} (hP : P ∈ birkhoffThalesCircle K L) :
    ‖P - K‖ ≤ ‖L - K‖ := by
  simpa [show P - K + (-1 : ℝ) • (P - L) = L - K by module] using
    isBirkhoffOrthogonal_def.mp hP (-1)

/-- The **Birkhoff Thales domain** radially bounded by `birkhoffThalesCircle K L` from `K`,
consisting of all `P` admitting `t ≥ 1` with `K + t • (P - K) ∈ birkhoffThalesCircle K L`. -/
def birkhoffThalesDomain (K L : E) : Set E :=
  {P : E | ∃ t : ℝ, 1 ≤ t ∧ K + t • (P - K) ∈ birkhoffThalesCircle K L}

theorem birkhoffThalesDomain_def (K L : E) :
    birkhoffThalesDomain K L =
      {P : E | ∃ t : ℝ, 1 ≤ t ∧ K + t • (P - K) ∈ birkhoffThalesCircle K L} := by rfl

@[simp, grind =] theorem mem_birkhoffThalesDomain_iff {K L P : E} :
    P ∈ birkhoffThalesDomain K L ↔
      ∃ t : ℝ, 1 ≤ t ∧ K + t • (P - K) ∈ birkhoffThalesCircle K L := by rfl

theorem left_mem_birkhoffThalesDomain (K L : E) : K ∈ birkhoffThalesDomain K L :=
  ⟨1, le_rfl, by simp⟩

theorem subset_birkhoffThalesDomain (K L : E) :
    birkhoffThalesCircle K L ⊆ birkhoffThalesDomain K L := fun _ hP ↦ ⟨1, le_rfl, by simpa using hP⟩

/-- `birkhoffThalesCircle K L` is closed in any real seminormed space. -/
theorem isClosed_birkhoffThalesCircle (K L : E) : IsClosed (birkhoffThalesCircle K L) := by
  rw [show birkhoffThalesCircle K L = ⋂ t : ℝ, {P : E | ‖P - K‖ ≤ ‖P - K + t • (P - L)‖} by
    ext P; simp [isBirkhoffOrthogonal_def]]
  exact isClosed_iInter fun t ↦ isClosed_le (by fun_prop) (by fun_prop)

/-- `birkhoffThalesCircle K L` is bounded, being contained in `Metric.closedBall K ‖L - K‖`. -/
theorem isBounded_birkhoffThalesCircle (K L : E) :
    Bornology.IsBounded (birkhoffThalesCircle K L) :=
  (isBounded_closedBall (x := K) (r := ‖L - K‖)).subset fun _ hP ↦ by
    rw [mem_closedBall, dist_eq_norm]; exact norm_sub_le_of_mem_birkhoffThalesCircle hP

/-- In any `ProperSpace`, `birkhoffThalesCircle K L` is compact. -/
theorem isCompact_birkhoffThalesCircle [ProperSpace E] (K L : E) :
    IsCompact (birkhoffThalesCircle K L) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_birkhoffThalesCircle K L)
    (isBounded_birkhoffThalesCircle K L)

/-- **Ray convexity of `birkhoffThalesCircle`**: without any smoothness assumption, the set of
positive parameters `t > 0` with `K + t • u ∈ birkhoffThalesCircle K L` is convex. -/
theorem birkhoffThalesCircle_convex_on_ray (K L u : E) :
    Convex ℝ {t : ℝ | 0 < t ∧ K + t • u ∈ birkhoffThalesCircle K L} := by
  intro t₁ ⟨ht₁, hmem₁⟩ t₂ ⟨ht₂, hmem₂⟩ a b ha hb hab
  simp only [smul_eq_mul, mem_ofPred_eq]
  have ht_pos : 0 < a * t₁ + b * t₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using ht₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos ht₁) (mul_nonneg hb ht₂.le)
  refine ⟨ht_pos, ?_⟩
  rw [mem_birkhoffThalesCircle_iff, add_sub_cancel_left]
  rcases eq_or_ne ‖u‖ 0 with hu | hu
  · exact isBirkhoffOrthogonal_of_norm_eq_zero (by rw [norm_smul, hu, mul_zero]) _
  · have extract {t : ℝ} (ht : 0 < t) (hmem : K + t • u ∈ birkhoffThalesCircle K L) :
        ∃ f : StrongDual ℝ E, f u = ‖u‖ ^ 2 ∧ ‖f‖ = ‖u‖ ∧ f (K - L) = -(t * ‖u‖ ^ 2) := by
      rw [mem_birkhoffThalesCircle_iff, add_sub_cancel_left,
        isBirkhoffOrthogonal_smul_left_iff ht.ne', isBirkhoffOrthogonal_iff_exists_dualitySet]
        at hmem
      obtain ⟨f, hf, hfy⟩ := hmem
      obtain ⟨hfu', hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
      have hfu : f u = ‖u‖ ^ 2 := by simpa using hfu'
      refine ⟨f, hfu, hfn, ?_⟩
      rw [show K + t • u - L = t • u + (K - L) by abel, map_add, map_smul, smul_eq_mul, hfu] at hfy
      linarith
    obtain ⟨f₁, h1u, h1n, h1KL⟩ := extract ht₁ hmem₁
    obtain ⟨f₂, h2u, h2n, h2KL⟩ := extract ht₂ hmem₂
    let f : StrongDual ℝ E := a • f₁ + b • f₂
    have hfu : f u = ‖u‖ ^ 2 := by simp [f, h1u, h2u, ← add_mul, hab]
    have hfn : ‖f‖ = ‖u‖ := le_antisymm
      ((norm_nonneg_comb_le ha hb).trans_eq (by rw [h1n, h2n, ← add_mul, hab, one_mul]))
      (le_of_mul_le_mul_right (calc ‖u‖ * ‖u‖ = f u := by rw [hfu, sq]
        _ ≤ ‖f u‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖u‖ := f.le_opNorm u) (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)))
    rw [isBirkhoffOrthogonal_smul_left_iff ht_pos.ne', isBirkhoffOrthogonal_iff_exists_dualitySet]
    refine ⟨f, TauCeti.mem_dualitySet_iff.mpr ⟨by simpa using hfu, hfn⟩, ?_⟩
    rw [show K + (a * t₁ + b * t₂) • u - L = (a * t₁ + b * t₂) • u + (K - L) by abel,
      map_add, map_smul, smul_eq_mul, hfu]
    simp only [f, add_apply, smul_apply, smul_eq_mul, h1KL, h2KL]; ring

/-- On a smooth real seminormed space, a positive ray `K + t • u` (`t > 0`, `‖u‖ ≠ 0`) meets
`birkhoffThalesCircle K L` at the unique parameter
`t = lumerSemiInnerProduct (L - K) u / ‖u‖ ^ 2`. -/
theorem ray_mem_birkhoffThalesCircle_iff_of_isSmoothNorm [IsSmoothNorm E]
    (K L : E) {u : E} (hu : ‖u‖ ≠ 0) {t : ℝ} (ht : 0 < t) :
    K + t • u ∈ birkhoffThalesCircle K L ↔ t = lumerSemiInnerProduct (L - K) u / ‖u‖ ^ 2 := by
  rw [mem_birkhoffThalesCircle_iff, add_sub_cancel_left,
    isBirkhoffOrthogonal_smul_left_iff ht.ne',
    isBirkhoffOrthogonal_iff_lumerSemiInnerProduct_eq_zero,
    show K + t • u - L = t • u - (L - K) by abel, lumerSemiInnerProduct_sub_left,
    lumerSemiInnerProduct_smul_left, lumerSemiInnerProduct_self, sub_eq_zero,
    eq_div_iff (pow_ne_zero 2 hu)]

/-- `birkhoffThalesDomain K L` is star-convex at `K` in any real seminormed space. -/
theorem starConvex_birkhoffThalesDomain (K L : E) :
    StarConvex ℝ K (birkhoffThalesDomain K L) := by
  intro P hP a b ha hb hab
  rw [show a • K + b • P = K + b • (P - K) by rw [show a = 1 - b by linarith]; module,
    mem_birkhoffThalesDomain_iff]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · exact ⟨1, le_rfl, by simp⟩
  · obtain ⟨t, ht1, ht_mem⟩ := mem_birkhoffThalesDomain_iff.mp hP
    refine ⟨t / b, (one_le_div hb_pos).mpr ((by linarith : b ≤ 1).trans ht1), ?_⟩
    rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hb_pos.ne']

/-- In any real inner product space, `birkhoffThalesCircle K L` is the metric sphere centered at
the midpoint `(2⁻¹ : ℝ) • (K + L)` with radius `2⁻¹ * ‖L - K‖`. -/
theorem birkhoffThalesCircle_eq_sphere {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] (K L : F) :
    birkhoffThalesCircle K L = Metric.sphere ((2⁻¹ : ℝ) • (K + L)) (2⁻¹ * ‖L - K‖) := by
  let c : F := (2⁻¹ : ℝ) • (K + L); let d : F := (2⁻¹ : ℝ) • (L - K); ext P
  rw [mem_birkhoffThalesCircle_iff, isBirkhoffOrthogonal_iff_inner_eq_zero, mem_sphere_iff_norm,
    show P - K = (P - c) + d by dsimp [c, d]; module,
    show P - L = (P - c) - d by dsimp [c, d]; module,
    inner_sub_right, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm d (P - c),
    show ‖P - c‖ ^ 2 + ⟪d, P - c⟫_ℝ - (⟪d, P - c⟫_ℝ + ‖d‖ ^ 2) = ‖P - c‖ ^ 2 - ‖d‖ ^ 2 by ring,
    sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    show ‖d‖ = 2⁻¹ * ‖L - K‖ by dsimp [d]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]]
end GeneralThales

section SphericalThalesCharacterization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isSmoothNorm_of_birkhoffThalesCircle_eq_sphere
    (h : ∀ K L : E, K ≠ L → ∃ (c : E) (r : ℝ), birkhoffThalesCircle K L = Metric.sphere c r) :
    IsSmoothNorm E := by
  rw [isSmoothNorm_iff]; intro x f₁ hf₁ f₂ hf₂
  rcases eq_or_ne x 0 with rfl | hx
  · rw [TauCeti.dualitySet_zero] at hf₁ hf₂; exact hf₁.trans hf₂.symm
  · have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let u : E := ‖x‖⁻¹ • x; have hu : ‖u‖ = 1 := norm_inv_smul_eq_one hx_ne
    let g₁ : StrongDual ℝ E := ‖x‖⁻¹ • f₁; let g₂ : StrongDual ℝ E := ‖x‖⁻¹ • f₂
    have hg₁ : g₁ ∈ TauCeti.dualitySet ℝ u := by
      simpa [g₁, u] using TauCeti.star_smul_mem_dualitySet hf₁ ‖x‖⁻¹
    have hg₂ : g₂ ∈ TauCeti.dualitySet ℝ u := by
      simpa [g₂, u] using TauCeti.star_smul_mem_dualitySet hf₂ ‖x‖⁻¹
    suffices hgeq : g₁ = g₂ by
      simpa [g₁, g₂, smul_inv_smul₀ hx_ne] using congrArg (fun φ : StrongDual ℝ E ↦ ‖x‖ • φ) hgeq
    by_contra hne
    obtain ⟨w, hfw⟩ : ∃ w : E, g₁ w ≠ g₂ w := by
      by_contra hall; push Not at hall; exact hne (ContinuousLinearMap.ext hall)
    let v : E := (g₂ w - g₁ w)⁻¹ • w
    have hdiff1 : g₂ v - g₁ v = 1 := by
      simp only [v, map_smul, smul_eq_mul]
      rw [← mul_sub, inv_mul_cancel₀ (sub_ne_zero.mpr hfw.symm)]
    let C := 2 * ‖v‖ + 2; let z : E := v + C • u
    have hgu_eq {g : StrongDual ℝ E} (hg : g ∈ TauCeti.dualitySet ℝ u) : g u = 1 := by
      simpa [hu] using (TauCeti.mem_dualitySet_iff.mp hg).1
    have hgz_eq {g : StrongDual ℝ E} (hg : g ∈ TauCeti.dualitySet ℝ u) : g z = g v + C := by
      rw [show z = v + C • u from rfl, map_add, g.map_smul C u, smul_eq_mul, hgu_eq hg, mul_one]
    have hz_ge {g : StrongDual ℝ E} (hg : g ∈ TauCeti.dualitySet ℝ u) : 2 ≤ g z := by
      have habs : |g v| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs, (TauCeti.mem_dualitySet_iff.mp hg).2.trans hu] using g.le_opNorm v
      have hgz := hgz_eq hg; dsimp [C] at hgz; linarith [(abs_le.mp habs).1, norm_nonneg v]
    obtain ⟨c, r, hcirc⟩ := h 0 z fun h0 ↦ by
      have h2 := hz_ge hg₁; rw [← h0, map_zero] at h2; linarith
    let t₁ := g₁ z; let t₂ := g₂ z; have ht₁_ge2 : 2 ≤ t₁ := hz_ge hg₁
    have ht₂_eq : t₂ = t₁ + 1 := by dsimp [t₁, t₂]; rw [hgz_eq hg₁, hgz_eq hg₂]; linarith
    have h0_mem : ‖(0 : E) - c‖ = r :=
      mem_sphere_iff_norm.mp (hcirc ▸ left_mem_birkhoffThalesCircle 0 z)
    have ht_mem {g : StrongDual ℝ E} (hg : g ∈ TauCeti.dualitySet ℝ u) (hgz : 0 < g z) :
        ‖g z • u - c‖ = r := mem_sphere_iff_norm.mp (hcirc ▸ by
      rw [mem_birkhoffThalesCircle_iff, sub_zero, isBirkhoffOrthogonal_smul_left_iff hgz.ne',
        isBirkhoffOrthogonal_iff_exists_dualitySet]
      exact ⟨g, hg, by rw [map_sub, map_smul, smul_eq_mul, hgu_eq hg, mul_one, sub_self]⟩)
    have ht₁_mem : ‖t₁ • u - c‖ = r := ht_mem hg₁ (by linarith)
    have ht₂_mem : ‖t₂ • u - c‖ = r := ht_mem hg₂ (by linarith)
    have h1_le : ‖u - c‖ ≤ r := by
      calc ‖u - c‖ = ‖(1 - 1 / t₁) • ((0 : E) - c) + (1 / t₁) • (t₁ • u - c)‖ := congrArg norm (by
            rw [smul_sub, smul_sub, smul_smul, div_mul_cancel₀ _ (by linarith : t₁ ≠ 0)]; module)
        _ ≤ (1 - 1 / t₁) * ‖(0 : E) - c‖ + (1 / t₁) * ‖t₁ • u - c‖ :=
            norm_nonneg_comb_le (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith)))
              (by positivity)
        _ = r := by rw [h0_mem, ht₁_mem]; ring
    have h1_ge : r ≤ ‖u - c‖ := by
      set α := (t₂ - t₁) / (t₂ - 1); have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
      have ha1 : α + (1 - α) * t₂ = t₁ := by
        dsimp [α]; field_simp [show t₂ - 1 ≠ 0 by linarith]; ring
      have htri : r ≤ α * ‖u - c‖ + (1 - α) * r := by
        calc r = ‖α • (u - c) + (1 - α) • (t₂ • u - c)‖ := ht₁_mem.symm.trans (congrArg norm (by
              calc t₁ • u - c = (α + (1 - α) * t₂) • u - (α + (1 - α)) • c := by
                    rw [ha1, add_sub_cancel, one_smul]
                _ = α • (u - c) + (1 - α) • (t₂ • u - c) := by module))
          _ ≤ α * ‖u - c‖ + (1 - α) * ‖t₂ • u - c‖ := norm_nonneg_comb_le hα_pos.le
              (by dsimp [α]; rw [sub_nonneg, div_le_one (by linarith)]; linarith)
          _ = α * ‖u - c‖ + (1 - α) * r := by rw [ht₂_mem]
      exact le_of_mul_le_mul_left (by linarith) hα_pos
    have hu_mem : u ∈ birkhoffThalesCircle 0 z := by
      rw [hcirc, mem_sphere_iff_norm]; exact le_antisymm h1_le h1_ge
    rw [mem_birkhoffThalesCircle_iff, sub_zero,
      isBirkhoffOrthogonal_iff_exists_dualitySet] at hu_mem
    obtain ⟨g, hg, hguz⟩ := hu_mem
    rw [map_sub, hgu_eq hg, sub_eq_zero] at hguz; linarith [hz_ge hg]

/-- **Spherical Birkhoff Thales circle characterization of inner product spaces**: every
nondegenerate `birkhoffThalesCircle K L` (`K ≠ L`) is a metric sphere `Metric.sphere c r` if and
only if `Nonempty (InnerProductSpace ℝ E)`. -/
theorem forall_birkhoffThalesCircle_eq_sphere_iff_nonempty_innerProductSpace :
    (∀ K L : E, K ≠ L → ∃ (c : E) (r : ℝ), birkhoffThalesCircle K L = Metric.sphere c r) ↔
      Nonempty (InnerProductSpace ℝ E) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have : IsSmoothNorm E := isSmoothNorm_of_birkhoffThalesCircle_eq_sphere h
    refine ⟨innerProductSpaceOfBirkhoffAddSub fun u hu v hv ↦ ?_⟩
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    obtain ⟨c, r, hcirc⟩ := h (-v) v fun heq ↦ by
      have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rw 1 [← heq]; exact neg_add_cancel v
      rw [(smul_eq_zero.mp h2).resolve_left two_ne_zero, norm_zero] at hv1; exact zero_ne_one hv1
    have hL_sp : ‖v - c‖ = r :=
      mem_sphere_iff_norm.mp (hcirc ▸ right_mem_birkhoffThalesCircle (-v) v)
    have hcv_r : ‖c + v‖ = r := by
      rw [← norm_neg (c + v), show -(c + v) = -v - c by abel]
      exact mem_sphere_iff_norm.mp (hcirc ▸ left_mem_birkhoffThalesCircle (-v) v)
    have hr_eq1 : r = 1 := by
      have hR_mem : (2 : ℝ) • c + v ∈ birkhoffThalesCircle (-v) v := by
        rw [hcirc, mem_sphere_iff_norm, show (2 : ℝ) • c + v - c = c + v by module]; exact hcv_r
      rw [mem_birkhoffThalesCircle_iff, show (2 : ℝ) • c + v - -v = (2 : ℝ) • (c + v) by module,
        show (2 : ℝ) • c + v - v = (2 : ℝ) • c by abel,
        isBirkhoffOrthogonal_smul_left_iff two_ne_zero,
        isBirkhoffOrthogonal_smul_right_iff two_ne_zero] at hR_mem
      refine le_antisymm (by simpa [neg_one_smul, show c + v + -c = v by abel, hv1, hcv_r] using
        isBirkhoffOrthogonal_def.mp hR_mem (-1)) ?_
      have htri := norm_add_le (v - c) (c + v)
      rw [show (v - c) + (c + v) = (2 : ℝ) • v by module, norm_smul,
        Real.norm_of_nonneg two_pos.le, hv1, mul_one, hL_sp, hcv_r] at htri; linarith
    rw [hr_eq1] at hL_sp hcirc
    have hc_zero : c = 0 := by
      have hP1 : c - v ∈ birkhoffThalesCircle (-v) v := by
        rw [hcirc, mem_sphere_iff_norm, sub_sub_cancel_left, norm_neg, hv1]
      have hP2 : (2 : ℝ) • c - v ∈ birkhoffThalesCircle (-v) v := by
        rw [hcirc, mem_sphere_iff_norm, show (2 : ℝ) • c - v - c = -(v - c) by module,
          norm_neg, hL_sp]
      rw [mem_birkhoffThalesCircle_iff, sub_neg_eq_add, sub_add_cancel,
        isBirkhoffOrthogonal_iff_lumerSemiInnerProduct_eq_zero, lumerSemiInnerProduct_sub_left,
        lumerSemiInnerProduct_sub_left] at hP1
      rw [mem_birkhoffThalesCircle_iff, show (2 : ℝ) • c - v - -v = (2 : ℝ) • c by module,
        show (2 : ℝ) • c - v - v = (2 : ℝ) • (c - v) by module,
        isBirkhoffOrthogonal_smul_left_iff two_ne_zero,
        isBirkhoffOrthogonal_smul_right_iff two_ne_zero,
        isBirkhoffOrthogonal_iff_lumerSemiInnerProduct_eq_zero, lumerSemiInnerProduct_sub_left,
        show lumerSemiInnerProduct v c = 0 by linarith, sub_zero, lumerSemiInnerProduct_self] at hP2
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hP2)
    have hu_mem : u ∈ birkhoffThalesCircle (-v) v := by
      rw [hcirc, hc_zero, mem_sphere_zero_iff_norm]; exact hu1
    rwa [mem_birkhoffThalesCircle_iff, sub_neg_eq_add] at hu_mem
  · rintro ⟨inst⟩ K L _
    let : InnerProductSpace ℝ E :=
      InnerProductSpace.ofNorm ℝ (@parallelogram_law_with_norm_mul ℝ E _ _ inst)
    exact ⟨(2⁻¹ : ℝ) • (K + L), 2⁻¹ * ‖L - K‖, birkhoffThalesCircle_eq_sphere K L⟩
end SphericalThalesCharacterization

/-! ### Nontrivial positive and negative witnesses -/

/-- Positive witness: `lumerSemiInnerProduct` on `EuclideanSpace ℝ (Fin 2)` satisfies
`IsLumerSemiInnerProduct`. -/
theorem isLumerSemiInnerProduct_euclideanSpace_fin_two :
    IsLumerSemiInnerProduct (lumerSemiInnerProduct (E := EuclideanSpace ℝ (Fin 2))) :=
  isLumerSemiInnerProduct_lumerSemiInnerProduct

/-- Negative witness: the zero pairing on `EuclideanSpace ℝ (Fin 2)` fails
`IsLumerSemiInnerProduct`. -/
theorem not_isLumerSemiInnerProduct_zero_euclideanSpace_fin_two :
    ¬ IsLumerSemiInnerProduct (fun _ _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := fun h ↦ by
  have h1 := h.apply_self (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)); simp at h1

/-- Positive witness: on `EuclideanSpace ℝ (Fin 2)`, `birkhoffThalesCircle 0 (2, 0)` equals
`Metric.sphere (1, 0) 1`. -/
theorem birkhoffThalesCircle_eq_sphere_euclideanSpace_fin_two :
    birkhoffThalesCircle (0 : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) =
      Metric.sphere (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 := by
  rw [birkhoffThalesCircle_eq_sphere, zero_add, sub_zero]
  refine congrArg₂ Metric.sphere ?_ (by simp); ext i; fin_cases i <;> simp

private lemma pi_fin_two_norm_eq {v : Fin 2 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : |v 0| ≤ r) (h1 : |v 1| ≤ r) (heq : |v 0| = r ∨ |v 1| = r) : ‖v‖ = r :=
  le_antisymm ((pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ by fin_cases i <;> simpa)
    (heq.elim (fun h ↦ h ▸ by simpa using norm_le_pi_norm v 0)
      (fun h ↦ h ▸ by simpa using norm_le_pi_norm v 1))

/-- Negative witness on `Fin 2 → ℝ` (supremum norm): `x = (0, 1)` and `y = (2, 1)` are isosceles
orthogonal yet fail Birkhoff--James orthogonality. -/
theorem exists_isIsoscelesOrthogonal_not_isBirkhoffOrthogonal_pi_fin_two :
    ∃ x y : Fin 2 → ℝ, IsIsoscelesOrthogonal x y ∧ ¬ IsBirkhoffOrthogonal ℝ x y := by
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  have hx : ‖x‖ = 1 := pi_fin_two_norm_eq zero_le_one (by norm_num [x]) (by norm_num [x])
    (Or.inr (by norm_num [x]))
  have hadd : ‖x + y‖ = 2 := pi_fin_two_norm_eq zero_le_two (by norm_num [x, y])
    (by norm_num [x, y]) (Or.inl (by norm_num [x, y]))
  have hsub : ‖x - y‖ = 2 := pi_fin_two_norm_eq zero_le_two (by norm_num [x, y])
    (by norm_num [x, y]) (Or.inl (by norm_num [x, y]))
  refine ⟨x, y, isIsoscelesOrthogonal_def.mpr (hadd.trans hsub.symm), fun h ↦ ?_⟩
  have hc := isBirkhoffOrthogonal_def.mp h (-(1 / 3 : ℝ)); rw [hx] at hc
  have hle : ‖x + (-(1 / 3 : ℝ)) • y‖ ≤ 2 / 3 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by fin_cases i <;> norm_num [x, y]
  linarith

/-- Negative witness on `Fin 2 → ℝ`: the supremum norm does not arise from any real inner product
space structure (via `james_innerProductSpace_tfae`). -/
theorem not_nonempty_innerProductSpace_of_isosceles_pi_fin_two :
    ¬ Nonempty (InnerProductSpace ℝ (Fin 2 → ℝ)) := fun h ↦ by
  have hIB := ((james_innerProductSpace_tfae (Fin 2 → ℝ)).out 1 3).mp h
  obtain ⟨x, y, hiso, hnb⟩ := exists_isIsoscelesOrthogonal_not_isBirkhoffOrthogonal_pi_fin_two
  exact hnb (hIB x y hiso)

/-- Negative witness on `Fin 2 → ℝ` (supremum norm): with `K = (0, 0)` and `L = (1 / 3, 1)`,
the star-convex domain `birkhoffThalesDomain K L` is not convex. -/
theorem not_convex_birkhoffThalesDomain_pi_fin_two :
    ¬ Convex ℝ (birkhoffThalesDomain (0 : Fin 2 → ℝ)
        (fun i : Fin 2 ↦ if i = 0 then (1 / 3 : ℝ) else 1)) := by
  let L : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 3 : ℝ) else 1
  let P₁ : Fin 2 → ℝ := fun _ ↦ 1
  let P₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 3 : ℝ) else -(1 / 3)
  have hP₁ : P₁ ∈ birkhoffThalesCircle 0 L := isBirkhoffOrthogonal_def.mpr fun t ↦ by
    rw [show ‖P₁ - 0‖ = 1 by simp [P₁],
      show (1 : ℝ) = ‖(P₁ - 0 + t • (P₁ - L)) 1‖ by simp [P₁, L]]; exact norm_le_pi_norm _ 1
  have hP₂ : P₂ ∈ birkhoffThalesCircle 0 L := isBirkhoffOrthogonal_def.mpr fun t ↦ by
    have hn : ‖P₂ - 0‖ = 1 / 3 := by
      rw [sub_zero]; exact pi_fin_two_norm_eq (by positivity) (by norm_num [P₂])
        (by norm_num [P₂]) (Or.inl (by norm_num [P₂]))
    rw [hn, show (1 / 3 : ℝ) = ‖(P₂ - 0 + t • (P₂ - L)) 0‖ by simp [P₂, L]]
    exact norm_le_pi_norm _ 0
  intro hconv; obtain ⟨s, hs1, hs_mem⟩ := mem_birkhoffThalesDomain_iff.mp
    (hconv (subset_birkhoffThalesDomain 0 L hP₁) (subset_birkhoffThalesDomain 0 L hP₂)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  let Q : Fin 2 → ℝ := s • ((1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂)
  have hQ0 : Q 0 = (2 / 3 : ℝ) * s := by simp [Q, P₁, P₂]; ring
  have hQ1 : Q 1 = (1 / 3 : ℝ) * s := by simp [Q, P₁, P₂]; ring
  have hQ_norm : ‖Q‖ = (2 / 3 : ℝ) * s := pi_fin_two_norm_eq (by positivity)
    (by rw [hQ0, abs_of_pos (by positivity)]) (by rw [hQ1, abs_of_pos (by positivity)]; linarith)
    (Or.inl (by rw [hQ0, abs_of_pos (by positivity)]))
  have ht := isBirkhoffOrthogonal_def.mp (mem_birkhoffThalesCircle_iff.mp hs_mem) (-(1 / (6 * s)))
  rw [zero_add, sub_zero, sub_zero] at ht
  let R : Fin 2 → ℝ := Q + (-(1 / (6 * s))) • (Q - L); change ‖Q‖ ≤ ‖R‖ at ht; rw [hQ_norm] at ht
  have hlt : ‖R‖ < (2 / 3 : ℝ) * s := (pi_norm_lt_iff (by positivity)).mpr fun i ↦ by
    fin_cases i
    · have hc0 : R 0 = (2 / 3 : ℝ) * s - 1 / 9 + 1 / (18 * s) := by
        simp only [R, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hQ0, L, ↓reduceIte]
        field_simp [hs_pos.ne']; ring
      have : 1 / (18 * s) ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have : (0 : ℝ) ≤ 1 / (18 * s) := by positivity
      change ‖R 0‖ < _; rw [hc0, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    · have hc1 : R 1 = (1 / 3 : ℝ) * s - 1 / 18 + 1 / (6 * s) := by
        simp only [R, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hQ1, L, one_ne_zero,
          ↓reduceIte]; field_simp [hs_pos.ne']; ring
      have : 1 / (6 * s) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have : (0 : ℝ) ≤ 1 / (6 * s) := by positivity
      change ‖R 1‖ < _; rw [hc1, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  linarith
end NormedSpace
