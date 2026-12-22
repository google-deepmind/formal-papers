module

public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.CapVolume
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Rankin's Spherical Cap Packing Upper Bound and High-Dimensional Asymptotics

For spherical caps of angular radius `α` on the unit sphere `Metric.sphere (0 : V) 1` in a real
inner product space `V`, cap disjointness is governed by the pairwise inner-product threshold
`Real.cos (2 * α) = 2 * Real.cos α ^ 2 - 1`. When `α ∈ (π / 4, π / 2)` so `Real.cos (2 * α) < 0`,
Rankin's first bound limits any cap packing in arbitrary dimension to at most
`1 - 1 / Real.cos (2 * α)` caps. When `α ∈ (0, π / 4)` so `t₀ = √(Real.cos (2 * α)) ∈ (0, 1)`,
integrating the Blichfeldt–Rankin linear weight `max 0 (⟪y, x_i⟫ - t₀)` over the uniform
probability measure on `Metric.sphere (0 : E) 1` yields Rankin's finite-dimensional upper bound
`Metric.rankinCapBound α d` and its exact high-dimensional asymptotic equivalence
`√(π d^3 cos(2α) / 2) / (√2 sin α)^(d - 1)` as `d → ∞`.

## Main declarations

* `Metric.disjoint_closedSphericalCap_iff_inner_lt`, `Metric.disjoint_closedSphericalCap_cos_iff`,
  `Metric.disjoint_openSphericalCap_iff_inner_le`, `Metric.disjoint_openSphericalCap_cos_iff`:
  exact inner-product criteria for disjointness of closed and open spherical caps.
* `Metric.sum_sq_add_two_mul_sum_max_inner_sub_le`, `Metric.sum_max_inner_sub_le`,
  `Metric.card_le_one_sub_inv_cos_two_mul`: pointwise Blichfeldt–Rankin linear-weight inequalities
  and Rankin's dimension-free obtuse-angle cap bound for `α ∈ (π / 4, π / 2)`.
* `Metric.rankinWeightIntegral`, `Metric.integral_max_inner_sub_uniformSphereMeasure`,
  `Metric.rankinWeightIntegral_pos`: spherical Beta-slice evaluation and strict positivity of the
  linear cap-weight integral.
* `Metric.rankinCapBound`, `Metric.card_le_rankinCapBound_finrank_of_inner_le`,
  `Metric.card_le_rankinCapBound_of_inner_le`,
  `Metric.card_le_rankinCapBound_of_disjoint_openSphericalCap`,
  `Metric.card_le_rankinCapBound`: Rankin's finite-dimensional spherical cap packing bound.
* `Metric.inv_beta_one_half_isEquivalent`, `Metric.integral_sub_mul_one_sub_sq_rpow_isEquivalent`,
  `Metric.rankinWeightIntegral_isEquivalent`, `Metric.rankinCapBound_isEquivalent`: exact
  `Filter.atTop` asymptotic equivalences as `d → ∞`.
* `Metric.exists_disjoint_closedSphericalCap_card_eq_two_mul`,
  `Metric.two_mul_le_rankinCapBound`,
  `Metric.not_disjoint_closedSphericalCap_ortho_euclideanFinThree`,
  `Metric.not_disjoint_openSphericalCap_ortho_euclideanFinThree`: cross-polytope `2 * d`-cap
  packing, linear lower bound, and `α = π / 4` / `α > π / 4` threshold sharpness witnesses.

## References

* Miroslav Marinov, *Exponentially sized pointsets with angles less than 61 degrees*,
  arXiv:2110.02415 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Metric

open Filter MeasureTheory Set
open scoped Asymptotics RealInnerProductSpace Topology

/-! ### Cap Disjointness and Pairwise Inner Products -/

section CapDisjointness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma inner_inv_norm_add_smul_left {x y : sphere (0 : V) 1}
    (hu : 0 < ‖(x : V) + (y : V)‖) :
    ⟪‖(x : V) + (y : V)‖⁻¹ • ((x : V) + (y : V)), (x : V)⟫ = ‖(x : V) + (y : V)‖ / 2 := by
  have hx : ‖(x : V)‖ = 1 := norm_eq_of_mem_sphere x
  have hy : ‖(y : V)‖ = 1 := norm_eq_of_mem_sphere y
  have hsq : ‖(x : V) + (y : V)‖ ^ 2 = 2 * (1 + ⟪(x : V), (y : V)⟫) := by
    rw [norm_add_sq_real, hx, hy]
    ring
  rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hx,
    real_inner_comm (x : V) (y : V), one_pow]
  have h1 : 1 + ⟪(x : V), (y : V)⟫ = ‖(x : V) + (y : V)‖ ^ 2 / 2 := by linarith
  rw [h1]
  field_simp [hu.ne']

/-- For `r > 0`, two closed spherical caps of height `r` around unit vectors `a` and `b` are
disjoint if and only if `⟪(a : V), (b : V)⟫ < 2 * r ^ 2 - 1`. -/
theorem disjoint_closedSphericalCap_iff_inner_lt {a b : sphere (0 : V) 1} {r : ℝ} (hr : 0 < r) :
    Disjoint (closedSphericalCap (a : V) r) (closedSphericalCap (b : V) r) ↔
      ⟪(a : V), (b : V)⟫ < 2 * r ^ 2 - 1 := by
  refine ⟨fun hdisj ↦ ?_, disjoint_closedSphericalCap hr⟩
  by_contra! hab
  set u : V := (a : V) + (b : V)
  have hu_sq : ‖u‖ ^ 2 = 2 * (1 + ⟪(a : V), (b : V)⟫) := by
    rw [norm_add_sq_real, norm_eq_of_mem_sphere a, norm_eq_of_mem_sphere b]
    ring
  have h2r_le : 2 * r ≤ ‖u‖ := by
    have hsq : (2 * r) ^ 2 ≤ ‖u‖ ^ 2 := by linarith
    nlinarith [norm_nonneg u]
  have hu_pos : 0 < ‖u‖ := by linarith
  let m : sphere (0 : V) 1 := ⟨‖u‖⁻¹ • u, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']⟩
  have hma : m ∈ closedSphericalCap (a : V) r := by
    rw [mem_closedSphericalCap]
    change r ≤ ⟪‖(a : V) + (b : V)‖⁻¹ • ((a : V) + (b : V)), (a : V)⟫
    rw [inner_inv_norm_add_smul_left hu_pos]
    linarith
  have hmb : m ∈ closedSphericalCap (b : V) r := by
    rw [mem_closedSphericalCap]
    change r ≤ ⟪‖(a : V) + (b : V)‖⁻¹ • ((a : V) + (b : V)), (b : V)⟫
    have hu_pos' : 0 < ‖(b : V) + (a : V)‖ := by rwa [add_comm]
    rw [add_comm (a : V) (b : V), inner_inv_norm_add_smul_left hu_pos', add_comm (b : V) (a : V)]
    linarith
  exact Set.disjoint_left.mp hdisj hma hmb

/-- For angular radius `α ∈ (0, π / 2)`, two closed spherical caps at height `cos α` around unit
vectors `a` and `b` are disjoint if and only if `⟪(a : V), (b : V)⟫ < cos (2 * α)`. -/
theorem disjoint_closedSphericalCap_cos_iff {a b : sphere (0 : V) 1} {α : ℝ}
    (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    Disjoint (closedSphericalCap (a : V) (Real.cos α))
        (closedSphericalCap (b : V) (Real.cos α)) ↔
      ⟪(a : V), (b : V)⟫ < Real.cos (2 * α) := by
  have hcos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  rw [disjoint_closedSphericalCap_iff_inner_lt hcos, Real.cos_two_mul]

/-- For `r ≥ 0`, two open spherical caps of height `r` around unit vectors `a` and `b` are disjoint
if and only if `⟪(a : V), (b : V)⟫ ≤ 2 * r ^ 2 - 1`. -/
theorem disjoint_openSphericalCap_iff_inner_le {a b : sphere (0 : V) 1} {r : ℝ} (hr : 0 ≤ r) :
    Disjoint (openSphericalCap (a : V) r) (openSphericalCap (b : V) r) ↔
      ⟪(a : V), (b : V)⟫ ≤ 2 * r ^ 2 - 1 := by
  set u : V := (a : V) + (b : V)
  have hu_sq : ‖u‖ ^ 2 = 2 * (1 + ⟪(a : V), (b : V)⟫) := by
    rw [norm_add_sq_real, norm_eq_of_mem_sphere a, norm_eq_of_mem_sphere b]
    ring
  refine ⟨fun hdisj ↦ ?_, fun hab ↦ Set.disjoint_left.mpr fun x hxa hxb ↦ ?_⟩
  · by_contra! hab
    have h2r_lt : 2 * r < ‖u‖ := by
      have hsq : (2 * r) ^ 2 < ‖u‖ ^ 2 := by linarith
      nlinarith [norm_nonneg u, hr]
    have hu_pos : 0 < ‖u‖ := by linarith
    let m : sphere (0 : V) 1 := ⟨‖u‖⁻¹ • u, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']⟩
    have hma : m ∈ openSphericalCap (a : V) r := by
      rw [mem_openSphericalCap]
      change r < ⟪‖(a : V) + (b : V)‖⁻¹ • ((a : V) + (b : V)), (a : V)⟫
      rw [inner_inv_norm_add_smul_left hu_pos]
      linarith
    have hmb : m ∈ openSphericalCap (b : V) r := by
      rw [mem_openSphericalCap]
      change r < ⟪‖(a : V) + (b : V)‖⁻¹ • ((a : V) + (b : V)), (b : V)⟫
      have hu_pos' : 0 < ‖(b : V) + (a : V)‖ := by rwa [add_comm]
      rw [add_comm (a : V) (b : V), inner_inv_norm_add_smul_left hu_pos', add_comm (b : V) (a : V)]
      linarith
    exact Set.disjoint_left.mp hdisj hma hmb
  · rw [mem_openSphericalCap] at hxa hxb
    have hcs : ⟪(x : V), u⟫ ≤ ‖u‖ := by
      simpa only [norm_eq_of_mem_sphere x, one_mul] using real_inner_le_norm (x : V) u
    have hlt : 2 * r < ‖u‖ := by
      have hsum : ⟪(x : V), u⟫ = ⟪(x : V), (a : V)⟫ + ⟪(x : V), (b : V)⟫ := inner_add_right _ _ _
      linarith
    have hsq : (2 * r) ^ 2 < ‖u‖ ^ 2 := by nlinarith [hr]
    linarith

/-- For angular radius `α ∈ [0, π / 2]`, two open spherical caps at height `cos α` around unit
vectors `a` and `b` are disjoint if and only if `⟪(a : V), (b : V)⟫ ≤ cos (2 * α)`. -/
theorem disjoint_openSphericalCap_cos_iff {a b : sphere (0 : V) 1} {α : ℝ}
    (hα : α ∈ Icc 0 (Real.pi / 2)) :
    Disjoint (openSphericalCap (a : V) (Real.cos α))
        (openSphericalCap (b : V) (Real.cos α)) ↔
      ⟪(a : V), (b : V)⟫ ≤ Real.cos (2 * α) := by
  have hcos : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  rw [disjoint_openSphericalCap_iff_inner_le hcos, Real.cos_two_mul]

end CapDisjointness

/-! ### Pointwise Blichfeldt–Rankin Inequality and Rankin's First Bound -/

section PointwiseRankin

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Combined quadratic-plus-linear Blichfeldt–Rankin inequality: for any finite family of unit
vectors `x i` (`i ∈ s`) with pairwise inner products at most `t₀ ^ 2` (`0 ≤ t₀ ≤ 1`) and any unit
vector `y`, the shifted positive parts `c i = max 0 (⟪y, x i⟫ - t₀)` satisfy
`(∑ i ∈ s, c i ^ 2) + 2 * t₀ * ∑ i ∈ s, c i ≤ 1 - t₀ ^ 2`. -/
theorem sum_sq_add_two_mul_sum_max_inner_sub_le {ι : Type*} (s : Finset ι) (x : ι → V) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀_le : t₀ ≤ 1) (hx_norm : ∀ i ∈ s, ‖x i‖ = 1)
    (hx_inner : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫ ≤ t₀ ^ 2) {y : V} (hy : ‖y‖ = 1) :
    (∑ i ∈ s, max 0 (⟪y, x i⟫ - t₀) ^ 2) + 2 * t₀ * ∑ i ∈ s, max 0 (⟪y, x i⟫ - t₀) ≤
      1 - t₀ ^ 2 := by
  classical
  set c : ι → ℝ := fun i ↦ max 0 (⟪y, x i⟫ - t₀)
  set S₁ : ℝ := ∑ i ∈ s, c i
  set S₂ : ℝ := ∑ i ∈ s, c i ^ 2
  have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ le_max_left 0 _
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun i _ ↦ hc_nn i
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)
  have hpoint : ∀ i, c i * ⟪y, x i⟫ = c i ^ 2 + t₀ * c i := fun i ↦ by
    rcases le_or_gt ⟪y, x i⟫ t₀ with hle | hgt
    · have hci : c i = 0 := max_eq_left (sub_nonpos.mpr hle)
      simp [hci]
    · have hci : c i = ⟪y, x i⟫ - t₀ := max_eq_right (sub_nonneg.mpr hgt.le)
      rw [hci]
      ring
  have hinner_sum : ⟪y, ∑ i ∈ s, c i • x i⟫ = S₂ + t₀ * S₁ := by
    rw [inner_sum]
    calc ∑ i ∈ s, ⟪y, c i • x i⟫
        = ∑ i ∈ s, c i * ⟪y, x i⟫ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_right]
      _ = ∑ i ∈ s, (c i ^ 2 + t₀ * c i) := Finset.sum_congr rfl fun i _ ↦ hpoint i
      _ = S₂ + t₀ * S₁ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs : S₂ + t₀ * S₁ ≤ ‖∑ i ∈ s, c i • x i‖ := by
    rw [← hinner_sum]
    simpa only [hy, one_mul] using real_inner_le_norm y (∑ i ∈ s, c i • x i)
  have hcs_sq : (S₂ + t₀ * S₁) ^ 2 ≤ ‖∑ i ∈ s, c i • x i‖ ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hS₂_nn (mul_nonneg ht₀ hS₁_nn)) hcs 2
  have hnorm_expand : ‖∑ i ∈ s, c i • x i‖ ^ 2 ≤ (1 - t₀ ^ 2) * S₂ + t₀ ^ 2 * S₁ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hpair : ∀ i ∈ s, ∀ j ∈ s,
        ⟪c i • x i, c j • x j⟫ ≤
          c i * c j * t₀ ^ 2 + if i = j then (1 - t₀ ^ 2) * c i ^ 2 else 0 := by
      intro i hi j hj
      rw [real_inner_smul_left, real_inner_smul_right]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hx_norm i hi, one_pow]
        linarith
      · rw [ite_eq_right hij, add_zero]
        have hmul_nn : 0 ≤ c i * c j := mul_nonneg (hc_nn i) (hc_nn j)
        nlinarith [hx_inner i hi j hj hij]
    calc ∑ i ∈ s, ⟪c i • x i, ∑ j ∈ s, c j • x j⟫
        = ∑ i ∈ s, ∑ j ∈ s, ⟪c i • x i, c j • x j⟫ :=
          Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
      _ ≤ ∑ i ∈ s, ∑ j ∈ s,
            (c i * c j * t₀ ^ 2 + if i = j then (1 - t₀ ^ 2) * c i ^ 2 else 0) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpair i hi j hj
      _ = (∑ i ∈ s, ∑ j ∈ s, c i * c j * t₀ ^ 2) +
            ∑ i ∈ s, ∑ j ∈ s, if i = j then (1 - t₀ ^ 2) * c i ^ 2 else 0 := by
          simp only [Finset.sum_add_distrib]
      _ = t₀ ^ 2 * S₁ ^ 2 + (1 - t₀ ^ 2) * S₂ := by
          have hdiag : (∑ i ∈ s, ∑ j ∈ s, if i = j then (1 - t₀ ^ 2) * c i ^ 2 else 0) =
              (1 - t₀ ^ 2) * S₂ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp [hi]
          have hprod : (∑ i ∈ s, ∑ j ∈ s, c i * c j * t₀ ^ 2) = t₀ ^ 2 * S₁ ^ 2 := by
            simp only [S₁, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          rw [hdiag, hprod]
      _ = (1 - t₀ ^ 2) * S₂ + t₀ ^ 2 * S₁ ^ 2 := add_comm _ _
  have hquad : S₂ * (S₂ + 2 * t₀ * S₁ - (1 - t₀ ^ 2)) ≤ 0 := by nlinarith
  rcases eq_or_lt_of_le hS₂_nn with hS₂_zero | hS₂_pos
  · have hc_zero : ∀ i ∈ s, c i = 0 := by
      intro i hi
      have hsq0 : c i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (c j)).mp hS₂_zero.symm i hi
      exact sq_eq_zero_iff.mp hsq0
    have hS₁_zero : S₁ = 0 := Finset.sum_eq_zero hc_zero
    rw [← hS₂_zero, hS₁_zero]
    nlinarith
  · nlinarith

/-- Pointwise Blichfeldt–Rankin linear-weight inequality: for any finite family of unit vectors
`x i` (`i ∈ s`) with pairwise inner products at most `t₀ ^ 2` (`0 < t₀ ≤ 1`) and any unit vector
`y`, `∑ i ∈ s, max 0 (⟪y, x i⟫ - t₀) ≤ (1 - t₀ ^ 2) / (2 * t₀)`. -/
theorem sum_max_inner_sub_le {ι : Type*} (s : Finset ι) (x : ι → V) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (ht₀_le : t₀ ≤ 1) (hx_norm : ∀ i ∈ s, ‖x i‖ = 1)
    (hx_inner : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫ ≤ t₀ ^ 2) {y : V} (hy : ‖y‖ = 1) :
    ∑ i ∈ s, max 0 (⟪y, x i⟫ - t₀) ≤ (1 - t₀ ^ 2) / (2 * t₀) := by
  have h := sum_sq_add_two_mul_sum_max_inner_sub_le s x ht₀.le ht₀_le hx_norm hx_inner hy
  have hsq_nn : 0 ≤ ∑ i ∈ s, max 0 (⟪y, x i⟫ - t₀) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Rankin's first bound in the obtuse-angle regime `α ∈ (π / 4, π / 2)`: any finite family `S` of
unit vectors in `V` with pairwise inner products at most `cos (2 * α)` has cardinality at most
`1 - 1 / cos (2 * α)`, independent of the dimension of `V`. -/
theorem card_le_one_sub_inv_cos_two_mul {α : ℝ} (hα : α ∈ Ioo (Real.pi / 4) (Real.pi / 2))
    (S : Finset (sphere (0 : V) 1))
    (hS : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ⟪(p : V), (q : V)⟫ ≤ Real.cos (2 * α)) :
    (S.card : ℝ) ≤ 1 - 1 / Real.cos (2 * α) := by
  classical
  have hcos_neg : Real.cos (2 * α) < 0 := by
    rw [← neg_pos, ← Real.cos_pi_sub]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.2, Real.pi_pos], by linarith [hα.1]⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]
    have hneg : 1 / Real.cos (2 * α) < 0 := div_neg_of_pos_of_neg one_pos hcos_neg
    linarith
  · have hnorm_nn : 0 ≤ ‖∑ p ∈ S, (p : V)‖ ^ 2 := sq_nonneg _
    have hexpand : ‖∑ p ∈ S, (p : V)‖ ^ 2 ≤
        (S.card : ℝ) + (S.card : ℝ) * ((S.card : ℝ) - 1) * Real.cos (2 * α) := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have hpair : ∀ p ∈ S, ∀ q ∈ S,
          ⟪(p : V), (q : V)⟫ ≤ if p = q then 1 else Real.cos (2 * α) := by
        intro p hp q hq
        by_cases hpq : p = q
        · subst hpq
          rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
        · rw [ite_eq_right hpq]
          exact hS p hp q hq hpq
      calc ∑ p ∈ S, ⟪(p : V), ∑ q ∈ S, (q : V)⟫
          = ∑ p ∈ S, ∑ q ∈ S, ⟪(p : V), (q : V)⟫ :=
            Finset.sum_congr rfl fun p _ ↦ inner_sum _ _ _
        _ ≤ ∑ p ∈ S, ∑ q ∈ S, if p = q then (1 : ℝ) else Real.cos (2 * α) :=
            Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hpair p hp q hq
        _ = (S.card : ℝ) + (S.card : ℝ) * ((S.card : ℝ) - 1) * Real.cos (2 * α) := by
            have hrow : ∀ p ∈ S,
                (∑ q ∈ S, if p = q then (1 : ℝ) else Real.cos (2 * α)) =
                  1 + ((S.card : ℝ) - 1) * Real.cos (2 * α) := by
              intro p hp
              have hsplit : (∑ q ∈ S, if p = q then (1 : ℝ) else Real.cos (2 * α)) =
                  ∑ q ∈ S, (Real.cos (2 * α) + if p = q then 1 - Real.cos (2 * α) else 0) := by
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                split_ifs <;> ring
              rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              simp only [Finset.sum_ite_eq, hp, ↓reduceIte]
              ring
            rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
            ring
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hlin : 0 ≤ 1 + ((S.card : ℝ) - 1) * Real.cos (2 * α) := by nlinarith
    have hmul : ((S.card : ℝ) - 1) * (-Real.cos (2 * α)) ≤ 1 := by linarith
    have hneg_pos : 0 < -Real.cos (2 * α) := neg_pos.mpr hcos_neg
    have hdiv : (S.card : ℝ) - 1 ≤ 1 / (-Real.cos (2 * α)) := (le_div_iff₀ hneg_pos).mpr hmul
    rw [div_neg] at hdiv
    linarith

end PointwiseRankin

/-! ### Finite-Dimensional Spherical Weight Integral and Rankin's Cap Bound -/

section FiniteDimensionalBound

/-- Spherical Beta-slice integral of the linear cap weight `max 0 (z - t₀)` in ambient dimension
`d`: `B(1 / 2, (d - 1) / 2)⁻¹ * ∫ z in t₀..1, (z - t₀) * (1 - z ^ 2) ^ ((d - 3) / 2)`. -/
def rankinWeightIntegral (d : ℕ) (t₀ : ℝ) : ℝ :=
  (ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2))⁻¹ *
    ∫ z in t₀..1, (z - t₀) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2)

/-- Definitional unfolding of `Metric.rankinWeightIntegral`. -/
theorem rankinWeightIntegral_def (d : ℕ) (t₀ : ℝ) :
    rankinWeightIntegral d t₀ =
      (ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2))⁻¹ *
        ∫ z in t₀..1, (z - t₀) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  rfl

private def centeredBetaDensity (a : ℝ) : ℝ → ℝ :=
  (Ioo (-1 : ℝ) 1).indicator fun z ↦
    (1 - z ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a

private lemma measurable_centeredBetaDensity (a : ℝ) : Measurable (centeredBetaDensity a) := by
  refine Measurable.indicator ?_ measurableSet_Ioo
  fun_prop

private lemma centeredBetaDensity_nonneg {a : ℝ} (ha : 0 < a) (z : ℝ) :
    0 ≤ centeredBetaDensity a z := by
  by_cases hz : z ∈ Ioo (-1 : ℝ) 1
  · simp only [centeredBetaDensity, indicator_of_mem hz]
    have h1 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    exact div_nonneg (Real.rpow_nonneg h1.le _)
      (ProbabilityTheory.beta_pos (by norm_num) ha).le
  · simp [centeredBetaDensity, hz]

private lemma betaMeasure_map_centered_eq_withDensity_centeredBetaDensity (a : ℝ) :
    (ProbabilityTheory.betaMeasure a a).map (fun x ↦ -1 + 2 * x) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (centeredBetaDensity a z)) := by
  rw [TauCeti.Probability.betaMeasure_map_centered_eq_withDensity a]
  congr 1
  funext z
  by_cases hz : z ∈ Ioo (-1 : ℝ) 1 <;> simp [centeredBetaDensity, hz]

/-- In any finite-dimensional real inner product space `E` of dimension `d ≥ 2`, the uniform
sphere expectation of `max 0 (⟪(y : E), v⟫ - t₀)` along a unit vector `v` and threshold
`t₀ ∈ [-1, 1]` equals `Metric.rankinWeightIntegral (Module.finrank ℝ E) t₀`. -/
theorem integral_max_inner_sub_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : ‖v‖ = 1) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1) :
    ∫ y : sphere (0 : E) 1, max 0 (⟪(y : E), v⟫ - t₀)
        ∂(TauCeti.Probability.uniformSphereMeasure E) =
      rankinWeightIntegral (Module.finrank ℝ E) t₀ := by
  set d : ℕ := Module.finrank ℝ E
  set a : ℝ := ((d : ℝ) - 1) / 2
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha_pos : 0 < a := by simp only [a]; linarith
  have hcomm : (fun y : sphere (0 : E) 1 ↦ max 0 (⟪(y : E), v⟫ - t₀)) =
      fun y : sphere (0 : E) 1 ↦ max 0 (⟪v, (y : E)⟫ - t₀) := by
    funext y
    rw [real_inner_comm]
  have hmeas_in : Measurable (fun y : sphere (0 : E) 1 ↦ ⟪v, (y : E)⟫) := by fun_prop
  have hmeas_g : Measurable (fun z : ℝ ↦ max 0 (z - t₀)) := by fun_prop
  have hlaw : (TauCeti.Probability.uniformSphereMeasure E).map
      (fun y : sphere (0 : E) 1 ↦ ⟪v, (y : E)⟫) =
      (ProbabilityTheory.betaMeasure a a).map (fun x ↦ -1 + 2 * x) := by
    rw [TauCeti.Probability.map_inner_uniformSphereMeasure hd v, hv]
    simp only [one_mul, a, d]
  have hpoint : ∀ z : ℝ, centeredBetaDensity a z • max 0 (z - t₀) =
      (Ioo t₀ 1).indicator (fun z ↦
        (ProbabilityTheory.beta (1 / 2) a)⁻¹ *
          ((z - t₀) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2))) z := fun z ↦ by
    have hexp : a - 1 = ((d : ℝ) - 3) / 2 := by simp only [a]; ring
    rw [smul_eq_mul]
    by_cases hz_t : z ∈ Ioo t₀ 1
    · have hz_1 : z ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₀.1, hz_t.1], hz_t.2⟩
      rw [indicator_of_mem hz_t]
      simp only [centeredBetaDensity, indicator_of_mem hz_1,
        max_eq_right (sub_nonneg.mpr hz_t.1.le), hexp]
      ring
    · rw [indicator_of_notMem hz_t]
      by_cases hz_1 : z ∈ Ioo (-1 : ℝ) 1
      · have hle : z ≤ t₀ := le_of_not_gt fun hgt ↦ hz_t ⟨hgt, hz_1.2⟩
        simp [centeredBetaDensity, indicator_of_mem hz_1, max_eq_left (sub_nonpos.mpr hle)]
      · simp [centeredBetaDensity, hz_1]
  rw [hcomm, ← integral_map hmeas_in.aemeasurable hmeas_g.aestronglyMeasurable, hlaw,
    betaMeasure_map_centered_eq_withDensity_centeredBetaDensity a,
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (measurable_centeredBetaDensity a).aemeasurable
      (Filter.Eventually.of_forall (centeredBetaDensity_nonneg ha_pos))]
  simp only [hpoint]
  rw [integral_indicator measurableSet_Ioo, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht₀.2, rankinWeightIntegral_def]

/-- For every ambient dimension `d ≥ 2` and threshold `t₀ ∈ (-1, 1)`, `Metric.rankinWeightIntegral`
is strictly positive. -/
theorem rankinWeightIntegral_pos {d : ℕ} (hd : 2 ≤ d) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    0 < rankinWeightIntegral d t₀ := by
  set a : ℝ := ((d : ℝ) - 1) / 2
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha_pos : 0 < a := by simp only [a]; linarith
  have hb_pos : 0 < ProbabilityTheory.beta (1 / 2) a :=
    ProbabilityTheory.beta_pos (by norm_num) ha_pos
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure a a) :=
    ProbabilityTheory.isProbabilityMeasureBeta ha_pos ha_pos
  have : IsProbabilityMeasure ((ProbabilityTheory.betaMeasure a a).map (fun x ↦ -1 + 2 * x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hρ_int : Integrable (centeredBetaDensity a) volume :=
    TauCeti.MeasureTheory.integrable_of_eq_withDensity
      (betaMeasure_map_centered_eq_withDensity_centeredBetaDensity a)
      (measurable_centeredBetaDensity a).aemeasurable
      (Filter.Eventually.of_forall (centeredBetaDensity_nonneg ha_pos))
  set g : ℝ → ℝ := fun z ↦ (z - t₀) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2)
  have hg_meas : Measurable g := by fun_prop
  have hexp : a - 1 = ((d : ℝ) - 3) / 2 := by simp only [a]; ring
  have hg_int_ind : Integrable ((Ioo t₀ 1).indicator g) volume := by
    refine (hρ_int.const_mul (2 * ProbabilityTheory.beta (1 / 2) a)).mono'
      (hg_meas.indicator measurableSet_Ioo).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Ioo t₀ 1
    · have hz1 : z ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht₀.1, hz.1], hz.2⟩
      have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz1.1, hz1.2]
      have hrp : 0 ≤ (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2) := Real.rpow_nonneg h1z.le _
      have hzt : 0 < z - t₀ := sub_pos.mpr hz.1
      have hzt2 : z - t₀ ≤ 2 := by linarith [ht₀.1, hz.2]
      rw [indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hzt.le hrp)]
      simp only [centeredBetaDensity, indicator_of_mem hz1, hexp]
      have hcancel : 2 * ProbabilityTheory.beta (1 / 2) a *
          ((1 - z ^ 2) ^ (((d : ℝ) - 3) / 2) / ProbabilityTheory.beta (1 / 2) a) =
          2 * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2) := by field_simp [hb_pos.ne']
      rw [hcancel]
      exact mul_le_mul_of_nonneg_right hzt2 hrp
    · simp only [indicator_of_notMem hz, norm_zero]
      exact mul_nonneg (by positivity) (centeredBetaDensity_nonneg ha_pos z)
  have hg_int : IntegrableOn g (Ioo t₀ 1) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mp hg_int_ind
  have hg_pos : ∀ z ∈ Ioo t₀ 1, 0 < g z := fun z hz ↦ by
    have hz1 : -1 < z := by linarith [ht₀.1, hz.1]
    have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz1, hz.2]
    exact mul_pos (sub_pos.mpr hz.1) (Real.rpow_pos_of_pos h1z _)
  have hint_pos : 0 < ∫ z in Ioo t₀ 1, g z := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦ (hg_pos z hz).le) hg_int]
    have hsupp : Function.support g ∩ Ioo t₀ 1 = Ioo t₀ 1 :=
      Set.inter_eq_right.mpr fun z hz ↦ (hg_pos z hz).ne'
    rw [hsupp, Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr ht₀.2
  rw [rankinWeightIntegral_def, intervalIntegral.integral_of_le ht₀.2.le,
    integral_Ioc_eq_integral_Ioo]
  exact mul_pos (inv_pos.mpr hb_pos) hint_pos

/-- Rankin's finite-dimensional spherical cap packing upper bound for angular radius `α` in ambient
dimension `d`: `0` for `d = 0` (`S⁻¹ = ∅`), `2` for `d = 1` (`S⁰ = {±1}`), and
`(1 - cos(2α)) / (2 * √(cos(2α)) * rankinWeightIntegral d √(cos(2α)))` for `d ≥ 2`. -/
def rankinCapBound (α : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0
  else if d = 1 then 2
  else
    (1 - Real.cos (2 * α)) /
      (2 * Real.sqrt (Real.cos (2 * α)) *
        rankinWeightIntegral d (Real.sqrt (Real.cos (2 * α))))

/-- Definitional unfolding of `Metric.rankinCapBound`. -/
theorem rankinCapBound_def (α : ℝ) (d : ℕ) :
    rankinCapBound α d =
      if d = 0 then 0
      else if d = 1 then 2
      else
        (1 - Real.cos (2 * α)) /
          (2 * Real.sqrt (Real.cos (2 * α)) *
            rankinWeightIntegral d (Real.sqrt (Real.cos (2 * α)))) := by
  rfl

/-- In dimension `0`, `Metric.rankinCapBound` equals `0`. -/
@[simp, grind =]
theorem rankinCapBound_zero (α : ℝ) : rankinCapBound α 0 = 0 := by
  rfl

/-- In dimension `1`, `Metric.rankinCapBound` equals `2`. -/
@[simp, grind =]
theorem rankinCapBound_one (α : ℝ) : rankinCapBound α 1 = 2 := by
  rfl

/-- Evaluation of `Metric.rankinCapBound` in ambient dimensions `d ≥ 2`. -/
theorem rankinCapBound_of_two_le {d : ℕ} (hd : 2 ≤ d) (α : ℝ) :
    rankinCapBound α d =
      (1 - Real.cos (2 * α)) /
        (2 * Real.sqrt (Real.cos (2 * α)) *
          rankinWeightIntegral d (Real.sqrt (Real.cos (2 * α)))) := by
  rw [rankinCapBound_def, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma sqrt_cos_two_mul_mem_Ioo {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 4)) :
    Real.sqrt (Real.cos (2 * α)) ∈ Ioo (0 : ℝ) 1 := by
  have hcos_pos : 0 < Real.cos (2 * α) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩
  have hcos_lt : Real.cos (2 * α) < 1 := by
    have hsin_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
    have h1 : 1 - Real.cos (2 * α) = 2 * Real.sin α ^ 2 := by
      have hsq := Real.sin_sq_add_cos_sq α
      rw [Real.cos_two_mul]
      linarith
    nlinarith
  refine ⟨Real.sqrt_pos.mpr hcos_pos, ?_⟩
  rw [Real.sqrt_lt' one_pos, one_pow]
  exact hcos_lt

/-- For every `α ∈ (0, π / 4)` and ambient dimension `d ≥ 1`, `Metric.rankinCapBound α d` is
strictly positive. -/
theorem rankinCapBound_pos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 4)) {d : ℕ} (hd : 1 ≤ d) :
    0 < rankinCapBound α d := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp
  · rw [rankinCapBound_of_two_le hd2]
    have ht₀ := sqrt_cos_two_mul_mem_Ioo hα
    have hcos_pos : 0 < Real.cos (2 * α) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩
    have h1m : 0 < 1 - Real.cos (2 * α) := by
      have hsq : Real.sqrt (Real.cos (2 * α)) ^ 2 = Real.cos (2 * α) := Real.sq_sqrt hcos_pos.le
      nlinarith [ht₀.1, ht₀.2]
    have hw : 0 < rankinWeightIntegral d (Real.sqrt (Real.cos (2 * α))) :=
      rankinWeightIntegral_pos hd2 ⟨by linarith [ht₀.1], ht₀.2⟩
    exact div_pos h1m (mul_pos (mul_pos two_pos ht₀.1) hw)

private lemma integrable_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun _ ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun _ ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Rankin's spherical cap packing bound on `EuclideanSpace ℝ (Fin d)` under pairwise inner-product
separation `⟪p, q⟫ ≤ cos(2α)` for `α ∈ (0, π / 4)` and arbitrary dimension `d : ℕ`. -/
theorem card_le_rankinCapBound_of_inner_le {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 4)) {d : ℕ}
    (S : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hS : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      ⟪(p : EuclideanSpace ℝ (Fin d)), (q : EuclideanSpace ℝ (Fin d))⟫ ≤ Real.cos (2 * α)) :
    (S.card : ℝ) ≤ rankinCapBound α d := by
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [rankinCapBound_zero]
    have hempty : S = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun p _ ↦ ?_
      have h0 : (p : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
      have hnorm : ‖(p : EuclideanSpace ℝ (Fin 0))‖ = 1 := norm_eq_of_mem_sphere p
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    simp [hempty]
  · rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hd0) with hd1 | hd
    · subst hd1
      rw [rankinCapBound_one]
      classical
      let epos : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
        ⟨EuclideanSpace.single 0 1, by simp⟩
      let eneg : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
        ⟨EuclideanSpace.single 0 (-1), by simp⟩
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
        ext i
        simp [Subsingleton.elim i 0]
      have hsub : S ⊆ {epos, eneg} := fun p _ ↦ by
        have hnorm : ‖(p : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by
          rw [norm_eq_of_mem_sphere p, one_pow]
        rw [EuclideanSpace.norm_sq_eq, huniv, Finset.sum_singleton,
          Real.norm_eq_abs, sq_abs] at hnorm
        rcases sq_eq_one_iff.mp hnorm with hp1 | hp1
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          left
          refine Subtype.ext (PiLp.ext fun i ↦ ?_)
          rw [Subsingleton.elim i 0]
          simpa [epos] using hp1
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          right
          refine Subtype.ext (PiLp.ext fun i ↦ ?_)
          rw [Subsingleton.elim i 0]
          simpa [eneg] using hp1
      have hcard : S.card ≤ 2 :=
        (Finset.card_le_card hsub).trans (Finset.card_insert_le epos {eneg})
      exact_mod_cast hcard
    · rw [rankinCapBound_of_two_le hd]
      set t₀ : ℝ := Real.sqrt (Real.cos (2 * α))
      have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := sqrt_cos_two_mul_mem_Ioo hα
      have ht₀_sq : t₀ ^ 2 = Real.cos (2 * α) := Real.sq_sqrt (by
        have hpos : 0 < Real.cos (2 * α) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩
        exact hpos.le)
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
        refine ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), 0, fun h ↦ ?_⟩
        have h1 : (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) ⟨0, by omega⟩ = 0 := by
          rw [h]; rfl
        simp at h1
      set μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
      let f : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
          sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
        fun p y ↦ max 0 (⟪(y : EuclideanSpace ℝ (Fin d)), (p : EuclideanSpace ℝ (Fin d))⟫ - t₀)
      have hf_int : ∀ p ∈ S, Integrable (f p) μ := fun p _ ↦ by
        refine Integrable.of_bound (by fun_prop) (1 + t₀) (Filter.Eventually.of_forall fun y ↦ ?_)
        have hnn : 0 ≤ f p y := le_max_left 0 _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hcs : ⟪(y : EuclideanSpace ℝ (Fin d)), (p : EuclideanSpace ℝ (Fin d))⟫ ≤ 1 := by
          simpa [norm_eq_of_mem_sphere] using
            real_inner_le_norm (y : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d))
        exact max_le (by linarith [ht₀.1]) (by linarith [ht₀.1])
      have hpoint : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ∑ p ∈ S, f p y ≤ (1 - t₀ ^ 2) / (2 * t₀) := fun y ↦
        sum_max_inner_sub_le S (fun p ↦ (p : EuclideanSpace ℝ (Fin d))) ht₀.1 ht₀.2.le
          (fun p _ ↦ norm_eq_of_mem_sphere p)
          (fun p hp q hq hpq ↦ ht₀_sq ▸ hS p hp q hq hpq)
          (norm_eq_of_mem_sphere y)
      have hint_le : ∫ y, (∑ p ∈ S, f p y) ∂μ ≤ (1 - t₀ ^ 2) / (2 * t₀) := by
        calc ∫ y, (∑ p ∈ S, f p y) ∂μ
            ≤ ∫ _, ((1 - t₀ ^ 2) / (2 * t₀)) ∂μ :=
              integral_mono (integrable_sum_fun S hf_int) (integrable_const _) hpoint
          _ = (1 - t₀ ^ 2) / (2 * t₀) := by simp
      rw [integral_sum_fun S hf_int] at hint_le
      have hterm : ∀ p ∈ S, ∫ y, f p y ∂μ = rankinWeightIntegral d t₀ := fun p _ ↦ by
        have heval := integral_max_inner_sub_uniformSphereMeasure
          (E := EuclideanSpace ℝ (Fin d))
          (by rw [finrank_euclideanSpace_fin]; exact hd) (norm_eq_of_mem_sphere p)
          ⟨by linarith [ht₀.1], ht₀.2.le⟩
        rwa [finrank_euclideanSpace_fin] at heval
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at hint_le
      have hw_pos : 0 < rankinWeightIntegral d t₀ :=
        rankinWeightIntegral_pos hd ⟨by linarith [ht₀.1], ht₀.2⟩
      have h2t_pos : 0 < 2 * t₀ := mul_pos two_pos ht₀.1
      rw [← ht₀_sq, le_div_iff₀ (mul_pos h2t_pos hw_pos)]
      have hmul := (le_div_iff₀ h2t_pos).mp hint_le
      linarith

/-- Universe-polymorphic Rankin spherical cap packing bound on any finite-dimensional real inner
product space `E` under pairwise inner-product separation `⟪p, q⟫ ≤ cos(2α)`. -/
theorem card_le_rankinCapBound_finrank_of_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 4))
    (S : Finset (sphere (0 : E) 1))
    (hS : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ⟪(p : E), (q : E)⟫ ≤ Real.cos (2 * α)) :
    (S.card : ℝ) ≤ rankinCapBound α (Module.finrank ℝ E) := by
  classical
  let e := (stdOrthonormalBasis ℝ E).repr
  let φ : sphere (0 : E) 1 → sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 :=
    fun p ↦ ⟨e (p : E), by rw [mem_sphere_zero_iff_norm, e.norm_map, norm_eq_of_mem_sphere]⟩
  have hφ_inj : Function.Injective φ := fun p q hpq ↦
    Subtype.ext (e.injective (Subtype.ext_iff.mp hpq))
  have hcard : (S.image φ).card = S.card := Finset.card_image_of_injective S hφ_inj
  rw [← hcard]
  refine card_le_rankinCapBound_of_inner_le hα (S.image φ) ?_
  intro u hu v hv huv
  rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
  have hpq : p ≠ q := fun h ↦ huv (congrArg φ h)
  change ⟪e (p : E), e (q : E)⟫ ≤ Real.cos (2 * α)
  rw [e.inner_map_map]
  exact hS p hp q hq hpq

/-- Rankin's spherical cap packing bound for pairwise disjoint open spherical caps (allowing
boundary kissing contacts) of angular radius `α ∈ (0, π / 4)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem card_le_rankinCapBound_of_disjoint_openSphericalCap {α : ℝ}
    (hα : α ∈ Ioo 0 (Real.pi / 4)) {d : ℕ}
    (S : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hS : (S : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).PairwiseDisjoint
      fun p ↦ openSphericalCap (p : EuclideanSpace ℝ (Fin d)) (Real.cos α)) :
    (S.card : ℝ) ≤ rankinCapBound α d :=
  card_le_rankinCapBound_of_inner_le hα S fun p hp q hq hpq ↦
    (disjoint_openSphericalCap_cos_iff ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩).mp
      (hS hp hq hpq)

/-- Rankin's spherical cap packing bound for pairwise disjoint closed spherical caps of angular
radius `α ∈ (0, π / 4)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem card_le_rankinCapBound {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 4)) {d : ℕ}
    (S : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hS : (S : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).PairwiseDisjoint
      fun p ↦ closedSphericalCap (p : EuclideanSpace ℝ (Fin d)) (Real.cos α)) :
    (S.card : ℝ) ≤ rankinCapBound α d :=
  card_le_rankinCapBound_of_inner_le hα S fun p hp q hq hpq ↦
    ((disjoint_closedSphericalCap_cos_iff ⟨hα.1, by linarith [hα.2, Real.pi_pos]⟩).mp
      (hS hp hq hpq)).le

end FiniteDimensionalBound

/-! ### Exact High-Dimensional Asymptotics as `d → ∞` -/

section Asymptotics

private lemma inv_beta_div_sqrt_eq {d : ℕ} (hd : 2 ≤ d) :
    (ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2))⁻¹ /
        Real.sqrt ((d : ℝ) / (2 * Real.pi)) =
      (Real.Gamma (((d : ℝ) - 1) / 2 + 1 / 2) / Real.Gamma (((d : ℝ) - 1) / 2)) /
        Real.sqrt ((d : ℝ) / 2) := by
  set a : ℝ := ((d : ℝ) - 1) / 2
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha_pos : 0 < a := by simp only [a]; linarith
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha_pos
  have hGap : 0 < Real.Gamma (a + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hbeta : (ProbabilityTheory.beta (1 / 2) a)⁻¹ =
      (Real.Gamma (a + 1 / 2) / Real.Gamma a) / Real.sqrt Real.pi := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq, add_comm (1 / 2 : ℝ) a]
    field_simp [hpi_pos.ne', hGa.ne', hGap.ne']
  have hden : Real.sqrt Real.pi * Real.sqrt ((d : ℝ) / (2 * Real.pi)) =
      Real.sqrt ((d : ℝ) / 2) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]
    congr 1
    field_simp [Real.pi_ne_zero]
  rw [hbeta, div_div, hden]

/-- As `d → ∞`, the reciprocal central Beta normalizing factor `B(1 / 2, (d - 1) / 2)⁻¹` is
asymptotically equivalent to `√(d / (2π))`. -/
theorem inv_beta_one_half_isEquivalent :
    (fun d : ℕ ↦ (ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2))⁻¹) ~[Filter.atTop]
      fun d : ℕ ↦ Real.sqrt ((d : ℝ) / (2 * Real.pi)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim_sub : ∀ c : ℝ,
      Tendsto (fun d : ℕ ↦ Real.sqrt (1 - c / (d : ℝ))) atTop (𝓝 1) := fun c ↦ by
    have h0 : Tendsto (fun d : ℕ ↦ c / (d : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun d : ℕ ↦ 1 - c / (d : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp h1
    rwa [Real.sqrt_one] at hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim_sub 2) (hlim_sub 1) ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with d hd
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have ha_gt : 1 / 2 < ((d : ℝ) - 1) / 2 := by linarith
    have hlow := sqrt_sub_half_le_Gamma_add_half_div_Gamma ha_gt
    have hquot : Real.sqrt (1 - 2 / (d : ℝ)) =
        Real.sqrt (((d : ℝ) - 1) / 2 - 1 / 2) / Real.sqrt ((d : ℝ) / 2) := by
      rw [← Real.sqrt_div (by linarith)]
      congr 1
      field_simp [(by linarith : (d : ℝ) ≠ 0)]
      ring
    change Real.sqrt (1 - 2 / (d : ℝ)) ≤
      (ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2))⁻¹ /
        Real.sqrt ((d : ℝ) / (2 * Real.pi))
    rw [inv_beta_div_sqrt_eq (by omega : 2 ≤ d), hquot]
    exact div_le_div_of_nonneg_right hlow (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with d hd
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have ha_pos : 0 < ((d : ℝ) - 1) / 2 := by linarith
    have hhigh := Gamma_add_half_div_Gamma_le_sqrt ha_pos
    have hquot : Real.sqrt (1 - 1 / (d : ℝ)) =
        Real.sqrt (((d : ℝ) - 1) / 2) / Real.sqrt ((d : ℝ) / 2) := by
      rw [← Real.sqrt_div ha_pos.le]
      congr 1
      field_simp [(by linarith : (d : ℝ) ≠ 0)]
    change (ProbabilityTheory.beta (1 / 2) (((d : ℝ) - 1) / 2))⁻¹ /
        Real.sqrt ((d : ℝ) / (2 * Real.pi)) ≤ Real.sqrt (1 - 1 / (d : ℝ))
    rw [inv_beta_div_sqrt_eq (by omega : 2 ≤ d), hquot]
    exact div_le_div_of_nonneg_right hhigh (Real.sqrt_nonneg _)

private lemma integral_sub_mul_exp_neg_mul {t₀ b c : ℝ} (hc : 0 < c) :
    ∫ z in t₀..b, (z - t₀) * Real.exp (-c * (z - t₀)) =
      (1 - (1 + c * (b - t₀)) * Real.exp (-c * (b - t₀))) / c ^ 2 := by
  let F : ℝ → ℝ := fun z ↦ -((1 + c * (z - t₀)) / c ^ 2) * Real.exp (-c * (z - t₀))
  have hderiv : ∀ z ∈ uIcc t₀ b, HasDerivAt F ((z - t₀) * Real.exp (-c * (z - t₀))) z := by
    intro z _
    have h1 : HasDerivAt (fun w : ℝ ↦ 1 + c * (w - t₀)) c z := by
      simpa using (((hasDerivAt_id z).sub_const t₀).const_mul c).const_add 1
    have h2 : HasDerivAt (fun w : ℝ ↦ -((1 + c * (w - t₀)) / c ^ 2)) (-(c / c ^ 2)) z :=
      (h1.div_const (c ^ 2)).neg
    have h3 : HasDerivAt (fun w : ℝ ↦ Real.exp (-c * (w - t₀)))
        (Real.exp (-c * (z - t₀)) * (-c)) z := by
      have hlin : HasDerivAt (fun w : ℝ ↦ -c * (w - t₀)) (-c) z := by
        simpa only [mul_one, id_eq] using ((hasDerivAt_id z).sub_const t₀).const_mul (-c)
      exact hlin.exp
    refine (h2.mul h3).congr_deriv ?_
    field_simp [hc.ne']
    ring
  have hint : IntervalIntegrable (fun z : ℝ ↦ (z - t₀) * Real.exp (-c * (z - t₀))) volume t₀ b :=
    Continuous.intervalIntegrable (by fun_prop) t₀ b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self, mul_zero, add_zero, Real.exp_zero, mul_one]
  ring

private lemma one_add_mul_exp_neg_le {x : ℝ} (hx : 1 ≤ x) :
    (1 + x) * Real.exp (-x) ≤ 54 / x ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have h1 : 1 + x / 3 ≤ Real.exp (x / 3) := by linarith [Real.add_one_le_exp (x / 3)]
  have h2 : (1 + x / 3) ^ 3 ≤ Real.exp x := by
    have hexp : Real.exp x = Real.exp (x / 3) ^ 3 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [hexp]
    exact pow_le_pow_left₀ (by positivity) h1 3
  have h3 : x ^ 3 / 27 ≤ Real.exp x := by nlinarith
  have h4 : 1 + x ≤ 2 * x := by linarith
  rw [Real.exp_neg, ← div_eq_mul_inv]
  calc (1 + x) / Real.exp x
      ≤ (2 * x) / Real.exp x := div_le_div_of_nonneg_right h4 (Real.exp_pos x).le
    _ ≤ (2 * x) / (x ^ 3 / 27) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h3
    _ = 54 / x ^ 2 := by field_simp [hx_pos.ne']; ring

private lemma exp_neg_div_one_sub_le {w : ℝ} (hw₁ : w < 1) :
    Real.exp (-(w / (1 - w))) ≤ 1 - w := by
  have hsub : 0 < 1 - w := sub_pos.mpr hw₁
  have h1 : 1 / (1 - w) ≤ Real.exp (w / (1 - w)) := by
    have heq : w / (1 - w) + 1 = 1 / (1 - w) := by field_simp [hsub.ne']; ring
    linarith [Real.add_one_le_exp (w / (1 - w))]
  have h2 := mul_le_mul_of_nonneg_right h1
    (mul_pos hsub (Real.exp_pos (-(w / (1 - w))))).le
  have hleft : 1 / (1 - w) * ((1 - w) * Real.exp (-(w / (1 - w)))) =
      Real.exp (-(w / (1 - w))) := by field_simp [hsub.ne']
  have hright : Real.exp (w / (1 - w)) * ((1 - w) * Real.exp (-(w / (1 - w)))) = 1 - w := by
    calc Real.exp (w / (1 - w)) * ((1 - w) * Real.exp (-(w / (1 - w))))
        = (1 - w) * (Real.exp (w / (1 - w)) * Real.exp (-(w / (1 - w)))) := by ring
      _ = (1 - w) * Real.exp 0 := by rw [← Real.exp_add, add_neg_cancel]
      _ = 1 - w := by simp
  linarith

private lemma integral_sub_mul_one_sub_sq_rpow_le {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    {d : ℕ} (hd : 4 ≤ d) :
    (∫ z in t₀..1, (z - t₀) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2)) ≤
      (1 - t₀ ^ 2) ^ (((d : ℝ) + 1) / 2) / (((d : ℝ) - 3) ^ 2 * t₀ ^ 2) := by
  set m : ℝ := ((d : ℝ) - 3) / 2
  have hd_real : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm_pos : 0 < m := by simp only [m]; linarith
  have h1m_pos : 0 < 1 - t₀ ^ 2 := by nlinarith [ht₀.1, ht₀.2]
  set c : ℝ := 2 * m * t₀ / (1 - t₀ ^ 2)
  have hc_pos : 0 < c := div_pos (mul_pos (mul_pos two_pos hm_pos) ht₀.1) h1m_pos
  have hcont_lhs : Continuous (fun z : ℝ ↦ (z - t₀) * (1 - z ^ 2) ^ m) :=
    (continuous_id.sub continuous_const).mul
      ((continuous_const.sub (continuous_id.pow 2)).rpow_const fun _ ↦ Or.inr hm_pos.le)
  have hcont_rhs : Continuous (fun z : ℝ ↦
      (1 - t₀ ^ 2) ^ m * ((z - t₀) * Real.exp (-c * (z - t₀)))) := by fun_prop
  have hmono : ∀ z ∈ Icc t₀ 1,
      (z - t₀) * (1 - z ^ 2) ^ m ≤
        (1 - t₀ ^ 2) ^ m * ((z - t₀) * Real.exp (-c * (z - t₀))) := by
    intro z hz
    have hzt_nn : 0 ≤ z - t₀ := sub_nonneg.mpr hz.1
    have h1z_nn : 0 ≤ 1 - z ^ 2 := by nlinarith [ht₀.1, hz.1, hz.2]
    have hlin : 1 - z ^ 2 ≤ (1 - t₀ ^ 2) * (1 - (2 * t₀ / (1 - t₀ ^ 2)) * (z - t₀)) := by
      have hring : (1 - t₀ ^ 2) * (1 - (2 * t₀ / (1 - t₀ ^ 2)) * (z - t₀)) =
          (1 - t₀ ^ 2) - 2 * t₀ * (z - t₀) := by field_simp [h1m_pos.ne']
      rw [hring]
      nlinarith
    have hexp_le : 1 - (2 * t₀ / (1 - t₀ ^ 2)) * (z - t₀) ≤
        Real.exp (-(2 * t₀ / (1 - t₀ ^ 2)) * (z - t₀)) := by
      have h := Real.add_one_le_exp (-(2 * t₀ / (1 - t₀ ^ 2)) * (z - t₀))
      linarith
    have hprod_le : 1 - z ^ 2 ≤
        (1 - t₀ ^ 2) * Real.exp (-(2 * t₀ / (1 - t₀ ^ 2)) * (z - t₀)) :=
      hlin.trans (mul_le_mul_of_nonneg_left hexp_le h1m_pos.le)
    have hrpow : (1 - z ^ 2) ^ m ≤
        ((1 - t₀ ^ 2) * Real.exp (-(2 * t₀ / (1 - t₀ ^ 2)) * (z - t₀))) ^ m :=
      Real.rpow_le_rpow h1z_nn hprod_le hm_pos.le
    rw [Real.mul_rpow h1m_pos.le (Real.exp_pos _).le,
      Real.rpow_def_of_pos (Real.exp_pos _) m, Real.log_exp] at hrpow
    have hcm : -(2 * t₀ / (1 - t₀ ^ 2)) * (z - t₀) * m = -c * (z - t₀) := by
      simp only [c]; ring
    rw [hcm] at hrpow
    calc (z - t₀) * (1 - z ^ 2) ^ m
        ≤ (z - t₀) * ((1 - t₀ ^ 2) ^ m * Real.exp (-c * (z - t₀))) :=
          mul_le_mul_of_nonneg_left hrpow hzt_nn
      _ = (1 - t₀ ^ 2) ^ m * ((z - t₀) * Real.exp (-c * (z - t₀))) := by ring
  calc ∫ z in t₀..1, (z - t₀) * (1 - z ^ 2) ^ m
      ≤ ∫ z in t₀..1, (1 - t₀ ^ 2) ^ m * ((z - t₀) * Real.exp (-c * (z - t₀))) :=
        intervalIntegral.integral_mono_on ht₀.2.le
          (hcont_lhs.intervalIntegrable t₀ 1) (hcont_rhs.intervalIntegrable t₀ 1) hmono
    _ = (1 - t₀ ^ 2) ^ m * ∫ z in t₀..1, (z - t₀) * Real.exp (-c * (z - t₀)) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (1 - t₀ ^ 2) ^ m * (1 / c ^ 2) := by
        rw [integral_sub_mul_exp_neg_mul hc_pos]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h1m_pos.le m)
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg c)
        have hpos : 0 ≤ (1 + c * (1 - t₀)) * Real.exp (-c * (1 - t₀)) :=
          mul_nonneg (by nlinarith [ht₀.2, hc_pos]) (Real.exp_pos _).le
        linarith
    _ = (1 - t₀ ^ 2) ^ (((d : ℝ) + 1) / 2) / (((d : ℝ) - 3) ^ 2 * t₀ ^ 2) := by
        have hpow_add : (1 - t₀ ^ 2) ^ m * (1 - t₀ ^ 2) ^ (2 : ℕ) =
            (1 - t₀ ^ 2) ^ (((d : ℝ) + 1) / 2) := by
          rw [← Real.rpow_natCast (1 - t₀ ^ 2) 2, ← Real.rpow_add h1m_pos]
          congr 1
          simp only [m]
          ring
        have hc_sq : 1 / c ^ 2 = (1 - t₀ ^ 2) ^ (2 : ℕ) / (((d : ℝ) - 3) ^ 2 * t₀ ^ 2) := by
          simp only [c, m]
          field_simp [h1m_pos.ne', ht₀.1.ne', (by linarith : (d : ℝ) - 3 ≠ 0)]
        rw [hc_sq, mul_div_assoc', hpow_add]

private lemma integral_sub_mul_one_sub_sq_rpow_ge {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    {d : ℕ} (hd : 4 ≤ d) {η : ℝ} (hη_pos : 0 < η) (hη_lt : t₀ + η < 1) :
    let c' : ℝ := ((d : ℝ) - 3) * (2 * t₀ + η) / (2 * (1 - (t₀ + η) ^ 2))
    (1 - t₀ ^ 2) ^ (((d : ℝ) - 3) / 2) *
        ((1 - (1 + c' * η) * Real.exp (-c' * η)) / c' ^ 2) ≤
      ∫ z in t₀..1, (z - t₀) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  intro c'
  set m : ℝ := ((d : ℝ) - 3) / 2
  have hd_real : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm_pos : 0 < m := by simp only [m]; linarith
  have h1m_pos : 0 < 1 - t₀ ^ 2 := by nlinarith [ht₀.1, ht₀.2]
  have h1mη_pos : 0 < 1 - (t₀ + η) ^ 2 := by nlinarith [ht₀.1, hη_pos, hη_lt]
  have hc'_pos : 0 < c' :=
    div_pos (mul_pos (by linarith) (by linarith [ht₀.1])) (mul_pos two_pos h1mη_pos)
  have hcont_rhs : Continuous (fun z : ℝ ↦ (z - t₀) * (1 - z ^ 2) ^ m) :=
    (continuous_id.sub continuous_const).mul
      ((continuous_const.sub (continuous_id.pow 2)).rpow_const fun _ ↦ Or.inr hm_pos.le)
  have hcont_lhs : Continuous (fun z : ℝ ↦
      (1 - t₀ ^ 2) ^ m * ((z - t₀) * Real.exp (-c' * (z - t₀)))) := by fun_prop
  have hmono : ∀ z ∈ Icc t₀ (t₀ + η),
      (1 - t₀ ^ 2) ^ m * ((z - t₀) * Real.exp (-c' * (z - t₀))) ≤
        (z - t₀) * (1 - z ^ 2) ^ m := by
    intro z hz
    have hzt_nn : 0 ≤ z - t₀ := sub_nonneg.mpr hz.1
    have hz_lt1 : z < 1 := lt_of_le_of_lt hz.2 hη_lt
    set w : ℝ := (z ^ 2 - t₀ ^ 2) / (1 - t₀ ^ 2)
    have h1mw : 1 - w = (1 - z ^ 2) / (1 - t₀ ^ 2) := by
      simp only [w]
      field_simp [h1m_pos.ne']
      ring
    have h1z_pos : 0 < 1 - z ^ 2 := by nlinarith [ht₀.1, hz.1, hz_lt1]
    have hw₁ : w < 1 := by
      have hpos : 0 < 1 - w := h1mw ▸ div_pos h1z_pos h1m_pos
      linarith
    have hw_ratio : w / (1 - w) ≤ ((2 * t₀ + η) / (1 - (t₀ + η) ^ 2)) * (z - t₀) := by
      have hquot : w / (1 - w) = (z + t₀) * (z - t₀) / (1 - z ^ 2) := by
        rw [h1mw]
        simp only [w]
        field_simp [h1m_pos.ne', h1z_pos.ne']
        ring
      rw [hquot]
      have hnum : (z + t₀) * (z - t₀) ≤ (2 * t₀ + η) * (z - t₀) :=
        mul_le_mul_of_nonneg_right (by linarith [hz.2]) hzt_nn
      have hden : 1 - (t₀ + η) ^ 2 ≤ 1 - z ^ 2 := by nlinarith [ht₀.1, hz.1, hz.2]
      calc (z + t₀) * (z - t₀) / (1 - z ^ 2)
          ≤ (2 * t₀ + η) * (z - t₀) / (1 - z ^ 2) :=
            div_le_div_of_nonneg_right hnum h1z_pos.le
        _ ≤ (2 * t₀ + η) * (z - t₀) / (1 - (t₀ + η) ^ 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (by linarith [ht₀.1]) hzt_nn) h1mη_pos hden
        _ = ((2 * t₀ + η) / (1 - (t₀ + η) ^ 2)) * (z - t₀) := by ring
    have hexp1 : Real.exp (-(((2 * t₀ + η) / (1 - (t₀ + η) ^ 2)) * (z - t₀))) ≤
        (1 - z ^ 2) / (1 - t₀ ^ 2) := by
      rw [← h1mw]
      exact (Real.exp_le_exp.mpr (neg_le_neg hw_ratio)).trans (exp_neg_div_one_sub_le hw₁)
    have hprod : (1 - t₀ ^ 2) *
        Real.exp (-(((2 * t₀ + η) / (1 - (t₀ + η) ^ 2)) * (z - t₀))) ≤ 1 - z ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hexp1 h1m_pos.le
      rwa [mul_div_cancel₀ _ h1m_pos.ne'] at h
    have hrpow : ((1 - t₀ ^ 2) *
        Real.exp (-(((2 * t₀ + η) / (1 - (t₀ + η) ^ 2)) * (z - t₀)))) ^ m ≤ (1 - z ^ 2) ^ m :=
      Real.rpow_le_rpow (mul_nonneg h1m_pos.le (Real.exp_pos _).le) hprod hm_pos.le
    rw [Real.mul_rpow h1m_pos.le (Real.exp_pos _).le,
      Real.rpow_def_of_pos (Real.exp_pos _) m, Real.log_exp] at hrpow
    have hcm : -(((2 * t₀ + η) / (1 - (t₀ + η) ^ 2)) * (z - t₀)) * m = -c' * (z - t₀) := by
      simp only [c', m]
      field_simp [h1mη_pos.ne']
    rw [hcm] at hrpow
    calc (1 - t₀ ^ 2) ^ m * ((z - t₀) * Real.exp (-c' * (z - t₀)))
        = (z - t₀) * ((1 - t₀ ^ 2) ^ m * Real.exp (-c' * (z - t₀))) := by ring
      _ ≤ (z - t₀) * (1 - z ^ 2) ^ m := mul_le_mul_of_nonneg_left hrpow hzt_nn
  have hsub_int : ∫ z in t₀..(t₀ + η), (z - t₀) * (1 - z ^ 2) ^ m ≤
      ∫ z in t₀..1, (z - t₀) * (1 - z ^ 2) ^ m := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_rhs.intervalIntegrable t₀ (t₀ + η))
      (hcont_rhs.intervalIntegrable (t₀ + η) 1)]
    have htail : 0 ≤ ∫ z in (t₀ + η)..1, (z - t₀) * (1 - z ^ 2) ^ m := by
      refine intervalIntegral.integral_nonneg hη_lt.le fun z hz ↦ ?_
      have h1z : 0 ≤ 1 - z ^ 2 := by nlinarith [ht₀.1, hη_pos, hz.1, hz.2]
      exact mul_nonneg (by linarith [hη_pos, hz.1]) (Real.rpow_nonneg h1z m)
    linarith
  refine le_trans ?_ hsub_int
  calc (1 - t₀ ^ 2) ^ m * ((1 - (1 + c' * η) * Real.exp (-c' * η)) / c' ^ 2)
      = (1 - t₀ ^ 2) ^ m * ∫ z in t₀..(t₀ + η), (z - t₀) * Real.exp (-c' * (z - t₀)) := by
        rw [integral_sub_mul_exp_neg_mul hc'_pos]
        simp only [add_sub_cancel_left]
    _ = ∫ z in t₀..(t₀ + η), (1 - t₀ ^ 2) ^ m * ((z - t₀) * Real.exp (-c' * (z - t₀))) :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ z in t₀..(t₀ + η), (z - t₀) * (1 - z ^ 2) ^ m :=
        intervalIntegral.integral_mono_on (by linarith)
          (hcont_lhs.intervalIntegrable t₀ (t₀ + η))
          (hcont_rhs.intervalIntegrable t₀ (t₀ + η)) hmono

private lemma integral_sub_mul_one_sub_sq_rpow_ratio_ge {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    {d : ℕ} (hd : 6 ≤ d)
    (hη_half : (Real.sqrt (Real.sqrt (d : ℝ)))⁻¹ < (1 - t₀) / 2)
    (hq_big : 2 / t₀ ≤ Real.sqrt (Real.sqrt (d : ℝ))) :
    let q : ℝ := Real.sqrt (Real.sqrt (d : ℝ))
    let η : ℝ := q⁻¹
    (1 - 54 / ((t₀ / 2) * q) ^ 2) *
        (((d : ℝ) / ((d : ℝ) - 3)) ^ 2 *
          ((1 - (t₀ + η) ^ 2) / (1 - t₀ ^ 2)) ^ 2 *
          ((2 * t₀) / (2 * t₀ + η)) ^ 2) ≤
      (∫ z in t₀..1, (z - t₀) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2)) /
        ((1 - t₀ ^ 2) ^ (((d : ℝ) + 1) / 2) / ((d : ℝ) ^ 2 * t₀ ^ 2)) := by
  intro q η
  have ht₀_pos : 0 < t₀ := ht₀.1
  have h1m_pos : 0 < 1 - t₀ ^ 2 := by nlinarith [ht₀.1, ht₀.2]
  have hd_real : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hη_pos : 0 < η := inv_pos.mpr hq_pos
  have hη_lt : t₀ + η < 1 := by linarith [ht₀.2]
  have h1mη_pos : 0 < 1 - (t₀ + η) ^ 2 := by nlinarith [ht₀_pos, hη_pos, hη_lt]
  have h1mη_le : 1 - (t₀ + η) ^ 2 ≤ 1 := by nlinarith
  set c' : ℝ := ((d : ℝ) - 3) * (2 * t₀ + η) / (2 * (1 - (t₀ + η) ^ 2))
  set A : ℝ := (1 - t₀ ^ 2) ^ (((d : ℝ) + 1) / 2) / ((d : ℝ) ^ 2 * t₀ ^ 2)
  set R : ℝ := ((d : ℝ) / ((d : ℝ) - 3)) ^ 2 *
    ((1 - (t₀ + η) ^ 2) / (1 - t₀ ^ 2)) ^ 2 * ((2 * t₀) / (2 * t₀ + η)) ^ 2
  have hlow := integral_sub_mul_one_sub_sq_rpow_ge ht₀ (by omega : 4 ≤ d) hη_pos hη_lt
  have hq4 : q ^ 4 = (d : ℝ) := by
    have hsq1 : q ^ 2 = Real.sqrt (d : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (d : ℝ)) ^ 2 := by rw [hsq1]
      _ = (d : ℝ) := Real.sq_sqrt (by linarith)
  have hq_ge1 : 1 ≤ q := by
    by_contra! hlt1
    have hlt4 : q ^ 4 < 1 := pow_lt_one₀ hq_pos.le hlt1 (by norm_num)
    linarith [hq4]
  have hc'η_ge : (t₀ / 2) * q ≤ c' * η := by
    have hd3 : (d : ℝ) / 2 ≤ (d : ℝ) - 3 := by linarith
    have h2t : 2 * t₀ ≤ 2 * t₀ + η := by linarith
    have hc'_ge : (d : ℝ) * t₀ / 2 ≤ c' := by
      calc (d : ℝ) * t₀ / 2
          = ((d : ℝ) / 2) * (2 * t₀) / 2 := by ring
        _ ≤ ((d : ℝ) - 3) * (2 * t₀ + η) / 2 := by
            refine div_le_div_of_nonneg_right ?_ two_pos.le
            exact mul_le_mul hd3 h2t (mul_pos two_pos ht₀_pos).le (by linarith)
        _ ≤ ((d : ℝ) - 3) * (2 * t₀ + η) / (2 * (1 - (t₀ + η) ^ 2)) := by
            refine div_le_div_of_nonneg_left
              (mul_nonneg (by linarith) (by linarith)) (mul_pos two_pos h1mη_pos) ?_
            linarith
    calc (t₀ / 2) * q
        ≤ (t₀ / 2) * q ^ 3 := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg ht₀_pos.le two_pos.le)
          nlinarith [sq_nonneg (q - 1), hq_ge1]
      _ = ((d : ℝ) * t₀ / 2) * η := by
          simp only [η]
          rw [← hq4]
          field_simp [hq_pos.ne']
      _ ≤ c' * η := mul_le_mul_of_nonneg_right hc'_ge hη_pos.le
  have h1_le_tq : 1 ≤ (t₀ / 2) * q := by
    have h := mul_le_mul_of_nonneg_left hq_big (div_nonneg ht₀_pos.le two_pos.le)
    have h1 : (t₀ / 2) * (2 / t₀) = 1 := by field_simp [ht₀_pos.ne']
    linarith
  have hrem_le : (1 + c' * η) * Real.exp (-c' * η) ≤ 54 / ((t₀ / 2) * q) ^ 2 := by
    have heq : -c' * η = -(c' * η) := by ring
    rw [heq]
    refine (one_add_mul_exp_neg_le (h1_le_tq.trans hc'η_ge)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num)
      (pow_pos (mul_pos (div_pos ht₀_pos two_pos) hq_pos) 2)
      (pow_le_pow_left₀ (mul_nonneg (div_nonneg ht₀_pos.le two_pos.le) hq_pos.le) hc'η_ge 2)
  have hA_pos : 0 < A :=
    div_pos (Real.rpow_pos_of_pos h1m_pos _)
      (mul_pos (pow_pos (by linarith : (0 : ℝ) < d) 2) (pow_pos ht₀_pos 2))
  have hpow_add : (1 - t₀ ^ 2) ^ (((d : ℝ) + 1) / 2) =
      (1 - t₀ ^ 2) ^ (((d : ℝ) - 3) / 2) * (1 - t₀ ^ 2) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast (1 - t₀ ^ 2) 2, ← Real.rpow_add h1m_pos]
    congr 1
    ring
  have hratio_eq : ((1 - t₀ ^ 2) ^ (((d : ℝ) - 3) / 2) / c' ^ 2) / A = R := by
    simp only [A, R, c']
    rw [hpow_add]
    have hc_pos : (1 - t₀ ^ 2) ^ (((d : ℝ) - 3) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos h1m_pos _).ne'
    have hd_ne : (d : ℝ) ≠ 0 := by linarith
    have hd3_ne : (d : ℝ) - 3 ≠ 0 := by linarith
    have h2t_ne : 2 * t₀ + η ≠ 0 := by linarith [ht₀_pos]
    field_simp [hc_pos, h1m_pos.ne', h1mη_pos.ne', hd_ne, hd3_ne, ht₀_pos.ne', h2t_ne]
  have hR_nn : 0 ≤ R :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  calc (1 - 54 / ((t₀ / 2) * q) ^ 2) * R
      ≤ (1 - (1 + c' * η) * Real.exp (-c' * η)) * R :=
        mul_le_mul_of_nonneg_right (by linarith) hR_nn
    _ = ((1 - t₀ ^ 2) ^ (((d : ℝ) - 3) / 2) *
          ((1 - (1 + c' * η) * Real.exp (-c' * η)) / c' ^ 2)) / A := by
        rw [← hratio_eq]
        ring
    _ ≤ (∫ z in t₀..1, (z - t₀) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2)) / A :=
        div_le_div_of_nonneg_right hlow hA_pos.le

/-- For any fixed `t₀ ∈ (0, 1)`, the Beta-slice integral
`∫ z in t₀..1, (z - t₀) * (1 - z ^ 2) ^ ((d - 3) / 2)` is asymptotically equivalent as `d → ∞`
to `(1 - t₀ ^ 2) ^ ((d + 1) / 2) / (d ^ 2 * t₀ ^ 2)`. -/
theorem integral_sub_mul_one_sub_sq_rpow_isEquivalent {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    (fun d : ℕ ↦ ∫ z in t₀..1, (z - t₀) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2)) ~[Filter.atTop]
      fun d : ℕ ↦ (1 - t₀ ^ 2) ^ (((d : ℝ) + 1) / 2) / ((d : ℝ) ^ 2 * t₀ ^ 2) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have ht₀_pos : 0 < t₀ := ht₀.1
  have h1m_pos : 0 < 1 - t₀ ^ 2 := by nlinarith [ht₀.1, ht₀.2]
  set A : ℕ → ℝ := fun d ↦ (1 - t₀ ^ 2) ^ (((d : ℝ) + 1) / 2) / ((d : ℝ) ^ 2 * t₀ ^ 2)
  set q : ℕ → ℝ := fun d ↦ Real.sqrt (Real.sqrt (d : ℝ))
  set η : ℕ → ℝ := fun d ↦ (q d)⁻¹
  have hq_atTop : Tendsto q atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hη_zero : Tendsto η atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hq_atTop
  have hd_ratio : Tendsto (fun d : ℕ ↦ ((d : ℝ) / ((d : ℝ) - 3)) ^ 2) atTop (𝓝 1) := by
    have h0 : Tendsto (fun d : ℕ ↦ (1 - 3 / (d : ℝ))⁻¹) atTop (𝓝 1) := by
      have h3 : Tendsto (fun d : ℕ ↦ 1 - 3 / (d : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa using h3.inv₀ one_ne_zero
    have hpow : Tendsto (fun d : ℕ ↦ ((1 - 3 / (d : ℝ))⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using h0.pow 2
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with d hd
    have hd_r : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_ne : (d : ℝ) ≠ 0 := by linarith
    have hd3_ne : (d : ℝ) - 3 ≠ 0 := by linarith
    congr 1
    field_simp [hd_ne, hd3_ne]
  set R : ℕ → ℝ := fun d ↦
    ((d : ℝ) / ((d : ℝ) - 3)) ^ 2 *
      ((1 - (t₀ + η d) ^ 2) / (1 - t₀ ^ 2)) ^ 2 *
      ((2 * t₀) / (2 * t₀ + η d)) ^ 2
  have hR_one : Tendsto R atTop (𝓝 1) := by
    have ht1 : Tendsto (fun d : ℕ ↦ ((1 - (t₀ + η d) ^ 2) / (1 - t₀ ^ 2)) ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun d : ℕ ↦ t₀ + η d) atTop (𝓝 t₀) := by
        simpa using (tendsto_const_nhds (x := t₀)).add hη_zero
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (h1.pow 2)).div_const (1 - t₀ ^ 2)
      rw [div_self h1m_pos.ne'] at h2
      simpa using h2.pow 2
    have ht2 : Tendsto (fun d : ℕ ↦ ((2 * t₀) / (2 * t₀ + η d)) ^ 2) atTop (𝓝 1) := by
      have h2t_ne : 2 * t₀ ≠ 0 := mul_ne_zero two_ne_zero ht₀_pos.ne'
      have h1 : Tendsto (fun d : ℕ ↦ 2 * t₀ + η d) atTop (𝓝 (2 * t₀)) := by
        simpa using (tendsto_const_nhds (x := 2 * t₀)).add hη_zero
      have h2 := (tendsto_const_nhds (x := 2 * t₀)).div h1 h2t_ne
      rw [div_self h2t_ne] at h2
      simpa using h2.pow 2
    simpa only [R, one_mul] using (hd_ratio.mul ht1).mul ht2
  set rem : ℕ → ℝ := fun d ↦ 54 / ((t₀ / 2) * q d) ^ 2
  have hrem_zero : Tendsto rem atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ ↦ (t₀ / 2) * q d) atTop atTop :=
      Tendsto.const_mul_atTop (div_pos ht₀_pos two_pos) hq_atTop
    have h2 : Tendsto (fun d : ℕ ↦ ((t₀ / 2) * q d) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
    exact tendsto_const_nhds.div_atTop h2
  have hL_one : Tendsto (fun d : ℕ ↦ (1 - rem d) * R d) atTop (𝓝 1) := by
    have h1 : Tendsto (fun d : ℕ ↦ 1 - rem d) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrem_zero
    simpa using h1.mul hR_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_one hd_ratio ?_ ?_
  · have hev_η : ∀ᶠ d : ℕ in atTop, η d < (1 - t₀) / 2 :=
      hη_zero.eventually (gt_mem_nhds (by linarith [ht₀.2]))
    have hev_q : ∀ᶠ d : ℕ in atTop, 2 / t₀ ≤ q d :=
      hq_atTop.eventually_ge_atTop (2 / t₀)
    filter_upwards [eventually_ge_atTop (6 : ℕ), hev_η, hev_q] with d hd hη_half hq_big
    exact integral_sub_mul_one_sub_sq_rpow_ratio_ge ht₀ hd hη_half hq_big
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with d hd
    have hd_real : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hup := integral_sub_mul_one_sub_sq_rpow_le ht₀ hd
    have hA_pos : 0 < A d :=
      div_pos (Real.rpow_pos_of_pos h1m_pos _)
        (mul_pos (pow_pos (by linarith : (0 : ℝ) < d) 2) (pow_pos ht₀_pos 2))
    calc (∫ z in t₀..1, (z - t₀) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2)) / A d
        ≤ ((1 - t₀ ^ 2) ^ (((d : ℝ) + 1) / 2) / (((d : ℝ) - 3) ^ 2 * t₀ ^ 2)) / A d :=
          div_le_div_of_nonneg_right hup hA_pos.le
      _ = ((d : ℝ) / ((d : ℝ) - 3)) ^ 2 := by
          simp only [A]
          have hc_ne : (1 - t₀ ^ 2) ^ (((d : ℝ) + 1) / 2) ≠ 0 :=
            (Real.rpow_pos_of_pos h1m_pos _).ne'
          field_simp [hc_ne, ht₀_pos.ne', (by linarith : (d : ℝ) ≠ 0),
            (by linarith : (d : ℝ) - 3 ≠ 0)]

/-- Exact `Filter.atTop` asymptotic equivalence for `Metric.rankinWeightIntegral d t₀` as `d → ∞`
at any fixed threshold `t₀ ∈ (0, 1)`. -/
theorem rankinWeightIntegral_isEquivalent {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    (fun d : ℕ ↦ rankinWeightIntegral d t₀) ~[Filter.atTop]
      fun d : ℕ ↦
        Real.sqrt ((d : ℝ) / (2 * Real.pi)) *
          ((1 - t₀ ^ 2) ^ (((d : ℝ) + 1) / 2) / ((d : ℝ) ^ 2 * t₀ ^ 2)) :=
  inv_beta_one_half_isEquivalent.mul (integral_sub_mul_one_sub_sq_rpow_isEquivalent ht₀)

/-- Exact high-dimensional asymptotic equivalence for Rankin's spherical cap packing bound: for any
fixed angular radius `α ∈ (0, π / 4)`, as `d → ∞`,
`rankinCapBound α d ~ √(π * d ^ 3 * cos(2α) / 2) / (√2 * sin α) ^ (d - 1)`. -/
theorem rankinCapBound_isEquivalent {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 4)) :
    rankinCapBound α ~[Filter.atTop]
      fun d : ℕ ↦
        Real.sqrt (Real.pi * (d : ℝ) ^ 3 * Real.cos (2 * α) / 2) /
          (Real.sqrt 2 * Real.sin α) ^ (d - 1) := by
  set t₀ : ℝ := Real.sqrt (Real.cos (2 * α))
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := sqrt_cos_two_mul_mem_Ioo hα
  have ht₀_pos : 0 < t₀ := ht₀.1
  have hcos_pos : 0 < Real.cos (2 * α) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩
  have ht₀_sq : t₀ ^ 2 = Real.cos (2 * α) := Real.sq_sqrt hcos_pos.le
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have h1m_eq : 1 - t₀ ^ 2 = (Real.sqrt 2 * Real.sin α) ^ 2 := by
    rw [ht₀_sq, mul_pow, Real.sq_sqrt two_pos.le, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq α
    linarith
  have h1m_pos : 0 < 1 - t₀ ^ 2 := by nlinarith [ht₀.1, ht₀.2]
  have hbase : (fun d : ℕ ↦ (1 - t₀ ^ 2) / (2 * t₀ * rankinWeightIntegral d t₀)) ~[Filter.atTop]
      fun d : ℕ ↦
        (1 - t₀ ^ 2) /
          (2 * t₀ *
            (Real.sqrt ((d : ℝ) / (2 * Real.pi)) *
              ((1 - t₀ ^ 2) ^ (((d : ℝ) + 1) / 2) / ((d : ℝ) ^ 2 * t₀ ^ 2)))) :=
    Asymptotics.IsEquivalent.refl.div
      (Asymptotics.IsEquivalent.refl.mul (rankinWeightIntegral_isEquivalent ht₀))
  have heq1 : rankinCapBound α =ᶠ[Filter.atTop]
      fun d : ℕ ↦ (1 - t₀ ^ 2) / (2 * t₀ * rankinWeightIntegral d t₀) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
    rw [rankinCapBound_of_two_le hd, ht₀_sq]
  have heq2 : (fun d : ℕ ↦
      (1 - t₀ ^ 2) /
        (2 * t₀ *
          (Real.sqrt ((d : ℝ) / (2 * Real.pi)) *
            ((1 - t₀ ^ 2) ^ (((d : ℝ) + 1) / 2) / ((d : ℝ) ^ 2 * t₀ ^ 2))))) =ᶠ[Filter.atTop]
      fun d : ℕ ↦
        Real.sqrt (Real.pi * (d : ℝ) ^ 3 * Real.cos (2 * α) / 2) /
          (Real.sqrt 2 * Real.sin α) ^ (d - 1) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hrpow_eq : (1 - t₀ ^ 2) ^ (((d : ℝ) + 1) / 2) =
        (1 - t₀ ^ 2) * (Real.sqrt 2 * Real.sin α) ^ (d - 1) := by
      have hsplit : ((d : ℝ) + 1) / 2 = 1 + ((d : ℝ) - 1) / 2 := by ring
      rw [hsplit, Real.rpow_add h1m_pos, Real.rpow_one]
      congr 1
      have h2s_pos : 0 < Real.sqrt 2 * Real.sin α := mul_pos (Real.sqrt_pos.mpr two_pos) hsin_pos
      rw [h1m_eq, ← Real.rpow_natCast (Real.sqrt 2 * Real.sin α) 2,
        ← Real.rpow_mul h2s_pos.le]
      have hexp : ((2 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2) = ((d - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        ring
      rw [hexp, Real.rpow_natCast]
    have hpref_eq : (d : ℝ) ^ 2 * t₀ ^ 2 / (2 * t₀ * Real.sqrt ((d : ℝ) / (2 * Real.pi))) =
        Real.sqrt (Real.pi * (d : ℝ) ^ 3 * Real.cos (2 * α) / 2) := by
      have hlhs_nn : 0 ≤ (d : ℝ) ^ 2 * t₀ ^ 2 /
          (2 * t₀ * Real.sqrt ((d : ℝ) / (2 * Real.pi))) :=
        div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_nonneg (mul_nonneg two_pos.le ht₀_pos.le) (Real.sqrt_nonneg _))
      rw [← Real.sqrt_sq hlhs_nn]
      congr 1
      have hnum_sq : ((d : ℝ) ^ 2 * t₀ ^ 2) ^ 2 = (d : ℝ) ^ 4 * Real.cos (2 * α) ^ 2 := by
        rw [mul_pow, ht₀_sq]
        ring
      have hden_sq : (2 * t₀ * Real.sqrt ((d : ℝ) / (2 * Real.pi))) ^ 2 =
          4 * Real.cos (2 * α) * ((d : ℝ) / (2 * Real.pi)) := by
        rw [mul_pow, mul_pow, ht₀_sq,
          Real.sq_sqrt (div_nonneg (by linarith) (mul_nonneg two_pos.le Real.pi_pos.le))]
        ring
      rw [div_pow, hnum_sq, hden_sq]
      field_simp [Real.pi_ne_zero, hcos_pos.ne', (by linarith : (d : ℝ) ≠ 0)]
      ring
    rw [hrpow_eq]
    have h2s_ne : (Real.sqrt 2 * Real.sin α) ^ (d - 1) ≠ 0 :=
      pow_ne_zero _ (mul_pos (Real.sqrt_pos.mpr two_pos) hsin_pos).ne'
    have hsq_ne : Real.sqrt ((d : ℝ) / (2 * Real.pi)) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos (by linarith) (mul_pos two_pos Real.pi_pos))).ne'
    rw [← hpref_eq]
    field_simp [h1m_pos.ne', ht₀_pos.ne', hsq_ne, h2s_ne, (by linarith : (d : ℝ) ≠ 0)]
  exact heq1.isEquivalent.trans (hbase.trans heq2.isEquivalent)

end Asymptotics

/-! ### Cross-Polytope Packing Lower Bound and Threshold Sharpness -/

section CrossPolytopeAndSharpness

private def crossPolytopeVertex (d : ℕ) : Fin d ⊕ Fin d → sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  | Sum.inl i => ⟨EuclideanSpace.single i (1 : ℝ), by simp⟩
  | Sum.inr i => ⟨EuclideanSpace.single i (-1 : ℝ), by simp⟩

private lemma crossPolytopeVertex_injective (d : ℕ) :
    Function.Injective (crossPolytopeVertex d) := by
  rintro (i | i) (j | j) h
  · have hi := congrArg
      (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪EuclideanSpace.single i (1 : ℝ), v⟫)
      (Subtype.ext_iff.mp h)
    by_cases hij : i = j
    · exact congrArg Sum.inl hij
    · simp [crossPolytopeVertex, EuclideanSpace.inner_single_left, hij] at hi
  · have hi := congrArg
      (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪EuclideanSpace.single i (1 : ℝ), v⟫)
      (Subtype.ext_iff.mp h)
    by_cases hij : i = j <;>
      simp [crossPolytopeVertex, EuclideanSpace.inner_single_left, hij] at hi
    norm_num at hi
  · have hi := congrArg
      (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪EuclideanSpace.single i (1 : ℝ), v⟫)
      (Subtype.ext_iff.mp h)
    by_cases hij : i = j <;>
      simp [crossPolytopeVertex, EuclideanSpace.inner_single_left, hij] at hi
    norm_num at hi
  · have hi := congrArg
      (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪EuclideanSpace.single i (1 : ℝ), v⟫)
      (Subtype.ext_iff.mp h)
    by_cases hij : i = j
    · exact congrArg Sum.inr hij
    · simp [crossPolytopeVertex, EuclideanSpace.inner_single_left, hij] at hi

/-- For every ambient dimension `d : ℕ` and angular radius `α ∈ (0, π / 4)`, the `2 * d` signed
standard basis vectors `±e_i` form a family of `2 * d` pairwise disjoint closed spherical caps of
angular radius `α` on `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_disjoint_closedSphericalCap_card_eq_two_mul (d : ℕ) {α : ℝ}
    (hα : α ∈ Ioo 0 (Real.pi / 4)) :
    ∃ S : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      S.card = 2 * d ∧
        (S : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).PairwiseDisjoint
          fun p ↦ closedSphericalCap (p : EuclideanSpace ℝ (Fin d)) (Real.cos α) := by
  let S : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Finset.univ.map ⟨crossPolytopeVertex d, crossPolytopeVertex_injective d⟩
  refine ⟨S, ?_, ?_⟩
  · simp only [S, Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  · intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_map] at hp hq
    rcases hp with ⟨u, _, rfl⟩
    rcases hq with ⟨v, _, rfl⟩
    have huv : u ≠ v := fun h ↦ hpq (congrArg (crossPolytopeVertex d) h)
    change Disjoint
      (closedSphericalCap (crossPolytopeVertex d u : EuclideanSpace ℝ (Fin d)) (Real.cos α))
      (closedSphericalCap (crossPolytopeVertex d v : EuclideanSpace ℝ (Fin d)) (Real.cos α))
    rw [disjoint_closedSphericalCap_cos_iff ⟨hα.1, by linarith [hα.2, Real.pi_pos]⟩]
    have hcos_pos : 0 < Real.cos (2 * α) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩
    have hle_zero :
        ⟪(crossPolytopeVertex d u : EuclideanSpace ℝ (Fin d)),
          (crossPolytopeVertex d v : EuclideanSpace ℝ (Fin d))⟫ ≤ 0 := by
      rcases u with i | i <;> rcases v with j | j
      · have hij : i ≠ j := fun h ↦ huv (congrArg Sum.inl h)
        simp [crossPolytopeVertex, EuclideanSpace.inner_single_left, hij]
      · by_cases hij : i = j <;> simp [crossPolytopeVertex, EuclideanSpace.inner_single_left, hij]
      · by_cases hij : i = j <;> simp [crossPolytopeVertex, EuclideanSpace.inner_single_left, hij]
      · have hij : i ≠ j := fun h ↦ huv (congrArg Sum.inr h)
        simp [crossPolytopeVertex, EuclideanSpace.inner_single_left, hij]
    exact lt_of_le_of_lt hle_zero hcos_pos

/-- Cross-polytope packing lower bound: for every dimension `d : ℕ` and `α ∈ (0, π / 4)`,
`2 * d ≤ Metric.rankinCapBound α d`. -/
theorem two_mul_le_rankinCapBound (d : ℕ) {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 4)) :
    (2 * (d : ℝ)) ≤ rankinCapBound α d := by
  obtain ⟨S, hcard, hdisj⟩ := exists_disjoint_closedSphericalCap_card_eq_two_mul d hα
  have hbound := card_le_rankinCapBound hα S hdisj
  rwa [hcard, Nat.cast_mul, Nat.cast_ofNat] at hbound

/-- Threshold sharpness at and beyond `α = π / 4`: for any `α ∈ [π / 4, π / 2)`, the closed
spherical caps of angular radius `α` around two orthogonal standard basis vectors on `S²` are not
disjoint. -/
theorem not_disjoint_closedSphericalCap_ortho_euclideanFinThree {α : ℝ}
    (hα : α ∈ Ico (Real.pi / 4) (Real.pi / 2)) :
    ¬ Disjoint
      (closedSphericalCap (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (Real.cos α))
      (closedSphericalCap (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (Real.cos α)) := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  change ¬ Disjoint (closedSphericalCap (e₀ : EuclideanSpace ℝ (Fin 3)) (Real.cos α))
    (closedSphericalCap (e₁ : EuclideanSpace ℝ (Fin 3)) (Real.cos α))
  rw [disjoint_closedSphericalCap_cos_iff ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩]
  have hinner : ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₁ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hcos_np : Real.cos (2 * α) ≤ 0 := by
    rw [← neg_nonneg, ← Real.cos_pi_sub]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.2, Real.pi_pos], by linarith [hα.1]⟩
  linarith

/-- Strict threshold sharpness for open caps beyond `α = π / 4`: for any `α ∈ (π / 4, π / 2]`, the
open spherical caps of angular radius `α` around two orthogonal standard basis vectors on `S²` are
not disjoint. -/
theorem not_disjoint_openSphericalCap_ortho_euclideanFinThree {α : ℝ}
    (hα : α ∈ Ioc (Real.pi / 4) (Real.pi / 2)) :
    ¬ Disjoint
      (openSphericalCap (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (Real.cos α))
      (openSphericalCap (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (Real.cos α)) := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  change ¬ Disjoint (openSphericalCap (e₀ : EuclideanSpace ℝ (Fin 3)) (Real.cos α))
    (openSphericalCap (e₁ : EuclideanSpace ℝ (Fin 3)) (Real.cos α))
  rw [disjoint_openSphericalCap_cos_iff ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩]
  have hinner : ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₁ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hcos_neg : Real.cos (2 * α) < 0 := by
    rw [← neg_pos, ← Real.cos_pi_sub]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.2, Real.pi_pos], by linarith [hα.1]⟩
  linarith

end CrossPolytopeAndSharpness

end Metric
