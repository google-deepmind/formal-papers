/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Polar Dual Bodies and Second-Moment Inner Products in Finsler Geometry

Under standard Lean axioms, we develop the polar dual body and second-moment inner product
(Binet--Legendre construction) associated to a continuous, positively $1$-homogeneous, positive
gauge $N : V \to \mathbb{R}$ on a finite-dimensional real inner product space, prove compactness,
convexity, and interior nonemptiness of the polar dual body, establish positive definiteness of
the second-moment bilinear form, and prove its invariance under every $N$-preserving continuous
linear automorphism via the Hilbert-space adjoint and Haar determinant rigidity.

## Main definitions

* `PaperLib.FinslerGeometry.polarDualBody`: the polar dual body
  `{y : V | ∀ x : V, |⟪x, y⟫_ℝ| ≤ N x}`.
* `PaperLib.FinslerGeometry.secondMomentBilinForm`: the second-moment bilinear form
  `(u, w) ↦ ∫ y in polarDualBody N, ⟪y, u⟫_ℝ * ⟪y, w⟫_ℝ`.

## Main results

* `PaperLib.FinslerGeometry.mem_polarDualBody_iff`,
  `PaperLib.FinslerGeometry.polarDualBody_eq_of_even`: membership and symmetric polar
  characterizations.
* `PaperLib.FinslerGeometry.isClosed_polarDualBody`,
  `PaperLib.FinslerGeometry.measurableSet_polarDualBody`,
  `PaperLib.FinslerGeometry.convex_polarDualBody`,
  `PaperLib.FinslerGeometry.zero_mem_polarDualBody`,
  `PaperLib.FinslerGeometry.exists_pos_closedBall_subset_polarDualBody`,
  `PaperLib.FinslerGeometry.zero_mem_interior_polarDualBody`,
  `PaperLib.FinslerGeometry.isBounded_polarDualBody`,
  `PaperLib.FinslerGeometry.isCompact_polarDualBody`: topological, measurability, convex, and
  compactness properties of `polarDualBody N`.
* `PaperLib.FinslerGeometry.volume_polarDualBody_pos`,
  `PaperLib.FinslerGeometry.volume_polarDualBody_lt_top`,
  `PaperLib.FinslerGeometry.integrableOn_inner_mul_polarDualBody`: Haar/Lebesgue volume bounds and
  quadratic integrability on `polarDualBody N`.
* `PaperLib.FinslerGeometry.secondMomentBilinForm_apply`,
  `PaperLib.FinslerGeometry.isSymm_secondMomentBilinForm`,
  `PaperLib.FinslerGeometry.secondMomentBilinForm_nonneg`,
  `PaperLib.FinslerGeometry.posDef_secondMomentBilinForm`: pointwise evaluation, symmetry,
  nonnegativity, and positive definiteness of `secondMomentBilinForm N`.
* `PaperLib.FinslerGeometry.polarDualBody_preimage_adjoint`,
  `PaperLib.FinslerGeometry.polarDualBody_image_adjoint`,
  `PaperLib.FinslerGeometry.abs_det_adjoint_eq_one_of_preserves_gauge`,
  `PaperLib.FinslerGeometry.abs_det_eq_one_of_preserves_gauge`,
  `PaperLib.FinslerGeometry.secondMomentBilinForm_comp_eq`: adjoint preimage/image invariance of
  `polarDualBody N`, unit determinant modulus of gauge-preserving automorphisms and their adjoints,
  and automorphism invariance of `secondMomentBilinForm N`.

## References

* V. S. Matveev and M. Troyanov, *The Binet--Legendre metric in Finsler geometry*,
  Geom. Topol. **16** (2012), 2135--2170.
* D. Bao, S.-S. Chern, and Z. Shen, *An Introduction to Riemann-Finsler Geometry*,
  Springer, New York, 2000, doi:10.1007/978-1-4612-1268-3.
* R. D. Holmes and A. C. Thompson, *$n$-dimensional area and content in Minkowski spaces*,
  Pacific J. Math. **85** (1979), 77--110, doi:10.2140/pjm.1979.85.77.
* Z. Shen, *Volume Comparison and Its Applications in Riemann--Finsler Geometry*,
  Adv. Math. **128** (1997), 306--328, doi:10.1006/aima.1997.1630.
* Z. Shen, *Lectures on Finsler Geometry*, World Scientific, Singapore, 2001,
  doi:10.1142/9789812811622.
* R. Schneider, *Convex Bodies: The Brunn--Minkowski Theory*, Cambridge University Press, 2014,
  doi:10.1017/cbo9781139003858.
* Xiyun Xu, Ming Xu, *Left invariant complex Finsler metrics on a complex Lie group*,
  arXiv:2512.19353 (2025) (source licensed under CC BY 4.0).

## Tags

Finsler geometry, Binet--Legendre metric, polar dual body, second-moment form, Haar measure
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace

noncomputable section

namespace PaperLib.FinslerGeometry

/-! ### 1. Polar Dual Bodies -/

section PolarDualBody

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The polar dual body `{y : V | ∀ x : V, |⟪x, y⟫_ℝ| ≤ N x}` of `N : V → ℝ` on a real inner
product space. -/
@[expose] def polarDualBody (N : V → ℝ) : Set V :=
  {y : V | ∀ x : V, |⟪x, y⟫_ℝ| ≤ N x}

/-- Membership characterization for `PaperLib.FinslerGeometry.polarDualBody`. -/
@[grind =]
theorem mem_polarDualBody_iff {N : V → ℝ} {y : V} :
    y ∈ polarDualBody N ↔ ∀ x : V, |⟪x, y⟫_ℝ| ≤ N x :=
  Iff.rfl

/-- For an even function `N`, the absolute-value polar dual body agrees with the one-sided polar
set `{y : V | ∀ x : V, ⟪x, y⟫_ℝ ≤ N x}`. -/
theorem polarDualBody_eq_of_even {N : V → ℝ} (heven : ∀ x : V, N (-x) = N x) :
    polarDualBody N = {y : V | ∀ x : V, ⟪x, y⟫_ℝ ≤ N x} := by
  ext y
  rw [mem_polarDualBody_iff, Set.mem_ofPred_eq]
  refine ⟨fun hy x ↦ (le_abs_self _).trans (hy x), fun hy x ↦ ?_⟩
  rw [abs_le]
  refine ⟨?_, hy x⟩
  have hneg := hy (-x)
  rw [inner_neg_left, heven x] at hneg
  linarith

/-- The polar dual body `polarDualBody N` is closed for every function `N : V → ℝ`. -/
theorem isClosed_polarDualBody (N : V → ℝ) : IsClosed (polarDualBody N) := by
  have heq : polarDualBody N = ⋂ x : V, {y : V | |⟪x, y⟫_ℝ| ≤ N x} := by
    ext y
    simp [mem_polarDualBody_iff]
  rw [heq]
  refine isClosed_iInter fun x ↦ ?_
  have hcont_inner : Continuous fun y : V ↦ ⟪x, y⟫_ℝ :=
    Continuous.inner (𝕜 := ℝ) continuous_const continuous_id
  exact isClosed_Iic.preimage hcont_inner.abs

/-- The polar dual body `polarDualBody N` is measurable for every function `N : V → ℝ`. -/
@[measurability]
theorem measurableSet_polarDualBody [MeasurableSpace V] [BorelSpace V] (N : V → ℝ) :
    MeasurableSet (polarDualBody N) :=
  (isClosed_polarDualBody N).measurableSet

/-- The polar dual body `polarDualBody N` is convex for every function `N : V → ℝ`. -/
theorem convex_polarDualBody (N : V → ℝ) : Convex ℝ (polarDualBody N) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_polarDualBody_iff] at hy₁ hy₂ ⊢
  intro x
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc
    |a * ⟪x, y₁⟫_ℝ + b * ⟪x, y₂⟫_ℝ|
      ≤ |a * ⟪x, y₁⟫_ℝ| + |b * ⟪x, y₂⟫_ℝ| := abs_add_le _ _
    _ = a * |⟪x, y₁⟫_ℝ| + b * |⟪x, y₂⟫_ℝ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * N x + b * N x := by
        gcongr
        · exact hy₁ x
        · exact hy₂ x
    _ = N x := by rw [← add_mul, hab, one_mul]

/-- The origin belongs to `polarDualBody N` whenever `N` is everywhere nonnegative. -/
theorem zero_mem_polarDualBody {N : V → ℝ} (hnonneg : ∀ x : V, 0 ≤ N x) :
    (0 : V) ∈ polarDualBody N := by
  rw [mem_polarDualBody_iff]
  intro x
  simpa using hnonneg x

private lemma map_zero_of_pos_hom {N : V → ℝ}
    (hhom : ∀ (t : ℝ) (x : V), 0 ≤ t → N (t • x) = t * N x) :
    N 0 = 0 := by
  simpa using hhom 0 0 le_rfl

variable [FiniteDimensional ℝ V]

/-- A continuous positively `1`-homogeneous function positive off `0` bounds a positive-radius
closed ball inside its polar dual body. -/
theorem exists_pos_closedBall_subset_polarDualBody {N : V → ℝ}
    (hcont : Continuous N)
    (hhom : ∀ (t : ℝ) (x : V), 0 ≤ t → N (t • x) = t * N x)
    (hpos : ∀ x : V, x ≠ 0 → 0 < N x) :
    ∃ m : ℝ, 0 < m ∧ Metric.closedBall (0 : V) m ⊆ polarDualBody N := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    rw [mem_polarDualBody_iff]
    intro x
    rw [Subsingleton.elim x 0, inner_zero_left, abs_zero, map_zero_of_pos_hom hhom]
  · have hne : (Metric.sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      (isCompact_sphere (0 : V) 1).exists_isMinOn hne hcont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      simp [h0] at hx₀_mem
    refine ⟨N x₀, hpos x₀ hx₀_ne, fun y hy ↦ ?_⟩
    rw [mem_polarDualBody_iff]
    intro x
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    by_cases hx : x = 0
    · subst hx
      simp [map_zero_of_pos_hom hhom]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hw_mem : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : V) 1 := by simp [norm_smul, hx]
      have hNx : N x = ‖x‖ * N (‖x‖⁻¹ • x) := by
        conv_lhs => rw [← smul_inv_smul₀ hnx.ne' x]
        exact hhom ‖x‖ (‖x‖⁻¹ • x) hnx.le
      calc
        |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
        _ ≤ ‖x‖ * N x₀ := mul_le_mul_of_nonneg_left hy hnx.le
        _ ≤ ‖x‖ * N (‖x‖⁻¹ • x) := mul_le_mul_of_nonneg_left (hx₀_min hw_mem) hnx.le
        _ = N x := hNx.symm

/-- The origin lies in the interior of `polarDualBody N`. -/
theorem zero_mem_interior_polarDualBody {N : V → ℝ}
    (hcont : Continuous N)
    (hhom : ∀ (t : ℝ) (x : V), 0 ≤ t → N (t • x) = t * N x)
    (hpos : ∀ x : V, x ≠ 0 → 0 < N x) :
    (0 : V) ∈ interior (polarDualBody N) := by
  obtain ⟨m, hm_pos, hm_sub⟩ := exists_pos_closedBall_subset_polarDualBody hcont hhom hpos
  exact mem_interior.mpr
    ⟨Metric.ball 0 m, Metric.ball_subset_closedBall.trans hm_sub,
      Metric.isOpen_ball, Metric.mem_ball_self hm_pos⟩

/-- The polar dual body `polarDualBody N` is bounded in a finite-dimensional real inner product
space for every continuous `N : V → ℝ`. -/
theorem isBounded_polarDualBody {N : V → ℝ} (hcont : Continuous N) :
    Bornology.IsBounded (polarDualBody N) := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · refine (Metric.isBounded_closedBall (x := (0 : V)) (r := 0)).subset fun y _ ↦ ?_
    simp [Subsingleton.elim y 0]
  · have hne : (Metric.sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨x₁, _, hx₁_max⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn hne hcont.continuousOn
    refine (Metric.isBounded_closedBall (x := (0 : V)) (r := max (N x₁) 0)).subset fun y hy ↦ ?_
    rw [mem_polarDualBody_iff] at hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hinner : ⟪‖y‖⁻¹ • y, y⟫_ℝ = ‖y‖ := by
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ hny.ne', one_mul]
      have hle : ‖y‖ ≤ N (‖y‖⁻¹ • y) := by
        have h := hy (‖y‖⁻¹ • y)
        rwa [hinner, abs_of_pos hny] at h
      exact hle.trans ((hx₁_max (by simp [norm_smul, hy0])).trans (le_max_left _ _))

/-- The polar dual body `polarDualBody N` is compact in a finite-dimensional real inner product
space for every continuous `N : V → ℝ`. -/
theorem isCompact_polarDualBody {N : V → ℝ} (hcont : Continuous N) :
    IsCompact (polarDualBody N) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_polarDualBody N) (isBounded_polarDualBody hcont)

end PolarDualBody

/-! ### 2. Second-Moment Bilinear Form and Automorphism Invariance -/

section SecondMoment

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The polar dual body `polarDualBody N` has strictly positive Lebesgue volume. -/
theorem volume_polarDualBody_pos {N : V → ℝ}
    (hcont : Continuous N)
    (hhom : ∀ (t : ℝ) (x : V), 0 ≤ t → N (t • x) = t * N x)
    (hpos : ∀ x : V, x ≠ 0 → 0 < N x) :
    0 < volume (polarDualBody N) := by
  obtain ⟨m, hm_pos, hm_sub⟩ := exists_pos_closedBall_subset_polarDualBody hcont hhom hpos
  exact (Metric.measure_ball_pos volume (0 : V) hm_pos).trans_le
    (measure_mono (Metric.ball_subset_closedBall.trans hm_sub))

/-- The polar dual body `polarDualBody N` has finite Lebesgue volume. -/
theorem volume_polarDualBody_lt_top {N : V → ℝ} (hcont : Continuous N) :
    volume (polarDualBody N) < ⊤ :=
  (isCompact_polarDualBody hcont).measure_lt_top

/-- For any `u, w : V`, the quadratic pairing `y ↦ ⟪y, u⟫_ℝ * ⟪y, w⟫_ℝ` is integrable on the
compact polar dual body `polarDualBody N`. -/
theorem integrableOn_inner_mul_polarDualBody {N : V → ℝ} (hcont : Continuous N) (u w : V) :
    IntegrableOn (fun y : V ↦ ⟪y, u⟫_ℝ * ⟪y, w⟫_ℝ) (polarDualBody N) volume := by
  have hu : Continuous fun y : V ↦ ⟪y, u⟫_ℝ :=
    Continuous.inner (𝕜 := ℝ) continuous_id continuous_const
  have hw : Continuous fun y : V ↦ ⟪y, w⟫_ℝ :=
    Continuous.inner (𝕜 := ℝ) continuous_id continuous_const
  exact (hu.mul hw).continuousOn.integrableOn_compact (isCompact_polarDualBody hcont)

/-- The second-moment real bilinear form on `V` induced by integration over `polarDualBody N`. -/
@[expose] def secondMomentBilinForm (N : V → ℝ)
    (hcont : Continuous N)
    (_hhom : ∀ (t : ℝ) (x : V), 0 ≤ t → N (t • x) = t * N x) :
    LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ
    (fun u w : V ↦ ∫ y in polarDualBody N, ⟪y, u⟫_ℝ * ⟪y, w⟫_ℝ)
    (fun u₁ u₂ w ↦ by
      simp_rw [inner_add_right, add_mul]
      exact integral_add (integrableOn_inner_mul_polarDualBody hcont u₁ w)
        (integrableOn_inner_mul_polarDualBody hcont u₂ w))
    (fun c u w ↦ by
      simp_rw [inner_smul_right, mul_assoc]
      exact integral_const_mul c _)
    (fun u w₁ w₂ ↦ by
      simp_rw [inner_add_right, mul_add]
      exact integral_add (integrableOn_inner_mul_polarDualBody hcont u w₁)
        (integrableOn_inner_mul_polarDualBody hcont u w₂))
    (fun c u w ↦ by
      simp_rw [inner_smul_right, mul_left_comm]
      exact integral_const_mul c _)

/-- Pointwise evaluation of `PaperLib.FinslerGeometry.secondMomentBilinForm`. -/
@[grind =]
theorem secondMomentBilinForm_apply (N : V → ℝ)
    (hcont : Continuous N)
    (hhom : ∀ (t : ℝ) (x : V), 0 ≤ t → N (t • x) = t * N x)
    (u w : V) :
    secondMomentBilinForm N hcont hhom u w =
      ∫ y in polarDualBody N, ⟪y, u⟫_ℝ * ⟪y, w⟫_ℝ :=
  rfl

/-- `secondMomentBilinForm` is symmetric. -/
theorem isSymm_secondMomentBilinForm (N : V → ℝ)
    (hcont : Continuous N)
    (hhom : ∀ (t : ℝ) (x : V), 0 ≤ t → N (t • x) = t * N x)
    (u w : V) :
    secondMomentBilinForm N hcont hhom u w = secondMomentBilinForm N hcont hhom w u := by
  simp only [secondMomentBilinForm_apply]
  refine setIntegral_congr_fun (measurableSet_polarDualBody N) fun y _ ↦ ?_
  exact mul_comm _ _

/-- `secondMomentBilinForm` is everywhere nonnegative on the diagonal. -/
theorem secondMomentBilinForm_nonneg (N : V → ℝ)
    (hcont : Continuous N)
    (hhom : ∀ (t : ℝ) (x : V), 0 ≤ t → N (t • x) = t * N x)
    (u : V) :
    0 ≤ secondMomentBilinForm N hcont hhom u u := by
  rw [secondMomentBilinForm_apply]
  exact setIntegral_nonneg (measurableSet_polarDualBody N)
    fun y _ ↦ mul_self_nonneg ⟪y, u⟫_ℝ

/-- `secondMomentBilinForm` is strictly positive definite off the origin. -/
theorem posDef_secondMomentBilinForm {N : V → ℝ}
    (hcont : Continuous N)
    (hhom : ∀ (t : ℝ) (x : V), 0 ≤ t → N (t • x) = t * N x)
    (hpos : ∀ x : V, x ≠ 0 → 0 < N x)
    {u : V} (hu : u ≠ 0) :
    0 < secondMomentBilinForm N hcont hhom u u := by
  -- Step 1: Choose an inner ball `U = B(y₀, m/4) ⊆ polarDualBody N` aligned with `u`.
  obtain ⟨m, hm_pos, hm_sub⟩ := exists_pos_closedBall_subset_polarDualBody hcont hhom hpos
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let y₀ : V := (m / 2) • (‖u‖⁻¹ • u)
  let U : Set V := Metric.ball y₀ (m / 4)
  have hy₀_norm : ‖y₀‖ = m / 2 := by simp [y₀, norm_smul, abs_of_pos hm_pos, hu]
  have hU_sub : U ⊆ polarDualBody N := by
    intro y hy
    apply hm_sub
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖y‖ ≤ ‖y - y₀‖ + ‖y₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (y - y₀) y₀
    have hy_ball : ‖y - y₀‖ < m / 4 := by
      simpa [U, Metric.mem_ball, dist_eq_norm] using hy
    linarith
  -- Step 2: Bound `⟪y, u⟫_ℝ^2` uniformly away from zero on `U`.
  have hy₀_inner : ⟪y₀, u⟫_ℝ = (m / 2) * ‖u‖ := by
    simp only [y₀, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq]
    field_simp [hnu.ne']
  have hU_lower : ∀ y ∈ U, ((m / 4) * ‖u‖) ^ 2 ≤ ⟪y, u⟫_ℝ * ⟪y, u⟫_ℝ := by
    intro y hy
    have hy_ball : ‖y - y₀‖ < m / 4 := by
      simpa [U, Metric.mem_ball, dist_eq_norm] using hy
    have hdiff : ⟪y₀ - y, u⟫_ℝ ≤ (m / 4) * ‖u‖ := by
      calc
        ⟪y₀ - y, u⟫_ℝ ≤ |⟪y₀ - y, u⟫_ℝ| := le_abs_self _
        _ ≤ ‖y₀ - y‖ * ‖u‖ := abs_real_inner_le_norm (y₀ - y) u
        _ = ‖y - y₀‖ * ‖u‖ := by rw [norm_sub_rev]
        _ ≤ (m / 4) * ‖u‖ := mul_le_mul_of_nonneg_right hy_ball.le hnu.le
    have hy_inner : (m / 4) * ‖u‖ ≤ ⟪y, u⟫_ℝ := by
      have hsub : ⟪y₀ - y, u⟫_ℝ = ⟪y₀, u⟫_ℝ - ⟪y, u⟫_ℝ := inner_sub_left y₀ y u
      linarith
    rw [← sq]
    exact pow_le_pow_left₀ (by positivity) hy_inner 2
  -- Step 3: Conclude by monotonicity of the set integral over `U ⊆ polarDualBody N`.
  have hf_int := integrableOn_inner_mul_polarDualBody hcont u u
  have hU_lt_top : volume U < ⊤ := measure_ball_lt_top
  have hmono_set := setIntegral_mono_set hf_int
    (ae_of_all _ fun y ↦ mul_self_nonneg ⟪y, u⟫_ℝ) hU_sub.eventuallySubset
  have hmono_on := setIntegral_mono_on (integrableOn_const hU_lt_top.ne)
    (hf_int.mono_set hU_sub) Metric.isOpen_ball.measurableSet hU_lower
  have hconst_eval :
      ∫ _ in U, ((m / 4) * ‖u‖) ^ 2 ∂volume = volume.real U * ((m / 4) * ‖u‖) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul]
  have hvol_pos : 0 < volume.real U :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y₀ (by positivity)).ne' hU_lt_top.ne
  rw [secondMomentBilinForm_apply]
  exact (mul_pos hvol_pos (by positivity)).trans_le (hconst_eval ▸ hmono_on.trans hmono_set)

omit [MeasurableSpace V] [BorelSpace V] in
/-- If a continuous linear automorphism `T : V ≃L[ℝ] V` preserves `N`, then the preimage of
`polarDualBody N` under the Hilbert-space adjoint `T.toContinuousLinearMap.adjoint` equals
`polarDualBody N`. -/
theorem polarDualBody_preimage_adjoint {N : V → ℝ}
    (T : V ≃L[ℝ] V) (hT : ∀ x : V, N (T x) = N x) :
    T.toContinuousLinearMap.adjoint ⁻¹' polarDualBody N = polarDualBody N := by
  ext y
  simp only [Set.mem_preimage, mem_polarDualBody_iff, ContinuousLinearMap.adjoint_inner_right]
  refine ⟨fun hy z ↦ ?_, fun hy x ↦ ?_⟩
  · have hz := hy (T.symm z)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at hz
    rwa [← hT (T.symm z), T.apply_symm_apply] at hz
  · rw [← hT x]
    exact hy (T x)

omit [MeasurableSpace V] [BorelSpace V] in
private lemma adjointEquiv_image_polarDualBody {N : V → ℝ}
    (T : V ≃L[ℝ] V) (hT : ∀ x : V, N (T x) = N x) :
    T.adjointEquiv '' polarDualBody N = polarDualBody N := by
  have hpre : ∀ y : V, T.adjointEquiv y ∈ polarDualBody N ↔ y ∈ polarDualBody N := fun y ↦ by
    simpa [ContinuousLinearEquiv.adjointEquiv_apply] using
      Set.ext_iff.mp (polarDualBody_preimage_adjoint T hT) y
  ext z
  refine ⟨?_, fun hz ↦ ⟨T.adjointEquiv.symm z, ?_, T.adjointEquiv.apply_symm_apply z⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact (hpre y).mpr hy
  · refine (hpre (T.adjointEquiv.symm z)).mp ?_
    rwa [T.adjointEquiv.apply_symm_apply]

omit [MeasurableSpace V] [BorelSpace V] in
/-- If a continuous linear automorphism `T : V ≃L[ℝ] V` preserves `N`, then the image of
`polarDualBody N` under the Hilbert-space adjoint `T.toContinuousLinearMap.adjoint` equals
`polarDualBody N`. -/
theorem polarDualBody_image_adjoint {N : V → ℝ}
    (T : V ≃L[ℝ] V) (hT : ∀ x : V, N (T x) = N x) :
    T.toContinuousLinearMap.adjoint '' polarDualBody N = polarDualBody N := by
  ext z
  refine ⟨?_, fun hz ↦ ⟨T.adjointEquiv.symm z, ?_, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact (Set.ext_iff.mp (polarDualBody_preimage_adjoint T hT) y).mpr hy
  · have hmem : T.adjointEquiv.symm z ∈ polarDualBody N := by
      have h1 : T.adjointEquiv (T.adjointEquiv.symm z) ∈ polarDualBody N := by
        rwa [T.adjointEquiv.apply_symm_apply]
      rw [ContinuousLinearEquiv.adjointEquiv_apply] at h1
      exact (Set.ext_iff.mp (polarDualBody_preimage_adjoint T hT) _).mp h1
    exact hmem
  · rw [← ContinuousLinearEquiv.adjointEquiv_apply]
    exact T.adjointEquiv.apply_symm_apply z

private lemma abs_det_adjointEquiv_eq_one {N : V → ℝ}
    (hcont : Continuous N)
    (hhom : ∀ (t : ℝ) (x : V), 0 ≤ t → N (t • x) = t * N x)
    (hpos : ∀ x : V, x ≠ 0 → 0 < N x)
    (T : V ≃L[ℝ] V) (hT : ∀ x : V, N (T x) = N x) :
    |LinearMap.det (T.adjointEquiv : V →ₗ[ℝ] V)| = 1 := by
  have hvol_eq :
      volume (polarDualBody N) =
        ENNReal.ofReal |LinearMap.det (T.adjointEquiv : V →ₗ[ℝ] V)| *
          volume (polarDualBody N) := by
    have himg := MeasureTheory.Measure.addHaar_image_continuousLinearEquiv
      (volume : Measure V) T.adjointEquiv (polarDualBody N)
    rwa [adjointEquiv_image_polarDualBody T hT] at himg
  have hdet_enn : ENNReal.ofReal |LinearMap.det (T.adjointEquiv : V →ₗ[ℝ] V)| = 1 := by
    have hmul :
        ENNReal.ofReal |LinearMap.det (T.adjointEquiv : V →ₗ[ℝ] V)| * volume (polarDualBody N) =
          1 * volume (polarDualBody N) := by
      rw [one_mul, ← hvol_eq]
    exact (ENNReal.mul_left_inj (volume_polarDualBody_pos hcont hhom hpos).ne'
      (volume_polarDualBody_lt_top hcont).ne).mp hmul
  rw [← ENNReal.ofReal_one] at hdet_enn
  exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) zero_le_one).mp hdet_enn

/-- Any continuous linear automorphism `T : V ≃L[ℝ] V` preserving a continuous positively
`1`-homogeneous gauge `N` strictly positive off `0` satisfies `|det (T^*)| = 1` for its
Hilbert-space adjoint. -/
theorem abs_det_adjoint_eq_one_of_preserves_gauge {N : V → ℝ}
    (hcont : Continuous N)
    (hhom : ∀ (t : ℝ) (x : V), 0 ≤ t → N (t • x) = t * N x)
    (hpos : ∀ x : V, x ≠ 0 → 0 < N x)
    (T : V ≃L[ℝ] V) (hT : ∀ x : V, N (T x) = N x) :
    |LinearMap.det (T.toContinuousLinearMap.adjoint : V →ₗ[ℝ] V)| = 1 := by
  have hS := abs_det_adjointEquiv_eq_one hcont hhom hpos T hT
  have hdet_map :
      (T.adjointEquiv : V →ₗ[ℝ] V) =
        (T.toContinuousLinearMap.adjoint : V →ₗ[ℝ] V) := by
    ext x
    exact ContinuousLinearEquiv.adjointEquiv_apply T x
  rwa [hdet_map] at hS

/-- Any continuous linear automorphism `T : V ≃L[ℝ] V` preserving a continuous positively
`1`-homogeneous gauge `N` strictly positive off `0` has unit determinant modulus `|det T| = 1`. -/
theorem abs_det_eq_one_of_preserves_gauge {N : V → ℝ}
    (hcont : Continuous N)
    (hhom : ∀ (t : ℝ) (x : V), 0 ≤ t → N (t • x) = t * N x)
    (hpos : ∀ x : V, x ≠ 0 → 0 < N x)
    (T : V ≃L[ℝ] V) (hT : ∀ x : V, N (T x) = N x) :
    |LinearMap.det (T : V →ₗ[ℝ] V)| = 1 := by
  have hS := abs_det_adjoint_eq_one_of_preserves_gauge hcont hhom hpos T hT
  rw [← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.det_adjoint, star_trivial] at hS
  exact hS

/-- **Automorphism Invariance of the Second-Moment Form.** Any continuous linear automorphism
`T : V ≃L[ℝ] V` preserving `N` preserves `secondMomentBilinForm N`. -/
theorem secondMomentBilinForm_comp_eq {N : V → ℝ}
    (hcont : Continuous N)
    (hhom : ∀ (t : ℝ) (x : V), 0 ≤ t → N (t • x) = t * N x)
    (hpos : ∀ x : V, x ≠ 0 → 0 < N x)
    (T : V ≃L[ℝ] V) (hT : ∀ x : V, N (T x) = N x)
    (u w : V) :
    secondMomentBilinForm N hcont hhom (T u) (T w) =
      secondMomentBilinForm N hcont hhom u w := by
  have hS_img : T.adjointEquiv '' polarDualBody N = polarDualBody N :=
    adjointEquiv_image_polarDualBody T hT
  have hdet_abs : |LinearMap.det (T.adjointEquiv : V →ₗ[ℝ] V)| = 1 :=
    abs_det_adjointEquiv_eq_one hcont hhom hpos T hT
  have hdet_ne : LinearMap.det (T.adjointEquiv : V →ₗ[ℝ] V) ≠ 0 := by
    intro h0
    simp [h0] at hdet_abs
  have hmap : Measure.map T.adjointEquiv (volume : Measure V) = volume := by
    have hm : Measure.map T.adjointEquiv (volume : Measure V) =
        ENNReal.ofReal |(LinearMap.det (T.adjointEquiv : V →ₗ[ℝ] V))⁻¹| • volume :=
      MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure V) hdet_ne
    have hinv : |(LinearMap.det (T.adjointEquiv : V →ₗ[ℝ] V))⁻¹| = 1 := by
      rw [abs_inv, hdet_abs, inv_one]
    rw [hm, hinv, ENNReal.ofReal_one, one_smul]
  have hmp : MeasurePreserving T.adjointEquiv (volume : Measure V) volume :=
    ⟨T.adjointEquiv.continuous.measurable, hmap⟩
  have hint := hmp.setIntegral_image_emb
    T.adjointEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z : V ↦ ⟪z, u⟫_ℝ * ⟪z, w⟫_ℝ) (polarDualBody N)
  rw [hS_img] at hint
  simp only [secondMomentBilinForm_apply]
  rw [hint]
  refine setIntegral_congr_fun (measurableSet_polarDualBody N) fun y _ ↦ ?_
  have hadj : ∀ v : V, ⟪y, T v⟫_ℝ = ⟪T.adjointEquiv y, v⟫_ℝ := fun v ↦ by
    calc
      ⟪y, T v⟫_ℝ = ⟪T.toContinuousLinearMap v, y⟫_ℝ := real_inner_comm _ _
      _ = ⟪v, T.toContinuousLinearMap.adjoint y⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right T.toContinuousLinearMap v y).symm
      _ = ⟪T.adjointEquiv y, v⟫_ℝ := by
          rw [ContinuousLinearEquiv.adjointEquiv_apply, real_inner_comm]
  rw [hadj u, hadj w]

end SecondMoment

/-! ### 3. Non-Vacuity Benchmarks -/

section Benchmarks

private lemma single_zero_ne_zero :
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp at h1

example :
    let N : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
    ∃ (hcont : Continuous N)
      (hhom : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ t → N (t • x) = t * N x),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (polarDualBody N) ∧
        0 < secondMomentBilinForm N hcont hhom
          (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ)) := by
  intro N
  have hcont : Continuous N := continuous_norm
  have hhom : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ t → N (t • x) = t * N x :=
    fun t x ht ↦ by simp [N, norm_smul, Real.norm_of_nonneg ht]
  have hpos : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → 0 < N x := fun x hx ↦ norm_pos_iff.mpr hx
  exact ⟨hcont, hhom, zero_mem_interior_polarDualBody hcont hhom hpos,
    posDef_secondMomentBilinForm hcont hhom hpos single_zero_ne_zero⟩

example :
    let N₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
    let N₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0| + |x 1|
    ∃ (hcont : Continuous N₁)
      (hhom : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ t → N₁ (t • x) = t * N₁ x),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (polarDualBody N₁) ∧
        0 < secondMomentBilinForm N₁ hcont hhom
          (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ)) ∧
        N₁ (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) = 2 ∧
        N₂ (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) = Real.sqrt 2 ∧
        N₁ (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) ≠
          N₂ (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) := by
  intro N₂ N₁
  have hcont : Continuous N₁ :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).abs)
  have hhom : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ t → N₁ (t • x) = t * N₁ x := by
    intro t x ht
    simp only [N₁, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht]
    ring
  have hpos : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → 0 < N₁ x := by
    intro x hx
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := by
        intro h1
        apply hx
        ext i
        fin_cases i <;> simp [h0, h1]
      have hpos1 : 0 < |x 1| := abs_pos.mpr h1
      dsimp [N₁]
      linarith [abs_nonneg (x 0)]
    · have hpos0 : 0 < |x 0| := abs_pos.mpr h0
      dsimp [N₁]
      linarith [abs_nonneg (x 1)]
  have hn1 : N₁ (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) = 2 := by
    simp [N₁]
    norm_num
  have hn2 :
      N₂ (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) = Real.sqrt 2 := by
    dsimp [N₂]
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
    norm_num
  refine ⟨hcont, hhom, zero_mem_interior_polarDualBody hcont hhom hpos,
    posDef_secondMomentBilinForm hcont hhom hpos single_zero_ne_zero, hn1, hn2, ?_⟩
  rw [hn1, hn2]
  intro heq
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
  norm_num at hsq

end Benchmarks

end PaperLib.FinslerGeometry
