/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Positive.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Canonical and Standard One-Sided Inverses of Bounded Hilbert-Space Operators

Standard and canonical (Moore–Penrose) left and right inverses for bounded linear operators
`A : E →L[𝕜] F` between inner product spaces, together with closed-range, bounded-below, and
strictly positive Gram properties when `A†` is surjective, proved directly from Banach's open
mapping theorem without extra Fredholm imports.

## Main declarations

* `PaperLib.ContinuousLinearMap.IsStandardRightInverse`,
  `PaperLib.ContinuousLinearMap.isStandardRightInverse_iff`,
  `PaperLib.ContinuousLinearMap.IsStandardRightInverse.unique`,
  `PaperLib.ContinuousLinearMap.IsStandardLeftInverse`,
  `PaperLib.ContinuousLinearMap.isStandardLeftInverse_iff`,
  `PaperLib.ContinuousLinearMap.isStandardLeftInverse_iff_comp`,
  `PaperLib.ContinuousLinearMap.IsStandardLeftInverse.unique`: standard right and left inverses
  with orthogonal-complement / adjoint-kernel vanishing conditions and uniqueness.
* `PaperLib.ContinuousLinearMap.exists_unit_span_of_rank_eq_one`,
  `PaperLib.ContinuousLinearMap.starProjection_span_singleton_eq_rankOne`: unit-vector spanning
  for rank-one submodules and rank-one projection formula.
* `PaperLib.ContinuousLinearMap.canonicalLeftInverse`,
  `PaperLib.ContinuousLinearMap.canonicalLeftInverse_def`,
  `PaperLib.ContinuousLinearMap.canonicalRightInverse`,
  `PaperLib.ContinuousLinearMap.canonicalRightInverse_def`,
  `PaperLib.ContinuousLinearMap.adjoint_canonicalLeftInverse`,
  `PaperLib.ContinuousLinearMap.adjoint_canonicalRightInverse`: canonical left and right inverses
  `(A† ∘L A)⁻¹ ∘L A†` and `A† ∘L (A ∘L A†)⁻¹`.
* `PaperLib.ContinuousLinearMap.ker_eq_bot_of_range_adjoint_eq_top`,
  `PaperLib.ContinuousLinearMap.injective_of_range_adjoint_eq_top`,
  `PaperLib.ContinuousLinearMap.exists_bounded_below_of_range_adjoint_eq_top`,
  `PaperLib.ContinuousLinearMap.isClosed_range_of_range_adjoint_eq_top`,
  `PaperLib.ContinuousLinearMap.range_eq_orthogonal_ker_adjoint_of_range_adjoint_eq_top`,
  `PaperLib.ContinuousLinearMap.isStrictlyPositive_adjoint_comp_self_of_range_adjoint_eq_top`,
  `PaperLib.ContinuousLinearMap.isUnit_adjoint_comp_self_of_range_adjoint_eq_top`,
  `PaperLib.ContinuousLinearMap.canonicalLeftInverse_comp_self`,
  `PaperLib.ContinuousLinearMap.canonicalLeftInverse_apply_of_mem_ker_adjoint`,
  `PaperLib.ContinuousLinearMap.self_comp_canonicalLeftInverse_eq_starProjection`,
  `PaperLib.ContinuousLinearMap.self_comp_canonicalLeftInverse_eq_one_sub_rankOne`,
  `PaperLib.ContinuousLinearMap.isStandardLeftInverse_canonicalLeftInverse`,
  `PaperLib.ContinuousLinearMap.isStandardLeftInverse_iff_eq_canonicalLeftInverse`,
  `PaperLib.ContinuousLinearMap.isStandardRightInverse_iff_eq_canonicalRightInverse`,
  `PaperLib.ContinuousLinearMap.isStandardRightInverse_iff_inner_hilbertBasis_zero`: closed-range
  duality, strict positivity of `A† ∘L A`, projection identities, and canonical characterizations.
-/

public section

noncomputable section

open scoped ENNReal InnerProduct InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- An operator `B : F →L[𝕜] E` is a standard right inverse of `A : E →L[𝕜] F` if `A ∘L B = 1`
and `ran B ⊆ (ker A)ᗮ`. -/
def IsStandardRightInverse (A : E →L[𝕜] F) (B : F →L[𝕜] E) : Prop :=
  A ∘L B = 1 ∧ ∀ x : F, B x ∈ (LinearMap.ker (A : E →ₗ[𝕜] F))ᗮ

/-- Equational characterization of `IsStandardRightInverse`. -/
@[grind =]
theorem isStandardRightInverse_iff {A : E →L[𝕜] F} {B : F →L[𝕜] E} :
    IsStandardRightInverse A B ↔
      A ∘L B = 1 ∧ ∀ x : F, B x ∈ (LinearMap.ker (A : E →ₗ[𝕜] F))ᗮ := Iff.rfl

/-- Standard right inverses are unique. -/
theorem IsStandardRightInverse.unique {A : E →L[𝕜] F} {B₁ B₂ : F →L[𝕜] E}
    (h₁ : IsStandardRightInverse A B₁) (h₂ : IsStandardRightInverse A B₂) :
    B₁ = B₂ := by
  ext x
  have hker : B₁ x - B₂ x ∈ LinearMap.ker (A : E →ₗ[𝕜] F) := by
    rw [LinearMap.mem_ker, coe_coe, map_sub]
    have e₁ := DFunLike.congr_fun h₁.1 x
    have e₂ := DFunLike.congr_fun h₂.1 x
    simp only [comp_apply, one_apply_eq_self] at e₁ e₂
    rw [e₁, e₂, sub_self]
  exact sub_eq_zero.mp <| inner_self_eq_zero.mp <|
    (Submodule.mem_orthogonal _ _).mp (Submodule.sub_mem _ (h₁.2 x) (h₂.2 x)) _ hker

/-- Any submodule of cardinal rank `1` is spanned by a unit vector. -/
theorem exists_unit_span_of_rank_eq_one {K : Submodule 𝕜 E} (hK : Module.rank 𝕜 K = 1) :
    ∃ e : E, ‖e‖ = 1 ∧ K = 𝕜 ∙ e := by
  have hne : K ≠ ⊥ := fun h ↦ by rw [h, rank_bot] at hK; exact zero_ne_one hK
  obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set e : E := (‖v‖ : 𝕜)⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have he_ne : e ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he_norm; exact zero_ne_one he_norm
  have hsub : 𝕜 ∙ e ≤ K := (Submodule.span_singleton_le_iff_mem _ _).mpr (K.smul_mem _ hvK)
  have : FiniteDimensional 𝕜 K :=
    Module.rank_lt_aleph0_iff.mp (hK.trans_lt Cardinal.one_lt_aleph0)
  have hfinrank : Module.finrank 𝕜 K = 1 := by rw [Module.finrank, hK]; simp
  exact ⟨e, he_norm, (Submodule.eq_of_le_of_finrank_eq hsub
    (by rw [finrank_span_singleton he_ne, hfinrank])).symm⟩

/-- The orthogonal projection onto `𝕜 ∙ e` for a unit vector `e` is `rankOne 𝕜 e e`. -/
theorem starProjection_span_singleton_eq_rankOne {e : E} (he : ‖e‖ = 1)
    [(𝕜 ∙ e).HasOrthogonalProjection] :
    (𝕜 ∙ e).starProjection = InnerProductSpace.rankOne 𝕜 e e := by
  ext x; rw [Submodule.starProjection_singleton, he, one_pow]
  simp [InnerProductSpace.rankOne_apply]

variable [CompleteSpace E] [CompleteSpace F]

/-- The canonical (Moore–Penrose) left inverse `(A† ∘L A)⁻¹ ∘L A†` of an operator. -/
@[expose]
def canonicalLeftInverse (A : E →L[𝕜] F) : F →L[𝕜] E :=
  Ring.inverse (A† ∘L A) ∘L A†

/-- The canonical (Moore–Penrose) right inverse `A† ∘L (A ∘L A†)⁻¹` of an operator. -/
@[expose]
def canonicalRightInverse (A : E →L[𝕜] F) : F →L[𝕜] E :=
  A† ∘L Ring.inverse (A ∘L A†)

theorem canonicalLeftInverse_def (A : E →L[𝕜] F) :
    canonicalLeftInverse A = Ring.inverse (A† ∘L A) ∘L A† := rfl

theorem canonicalRightInverse_def (A : E →L[𝕜] F) :
    canonicalRightInverse A = A† ∘L Ring.inverse (A ∘L A†) := rfl

@[simp]
theorem adjoint_canonicalLeftInverse (A : E →L[𝕜] F) :
    (canonicalLeftInverse A)† = canonicalRightInverse (A†) := by
  rw [canonicalLeftInverse_def, canonicalRightInverse_def, adjoint_comp, adjoint_adjoint,
    ← ringInverse_adjoint, adjoint_comp, adjoint_adjoint]

@[simp]
theorem adjoint_canonicalRightInverse (A : E →L[𝕜] F) :
    (canonicalRightInverse A)† = canonicalLeftInverse (A†) := by
  rw [canonicalRightInverse_def, canonicalLeftInverse_def, adjoint_comp, adjoint_adjoint,
    ← ringInverse_adjoint, adjoint_comp, adjoint_adjoint]

/-- If `A†` is surjective, then `A` has trivial kernel. -/
theorem ker_eq_bot_of_range_adjoint_eq_top {A : E →L[𝕜] F}
    (hsurj : LinearMap.range ((A†) : F →ₗ[𝕜] E) = ⊤) :
    LinearMap.ker (A : E →ₗ[𝕜] F) = ⊥ := by
  have h := orthogonal_range (A†)
  rw [adjoint_adjoint, hsurj, Submodule.top_orthogonal_eq_bot] at h
  exact h.symm

/-- If `A†` is surjective, then `A` is injective. -/
theorem injective_of_range_adjoint_eq_top {A : E →L[𝕜] F}
    (hsurj : LinearMap.range ((A†) : F →ₗ[𝕜] E) = ⊤) : Function.Injective A := by
  change Function.Injective (A : E →ₗ[𝕜] F)
  rw [← LinearMap.ker_eq_bot]
  exact ker_eq_bot_of_range_adjoint_eq_top hsurj

/-- If `A†` is surjective, then `A` is bounded below:
`∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖A x‖`. -/
theorem exists_bounded_below_of_range_adjoint_eq_top {A : E →L[𝕜] F}
    (hsurj : LinearMap.range ((A†) : F →ₗ[𝕜] E) = ⊤) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖A x‖ := by
  have hsurj_fn : Function.Surjective (A†) := LinearMap.range_eq_top.mp hsurj
  have hopen : IsOpenMap (A†) := (A†).isOpenMap hsurj_fn
  have h0 : (0 : E) ∈ (A†) '' Metric.ball (0 : F) 1 :=
    ⟨0, Metric.mem_ball_self zero_lt_one, map_zero _⟩
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (hopen _ Metric.isOpen_ball) (0 : E) h0
  refine ⟨r / 2, half_pos hr, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set s : ℝ := r / (2 * ‖x‖)
    have hs_pos : 0 < s := div_pos hr (mul_pos two_pos hxpos)
    set z : E := (s : 𝕜) • x
    have hz_ball : z ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg hs_pos.le]
      calc s * ‖x‖ = r / 2 := by dsimp [s]; field_simp
        _ < r := half_lt_self hr
    obtain ⟨y, hy_ball, hy_eq⟩ := hball hz_ball
    have hy_lt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
    have hre_zx : RCLike.re ⟪z, x⟫_𝕜 = (r / 2) * ‖x‖ := by
      rw [show z = (s : 𝕜) • x from rfl, inner_smul_left, RCLike.conj_ofReal,
        RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
      dsimp [s]; field_simp
    have hre_le : RCLike.re ⟪z, x⟫_𝕜 ≤ ‖A x‖ := by
      rw [← hy_eq, adjoint_inner_left]
      calc RCLike.re ⟪y, A x⟫_𝕜 ≤ ‖⟪y, A x⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖y‖ * ‖A x‖ := norm_inner_le_norm _ _
        _ ≤ 1 * ‖A x‖ := mul_le_mul_of_nonneg_right hy_lt.le (norm_nonneg _)
        _ = ‖A x‖ := one_mul _
    exact hre_zx ▸ hre_le

/-- If `A†` is surjective, then `A` has closed range. -/
theorem isClosed_range_of_range_adjoint_eq_top {A : E →L[𝕜] F}
    (hsurj : LinearMap.range ((A†) : F →ₗ[𝕜] E) = ⊤) :
    IsClosed (LinearMap.range (A : E →ₗ[𝕜] F) : Set F) := by
  obtain ⟨c, hc, hbd⟩ := exists_bounded_below_of_range_adjoint_eq_top hsurj
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hy
  choose v hv using hu
  have hcauchy_Au : CauchySeq (fun n ↦ A (v n)) := by
    have hEq : (fun n ↦ A (v n)) = u := funext hv
    rw [hEq]
    exact Filter.Tendsto.cauchySeq hy
  have hcauchy_v : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_Au (c * ε) (mul_pos hc hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    rw [dist_eq_norm, ← map_sub] at hlt
    have h1 := (hbd (v m - v n)).trans_lt hlt
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left h1 hc.le
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy_v
  have hAx : Filter.Tendsto (fun n ↦ A (v n)) Filter.atTop (nhds (A x)) :=
    (A.continuous.tendsto x).comp hx
  have hy_eq : y = A x := tendsto_nhds_unique hy (hAx.congr hv)
  exact hy_eq ▸ ⟨x, rfl⟩

/-- If `A†` is surjective, then `range A = (ker A†)ᗮ`. -/
theorem range_eq_orthogonal_ker_adjoint_of_range_adjoint_eq_top {A : E →L[𝕜] F}
    (hsurj : LinearMap.range ((A†) : F →ₗ[𝕜] E) = ⊤) :
    LinearMap.range (A : E →ₗ[𝕜] F) = (LinearMap.ker ((A†) : F →ₗ[𝕜] E))ᗮ := by
  let _ : CompleteSpace (LinearMap.range (A : E →ₗ[𝕜] F)) :=
    (isClosed_range_of_range_adjoint_eq_top hsurj).completeSpace_coe
  rw [← orthogonal_range A, Submodule.orthogonal_orthogonal]

/-- If `A†` is surjective, then `A† ∘L A` is strictly positive (`IsStrictlyPositive`). -/
theorem isStrictlyPositive_adjoint_comp_self_of_range_adjoint_eq_top {A : E →L[𝕜] F}
    (hsurj : LinearMap.range ((A†) : F →ₗ[𝕜] E) = ⊤) :
    IsStrictlyPositive (A† ∘L A) := by
  obtain ⟨c, hc, hbd⟩ := exists_bounded_below_of_range_adjoint_eq_top hsurj
  refine IsStrictlyPositive.iff_of_unital.mpr
    ⟨nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self A),
      isUnit_of_coercive (A† ∘L A) (sq_pos_of_pos hc) fun x ↦ ?_⟩
  have hinner : RCLike.re ⟪(A† ∘L A) x, x⟫_𝕜 = ‖A x‖ ^ 2 := by
    rw [comp_apply, adjoint_inner_left, inner_self_eq_norm_sq]
  rw [hinner]
  have h2 : (c * ‖x‖) ^ 2 ≤ ‖A x‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg x)) (hbd x) 2
  nlinarith

/-- If `A†` is surjective, then `A† ∘L A` is invertible (`IsUnit`). -/
theorem isUnit_adjoint_comp_self_of_range_adjoint_eq_top {A : E →L[𝕜] F}
    (hsurj : LinearMap.range ((A†) : F →ₗ[𝕜] E) = ⊤) : IsUnit (A† ∘L A) :=
  (isStrictlyPositive_adjoint_comp_self_of_range_adjoint_eq_top hsurj).isUnit

/-- If `A†` is surjective, then `canonicalLeftInverse A ∘L A = 1`. -/
theorem canonicalLeftInverse_comp_self {A : E →L[𝕜] F}
    (hsurj : LinearMap.range ((A†) : F →ₗ[𝕜] E) = ⊤) :
    canonicalLeftInverse A ∘L A = 1 := by
  rw [canonicalLeftInverse_def, comp_assoc]
  exact Ring.inverse_mul_cancel (A† ∘L A)
    (isUnit_adjoint_comp_self_of_range_adjoint_eq_top hsurj)

theorem canonicalLeftInverse_apply_of_mem_ker_adjoint {A : E →L[𝕜] F} {x : F}
    (hx : x ∈ LinearMap.ker ((A†) : F →ₗ[𝕜] E)) : canonicalLeftInverse A x = 0 := by
  rw [canonicalLeftInverse_def, comp_apply, show (A†) x = 0 from hx, map_zero]

/-- If `A†` is surjective, then `A ∘L canonicalLeftInverse A` is the orthogonal projection onto
`range A`. -/
theorem self_comp_canonicalLeftInverse_eq_starProjection {A : E →L[𝕜] F}
    (hsurj : LinearMap.range ((A†) : F →ₗ[𝕜] E) = ⊤) :
    let _ : CompleteSpace (LinearMap.range (A : E →ₗ[𝕜] F)) :=
      (isClosed_range_of_range_adjoint_eq_top hsurj).completeSpace_coe
    A ∘L canonicalLeftInverse A = (LinearMap.range (A : E →ₗ[𝕜] F)).starProjection := by
  let : CompleteSpace (LinearMap.range (A : E →ₗ[𝕜] F)) :=
    (isClosed_range_of_range_adjoint_eq_top hsurj).completeSpace_coe
  have hleft := canonicalLeftInverse_comp_self hsurj
  ext x
  obtain ⟨y, hy, z, hz, rfl⟩ :=
    (LinearMap.range (A : E →ₗ[𝕜] F)).exists_add_mem_mem_orthogonal x
  rw [map_add, map_add, Submodule.starProjection_eq_self_iff.mpr hy,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr hz, add_zero]
  obtain ⟨u, rfl⟩ := hy
  have hu : canonicalLeftInverse A (A u) = u := by
    simpa [comp_apply] using DFunLike.congr_fun hleft u
  have hz_ker : z ∈ LinearMap.ker ((A†) : F →ₗ[𝕜] E) := by rwa [← orthogonal_range A]
  change A (canonicalLeftInverse A (A u)) + A (canonicalLeftInverse A z) = A u
  rw [hu, canonicalLeftInverse_apply_of_mem_ker_adjoint hz_ker, map_zero, add_zero]

/-- If `A†` is surjective and `ker A† = 𝕜 ∙ e` with `‖e‖ = 1`, then
`A ∘L canonicalLeftInverse A = 1 - rankOne 𝕜 e e`. -/
theorem self_comp_canonicalLeftInverse_eq_one_sub_rankOne {A : E →L[𝕜] F} {e : F}
    (hsurj : LinearMap.range ((A†) : F →ₗ[𝕜] E) = ⊤)
    (he : ‖e‖ = 1) (hker : LinearMap.ker ((A†) : F →ₗ[𝕜] E) = 𝕜 ∙ e) :
    A ∘L canonicalLeftInverse A = 1 - InnerProductSpace.rankOne 𝕜 e e := by
  let : CompleteSpace (LinearMap.range (A : E →ₗ[𝕜] F)) :=
    (isClosed_range_of_range_adjoint_eq_top hsurj).completeSpace_coe
  have hrange : LinearMap.range (A : E →ₗ[𝕜] F) = (𝕜 ∙ e)ᗮ := by
    rw [range_eq_orthogonal_ker_adjoint_of_range_adjoint_eq_top hsurj, hker]
  rw [self_comp_canonicalLeftInverse_eq_starProjection hsurj,
    ← starProjection_span_singleton_eq_rankOne he]
  ext x; simp only [sub_apply, one_apply_eq_self]
  have hEq : (LinearMap.range (A : E →ₗ[𝕜] F)).starProjection x =
      (𝕜 ∙ e)ᗮ.starProjection x := by simp only [hrange]
  rw [hEq]; exact eq_sub_of_add_eq' (Submodule.starProjection_add_starProjection_orthogonal x)

/-- An operator `C : F →L[𝕜] E` is a standard left inverse of `A : E →L[𝕜] F` if `C†` is a
standard right inverse of `A†`. -/
def IsStandardLeftInverse (A : E →L[𝕜] F) (C : F →L[𝕜] E) : Prop :=
  IsStandardRightInverse (A†) (C†)

/-- Equational characterization of `IsStandardLeftInverse`. -/
@[grind =]
theorem isStandardLeftInverse_iff {A : E →L[𝕜] F} {C : F →L[𝕜] E} :
    IsStandardLeftInverse A C ↔ IsStandardRightInverse (A†) (C†) := Iff.rfl

/-- Characterization of a standard left inverse: `C ∘L A = 1` and `C` vanishes on `ker A†`. -/
theorem isStandardLeftInverse_iff_comp {A : E →L[𝕜] F} {C : F →L[𝕜] E} :
    IsStandardLeftInverse A C ↔
      C ∘L A = 1 ∧ ∀ x ∈ LinearMap.ker ((A†) : F →ₗ[𝕜] E), C x = 0 := by
  rw [isStandardLeftInverse_iff, isStandardRightInverse_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa only [adjoint_comp, adjoint_adjoint, adjoint_one] using
        congrArg (fun T : E →L[𝕜] E ↦ T†) h1,
      fun x hx ↦ ext_inner_right 𝕜 fun y ↦ ?_⟩
    rw [inner_zero_left, ← adjoint_inner_right]
    exact (Submodule.mem_orthogonal _ _).mp (h2 y) x hx
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa only [adjoint_comp, adjoint_one] using
        congrArg (fun T : E →L[𝕜] E ↦ T†) h1,
      fun y ↦ (Submodule.mem_orthogonal _ _).mpr ?_⟩
    intro x hx; rw [adjoint_inner_right, h2 x hx, inner_zero_left]

/-- Standard left inverses are unique. -/
theorem IsStandardLeftInverse.unique {A : E →L[𝕜] F} {C₁ C₂ : F →L[𝕜] E}
    (h₁ : IsStandardLeftInverse A C₁) (h₂ : IsStandardLeftInverse A C₂) : C₁ = C₂ :=
  adjoint.injective (IsStandardRightInverse.unique h₁ h₂)

/-- If `A†` is surjective, then `canonicalLeftInverse A` is a standard left inverse of `A`. -/
theorem isStandardLeftInverse_canonicalLeftInverse {A : E →L[𝕜] F}
    (hsurj : LinearMap.range ((A†) : F →ₗ[𝕜] E) = ⊤) :
    IsStandardLeftInverse A (canonicalLeftInverse A) :=
  isStandardLeftInverse_iff_comp.mpr
    ⟨canonicalLeftInverse_comp_self hsurj, fun _ hx ↦
      canonicalLeftInverse_apply_of_mem_ker_adjoint hx⟩

/-- If `A†` is surjective, `C` is a standard left inverse of `A` iff
`C = canonicalLeftInverse A`. -/
theorem isStandardLeftInverse_iff_eq_canonicalLeftInverse {A : E →L[𝕜] F} {C : F →L[𝕜] E}
    (hsurj : LinearMap.range ((A†) : F →ₗ[𝕜] E) = ⊤) :
    IsStandardLeftInverse A C ↔ C = canonicalLeftInverse A :=
  ⟨fun h ↦ h.unique (isStandardLeftInverse_canonicalLeftInverse hsurj),
    fun h ↦ h ▸ isStandardLeftInverse_canonicalLeftInverse hsurj⟩

/-- If `A` is surjective, `B` is a standard right inverse of `A` iff
`B = canonicalRightInverse A`. -/
theorem isStandardRightInverse_iff_eq_canonicalRightInverse {A : E →L[𝕜] F} {B : F →L[𝕜] E}
    (hsurj : LinearMap.range (A : E →ₗ[𝕜] F) = ⊤) :
    IsStandardRightInverse A B ↔ B = canonicalRightInverse A := by
  have hsurj' : LinearMap.range (((A†)†) : E →ₗ[𝕜] F) = ⊤ := by rwa [adjoint_adjoint]
  have h := isStandardLeftInverse_iff_eq_canonicalLeftInverse (A := A†) (C := B†) hsurj'
  rw [isStandardLeftInverse_iff, adjoint_adjoint, adjoint_adjoint] at h
  rw [h]; refine ⟨fun heq ↦ ?_, fun hEq ↦ hEq ▸ adjoint_canonicalRightInverse A⟩
  simpa only [adjoint_adjoint, adjoint_canonicalLeftInverse] using
    congrArg (fun T : E →L[𝕜] F ↦ T†) heq

/-- Hilbert-basis characterization of the standard right inverse: if `ker A = 𝕜 ∙ e`, `b` is a
Hilbert basis of `F`, and `A ∘L B = 1`, then `B` is a standard right inverse of `A` iff
`⟪e, B (b j)⟫_𝕜 = 0` for all `j : ℕ`. -/
theorem isStandardRightInverse_iff_inner_hilbertBasis_zero {A : E →L[𝕜] F} {B : F →L[𝕜] E}
    {e : E} (b : HilbertBasis ℕ 𝕜 F) (hker : LinearMap.ker (A : E →ₗ[𝕜] F) = 𝕜 ∙ e)
    (hAB : A ∘L B = 1) :
    IsStandardRightInverse A B ↔ ∀ j : ℕ, ⟪e, B (b j)⟫_𝕜 = 0 := by
  rw [isStandardRightInverse_iff, and_iff_right hAB]
  refine ⟨fun horth j ↦ (Submodule.mem_orthogonal _ _).mp (horth (b j)) e
      (hker ▸ Submodule.mem_span_singleton_self e), fun hinner x ↦ ?_⟩
  rw [hker, Submodule.mem_orthogonal_singleton_iff_inner_left]
  have hB0 : (B†) e = 0 := by
    refine b.repr.injective ?_; ext j
    rw [b.repr.map_zero, FunLike.coe_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
      ← inner_conj_symm, adjoint_inner_left, hinner j, map_zero]
  rw [← inner_conj_symm, ← adjoint_inner_left, hB0, inner_zero_left, map_zero]

end

end PaperLib.ContinuousLinearMap
