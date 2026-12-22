module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.NonSymmetricJohn

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Uniqueness of the John Ellipsoid and Symmetric Operator Characterization

This module defines affine ellipsoids (`Convex.IsEllipsoid`) and maximal-volume inscribed
ellipsoids (`Convex.IsJohnEllipsoid`) in real normed and inner product spaces, establishes the
measure-theoretic equivalence with volume maximization for every additive Haar measure, proves
uniqueness of the John ellipsoid for every convex body in a finite-dimensional real inner product
space, and derives the quadratic-form characterization and irreducibility corollary.

## Main declarations

- **Ellipsoids**: `Convex.IsEllipsoid`, `Convex.isEllipsoid_def`, `Convex.isEllipsoid_iff`,
  `Convex.isEllipsoid_iff_exists_linearEquiv_add`,
  `Convex.isEllipsoid_iff_exists_continuousLinearEquiv_add`, `Convex.IsEllipsoid.nonempty`,
  `Convex.IsEllipsoid.convex`, `Convex.IsEllipsoid.isConvexBody`,
  `Convex.IsEllipsoid.measure_pos`, `Convex.IsEllipsoid.measure_ne_zero`,
  `Convex.IsEllipsoid.measure_ne_top`, `Convex.IsEllipsoid.measureReal_pos`,
  `Convex.isEllipsoid_image_affineEquiv_iff`, `Convex.IsEllipsoid.image_affineEquiv`,
  `Convex.isEllipsoid_image_linearIsometryEquiv_iff`,
  `Convex.IsEllipsoid.image_linearIsometryEquiv`, `Convex.IsEllipsoid.vadd`,
  `Convex.IsEllipsoid.neg`, `Convex.IsEllipsoid.smul`, `Convex.isEllipsoid_closedBall`,
  `Convex.isEllipsoid_closedBall_one`, `Convex.not_isEllipsoid_empty`,
  `Convex.not_isEllipsoid_singleton`, `Convex.IsEllipsoid.center_unique`,
  `Convex.IsEllipsoid.affineEquiv_zero_eq`, `Convex.not_isEllipsoid_symmUnitCube_finTwo`.
- **Quadratic form & symmetry**: `Convex.eq_of_setOf_inner_le_one_eq`,
  `Convex.IsEllipsoid.eq_setOf_inner_le_one`,
  `Convex.IsEllipsoid.commute_of_image_linearIsometryEquiv_eq`.
- **John ellipsoid & volume maximization**: `Convex.IsJohnEllipsoid`, `Convex.isJohnEllipsoid_def`,
  `Convex.isJohnEllipsoid_iff`, `Convex.IsJohnEllipsoid.isEllipsoid`,
  `Convex.IsJohnEllipsoid.subset`, `Convex.IsJohnEllipsoid.nonempty`,
  `Convex.IsJohnEllipsoid.nonempty_interior`, `Convex.isJohnEllipsoid_image_affineEquiv_iff`,
  `Convex.IsJohnEllipsoid.image_affineEquiv`,
  `Convex.isJohnEllipsoid_image_linearIsometryEquiv_iff`,
  `Convex.IsJohnEllipsoid.image_linearIsometryEquiv`, `Convex.isJohnEllipsoid_closedBall_one_iff`,
  `Convex.isJohnEllipsoid_closedBall_one`, `Convex.isJohnEllipsoid_closedBall`,
  `Convex.not_isJohnEllipsoid_empty_left`, `Convex.not_isJohnEllipsoid_empty_right`,
  `Convex.isJohnEllipsoid_iff_maximal_volume`, `Convex.exists_isJohnEllipsoid`.
- **Uniqueness, inclusion & irreducibility**: `Convex.IsJohnEllipsoid.eq_of_isJohnEllipsoid`,
  `Convex.existsUnique_isJohnEllipsoid`, `Convex.IsJohnEllipsoid.subset_closedBall_finrank_mul`,
  `Convex.IsJohnEllipsoid.exists_eq_closedBall_zero_of_isIrreducible`.

## References

* Junjie Shan, *The $L_{p}$ Dual Minkowski Problem for Group-Invariant Convex Bodies*,
  arXiv:2507.13233 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex

/-! ### Ellipsoids (`IsEllipsoid`) -/

section Ellipsoids

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affine ellipsoid in a real normed space `E`: the image of `Metric.closedBall (0 : E) 1`
under an affine equivalence `e : E ≃ᵃ[ℝ] E`. -/
@[expose]
def IsEllipsoid (S : Set E) : Prop :=
  ∃ e : E ≃ᵃ[ℝ] E, S = e '' closedBall (0 : E) 1

/-- Definitional equality for `Convex.IsEllipsoid`. -/
theorem isEllipsoid_def (S : Set E) :
    IsEllipsoid S = ∃ e : E ≃ᵃ[ℝ] E, S = e '' closedBall (0 : E) 1 := rfl

/-- Characterization of `Convex.IsEllipsoid`. -/
@[grind =]
theorem isEllipsoid_iff {S : Set E} :
    IsEllipsoid S ↔ ∃ e : E ≃ᵃ[ℝ] E, S = e '' closedBall (0 : E) 1 := Iff.rfl

private def affineEquivOfLinearEquivAdd (T : E ≃ₗ[ℝ] E) (c : E) : E ≃ᵃ[ℝ] E :=
  T.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E c)

private theorem affineEquivOfLinearEquivAdd_apply (T : E ≃ₗ[ℝ] E) (c x : E) :
    affineEquivOfLinearEquivAdd T c x = T x + c :=
  add_comm c (T x)

private theorem affineEquiv_apply_eq (e : E ≃ᵃ[ℝ] E) (x : E) :
    e x = e.linear x + e 0 := by
  have h := e.map_vadd 0 x
  simpa [vadd_eq_add] using h

private noncomputable def homothetyAddEquiv (c : E) {r : ℝ} (hr : r ≠ 0) : E ≃ᵃ[ℝ] E :=
  (AffineEquiv.homothetyUnitsMulHom (0 : E) (Units.mk0 r hr)).trans
    (AffineEquiv.constVAdd ℝ E c)

private theorem homothetyAddEquiv_apply (c : E) {r : ℝ} (hr : r ≠ 0) (x : E) :
    homothetyAddEquiv c hr x = r • x + c := by
  simp only [homothetyAddEquiv, AffineEquiv.trans_apply,
    AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply,
    vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, AffineEquiv.constVAdd_apply, Units.val_mk0]
  exact add_comm c (r • x)

private theorem homothetyAddEquiv_image_closedBall (c : E) {r : ℝ} (hr : 0 < r) :
    homothetyAddEquiv c hr.ne' '' closedBall (0 : E) 1 = closedBall c r := by
  ext y
  simp only [mem_image, mem_closedBall, dist_eq_norm, sub_zero, homothetyAddEquiv_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hx
  · intro hy
    refine ⟨r⁻¹ • (y - c), ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_one₀ hr]
      exact hy
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]

/-- An affine ellipsoid is equivalently the image of `closedBall 0 1` under `x ↦ T x + c` for a
linear equivalence `T : E ≃ₗ[ℝ] E` and a translation vector `c : E`. -/
theorem isEllipsoid_iff_exists_linearEquiv_add {S : Set E} :
    IsEllipsoid S ↔ ∃ (T : E ≃ₗ[ℝ] E) (c : E), S = (fun x ↦ T x + c) '' closedBall (0 : E) 1 := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e.linear, e 0, ?_⟩
    congr 1
    ext x
    exact affineEquiv_apply_eq e x
  · rintro ⟨T, c, rfl⟩
    refine ⟨affineEquivOfLinearEquivAdd T c, ?_⟩
    congr 1
    ext x
    exact (affineEquivOfLinearEquivAdd_apply T c x).symm

/-- In a finite-dimensional real normed space, an affine ellipsoid is the image of `closedBall 0 1`
under `x ↦ T x + c` for a continuous linear equivalence `T : E ≃L[ℝ] E` and `c : E`. -/
theorem isEllipsoid_iff_exists_continuousLinearEquiv_add [FiniteDimensional ℝ E] {S : Set E} :
    IsEllipsoid S ↔
      ∃ (T : E ≃L[ℝ] E) (c : E), S = (fun x ↦ T x + c) '' closedBall (0 : E) 1 := by
  rw [isEllipsoid_iff_exists_linearEquiv_add]
  exact ⟨fun ⟨T, c, h⟩ ↦ ⟨T.toContinuousLinearEquiv, c, h⟩,
    fun ⟨T, c, h⟩ ↦ ⟨T.toLinearEquiv, c, h⟩⟩

/-- Every affine ellipsoid is nonempty. -/
theorem IsEllipsoid.nonempty {S : Set E} (hS : IsEllipsoid S) : S.Nonempty := by
  obtain ⟨e, rfl⟩ := hS
  exact ⟨e 0, 0, mem_closedBall_self zero_le_one, rfl⟩

/-- Every affine ellipsoid is convex. -/
theorem IsEllipsoid.convex {S : Set E} (hS : IsEllipsoid S) : Convex ℝ S := by
  obtain ⟨e, rfl⟩ := hS
  exact (convex_closedBall (0 : E) 1).affine_image e.toAffineMap

/-- In a finite-dimensional real normed space, every affine ellipsoid is a full-dimensional convex
body. -/
theorem IsEllipsoid.isConvexBody [FiniteDimensional ℝ E] {S : Set E} (hS : IsEllipsoid S) :
    IsConvexBody S := by
  obtain ⟨e, rfl⟩ := hS
  exact (isConvexBody_closedBall (0 : E) one_pos).image_affineEquiv e

/-- In a finite-dimensional real normed space, every affine ellipsoid has strictly positive measure
for any open-positive measure. -/
theorem IsEllipsoid.measure_pos [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E) [μ.IsOpenPosMeasure] {S : Set E} (hS : IsEllipsoid S) : 0 < μ S := by
  have hbody := hS.isConvexBody
  exact lt_of_lt_of_le (isOpen_interior.measure_pos μ hbody.nonempty_interior)
    (measure_mono interior_subset)

/-- In a finite-dimensional real normed space, every affine ellipsoid has nonzero measure
for any open-positive measure. -/
theorem IsEllipsoid.measure_ne_zero [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E) [μ.IsOpenPosMeasure] {S : Set E} (hS : IsEllipsoid S) : μ S ≠ 0 :=
  (hS.measure_pos μ).ne'

/-- In a finite-dimensional real normed space, every affine ellipsoid has finite measure
for any locally finite measure finite on compacts. -/
theorem IsEllipsoid.measure_ne_top [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {S : Set E} (hS : IsEllipsoid S) :
    μ S ≠ ⊤ :=
  hS.isConvexBody.isCompact.measure_lt_top.ne

/-- In a finite-dimensional real normed space, every affine ellipsoid has strictly positive real
measure for any open-positive measure finite on compacts. -/
theorem IsEllipsoid.measureReal_pos [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {S : Set E}
    (hS : IsEllipsoid S) : 0 < μ.real S :=
  ENNReal.toReal_pos (hS.measure_ne_zero μ) (hS.measure_ne_top μ)

/-- Affine equivalences preserve ellipsoids. -/
@[simp, grind =]
theorem isEllipsoid_image_affineEquiv_iff (f : E ≃ᵃ[ℝ] E) (S : Set E) :
    IsEllipsoid (f '' S) ↔ IsEllipsoid S := by
  have himg (g : E ≃ᵃ[ℝ] E) {A : Set E} (hA : IsEllipsoid A) : IsEllipsoid (g '' A) := by
    obtain ⟨e, rfl⟩ := hA
    exact ⟨e.trans g, by rw [← image_comp]; rfl⟩
  refine ⟨fun h ↦ ?_, himg f⟩
  simpa [← image_comp] using himg f.symm h

/-- The image of an affine ellipsoid under an affine equivalence is an affine ellipsoid. -/
theorem IsEllipsoid.image_affineEquiv {S : Set E} (hS : IsEllipsoid S) (f : E ≃ᵃ[ℝ] E) :
    IsEllipsoid (f '' S) :=
  (isEllipsoid_image_affineEquiv_iff f S).2 hS

/-- Linear isometry equivalences preserve ellipsoids. -/
@[simp, grind =]
theorem isEllipsoid_image_linearIsometryEquiv_iff (g : E ≃ₗᵢ[ℝ] E) (S : Set E) :
    IsEllipsoid (g '' S) ↔ IsEllipsoid S :=
  isEllipsoid_image_affineEquiv_iff g.toLinearEquiv.toAffineEquiv S

/-- The image of an affine ellipsoid under a linear isometry equivalence is an affine ellipsoid. -/
theorem IsEllipsoid.image_linearIsometryEquiv {S : Set E} (hS : IsEllipsoid S)
    (g : E ≃ₗᵢ[ℝ] E) : IsEllipsoid (g '' S) :=
  (isEllipsoid_image_linearIsometryEquiv_iff g S).2 hS

/-- Translation preserves ellipsoids. -/
theorem IsEllipsoid.vadd {S : Set E} (hS : IsEllipsoid S) (c : E) : IsEllipsoid (c +ᵥ S) := by
  rw [← image_vadd]
  exact hS.image_affineEquiv (AffineEquiv.constVAdd ℝ E c)

/-- Central reflection preserves ellipsoids. -/
theorem IsEllipsoid.neg {S : Set E} (hS : IsEllipsoid S) : IsEllipsoid (-S) := by
  rw [← image_neg_eq_neg]
  exact hS.image_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)

/-- Nonzero scalar dilation preserves ellipsoids. -/
theorem IsEllipsoid.smul {S : Set E} (hS : IsEllipsoid S) {r : ℝ} (hr : r ≠ 0) :
    IsEllipsoid (r • S) := by
  have h : homothetyAddEquiv (0 : E) hr '' S = r • S := by
    ext y
    simp only [mem_image, homothetyAddEquiv_apply, add_zero, mem_smul_set]
  rw [← h]
  exact hS.image_affineEquiv (homothetyAddEquiv (0 : E) hr)

/-- Every closed ball of strictly positive radius is an ellipsoid. -/
theorem isEllipsoid_closedBall (c : E) {r : ℝ} (hr : 0 < r) :
    IsEllipsoid (closedBall c r) :=
  ⟨homothetyAddEquiv c hr.ne', (homothetyAddEquiv_image_closedBall c hr).symm⟩

/-- Positive witness: the closed unit ball is an ellipsoid. -/
@[simp]
theorem isEllipsoid_closedBall_one : IsEllipsoid (closedBall (0 : E) 1) :=
  isEllipsoid_closedBall 0 one_pos

/-- Negative witness: the empty set is not an ellipsoid. -/
@[simp]
theorem not_isEllipsoid_empty : ¬ IsEllipsoid (∅ : Set E) := fun h ↦
  let ⟨_, hx⟩ := h.nonempty
  hx

/-- Negative witness: in a nontrivial real normed space, no singleton is an ellipsoid. -/
theorem not_isEllipsoid_singleton [Nontrivial E] (x : E) : ¬ IsEllipsoid ({x} : Set E) := by
  rintro ⟨e, he⟩
  obtain ⟨u, hu⟩ := exists_norm_eq (E := E) one_pos.le
  have h0 : e 0 = x := by
    have : e 0 ∈ ({x} : Set E) := he ▸ ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    simpa using this
  have hu_mem : e u = x := by
    have : e u ∈ ({x} : Set E) := he ▸ ⟨u, mem_closedBall_zero_iff.2 hu.le, rfl⟩
    simpa using this
  have hu0 : u = 0 := e.injective (hu_mem.trans h0.symm)
  rw [hu0, norm_zero] at hu
  norm_num at hu

/-- If a vector `v` satisfies `v +ᵥ A '' closedBall 0 1 = A '' closedBall 0 1` for a linear
equivalence `A : E ≃ₗ[ℝ] E`, then `v = 0`. -/
private theorem eq_zero_of_vadd_image_closedBall_eq {A : E ≃ₗ[ℝ] E} {v : E}
    (hv : v +ᵥ (A '' closedBall (0 : E) 1) = A '' closedBall (0 : E) 1) : v = 0 := by
  have hnat (n : ℕ) : (n : ℝ) • v ∈ A '' closedBall (0 : E) 1 := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_smul]
      exact ⟨0, mem_closedBall_self zero_le_one, map_zero A⟩
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm, ← hv]
      exact ⟨(n : ℝ) • v, ih, rfl⟩
  have hnorm (n : ℕ) : (n : ℝ) * ‖A.symm v‖ ≤ 1 := by
    obtain ⟨x, hx, hxn⟩ := hnat n
    have hsymm : A.symm ((n : ℝ) • v) = x := by rw [← hxn, A.symm_apply_apply]
    rw [map_smul] at hsymm
    have hle := mem_closedBall_zero_iff.1 hx
    rwa [← hsymm, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hle
  have hzero : ‖A.symm v‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖A.symm v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_gt ‖A.symm v‖⁻¹
    have h1 : 1 < (n : ℝ) * ‖A.symm v‖ := (inv_lt_iff_one_lt_mul₀ hpos).1 hn
    linarith [hnorm n]
  exact A.symm.injective (by simpa [norm_eq_zero] using hzero)

/-- **Uniqueness of the center of an ellipsoid.** If
`(fun x ↦ A₁ x + c₁) '' closedBall 0 1 = (fun x ↦ A₂ x + c₂) '' closedBall 0 1` for linear
equivalences `A₁, A₂ : E ≃ₗ[ℝ] E`, then `c₁ = c₂`. -/
theorem IsEllipsoid.center_unique {A₁ A₂ : E ≃ₗ[ℝ] E} {c₁ c₂ : E}
    (h : (fun x ↦ A₁ x + c₁) '' closedBall (0 : E) 1 =
      (fun x ↦ A₂ x + c₂) '' closedBall (0 : E) 1) : c₁ = c₂ := by
  have hrewrite (A : E ≃ₗ[ℝ] E) (c : E) :
      (fun x ↦ A x + c) '' closedBall (0 : E) 1 = c +ᵥ (A '' closedBall (0 : E) 1) := by
    ext y
    simp [mem_vadd_set, add_comm]
  rw [hrewrite A₁ c₁, hrewrite A₂ c₂] at h
  have hneg_set (A : E ≃ₗ[ℝ] E) : -(A '' closedBall (0 : E) 1) = A '' closedBall (0 : E) 1 := by
    ext y
    simp only [Set.mem_neg, mem_image, mem_closedBall_zero_iff]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨-x, by simpa using hx, by rw [map_neg, hxy, neg_neg]⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨-x, by simpa using hx, by rw [map_neg, hxy]⟩⟩
  have hneg_vadd (c : E) (S : Set E) : -(c +ᵥ S) = (-c) +ᵥ (-S) := by
    ext y
    simp [Set.mem_neg, mem_vadd_set, vadd_eq_add, add_comm]
  have hneg := congrArg Neg.neg h
  rw [hneg_vadd, hneg_vadd, hneg_set, hneg_set] at hneg
  have h2 : ((2 : ℝ) • (c₁ - c₂)) +ᵥ (A₁ '' closedBall (0 : E) 1) =
      A₁ '' closedBall (0 : E) 1 := by
    calc ((2 : ℝ) • (c₁ - c₂)) +ᵥ (A₁ '' closedBall (0 : E) 1)
        = (c₁ - c₂) +ᵥ ((c₁ - c₂) +ᵥ (A₁ '' closedBall (0 : E) 1)) := by
          rw [two_smul, add_vadd]
      _ = (c₁ - c₂) +ᵥ ((-c₂) +ᵥ (c₁ +ᵥ (A₁ '' closedBall (0 : E) 1))) := by
          conv_rhs => arg 2; rw [vadd_vadd, add_comm (-c₂) c₁, ← sub_eq_add_neg]
      _ = (c₁ - c₂) +ᵥ ((-c₂) +ᵥ (c₂ +ᵥ (A₂ '' closedBall (0 : E) 1))) := by rw [h]
      _ = (c₁ - c₂) +ᵥ (A₂ '' closedBall (0 : E) 1) := by
          rw [vadd_vadd (-c₂) c₂, neg_add_cancel, zero_vadd]
      _ = c₁ +ᵥ ((-c₂) +ᵥ (A₂ '' closedBall (0 : E) 1)) := by
          rw [sub_eq_add_neg, vadd_vadd]
      _ = c₁ +ᵥ ((-c₁) +ᵥ (A₁ '' closedBall (0 : E) 1)) := by rw [hneg]
      _ = A₁ '' closedBall (0 : E) 1 := by rw [vadd_vadd, add_neg_cancel, zero_vadd]
  have h0 := eq_zero_of_vadd_image_closedBall_eq h2
  rw [smul_eq_zero] at h0
  exact sub_eq_zero.1 (h0.resolve_left (by norm_num))

/-- If two affine equivalences map `closedBall 0 1` to the same set, they send `0` to the same
center. -/
theorem IsEllipsoid.affineEquiv_zero_eq {e₁ e₂ : E ≃ᵃ[ℝ] E}
    (h : e₁ '' closedBall (0 : E) 1 = e₂ '' closedBall (0 : E) 1) : e₁ 0 = e₂ 0 := by
  have h' : (fun x ↦ e₁.linear x + e₁ 0) '' closedBall (0 : E) 1 =
      (fun x ↦ e₂.linear x + e₂ 0) '' closedBall (0 : E) 1 := by
    have h1 : e₁ '' closedBall (0 : E) 1 =
        (fun x ↦ e₁.linear x + e₁ 0) '' closedBall (0 : E) 1 := by
      congr 1; funext x; exact affineEquiv_apply_eq e₁ x
    have h2 : e₂ '' closedBall (0 : E) 1 =
        (fun x ↦ e₂.linear x + e₂ 0) '' closedBall (0 : E) 1 := by
      congr 1; funext x; exact affineEquiv_apply_eq e₂ x
    exact h1.symm.trans (h.trans h2)
  exact IsEllipsoid.center_unique h'

/-- Negative witness: the 2-dimensional symmetric unit cube `symmUnitCube 2` is not an
ellipsoid. -/
theorem not_isEllipsoid_symmUnitCube_finTwo : ¬ IsEllipsoid (symmUnitCube 2) := by
  rintro ⟨e, he⟩
  let negL : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearEquiv.neg ℝ
  have heneg : (fun x ↦ (e.linear.trans negL) x + (-(e 0))) ''
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      (fun x ↦ e.linear x + e 0) '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    have hrhs : (fun x ↦ e.linear x + e 0) '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =
        symmUnitCube 2 := by
      rw [he]; congr 1; funext x; exact (affineEquiv_apply_eq e x).symm
    have hlhs : (fun x ↦ (e.linear.trans negL) x + (-(e 0))) ''
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = -symmUnitCube 2 := by
      rw [← hrhs]
      ext y
      simp only [mem_image, mem_closedBall_zero_iff, Set.mem_neg]
      have hneg_eq (x : EuclideanSpace ℝ (Fin 2)) :
          (e.linear.trans negL) x + -e 0 = -(e.linear x + e 0) := by
        change -(e.linear x) + -e 0 = -(e.linear x + e 0)
        abel
      constructor
      · rintro ⟨x, hx, hxy⟩
        refine ⟨x, hx, ?_⟩
        rw [← hxy, hneg_eq, neg_neg]
      · rintro ⟨x, hx, hxy⟩
        refine ⟨x, hx, ?_⟩
        rw [hneg_eq, hxy, neg_neg]
    rw [hlhs, hrhs, neg_symmUnitCube]
  have he0 : e 0 = 0 := by
    have h0 := IsEllipsoid.center_unique heneg
    have : (2 : ℝ) • e 0 = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 h0.symm
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := e.symm.linear
  have hL (x : EuclideanSpace ℝ (Fin 2)) : e.symm x = L x := by
    have hsymm0 : e.symm 0 = 0 := e.symm_apply_eq.2 he0.symm
    simpa [L, hsymm0] using affineEquiv_apply_eq e.symm x
  have hmem_L {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ symmUnitCube 2) : ‖L x‖ ≤ 1 := by
    rw [he] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : L x = y := by rw [← hL, ← hyx, e.symm_apply_apply]
    rwa [this, ← mem_closedBall_zero_iff]
  have hL_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖L x‖ ≤ 1) : x ∈ symmUnitCube 2 := by
    rw [he]
    refine ⟨L x, mem_closedBall_zero_iff.2 hx, ?_⟩
    rw [← hL, e.apply_symm_apply]
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hadd : u₀ + u₁ ∈ symmUnitCube 2 := fun i ↦ by fin_cases i <;> simp [u₀, u₁]
  have hsub : u₀ - u₁ ∈ symmUnitCube 2 := fun i ↦ by fin_cases i <;> simp [u₀, u₁]
  have hpar : ‖L u₀ + L u₁‖ ^ 2 + ‖L u₀ - L u₁‖ ^ 2 = 2 * (‖L u₀‖ ^ 2 + ‖L u₁‖ ^ 2) := by
    simpa [sq] using parallelogram_law_with_norm ℝ (L u₀) (L u₁)
  have h1 : ‖L u₀ + L u₁‖ ≤ 1 := by simpa [map_add] using hmem_L hadd
  have h2 : ‖L u₀ - L u₁‖ ≤ 1 := by simpa [map_sub] using hmem_L hsub
  have h1sq : ‖L u₀ + L u₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (L u₀ + L u₁)]
  have h2sq : ‖L u₀ - L u₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (L u₀ - L u₁)]
  have hsum : ‖L u₀‖ ^ 2 + ‖L u₁‖ ^ 2 ≤ 1 := by linarith
  have hsqrt2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 ≤ √2 := Real.sqrt_nonneg 2
  rcases le_or_gt (‖L u₀‖ ^ 2) (1 / 2) with hle0 | hgt0
  · have hmem0 : (√2 : ℝ) • u₀ ∈ symmUnitCube 2 := hL_mem <| by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hsqrt2_pos]
      nlinarith [sq_nonneg ‖L u₀‖]
    have hcoord := hmem0 0
    simp only [PiLp.smul_apply, smul_eq_mul, u₀, Matrix.cons_val_zero,
      mul_one, abs_of_nonneg hsqrt2_pos] at hcoord
    nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
  · have hle1 : ‖L u₁‖ ^ 2 ≤ 1 / 2 := by linarith
    have hmem1 : (√2 : ℝ) • u₁ ∈ symmUnitCube 2 := hL_mem <| by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hsqrt2_pos]
      nlinarith [sq_nonneg ‖L u₁‖]
    have hcoord := hmem1 1
    simp only [PiLp.smul_apply, smul_eq_mul, u₁, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_one, abs_of_nonneg hsqrt2_pos] at hcoord
    nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]

end Ellipsoids

/-! ### Quadratic-form characterization of centered ellipsoids -/

section QuadraticForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniqueness of the symmetric positive definite quadratic form defining `{x | ⟪x, P x⟫ ≤ 1}`. -/
theorem eq_of_setOf_inner_le_one_eq {P₁ P₂ : E →ₗ[ℝ] E}
    (hP₁_symm : P₁.IsSymmetric) (hP₁_pos : ∀ x ≠ 0, 0 < ⟪x, P₁ x⟫_ℝ)
    (hP₂_symm : P₂.IsSymmetric) (hP₂_pos : ∀ x ≠ 0, 0 < ⟪x, P₂ x⟫_ℝ)
    (heq : {x : E | ⟪x, P₁ x⟫_ℝ ≤ 1} = {x : E | ⟪x, P₂ x⟫_ℝ ≤ 1}) : P₁ = P₂ := by
  have hle (Q₁ Q₂ : E →ₗ[ℝ] E) (hQ₁_pos : ∀ x ≠ 0, 0 < ⟪x, Q₁ x⟫_ℝ)
      (hsub : {x : E | ⟪x, Q₁ x⟫_ℝ ≤ 1} = {x : E | ⟪x, Q₂ x⟫_ℝ ≤ 1}) (x : E) :
      ⟪x, Q₂ x⟫_ℝ ≤ ⟪x, Q₁ x⟫_ℝ := by
    by_cases hx : x = 0
    · simp [hx]
    have hpos : 0 < ⟪x, Q₁ x⟫_ℝ := hQ₁_pos x hx
    set r : ℝ := √⟪x, Q₁ x⟫_ℝ
    have hr_pos : 0 < r := Real.sqrt_pos.2 hpos
    have hr2 : r * r = ⟪x, Q₁ x⟫_ℝ := Real.mul_self_sqrt hpos.le
    have hmem₁ : r⁻¹ • x ∈ {y : E | ⟪y, Q₁ y⟫_ℝ ≤ 1} := by
      rw [Set.mem_ofPred_eq, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hsq : r⁻¹ * (r⁻¹ * ⟪x, Q₁ x⟫_ℝ) = 1 := by
        rw [← mul_assoc, ← hr2]
        field_simp
      exact hsq.le
    have hmem₂ : r⁻¹ • x ∈ {y : E | ⟪y, Q₂ y⟫_ℝ ≤ 1} := hsub ▸ hmem₁
    rw [Set.mem_ofPred_eq, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      ← mul_assoc, ← mul_inv, hr2, inv_mul_le_one₀ hpos] at hmem₂
    exact hmem₂
  have hquad (x : E) : ⟪x, (P₁ - P₂) x⟫_ℝ = 0 := by
    have h1 := hle P₁ P₂ hP₁_pos heq x
    have h2 := hle P₂ P₁ hP₂_pos heq.symm x
    simp only [LinearMap.sub_apply, inner_sub_right]
    linarith
  have hsymm : (P₁ - P₂).IsSymmetric := hP₁_symm.sub hP₂_symm
  have hzero : P₁ - P₂ = 0 := by
    rw [← hsymm.inner_map_self_eq_zero]
    intro x
    rw [hsymm x x]
    exact hquad x
  exact sub_eq_zero.1 hzero

/-- **Quadratic-form representation of centered ellipsoids.** If `S = A '' closedBall 0 1` for a
linear equivalence `A : E ≃ₗ[ℝ] E` in a finite-dimensional real inner product space, there exists a
unique symmetric positive definite linear map `P : E →ₗ[ℝ] E` such that
`S = {x | ⟪x, P x⟫_ℝ ≤ 1}`. -/
theorem IsEllipsoid.eq_setOf_inner_le_one [FiniteDimensional ℝ E] {S : Set E}
    (A : E ≃ₗ[ℝ] E) (hS : S = A '' closedBall (0 : E) 1) :
    ∃! P : E →ₗ[ℝ] E,
      P.IsSymmetric ∧ (∀ x ≠ 0, 0 < ⟪x, P x⟫_ℝ) ∧ S = {x : E | ⟪x, P x⟫_ℝ ≤ 1} := by
  let B : E →ₗ[ℝ] E := (A.symm : E →ₗ[ℝ] E)
  let P : E →ₗ[ℝ] E := B.adjoint ∘ₗ B
  have hP_symm : P.IsSymmetric := fun x y ↦ by
    simp only [P, LinearMap.coe_comp, Function.comp_apply]
    rw [B.adjoint_inner_left, B.adjoint_inner_right]
  have hP_pos : ∀ x ≠ 0, 0 < ⟪x, P x⟫_ℝ := fun x hx ↦ by
    simp only [P, LinearMap.coe_comp, Function.comp_apply]
    rw [B.adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (mt (fun h ↦ A.symm.injective (by simpa [B] using h)) hx)
  have hP_eq : S = {x : E | ⟪x, P x⟫_ℝ ≤ 1} := by
    rw [hS]
    ext x
    simp only [mem_image, mem_closedBall_zero_iff, Set.mem_ofPred_eq, P, LinearMap.coe_comp,
      Function.comp_apply, B.adjoint_inner_right, real_inner_self_eq_norm_sq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : B (A y) = y := A.symm_apply_apply y
      rw [this]
      exact (sq_le_one_iff_abs_le_one ‖y‖).2 (by rwa [abs_norm])
    · intro hx
      refine ⟨B x, ?_, A.apply_symm_apply x⟩
      have hsq : ‖B x‖ ^ 2 ≤ 1 := hx
      nlinarith [norm_nonneg (B x)]
  refine ⟨P, ⟨hP_symm, hP_pos, hP_eq⟩, fun Q ⟨hQ_symm, hQ_pos, hQ_eq⟩ ↦ ?_⟩
  exact eq_of_setOf_inner_le_one_eq hQ_symm hQ_pos hP_symm hP_pos (hQ_eq.symm.trans hP_eq)

/-- **Isometry invariance implies commutation.** If `S = {x | ⟪x, P x⟫_ℝ ≤ 1}` for a symmetric
positive definite `P : E →ₗ[ℝ] E`, and a linear isometry equivalence `g : E ≃ₗᵢ[ℝ] E` preserves
`S` (`g '' S = S`), then `P` commutes with `g`. -/
theorem IsEllipsoid.commute_of_image_linearIsometryEquiv_eq {P : E →ₗ[ℝ] E}
    (hP_symm : P.IsSymmetric) (hP_pos : ∀ x ≠ 0, 0 < ⟪x, P x⟫_ℝ)
    {S : Set E} (hS : S = {x : E | ⟪x, P x⟫_ℝ ≤ 1})
    {g : E ≃ₗᵢ[ℝ] E} (hg : g '' S = S) :
    P ∘ₗ g.toLinearMap = g.toLinearMap ∘ₗ P := by
  let Q : E →ₗ[ℝ] E := g.symm.toLinearMap ∘ₗ P ∘ₗ g.toLinearMap
  have hQ_apply (x : E) : Q x = g.symm (P (g x)) := rfl
  have hQ_inner (x y : E) : ⟪x, Q y⟫_ℝ = ⟪g x, P (g y)⟫_ℝ := by
    rw [hQ_apply, ← g.inner_map_eq_flip]
  have hQ_symm : Q.IsSymmetric := fun x y ↦ by
    rw [real_inner_comm, hQ_inner y x, ← hP_symm (g y) (g x), real_inner_comm, ← hQ_inner x y]
  have hQ_pos : ∀ x ≠ 0, 0 < ⟪x, Q x⟫_ℝ := fun x hx ↦ by
    rw [hQ_inner]
    exact hP_pos (g x) (by simpa using g.injective.ne hx)
  have hQ_eq : {x : E | ⟪x, Q x⟫_ℝ ≤ 1} = {x : E | ⟪x, P x⟫_ℝ ≤ 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, hQ_inner]
    have hiff : g x ∈ S ↔ x ∈ S := by
      conv_lhs => rw [← hg]
      exact g.injective.mem_set_image
    rwa [hS, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hiff
  have hQP : Q = P := eq_of_setOf_inner_le_one_eq hQ_symm hQ_pos hP_symm hP_pos hQ_eq
  ext x
  have hx := congrArg g (LinearMap.congr_fun hQP x)
  change g (g.symm (P (g x))) = g (P x) at hx
  rw [g.apply_symm_apply] at hx
  exact hx

end QuadraticForm

/-! ### John ellipsoids (`IsJohnEllipsoid`) and volume maximization -/

section JohnEllipsoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `S` is a **John ellipsoid** of `K` if an affine equivalence `e` sends `K` into affine John
position (`IsAffineJohnPosition (e '' K)`) and maps `S` onto the closed unit ball
(`S = e.symm '' closedBall 0 1`). -/
@[expose]
def IsJohnEllipsoid (K S : Set E) : Prop :=
  ∃ e : E ≃ᵃ[ℝ] E, IsAffineJohnPosition (e '' K) ∧ S = e.symm '' closedBall (0 : E) 1

/-- Definitional equality for `Convex.IsJohnEllipsoid`. -/
theorem isJohnEllipsoid_def (K S : Set E) :
    IsJohnEllipsoid K S =
      (∃ e : E ≃ᵃ[ℝ] E, IsAffineJohnPosition (e '' K) ∧ S = e.symm '' closedBall (0 : E) 1) :=
  rfl

/-- Characterization of `Convex.IsJohnEllipsoid`. -/
@[grind =]
theorem isJohnEllipsoid_iff {K S : Set E} :
    IsJohnEllipsoid K S ↔
      ∃ e : E ≃ᵃ[ℝ] E, IsAffineJohnPosition (e '' K) ∧ S = e.symm '' closedBall (0 : E) 1 :=
  Iff.rfl

/-- Every John ellipsoid is an affine ellipsoid. -/
theorem IsJohnEllipsoid.isEllipsoid {K S : Set E} (h : IsJohnEllipsoid K S) : IsEllipsoid S :=
  let ⟨e, _, hS⟩ := h
  ⟨e.symm, hS⟩

/-- Every John ellipsoid of `K` is contained in `K`. -/
theorem IsJohnEllipsoid.subset {K S : Set E} (h : IsJohnEllipsoid K S) : S ⊆ K := by
  obtain ⟨e, he, rfl⟩ := h
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := he.closedBall_subset hx
  rwa [← hyx, e.symm_apply_apply]

/-- Every John ellipsoid is nonempty. -/
theorem IsJohnEllipsoid.nonempty {K S : Set E} (h : IsJohnEllipsoid K S) : S.Nonempty :=
  h.isEllipsoid.nonempty

/-- Any set admitting a John ellipsoid in a finite-dimensional real normed space has nonempty
interior. -/
theorem IsJohnEllipsoid.nonempty_interior [FiniteDimensional ℝ E] {K S : Set E}
    (h : IsJohnEllipsoid K S) : (interior K).Nonempty :=
  h.isEllipsoid.isConvexBody.nonempty_interior.mono (interior_mono h.subset)

/-- Negative witness: `∅` has no John ellipsoid. -/
@[simp]
theorem not_isJohnEllipsoid_empty_left (S : Set E) : ¬ IsJohnEllipsoid (∅ : Set E) S := fun h ↦
  let ⟨_, hx⟩ := h.nonempty
  h.subset hx

/-- Negative witness: `∅` is never a John ellipsoid. -/
@[simp]
theorem not_isJohnEllipsoid_empty_right (K : Set E) : ¬ IsJohnEllipsoid K (∅ : Set E) := fun h ↦
  let ⟨_, hx⟩ := h.nonempty
  hx

/-- John ellipsoids are equivariant under affine equivalences. -/
@[simp, grind =]
theorem isJohnEllipsoid_image_affineEquiv_iff (f : E ≃ᵃ[ℝ] E) (K S : Set E) :
    IsJohnEllipsoid (f '' K) (f '' S) ↔ IsJohnEllipsoid K S := by
  have himg (g : E ≃ᵃ[ℝ] E) {A B : Set E} (h : IsJohnEllipsoid A B) :
      IsJohnEllipsoid (g '' A) (g '' B) := by
    obtain ⟨e, he, rfl⟩ := h
    refine ⟨g.symm.trans e, ?_, ?_⟩
    · simpa [← image_comp] using he
    · rw [← image_comp]
      rfl
  refine ⟨fun h ↦ ?_, himg f⟩
  simpa [← image_comp] using himg f.symm h

/-- The image of a John ellipsoid of `K` under an affine equivalence `f` is a John ellipsoid of
`f '' K`. -/
theorem IsJohnEllipsoid.image_affineEquiv {K S : Set E} (h : IsJohnEllipsoid K S)
    (f : E ≃ᵃ[ℝ] E) : IsJohnEllipsoid (f '' K) (f '' S) :=
  (isJohnEllipsoid_image_affineEquiv_iff f K S).2 h

/-- John ellipsoids are equivariant under linear isometry equivalences. -/
@[simp, grind =]
theorem isJohnEllipsoid_image_linearIsometryEquiv_iff (g : E ≃ₗᵢ[ℝ] E) (K S : Set E) :
    IsJohnEllipsoid (g '' K) (g '' S) ↔ IsJohnEllipsoid K S :=
  isJohnEllipsoid_image_affineEquiv_iff g.toLinearEquiv.toAffineEquiv K S

/-- The image of a John ellipsoid of `K` under a linear isometry equivalence `g` is a John
ellipsoid of `g '' K`. -/
theorem IsJohnEllipsoid.image_linearIsometryEquiv {K S : Set E} (h : IsJohnEllipsoid K S)
    (g : E ≃ₗᵢ[ℝ] E) : IsJohnEllipsoid (g '' K) (g '' S) :=
  (isJohnEllipsoid_image_linearIsometryEquiv_iff g K S).2 h

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- `closedBall 0 1` is a John ellipsoid of `K` if and only if `K` is in affine John position. -/
@[grind =]
theorem isJohnEllipsoid_closedBall_one_iff (K : Set E) :
    IsJohnEllipsoid K (closedBall (0 : E) 1) ↔ IsAffineJohnPosition K := by
  constructor
  · rintro ⟨e, he, hB⟩
    have he0 : e.symm 0 = 0 := by
      have h' : (AffineEquiv.refl ℝ E) '' closedBall (0 : E) 1 =
          e.symm '' closedBall (0 : E) 1 := by simpa using hB
      exact (IsEllipsoid.affineEquiv_zero_eq h').symm
    have he_lin : ∀ x, e.symm x = e.symm.linear x := fun x ↦ by
      simpa [he0] using affineEquiv_apply_eq e.symm x
    have hiso : ∀ x, ‖e.symm.linear x‖ = ‖x‖ := by
      have himg : e.symm.linear '' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
        have h' : e.symm.linear '' closedBall (0 : E) 1 = e.symm '' closedBall (0 : E) 1 := by
          congr 1; ext x; exact (he_lin x).symm
        exact h'.trans hB.symm
      have hnorm_le (x : E) : ‖e.symm.linear x‖ ≤ ‖x‖ := by
        by_cases hx : x = 0
        · simp [hx]
        have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
        have hmem : e.symm.linear (‖x‖⁻¹ • x) ∈ closedBall (0 : E) 1 :=
          himg ▸ ⟨‖x‖⁻¹ • x, mem_closedBall_zero_iff.2 (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxpos.le),
              inv_mul_cancel₀ hxpos.ne']), rfl⟩
        rw [mem_closedBall_zero_iff, map_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_le_one₀ hxpos] at hmem
        exact hmem
      have hnorm_ge (x : E) : ‖x‖ ≤ ‖e.symm.linear x‖ := by
        by_cases hx : e.symm.linear x = 0
        · have : x = 0 := e.symm.linear.injective (by simpa using hx)
          simp [this]
        have hxpos : 0 < ‖e.symm.linear x‖ := norm_pos_iff.2 hx
        have hmem :
            ‖e.symm.linear x‖⁻¹ • e.symm.linear x ∈ e.symm.linear '' closedBall (0 : E) 1 := by
          rw [himg, mem_closedBall_zero_iff, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_cancel₀ hxpos.ne']
        obtain ⟨y, hy, hyx⟩ := hmem
        have : e.symm.linear (‖e.symm.linear x‖⁻¹ • x) = e.symm.linear y := by
          rw [map_smul, hyx]
        rw [← e.symm.linear.injective this, mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_le_one₀ hxpos] at hy
        exact hy
      exact fun x ↦ le_antisymm (hnorm_le x) (hnorm_ge x)
    let U : E ≃ₗᵢ[ℝ] E := { e.symm.linear with norm_map' := hiso }
    have hK : K = U '' (e '' K) := by
      ext y
      simp only [mem_image, LinearIsometryEquiv.coe_mk, U]
      constructor
      · intro hy
        refine ⟨e y, ⟨y, hy, rfl⟩, ?_⟩
        change e.symm.linear (e y) = y
        rw [← he_lin, e.symm_apply_apply]
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        change e.symm.linear (e x) ∈ K
        rwa [← he_lin, e.symm_apply_apply]
    rw [hK, isAffineJohnPosition_image_linearIsometryEquiv_iff]
    exact he
  · intro hK
    exact ⟨AffineEquiv.refl ℝ E, by simpa using hK, by simp⟩

/-- Positive witness: `closedBall 0 1` is a John ellipsoid of itself. -/
@[simp]
theorem isJohnEllipsoid_closedBall_one :
    IsJohnEllipsoid (closedBall (0 : E) 1) (closedBall (0 : E) 1) :=
  (isJohnEllipsoid_closedBall_one_iff _).2 isAffineJohnPosition_closedBall_one

/-- Every closed ball of positive radius is its own John ellipsoid. -/
theorem isJohnEllipsoid_closedBall (c : E) {r : ℝ} (hr : 0 < r) :
    IsJohnEllipsoid (closedBall c r) (closedBall c r) := by
  rw [← homothetyAddEquiv_image_closedBall c hr, isJohnEllipsoid_image_affineEquiv_iff]
  exact isJohnEllipsoid_closedBall_one

/-- **Measure-theoretic equivalence.** In a finite-dimensional real normed space equipped with an
additive Haar measure `μ`, `S` is a John ellipsoid of `K` if and only if `S` is an ellipsoid
contained in `K` of maximal `μ.real`-volume among all ellipsoids contained in `K`. -/
theorem isJohnEllipsoid_iff_maximal_volume [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (K S : Set E) :
    IsJohnEllipsoid K S ↔
      IsEllipsoid S ∧ S ⊆ K ∧ ∀ S', IsEllipsoid S' → S' ⊆ K → μ.real S' ≤ μ.real S := by
  have himg_vol (e : E ≃ᵃ[ℝ] E) :
      μ.real (e '' closedBall (0 : E) 1) =
        |(e.linear : E →ₗ[ℝ] E).det| * μ.real (closedBall (0 : E) 1) := by
    have heq : e '' closedBall (0 : E) 1 = e 0 +ᵥ (e.linear '' closedBall (0 : E) 1) := by
      ext y
      simp only [mem_image, mem_closedBall_zero_iff, mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨e.linear x, ⟨x, hx, rfl⟩,
          by rw [← hxy, affineEquiv_apply_eq e x, add_comm]⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx,
          by rw [← hxy, affineEquiv_apply_eq e x, add_comm]⟩⟩
    rw [heq, measureReal_def, measure_vadd]
    change (μ ((e.linear : E →ₗ[ℝ] E) '' closedBall (0 : E) 1)).toReal =
      |(e.linear : E →ₗ[ℝ] E).det| * μ.real (closedBall (0 : E) 1)
    rw [μ.addHaar_image_linearMap (e.linear : E →ₗ[ℝ] E),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]
  have hball_pos : 0 < μ.real (closedBall (0 : E) 1) :=
    isEllipsoid_closedBall_one.measureReal_pos μ
  constructor
  · intro h
    refine ⟨h.isEllipsoid, h.subset, fun S' hS' hS'K ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := h
    obtain ⟨f, rfl⟩ := hS'
    let g : E ≃ᵃ[ℝ] E := f.trans e
    have hmaps : MapsTo (fun x ↦ g.linear.toContinuousLinearMap x + g 0)
        (closedBall (0 : E) 1) (e '' K) := fun x hx ↦ by
      refine ⟨f x, hS'K ⟨x, hx, rfl⟩, ?_⟩
      change g x = g.linear x + g 0
      exact affineEquiv_apply_eq g x
    have hdet : |(g.linear : E →ₗ[ℝ] E).det| ≤ 1 := by
      simpa [ContinuousLinearMap.det] using he.abs_det_le_one hmaps
    have hdet_eq : (g.linear : E →ₗ[ℝ] E).det =
        (e.linear : E →ₗ[ℝ] E).det * (f.linear : E →ₗ[ℝ] E).det :=
      LinearMap.det_comp _ _
    have he_symm_pos : 0 < |(e.symm.linear : E →ₗ[ℝ] E).det| :=
      abs_pos.2 e.symm.linear.isUnit_det'.ne_zero
    have he_mul : |(e.symm.linear : E →ₗ[ℝ] E).det| * |(e.linear : E →ₗ[ℝ] E).det| = 1 := by
      rw [← abs_mul, ← LinearMap.det_comp, show (e.symm.linear : E →ₗ[ℝ] E).comp
        (e.linear : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp, LinearMap.det_id, abs_one]
    have hf_le : |(f.linear : E →ₗ[ℝ] E).det| ≤ |(e.symm.linear : E →ₗ[ℝ] E).det| := by
      calc |(f.linear : E →ₗ[ℝ] E).det|
          = |(e.symm.linear : E →ₗ[ℝ] E).det| *
              (|(e.linear : E →ₗ[ℝ] E).det| * |(f.linear : E →ₗ[ℝ] E).det|) := by
            rw [← mul_assoc, he_mul, one_mul]
        _ = |(e.symm.linear : E →ₗ[ℝ] E).det| * |(g.linear : E →ₗ[ℝ] E).det| := by
            rw [hdet_eq, abs_mul]
        _ ≤ |(e.symm.linear : E →ₗ[ℝ] E).det| * 1 := mul_le_mul_of_nonneg_left hdet he_symm_pos.le
        _ = |(e.symm.linear : E →ₗ[ℝ] E).det| := mul_one _
    rw [himg_vol f, himg_vol e.symm]
    exact mul_le_mul_of_nonneg_right hf_le hball_pos.le
  · rintro ⟨⟨f, rfl⟩, hfK, hmax⟩
    refine ⟨f.symm, ⟨fun x hx ↦ ?_, fun T v hmaps ↦ ?_⟩, by simp⟩
    · exact ⟨f x, hfK ⟨x, hx, rfl⟩, f.symm_apply_apply x⟩
    · by_cases hT0 : T.det = 0
      · simp [hT0]
      let Teq : E ≃ₗ[ℝ] E := (T : E →ₗ[ℝ] E).equivOfDetNeZero hT0
      let g : E ≃ᵃ[ℝ] E := (affineEquivOfLinearEquivAdd Teq v).trans f
      have hgK : g '' closedBall (0 : E) 1 ⊆ K := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨z, hzK, hzx⟩ := hmaps hx
        have hfx : affineEquivOfLinearEquivAdd Teq v x = f.symm z := by
          dsimp only at hzx
          rw [affineEquivOfLinearEquivAdd_apply]
          exact hzx.symm
        change f (affineEquivOfLinearEquivAdd Teq v x) ∈ K
        rwa [hfx, f.apply_symm_apply]
      have hvol := hmax (g '' closedBall (0 : E) 1) ⟨g, rfl⟩ hgK
      rw [himg_vol g, himg_vol f] at hvol
      have hf_pos : 0 < |(f.linear : E →ₗ[ℝ] E).det| := abs_pos.2 f.linear.isUnit_det'.ne_zero
      have hmul_le := (mul_le_mul_iff_left₀ hball_pos).1 hvol
      have hg_det : (g.linear : E →ₗ[ℝ] E).det = (f.linear : E →ₗ[ℝ] E).det * T.det :=
        LinearMap.det_comp _ _
      rw [hg_det, abs_mul] at hmul_le
      exact (mul_le_iff_le_one_right hf_pos).1 hmul_le

/-- **Existence of a John ellipsoid.** Every compact set `K` with nonempty interior in a
finite-dimensional real normed space admits a John ellipsoid. -/
theorem exists_isJohnEllipsoid {K : Set E} (hK_comp : IsCompact K)
    (hK_int : (interior K).Nonempty) : ∃ S, IsJohnEllipsoid K S := by
  obtain ⟨e, he⟩ := exists_affineEquiv_isAffineJohnPosition hK_comp hK_int
  exact ⟨e.symm '' closedBall (0 : E) 1, e, he, rfl⟩

end FiniteDimensional

end JohnEllipsoid

/-! ### Uniqueness, John inclusion, and irreducible symmetry -/

section JohnUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Polar-decomposition helper: for any linear equivalence `T : E ≃ₗ[ℝ] E`, there exist an
orthonormal basis `b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E`, positive eigenvalues `μ`, and
a symmetric linear map `P : E →ₗ[ℝ] E` diagonalized in `b` with `P (b i) = μ i • b i`,
`T '' closedBall 0 1 = P '' closedBall 0 1`, and `∏ i, μ i = |T.det|`. -/
private theorem exists_pos_diag_image_closedBall_eq (T : E ≃ₗ[ℝ] E) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (μ : Fin (finrank ℝ E) → ℝ)
      (P : E →ₗ[ℝ] E),
      (∀ i, 0 < μ i) ∧ (∀ i, P (b i) = μ i • b i) ∧
      T '' closedBall (0 : E) 1 = P '' closedBall (0 : E) 1 ∧
      (∏ i, μ i) = |(T : E →ₗ[ℝ] E).det| := by
  let Tₗ : E →ₗ[ℝ] E := T
  let A : E →ₗ[ℝ] E := Tₗ ∘ₗ Tₗ.adjoint
  have hA_symm : A.IsSymmetric := fun x y ↦ by
    simp only [A, LinearMap.coe_comp, Function.comp_apply]
    rw [← Tₗ.adjoint_inner_right, Tₗ.adjoint_inner_left]
  have hadj_inj : Function.Injective Tₗ.adjoint := fun x y hxy ↦ by
    have hsub : Tₗ.adjoint (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    refine sub_eq_zero.1 ?_
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    have h0 : ⟪Tₗ.adjoint (x - y), T.symm (x - y)⟫_ℝ = 0 := by rw [hsub, inner_zero_left]
    rwa [Tₗ.adjoint_inner_left, show Tₗ (T.symm (x - y)) = x - y from T.apply_symm_apply _] at h0
  have hA_pos : ∀ x ≠ 0, 0 < ⟪x, A x⟫_ℝ := fun x hx ↦ by
    simp only [A, LinearMap.coe_comp, Function.comp_apply]
    rw [← Tₗ.adjoint_inner_left, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (by simpa using hadj_inj.ne hx)
  let b := hA_symm.eigenvectorBasis rfl
  let lam := hA_symm.eigenvalues rfl
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦
    eigenvalue_pos_of_pos (hA_symm.hasEigenvalue_eigenvalues rfl i) hA_pos
  let μ : Fin (finrank ℝ E) → ℝ := fun i ↦ √(lam i)
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ Real.sqrt_pos.2 (hlam_pos i)
  let P : E →ₗ[ℝ] E := ∑ i, μ i • ((rankOne ℝ (b i) (b i) : E →L[ℝ] E) : E →ₗ[ℝ] E)
  let Pinv : E →ₗ[ℝ] E := ∑ i, (μ i)⁻¹ • ((rankOne ℝ (b i) (b i) : E →L[ℝ] E) : E →ₗ[ℝ] E)
  have hP_b (j : Fin (finrank ℝ E)) : P (b j) = μ j • b j := by
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      rankOne_apply]
    rw [Finset.sum_eq_single j]
    · simp [b.orthonormal.1 j]
    · intro i _ hij
      simp [b.orthonormal.2 hij]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hPinv_b (j : Fin (finrank ℝ E)) : Pinv (b j) = (μ j)⁻¹ • b j := by
    simp only [Pinv, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      rankOne_apply]
    rw [Finset.sum_eq_single j]
    · simp [b.orthonormal.1 j]
    · intro i _ hij
      simp [b.orthonormal.2 hij]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hP_Pinv : P ∘ₗ Pinv = LinearMap.id := by
    refine b.toBasis.ext fun j ↦ ?_
    simp [hPinv_b j, hP_b j, smul_smul, (hμ_pos j).ne']
  have hP_sq : P ∘ₗ P = A := by
    refine b.toBasis.ext fun j ↦ ?_
    have hAb : A (b j) = lam j • b j := hA_symm.apply_eigenvectorBasis rfl j
    simp only [LinearMap.coe_comp, Function.comp_apply, OrthonormalBasis.coe_toBasis,
      hP_b j, map_smul, smul_smul, hAb]
    rw [Real.mul_self_sqrt (hlam_pos j).le]
  have hP_symm : P.IsSymmetric := by
    refine LinearMap.isSymmetric_sum _ fun i _ ↦ ?_
    intro x y
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, rankOne_apply,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm (b i) x]
    ring
  have hPinv_symm : Pinv.IsSymmetric := by
    refine LinearMap.isSymmetric_sum _ fun i _ ↦ ?_
    intro x y
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, rankOne_apply,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm (b i) x]
    ring
  let U : E →ₗ[ℝ] E := Tₗ.adjoint ∘ₗ Pinv
  have hU_norm (y : E) : ‖U y‖ = ‖y‖ := by
    have hsq : ‖U y‖ ^ 2 = ‖y‖ ^ 2 := by
      calc ‖U y‖ ^ 2 = ⟪Tₗ.adjoint (Pinv y), Tₗ.adjoint (Pinv y)⟫_ℝ := by
            rw [real_inner_self_eq_norm_sq]; rfl
        _ = ⟪Pinv y, A (Pinv y)⟫_ℝ := by
            rw [real_inner_comm, Tₗ.adjoint_inner_right, real_inner_comm]; rfl
        _ = ⟪Pinv y, P (P (Pinv y))⟫_ℝ := by
            have := LinearMap.congr_fun hP_sq (Pinv y)
            simpa using congrArg (fun z ↦ ⟪Pinv y, z⟫_ℝ) this.symm
        _ = ⟪Pinv y, P y⟫_ℝ := by
            have := LinearMap.congr_fun hP_Pinv y
            simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at this
            rw [this]
        _ = ⟪P (Pinv y), y⟫_ℝ := (hP_symm (Pinv y) y).symm
        _ = ⟪y, y⟫_ℝ := by
            have := LinearMap.congr_fun hP_Pinv y
            simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at this
            rw [this]
        _ = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hU_inj : Function.Injective U :=
    (injective_iff_map_eq_zero U).2 fun y hy ↦ by
      have := hU_norm y
      rw [hy, norm_zero] at this
      exact norm_eq_zero.1 this.symm
  let Ueq : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo U hU_inj
  let Uiso : E ≃ₗᵢ[ℝ] E := { Ueq with norm_map' := hU_norm }
  let V : E ≃ₗᵢ[ℝ] E := Uiso.symm
  have hV_eq (x : E) : V x = Pinv (T x) := by
    refine ext_inner_right ℝ fun y ↦ ?_
    calc ⟪V x, y⟫_ℝ = ⟪x, V.symm y⟫_ℝ := V.inner_map_eq_flip x y
      _ = ⟪x, U y⟫_ℝ := rfl
      _ = ⟪x, Tₗ.adjoint (Pinv y)⟫_ℝ := rfl
      _ = ⟪T x, Pinv y⟫_ℝ := Tₗ.adjoint_inner_right x (Pinv y)
      _ = ⟪Pinv (T x), y⟫_ℝ := (hPinv_symm (T x) y).symm
  have hTV (x : E) : T x = P (V x) := by
    rw [hV_eq]
    have := LinearMap.congr_fun hP_Pinv (T x)
    simpa using this.symm
  have himg : T '' closedBall (0 : E) 1 = P '' closedBall (0 : E) 1 := by
    have hV_ball : V '' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
      ext y
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ by
          rw [← hzy, mem_closedBall_zero_iff, V.norm_map]; exact mem_closedBall_zero_iff.1 hz,
        fun hy ↦ ⟨V.symm y, by simpa [V.symm.norm_map] using hy, V.apply_symm_apply y⟩⟩
    calc T '' closedBall (0 : E) 1 = (P ∘ V) '' closedBall (0 : E) 1 := by
          congr 1; ext x; exact hTV x
      _ = P '' (V '' closedBall (0 : E) 1) := image_comp P V _
      _ = P '' closedBall (0 : E) 1 := by rw [hV_ball]
  have hP_det : P.det = ∏ i, μ i := by
    rw [← LinearMap.det_toMatrix b.toBasis]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis P = Matrix.diagonal μ := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [LinearMap.toMatrix_apply, hP_b i]
      · simp [hij, LinearMap.toMatrix_apply, hP_b j]
    rw [hmat, Matrix.det_diagonal]
  have hV_det : |(V.toLinearEquiv : E →ₗ[ℝ] E).det| = 1 := by
    have hle (W : E ≃ₗᵢ[ℝ] E) : |(W.toLinearEquiv : E →ₗ[ℝ] E).det| ≤ 1 := by
      have : |(W.toContinuousLinearEquiv : E →L[ℝ] E).det| ≤
          ‖(W.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ finrank ℝ E := by
        simpa [Real.norm_eq_abs] using
          ContinuousLinearMap.norm_det_le_opNorm_pow (W.toContinuousLinearEquiv : E →L[ℝ] E)
      have hop : ‖(W.toContinuousLinearEquiv : E →L[ℝ] E)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [W.norm_map]
      exact this.trans ((pow_le_pow_left₀ (norm_nonneg _) hop _).trans_eq (one_pow _))
    have hmul : (V.toLinearEquiv : E →ₗ[ℝ] E).det *
        (V.symm.toLinearEquiv : E →ₗ[ℝ] E).det = 1 := by
      rw [← LinearMap.det_comp, show (V.toLinearEquiv : E →ₗ[ℝ] E).comp
        (V.symm.toLinearEquiv : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp, LinearMap.det_id]
    have habs := congrArg abs hmul
    rw [abs_mul, abs_one] at habs
    nlinarith [hle V, hle V.symm, abs_nonneg (V.toLinearEquiv : E →ₗ[ℝ] E).det,
      abs_nonneg (V.symm.toLinearEquiv : E →ₗ[ℝ] E).det]
  have hdet : ∏ i, μ i = |(T : E →ₗ[ℝ] E).det| := by
    have hTV_lin : (T : E →ₗ[ℝ] E) = P ∘ₗ (V.toLinearEquiv : E →ₗ[ℝ] E) := by
      ext x; exact hTV x
    rw [← hP_det, hTV_lin, LinearMap.det_comp, abs_mul, hV_det, mul_one,
      abs_of_pos (hP_det ▸ Finset.prod_pos fun i _ ↦ hμ_pos i)]
  exact ⟨b, μ, P, hμ_pos, hP_b, himg, hdet⟩

/-- **Uniqueness of the John ellipsoid.** Any two John ellipsoids of a convex set `K` in a
finite-dimensional real inner product space coincide. -/
theorem IsJohnEllipsoid.eq_of_isJohnEllipsoid {K S₁ S₂ : Set E} (hK_conv : Convex ℝ K)
    (h₁ : IsJohnEllipsoid K S₁) (h₂ : IsJohnEllipsoid K S₂) : S₁ = S₂ := by
  obtain ⟨e₁, he₁, rfl⟩ := h₁
  let K' : Set E := e₁ '' K
  let S₂' : Set E := e₁ '' S₂
  have hK'_conv : Convex ℝ K' := hK_conv.affine_image e₁.toAffineMap
  have h₂' : IsJohnEllipsoid K' S₂' := by
    simpa [K', S₂'] using h₂.image_affineEquiv e₁
  suffices h : closedBall (0 : E) 1 = S₂' by
    calc e₁.symm '' closedBall (0 : E) 1 = e₁.symm '' S₂' := by rw [h]
      _ = S₂ := by simp [S₂', ← image_comp]
  obtain ⟨e₂, he₂, hS₂'⟩ := h₂'
  let f : E ≃ᵃ[ℝ] E := e₂.symm
  let T : E ≃ₗ[ℝ] E := f.linear
  let c : E := f 0
  have hf_eq (x : E) : f x = T x + c := affineEquiv_apply_eq f x
  have hS₂'_sub : S₂' ⊆ K' := by
    rw [hS₂']
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := he₂.closedBall_subset hx
    rwa [← hyx, e₂.symm_apply_apply]
  have hdet_le : |(T : E →ₗ[ℝ] E).det| ≤ 1 := by
    have hmaps : MapsTo (fun x ↦ T.toContinuousLinearMap x + c) (closedBall (0 : E) 1) K' := by
      intro x hx
      refine hS₂'_sub ?_
      rw [hS₂']
      exact ⟨x, hx, hf_eq x⟩
    simpa [ContinuousLinearMap.det] using he₁.abs_det_le_one hmaps
  have hdet_ge : 1 ≤ |(T : E →ₗ[ℝ] E).det| := by
    have hmaps : MapsTo (fun x ↦ e₂.linear.toContinuousLinearMap x + e₂ 0)
        (closedBall (0 : E) 1) (e₂ '' K') := fun x hx ↦ by
      refine ⟨x, he₁.closedBall_subset hx, ?_⟩
      change e₂ x = e₂.linear x + e₂ 0
      exact affineEquiv_apply_eq e₂ x
    have hinv : |(e₂.linear : E →ₗ[ℝ] E).det| ≤ 1 := by
      simpa [ContinuousLinearMap.det] using he₂.abs_det_le_one hmaps
    have hmul : (e₂.linear : E →ₗ[ℝ] E).det * (T : E →ₗ[ℝ] E).det = 1 := by
      rw [← LinearMap.det_comp, show (e₂.linear : E →ₗ[ℝ] E).comp
        (T : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp [T, f], LinearMap.det_id]
    have habs := congrArg abs hmul
    rw [abs_mul, abs_one] at habs
    have hpos : 0 < |(T : E →ₗ[ℝ] E).det| := abs_pos.2 T.isUnit_det'.ne_zero
    nlinarith [abs_nonneg (e₂.linear : E →ₗ[ℝ] E).det]
  have hdet_eq : |(T : E →ₗ[ℝ] E).det| = 1 := le_antisymm hdet_le hdet_ge
  obtain ⟨b, μ, P, hμ_pos, hP_b, hT_ball, hμ_prod⟩ := exists_pos_diag_image_closedBall_eq T
  have hμ_prod_one : ∏ i, μ i = 1 := hμ_prod.trans hdet_eq
  have hP_sub : (fun x ↦ P x + c) '' closedBall (0 : E) 1 ⊆ K' := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ : P x ∈ T '' closedBall (0 : E) 1 := hT_ball ▸ ⟨x, hx, rfl⟩
    have hmem : f y ∈ S₂' := hS₂' ▸ ⟨y, hy, rfl⟩
    rw [hf_eq, hyx] at hmem
    exact hS₂'_sub hmem
  -- Step A: show `P = id`, i.e., `μ i = 1` for all `i`.
  let M : E →L[ℝ] E := ((1 / 2 : ℝ) • (LinearMap.id + P)).toContinuousLinearMap
  have hM_maps : MapsTo (fun x ↦ M x + (1 / 2 : ℝ) • c) (closedBall (0 : E) 1) K' := by
    intro x hx
    have h1 : x ∈ K' := he₁.closedBall_subset hx
    have h2 : P x + c ∈ K' := hP_sub ⟨x, hx, rfl⟩
    have hconv := hK'_conv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert hconv using 1
    simp only [M, LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, smul_add]
    abel
  have hM_det : |M.det| ≤ 1 := he₁.abs_det_le_one hM_maps
  have hM_det_eq : M.det = ∏ i, ((1 + μ i) / 2) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis (M : E →ₗ[ℝ] E) =
        Matrix.diagonal fun i ↦ (1 + μ i) / 2 := by
      ext i j
      have hMj : (M : E →ₗ[ℝ] E) (b j) = ((1 + μ j) / 2) • b j := by
        change (1 / 2 : ℝ) • (b j + P (b j)) = ((1 + μ j) / 2) • b j
        rw [hP_b j]
        module
      by_cases hij : i = j
      · subst hij
        simp [LinearMap.toMatrix_apply, hMj]
      · simp [hij, LinearMap.toMatrix_apply, hMj]
    rw [hmat, Matrix.det_diagonal]
  have hM_pos : 0 < M.det := hM_det_eq ▸ Finset.prod_pos fun i _ ↦ by linarith [hμ_pos i]
  rw [hM_det_eq, abs_of_pos (hM_det_eq ▸ hM_pos)] at hM_det
  have hsqrt_le (i : Fin (finrank ℝ E)) : √(μ i) ≤ (1 + μ i) / 2 := by
    have hsq : (√(μ i)) ^ 2 ≤ ((1 + μ i) / 2) ^ 2 := by
      rw [Real.sq_sqrt (hμ_pos i).le]
      nlinarith [sq_nonneg (1 - μ i)]
    nlinarith [Real.sqrt_nonneg (μ i), hμ_pos i]
  have hsqrt_prod : ∏ i, √(μ i) = 1 := by
    rw [← Real.sqrt_prod Finset.univ fun i _ ↦ (hμ_pos i).le, hμ_prod_one, Real.sqrt_one]
  have hμ_eq_one : ∀ i, μ i = 1 := by
    intro i
    by_contra hne
    have hlt_i : √(μ i) < (1 + μ i) / 2 := by
      refine lt_of_le_of_ne (hsqrt_le i) fun heq ↦ hne ?_
      have hsq := congrArg (· ^ 2) heq
      rw [Real.sq_sqrt (hμ_pos i).le] at hsq
      nlinarith [sq_nonneg (μ i - 1)]
    have hprod_lt := Finset.prod_lt_prod₀ (s := Finset.univ)
      (fun j _ ↦ Real.sqrt_pos.2 (hμ_pos j)) (fun j _ ↦ hsqrt_le j) ⟨i, Finset.mem_univ i, hlt_i⟩
    linarith
  have hP_id : P = LinearMap.id := by
    refine b.toBasis.ext fun i ↦ ?_
    simp [hP_b i, hμ_eq_one i]
  have hS₂'_ball : S₂' = closedBall c 1 := by
    have hT_eq : T '' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
      rw [hT_ball, hP_id]; simp
    ext y
    simp only [hS₂', mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : f x = T x + c := hf_eq x
      have hTx : T x ∈ closedBall (0 : E) 1 := hT_eq ▸ ⟨x, hx, rfl⟩
      rw [mem_closedBall, dist_eq_norm, hx', add_sub_cancel_right]
      exact mem_closedBall_zero_iff.1 hTx
    · intro hy
      rw [mem_closedBall, dist_eq_norm] at hy
      have hyc : y - c ∈ T '' closedBall (0 : E) 1 := by
        rw [hT_eq]
        exact mem_closedBall_zero_iff.2 hy
      obtain ⟨x, hx, hxy⟩ := hyc
      refine ⟨x, hx, ?_⟩
      rw [hf_eq x, hxy, sub_add_cancel]
  -- Step B: show `c = 0`.
  have hc_zero : c = 0 := by
    by_contra hc_ne
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc_ne
    set δ : ℝ := ‖c‖ / 2
    have hδ_pos : 0 < δ := half_pos hc_pos
    let u : E := ‖c‖⁻¹ • c
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le), inv_mul_cancel₀ hc_pos.ne']
    have hc_eq : c = (2 * δ) • u := by
      dsimp only [δ, u]
      rw [smul_smul, show 2 * (‖c‖ / 2) * ‖c‖⁻¹ = 1 by field_simp, one_smul]
    let L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + δ • rankOne ℝ u u
    have hL_apply (x : E) : L x = x + (δ * ⟪x, u⟫_ℝ) • u := by
      simp only [L, add_apply, ContinuousLinearMap.id_apply, smul_apply, rankOne_apply,
        real_inner_comm u x, smul_smul]
    have hL_maps : MapsTo (fun x ↦ L x + δ • u) (closedBall (0 : E) 1) K' := by
      intro x hx
      have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
      set t : ℝ := ⟪x, u⟫_ℝ
      set w : E := x - t • u
      have hwu : ⟪w, u⟫_ℝ = 0 := by
        simp [w, t, inner_sub_left, inner_smul_left, hu_norm]
      have hxw : x = t • u + w := by simp [w]
      have hnorm_split (s : ℝ) : ‖s • u + w‖ ^ 2 = s ^ 2 + ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs,
          inner_smul_left, real_inner_comm w u, hwu, mul_zero, mul_zero, add_zero]
      have hx_sq : t ^ 2 + ‖w‖ ^ 2 ≤ 1 := by
        rw [← hnorm_split t, ← hxw]
        exact (sq_le_one_iff_abs_le_one ‖x‖).2 (by rwa [abs_norm])
      have hw_norm : ‖w‖ ≤ 1 := by nlinarith [sq_nonneg t, sq_nonneg ‖w‖]
      have ht_abs : |t| ≤ 1 := abs_le.2 ⟨by nlinarith [sq_nonneg ‖w‖],
        by nlinarith [sq_nonneg ‖w‖]⟩
      have ht_ge : -1 ≤ t := (abs_le.1 ht_abs).1
      have ht_le : t ≤ 1 := (abs_le.1 ht_abs).2
      set s₀ : ℝ := (1 + δ) * t + δ
      have hy_eq : L x + δ • u = s₀ • u + w := by
        calc L x + δ • u = x + (δ * t) • u + δ • u := by rw [hL_apply]
          _ = (t • u + w) + (δ * t) • u + δ • u := by rw [hxw]
          _ = s₀ • u + w := by dsimp only [s₀]; module
      rcases le_or_gt s₀ (2 * δ) with hs₀_le | hs₀_gt
      · rcases le_or_gt 0 s₀ with hs₀_ge | hs₀_lt
        · -- Case 1: `0 ≤ s₀ ≤ 2 * δ`
          let α : ℝ := s₀ / (2 * δ)
          have hα0 : 0 ≤ α := div_nonneg hs₀_ge (by positivity)
          have hα1 : α ≤ 1 := (div_le_one (by positivity)).2 hs₀_le
          have hwK : w ∈ K' := he₁.closedBall_subset (mem_closedBall_zero_iff.2 hw_norm)
          have hcwK : c + w ∈ K' := hS₂'_sub <| by
            rw [hS₂'_ball, mem_closedBall, dist_eq_norm, add_sub_cancel_left]
            exact hw_norm
          have hconv := hK'_conv hwK hcwK (sub_nonneg.2 hα1) hα0 (sub_add_cancel 1 α)
          convert hconv using 1
          dsimp only
          rw [hy_eq, hc_eq, smul_add]
          have hαmul : α * (2 * δ) = s₀ := div_mul_cancel₀ s₀ (by positivity)
          conv_rhs => rw [smul_smul α (2 * δ) u, hαmul]
          module
        · -- Case 3: `s₀ < 0`
          have hs_le : t ≤ s₀ := by dsimp only [s₀]; nlinarith
          have hs_sq : s₀ ^ 2 ≤ t ^ 2 := by nlinarith
          have hy_norm : ‖L x + δ • u‖ ≤ 1 := by
            rw [hy_eq]
            have hsq : ‖s₀ • u + w‖ ^ 2 ≤ 1 := (hnorm_split s₀).symm ▸ by linarith
            nlinarith [norm_nonneg (s₀ • u + w)]
          exact he₁.closedBall_subset (mem_closedBall_zero_iff.2 hy_norm)
      · -- Case 2: `2 * δ < s₀`
        set s : ℝ := s₀ - 2 * δ
        have hs_pos : 0 < s := sub_pos.2 hs₀_gt
        have hs_le : s ≤ t := by dsimp only [s, s₀]; nlinarith
        have hs_sq : s ^ 2 ≤ t ^ 2 := by nlinarith
        have hy_diff : (L x + δ • u) - c = s • u + w := by
          rw [hy_eq, hc_eq]
          dsimp only [s]
          module
        have hy_ball : L x + δ • u ∈ closedBall c 1 := by
          rw [mem_closedBall, dist_eq_norm, hy_diff]
          have hsq : ‖s • u + w‖ ^ 2 ≤ 1 := (hnorm_split s).symm ▸ by linarith
          nlinarith [norm_nonneg (s • u + w)]
        exact hS₂'_sub (hS₂'_ball ▸ hy_ball)
    have hL_det : L.det = 1 + δ := by
      classical
      have hon : Orthonormal ℝ ((↑) : ({u} : Set E) → E) := by
        refine orthonormal_iff_ite.2 fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
        obtain rfl : a = u := by simpa using ha
        obtain rfl : b = u := by simpa using hb
        simp [hu_norm]
      obtain ⟨w, b, hsub, hb_eq⟩ := hon.exists_orthonormalBasis_extension
      let u_idx : w := ⟨u, hsub (mem_singleton u)⟩
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
      have hmat : LinearMap.toMatrix b.toBasis b.toBasis (L : E →ₗ[ℝ] E) =
          Matrix.diagonal fun i : w ↦ if i = u_idx then 1 + δ else 1 := by
        ext i j
        have hLj : (L : E →ₗ[ℝ] E) (b j) = (if j = u_idx then 1 + δ else 1) • b j := by
          have hb_app (k : w) : b k = (k : E) := congrFun hb_eq k
          rw [ContinuousLinearMap.coe_coe, hL_apply, hb_app j]
          by_cases hj : j = u_idx
          · subst hj
            simp only [↓reduceIte, u_idx, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
            module
          · have hju : ⟪(j : E), u⟫_ℝ = 0 := by
              have hbu : b u_idx = u := congrFun hb_eq u_idx
              rw [← hb_app j, ← hbu]
              exact b.orthonormal.2 hj
            simp [hj, hju]
        rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hLj, map_smul,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← OrthonormalBasis.coe_toBasis,
          b.toBasis.repr_self, Finsupp.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hmat, Matrix.det_diagonal, Finset.prod_ite_eq']
      simp
    have hL_le := he₁.abs_det_le_one hL_maps
    rw [hL_det, abs_of_pos (by linarith)] at hL_le
    linarith
  rw [hS₂'_ball, hc_zero]

/-- **Existence and uniqueness of the John ellipsoid.** Every compact convex set `K` with nonempty
interior in a finite-dimensional real inner product space admits a unique John ellipsoid. -/
theorem existsUnique_isJohnEllipsoid {K : Set E} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty) : ∃! S, IsJohnEllipsoid K S := by
  obtain ⟨S, hS⟩ := exists_isJohnEllipsoid hK_comp hK_int
  exact ⟨S, hS, fun S' hS' ↦ hS'.eq_of_isJohnEllipsoid hK_conv hS⟩

/-- **John inclusion for a centered ball John ellipsoid.** If `closedBall 0 r` (`r > 0`) is the
John ellipsoid of a compact convex set `K` in an `n`-dimensional real inner product space, then
`closedBall 0 r ⊆ K ⊆ closedBall 0 (n * r)`. -/
theorem IsJohnEllipsoid.subset_closedBall_finrank_mul {K : Set E} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hK : IsJohnEllipsoid K (closedBall (0 : E) r)) :
    closedBall (0 : E) r ⊆ K ∧ K ⊆ closedBall (0 : E) (finrank ℝ E * r) := by
  let f : E ≃ᵃ[ℝ] E := homothetyAddEquiv (0 : E) (inv_ne_zero hr.ne')
  have hf_apply (x : E) : f x = r⁻¹ • x := by
    simp [f, homothetyAddEquiv_apply]
  have hf_ball : f '' closedBall (0 : E) r = closedBall (0 : E) 1 := by
    ext y
    simp only [mem_image, mem_closedBall_zero_iff, hf_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_one₀ hr]
      exact hx
    · intro hy
      refine ⟨r • y, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le hy
      · rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hjohn : IsAffineJohnPosition (f '' K) := by
    rw [← isJohnEllipsoid_closedBall_one_iff, ← hf_ball, isJohnEllipsoid_image_affineEquiv_iff]
    exact hK
  have hconv' : Convex ℝ (f '' K) := hK_conv.affine_image f.toAffineMap
  have hcomp' : IsCompact (f '' K) := hK_comp.image
    (AffineMap.continuous_linear_iff.1 f.toAffineMap.linear.continuous_of_finiteDimensional)
  have houter := hjohn.subset_closedBall_finrank hconv' hcomp'
  refine ⟨hK.subset, fun x hx ↦ ?_⟩
  have hx' : f x ∈ closedBall (0 : E) (finrank ℝ E) := houter ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff, hf_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_iff₀ hr] at hx'
  simpa [mem_closedBall_zero_iff, mul_comm] using hx'

/-- **Irreducible group invariance forces the John ellipsoid to be a centered ball.** If a
subgroup `G` of linear isometry equivalences has no nontrivial invariant subspaces in a real inner
product space `E` of dimension at least `2`, and a convex set `K` is `G`-invariant with John
ellipsoid `S`, then `S = closedBall 0 r` for some `r > 0`. -/
theorem IsJohnEllipsoid.exists_eq_closedBall_zero_of_isIrreducible (hdim : 2 ≤ finrank ℝ E)
    (G : Subgroup (E ≃ₗᵢ[ℝ] E))
    (hG : ∀ W : Submodule ℝ E, (∀ g ∈ G, ∀ x ∈ W, g x ∈ W) → W = ⊥ ∨ W = ⊤)
    {K S : Set E} (hK_conv : Convex ℝ K) (hK_inv : ∀ g ∈ G, g '' K = K)
    (hK_john : IsJohnEllipsoid K S) :
    ∃ r > 0, S = closedBall (0 : E) r := by
  have hg_S (g : E ≃ₗᵢ[ℝ] E) (hg : g ∈ G) : g '' S = S := by
    have h1 : IsJohnEllipsoid K (g '' S) := by
      simpa only [hK_inv g hg] using hK_john.image_linearIsometryEquiv g
    exact h1.eq_of_isJohnEllipsoid hK_conv hK_john
  obtain ⟨A, c, hS_eq⟩ := isEllipsoid_iff_exists_linearEquiv_add.1 hK_john.isEllipsoid
  have hc_fix (g : E ≃ₗᵢ[ℝ] E) (hg : g ∈ G) : g c = c := by
    have h1 : (fun x ↦ ((A.trans g.toLinearEquiv) : E ≃ₗ[ℝ] E) x + g c) '' closedBall (0 : E) 1 =
        (fun x ↦ A x + c) '' closedBall (0 : E) 1 := by
      calc (fun x ↦ ((A.trans g.toLinearEquiv) : E ≃ₗ[ℝ] E) x + g c) '' closedBall (0 : E) 1
          = g '' ((fun x ↦ A x + c) '' closedBall (0 : E) 1) := by
            ext y
            simp only [mem_image, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv]
            exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨A x + c, ⟨x, hx, rfl⟩, by simp [map_add, hxy]⟩,
              fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, ← map_add]⟩⟩
        _ = g '' S := by rw [← hS_eq]
        _ = S := hg_S g hg
        _ = (fun x ↦ A x + c) '' closedBall (0 : E) 1 := hS_eq
    exact IsEllipsoid.center_unique h1
  have hc_zero : c = 0 := by
    let W₀ : Submodule ℝ E := Submodule.span ℝ {c}
    have hW₀_inv : ∀ g ∈ G, ∀ x ∈ W₀, g x ∈ W₀ := fun g hg x hx ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul, hc_fix g hg]
      exact Submodule.smul_mem W₀ a (Submodule.subset_span (mem_singleton c))
    rcases hG W₀ hW₀_inv with hbot | htop
    · have : c ∈ W₀ := Submodule.subset_span (mem_singleton c)
      rwa [hbot, Submodule.mem_bot] at this
    · exfalso
      have hfin : finrank ℝ W₀ ≤ 1 := (finrank_span_le_card ({c} : Set E)).trans (by simp)
      rw [htop, finrank_top] at hfin
      omega
  have hS_lin : S = A '' closedBall (0 : E) 1 := by
    simpa [hc_zero] using hS_eq
  obtain ⟨P, ⟨hP_symm, hP_pos, hP_eq⟩, -⟩ := IsEllipsoid.eq_setOf_inner_le_one A hS_lin
  have hn_pos : 0 < finrank ℝ E := lt_of_lt_of_le (by omega) hdim
  let i₀ : Fin (finrank ℝ E) := ⟨0, hn_pos⟩
  let lam : ℝ := hP_symm.eigenvalues rfl i₀
  have hlam_pos : 0 < lam := eigenvalue_pos_of_pos (hP_symm.hasEigenvalue_eigenvalues rfl i₀) hP_pos
  let W : Submodule ℝ E := Module.End.eigenspace P lam
  have hW_ne_bot : W ≠ ⊥ := by
    have hv := hP_symm.hasEigenvector_eigenvectorBasis rfl i₀
    intro hbot
    apply hv.2
    have : hP_symm.eigenvectorBasis rfl i₀ ∈ W := hv.1
    rwa [hbot, Submodule.mem_bot] at this
  have hW_inv : ∀ g ∈ G, ∀ x ∈ W, g x ∈ W := fun g hg x hx ↦ by
    have hcomm := IsEllipsoid.commute_of_image_linearIsometryEquiv_eq hP_symm hP_pos hP_eq
      (hg_S g hg)
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have hgx := LinearMap.congr_fun hcomm x
    change P (g x) = g (P x) at hgx
    rw [hgx, hx, map_smul]
  have hW_top : W = ⊤ := (hG W hW_inv).resolve_left hW_ne_bot
  have hP_scalar (x : E) : P x = lam • x := by
    have hx : x ∈ W := hW_top ▸ Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.1 hx
  refine ⟨(√lam)⁻¹, inv_pos.2 (Real.sqrt_pos.2 hlam_pos), ?_⟩
  rw [hP_eq]
  ext x
  simp only [Set.mem_ofPred_eq, hP_scalar, inner_smul_right, real_inner_self_eq_norm_sq,
    mem_closedBall_zero_iff]
  have hsq : lam * ‖x‖ ^ 2 ≤ 1 ↔ (√lam * ‖x‖) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlam_pos.le, one_pow]
  rw [hsq, sq_le_sq, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), abs_one,
    ← le_div_iff₀' (Real.sqrt_pos.2 hlam_pos), div_eq_inv_mul, mul_one]

end JohnUniqueness

end Convex
