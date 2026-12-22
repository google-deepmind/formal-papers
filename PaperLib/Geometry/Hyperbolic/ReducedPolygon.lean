/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Reflection
import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle

/-!
# Hyperbolic Supporting Lines, Minimal Width, and Ordinary Reduced Polygons

Defines hyperbolic supporting lines, distance between geodesics, width along a supporting line,
minimal width (thickness), reduced convex bodies, and ordinary reduced hyperbolic odd-gons in the
upper half-plane model `ℍ` of the hyperbolic plane, together with the unconditional strict lower
diameter bound `w < diam(P)`.

## Main declarations

* `UpperHalfPlane.IsSupportingLine`: a geodesic line supporting a subset of `ℍ`.
* `UpperHalfPlane.lineDist`: infimal geodesic distance between two hyperbolic lines.
* `UpperHalfPlane.widthAlong`: width of a set with respect to a supporting line.
* `UpperHalfPlane.minimalWidth`: minimal width (thickness) over all supporting lines.
* `UpperHalfPlane.IsConvexBody`: a compact geodesically convex subset of `ℍ` with nonempty interior.
* `UpperHalfPlane.IsReduced`: a convex body whose proper convex sub-bodies have strictly smaller
  minimal width.
* `UpperHalfPlane.oppSideIdx`: the opposite side index `i + ⌊n / 2⌋` of an `n`-gon.
* `TauCeti.UpperHalfPlane.CompactConvexPolygon.IsOrdinaryReduced`: the geometric condition that `n`
  is odd, `0 < w`, and every vertex projects orthogonally into the relative interior of its
  opposite side at distance `w`.
* `TauCeti.UpperHalfPlane.CompactConvexPolygon.IsOrdinaryReduced.width_lt_diam`: unconditional
  strict lower bound `w < Metric.diam P.carrier`.

## References

* Ádám Sagmeister, *On the area of ordinary hyperbolic reduced polygons*, arXiv:2403.11360
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups Real Pointwise

namespace UpperHalfPlane

open TauCeti.UpperHalfPlane

/-- A hyperbolic geodesic line `Set.range (geodesicLine g)` supports `K : Set ℍ` if it meets `K`
and `K` is contained in one of the two closed half-planes bounded by that geodesic. -/
def IsSupportingLine (g : PSL(2, ℝ)) (K : Set ℍ) : Prop :=
  (K ∩ Set.range (geodesicLine g)).Nonempty ∧
    (K ⊆ closure (leftHalfPlane g) ∨ K ⊆ closure (rightHalfPlane g))

/-- Unfolded characterization of a supporting geodesic line. -/
theorem isSupportingLine_def (g : PSL(2, ℝ)) (K : Set ℍ) :
    IsSupportingLine g K =
      ((K ∩ Set.range (geodesicLine g)).Nonempty ∧
        (K ⊆ closure (leftHalfPlane g) ∨ K ⊆ closure (rightHalfPlane g))) := by
  rfl

/-- Equivalence characterization of a supporting geodesic line. -/
@[simp]
theorem isSupportingLine_iff {g : PSL(2, ℝ)} {K : Set ℍ} :
    IsSupportingLine g K ↔
      (K ∩ Set.range (geodesicLine g)).Nonempty ∧
        (K ⊆ closure (leftHalfPlane g) ∨ K ⊆ closure (rightHalfPlane g)) :=
  Iff.rfl

/-- Orientation-preserving hyperbolic isometries preserve supporting lines. -/
theorem IsSupportingLine.smul (h : PSL(2, ℝ)) {g : PSL(2, ℝ)} {K : Set ℍ}
    (hg : IsSupportingLine g K) : IsSupportingLine (h * g) (h • K) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hxK, t, rfl⟩ := hg.1
    refine ⟨h • geodesicLine g t, Set.smul_mem_smul_set hxK, t, ?_⟩
    rw [smul_geodesicLine]
  · rcases hg.2 with hL | hR
    · left
      rw [← smul_leftHalfPlane, closure_smul]
      exact Set.smul_set_mono hL
    · right
      rw [← smul_rightHalfPlane, closure_smul]
      exact Set.smul_set_mono hR

/-- The geodesic distance between two hyperbolic lines in `ℍ`. -/
def lineDist (g₁ g₂ : PSL(2, ℝ)) : ℝ :=
  sInf { d : ℝ | ∃ x ∈ Set.range (geodesicLine g₁),
    ∃ y ∈ Set.range (geodesicLine g₂), d = dist x y }

/-- Unfolded definition of distance between two hyperbolic lines. -/
theorem lineDist_def (g₁ g₂ : PSL(2, ℝ)) :
    lineDist g₁ g₂ = sInf { d : ℝ | ∃ x ∈ Set.range (geodesicLine g₁),
      ∃ y ∈ Set.range (geodesicLine g₂), d = dist x y } := by
  rfl

/-- The distance between two hyperbolic lines is nonnegative. -/
theorem lineDist_nonneg (g₁ g₂ : PSL(2, ℝ)) : 0 ≤ lineDist g₁ g₂ := by
  refine Real.sInf_nonneg ?_
  rintro d ⟨x, _, y, _, rfl⟩
  exact dist_nonneg

/-- Every hyperbolic line has zero distance to itself. -/
@[simp]
theorem lineDist_self (g : PSL(2, ℝ)) : lineDist g g = 0 := by
  apply le_antisymm _ (lineDist_nonneg g g)
  refine csInf_le ⟨0, ?_⟩ ⟨geodesicLine g 0, ⟨0, rfl⟩, geodesicLine g 0, ⟨0, rfl⟩,
    (dist_self _).symm⟩
  rintro d ⟨x, _, y, _, rfl⟩
  exact dist_nonneg

/-- The hyperbolic width of `K` with respect to a supporting geodesic line `g`, defined as the
supremum of distances from `g` to all supporting lines of `K`. -/
def widthAlong (K : Set ℍ) (g : PSL(2, ℝ)) : ℝ :=
  sSup { d : ℝ | ∃ g' : PSL(2, ℝ), IsSupportingLine g' K ∧ d = lineDist g g' }

/-- Unfolded definition of `widthAlong`. -/
theorem widthAlong_def (K : Set ℍ) (g : PSL(2, ℝ)) :
    widthAlong K g =
      sSup { d : ℝ | ∃ g' : PSL(2, ℝ), IsSupportingLine g' K ∧ d = lineDist g g' } := by
  rfl

/-- The minimal width (thickness) of `K`, defined as the infimum of `widthAlong K g` over all
supporting lines `g` of `K`. -/
def minimalWidth (K : Set ℍ) : ℝ :=
  sInf { d : ℝ | ∃ g : PSL(2, ℝ), IsSupportingLine g K ∧ d = widthAlong K g }

/-- Unfolded definition of `minimalWidth`. -/
theorem minimalWidth_def (K : Set ℍ) :
    minimalWidth K =
      sInf { d : ℝ | ∃ g : PSL(2, ℝ), IsSupportingLine g K ∧ d = widthAlong K g } := by
  rfl

/-- A convex body in the hyperbolic plane `ℍ`: a compact geodesically convex set with nonempty
interior. -/
def IsConvexBody (K : Set ℍ) : Prop :=
  IsCompact K ∧ (interior K).Nonempty ∧ ∀ x ∈ K, ∀ y ∈ K, geodesicSegment x y ⊆ K

/-- Unfolded definition of `IsConvexBody`. -/
theorem isConvexBody_def (K : Set ℍ) :
    IsConvexBody K =
      (IsCompact K ∧ (interior K).Nonempty ∧ ∀ x ∈ K, ∀ y ∈ K, geodesicSegment x y ⊆ K) := by
  rfl

/-- Equivalence characterization of `IsConvexBody`. -/
@[simp]
theorem isConvexBody_iff {K : Set ℍ} :
    IsConvexBody K ↔
      IsCompact K ∧ (interior K).Nonempty ∧ ∀ x ∈ K, ∀ y ∈ K, geodesicSegment x y ⊆ K :=
  Iff.rfl

/-- A convex body `K ⊆ ℍ` is reduced if every proper convex sub-body `K' ⊂ K` has strictly
smaller minimal width than `K`. -/
def IsReduced (K : Set ℍ) : Prop :=
  IsConvexBody K ∧ ∀ K' : Set ℍ, IsConvexBody K' → K' ⊂ K → minimalWidth K' < minimalWidth K

/-- Unfolded definition of `IsReduced`. -/
theorem isReduced_def (K : Set ℍ) :
    IsReduced K =
      (IsConvexBody K ∧
        ∀ K' : Set ℍ, IsConvexBody K' → K' ⊂ K → minimalWidth K' < minimalWidth K) := by
  rfl

/-- Equivalence characterization of `IsReduced`. -/
@[simp]
theorem isReduced_iff {K : Set ℍ} :
    IsReduced K ↔
      IsConvexBody K ∧ ∀ K' : Set ℍ, IsConvexBody K' → K' ⊂ K → minimalWidth K' < minimalWidth K :=
  Iff.rfl

private lemma cosh_dist_vertical_rotation (d₁ d₂ θ : ℝ) :
    Real.cosh (dist (UpperHalfPlane.mk ⟨0, Real.exp d₁⟩ (Real.exp_pos d₁))
        (rotation θ • UpperHalfPlane.mk ⟨0, Real.exp d₂⟩ (Real.exp_pos d₂))) =
      Real.cosh d₁ * Real.cosh d₂ - Real.sinh d₁ * Real.sinh d₂ * Real.cos (2 * θ) := by
  set y₁ : ℝ := Real.exp d₁
  set y₂ : ℝ := Real.exp d₂
  have hy₁ : 0 < y₁ := Real.exp_pos d₁
  have hy₂ : 0 < y₂ := Real.exp_pos d₂
  set w : ℍ := rotation θ • UpperHalfPlane.mk ⟨0, y₂⟩ hy₂
  set D : ℝ := Real.cos θ ^ 2 + y₂ ^ 2 * Real.sin θ ^ 2
  have hD : 0 < D := by
    rcases eq_or_ne (Real.sin θ) 0 with hs | hs
    · have hc : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      dsimp only [D]
      rw [hc, hs]
      norm_num
    · dsimp only [D]
      nlinarith [sq_pos_of_ne_zero hs, sq_pos_of_pos hy₂, sq_nonneg (Real.cos θ)]
  have hw_coe : (w : ℂ) = ((Real.sin θ : ℂ) + Complex.I * y₂ * Real.cos θ) /
      ((Real.cos θ : ℂ) - Complex.I * y₂ * Real.sin θ) := by
    dsimp only [w]
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Algebra.algebraMap_self_apply, Complex.ofReal_neg]
    rw [show (⟨0, y₂⟩ : ℂ) = Complex.I * y₂ by simp [Complex.ext_iff]]
    congr 1 <;> ring
  have hden_normSq : Complex.normSq ((Real.cos θ : ℂ) - Complex.I * y₂ * Real.sin θ) = D := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, D]
    ring
  have hnum_normSq : Complex.normSq ((Real.sin θ : ℂ) + Complex.I * y₂ * Real.cos θ) =
      Real.sin θ ^ 2 + y₂ ^ 2 * Real.cos θ ^ 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hw_sq : w.re ^ 2 + w.im ^ 2 = (Real.sin θ ^ 2 + y₂ ^ 2 * Real.cos θ ^ 2) / D := by
    have hns : Complex.normSq (w : ℂ) = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      ring
    rw [← hns, hw_coe, map_div₀, hnum_normSq, hden_normSq]
  have hw_im : w.im = y₂ / D := by
    rw [← UpperHalfPlane.coe_im, hw_coe, Complex.div_im, hden_normSq, ← sub_div]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination y₂ * Real.sin_sq_add_cos_sq θ
  rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, zero_sub, neg_sq]
  have hy₁0 : y₁ ≠ 0 := hy₁.ne'
  have hy₂0 : y₂ ≠ 0 := hy₂.ne'
  have hlhs : (w.re ^ 2 + y₁ ^ 2 + w.im ^ 2) / (2 * y₁ * w.im) =
      ((1 + y₁ ^ 2 * y₂ ^ 2) * Real.sin θ ^ 2 + (y₁ ^ 2 + y₂ ^ 2) * Real.cos θ ^ 2) /
        (2 * y₁ * y₂) := by
    rw [show w.re ^ 2 + y₁ ^ 2 + w.im ^ 2 = (w.re ^ 2 + w.im ^ 2) + y₁ ^ 2 by ring, hw_sq, hw_im]
    have hD0 : D ≠ 0 := hD.ne'
    field_simp
    dsimp only [D]
    ring
  rw [hlhs, Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq, Real.cos_two_mul',
    Real.exp_neg, Real.exp_neg]
  change ((1 + y₁ ^ 2 * y₂ ^ 2) * Real.sin θ ^ 2 + (y₁ ^ 2 + y₂ ^ 2) * Real.cos θ ^ 2) /
      (2 * y₁ * y₂) = (y₁ + y₁⁻¹) / 2 * ((y₂ + y₂⁻¹) / 2) -
      (y₁ - y₁⁻¹) / 2 * ((y₂ - y₂⁻¹) / 2) * (Real.cos θ ^ 2 - Real.sin θ ^ 2)
  field_simp
  linear_combination (y₁ ^ 2 * y₂ ^ 2 + y₁ ^ 2 + y₂ ^ 2 + 1) * Real.sin_sq_add_cos_sq θ

/-- Hyperbolic Pythagorean theorem on `ℍ` for a right angle at `A`. -/
private lemma cosh_dist_eq_mul_of_interiorAngle_eq_pi_div_two {A B C : ℍ}
    (hAB : A ≠ B) (hAC : A ≠ C) (h90 : UpperHalfPlane.interiorAngle A B C = Real.pi / 2) :
    Real.cosh (dist B C) = Real.cosh (dist A B) * Real.cosh (dist A C) := by
  let g : PSL(2, ℝ) := (geodesicBetween A B)⁻¹
  let B' : ℍ := g • B
  let C' : ℍ := g • C
  have hA' : g • A = UpperHalfPlane.I := inv_geodesicBetween_smul_left A B
  have hB' : B' = geodesicLine 1 (dist A B) := inv_geodesicBetween_smul_right A B
  have hd_AC : dist UpperHalfPlane.I C' = dist A C := by
    rw [← hA']
    exact (isometry_smul ℍ g).dist_eq A C
  have hd_BC : dist B' C' = dist B C := (isometry_smul ℍ g).dist_eq B C
  have hang : UpperHalfPlane.interiorAngle A B C =
      UpperHalfPlane.interiorAngle UpperHalfPlane.I B' C' := by
    rw [← TauCeti.UpperHalfPlane.interiorAngle_smul g hAB hAC, hA']
  have hcos_eq : Real.cos (UpperHalfPlane.interiorAngle A B C) =
      Real.cos (UpperHalfPlane.interiorAngle UpperHalfPlane.I B' C') := by
    rw [hang]
  obtain ⟨θ₁, hθ₁⟩ := exists_geodesicBetween_I_eq_rotation C'
  have hrot_add_pi (t : ℝ) :
      (↑(rotation (t + Real.pi)) : PSL(2, ℝ)) = ↑(rotation t) := by
    have hneg : rotation (t + Real.pi) = -rotation t := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_rotation, Real.cos_add_pi, Real.sin_add_pi]
    have hinv : (-rotation t)⁻¹ * rotation t = -1 := by
      rw [inv_neg, neg_mul, inv_mul_cancel]
    rw [hneg, QuotientGroup.eq, hinv, Subgroup.mem_center_iff]
    intro M
    simp
  have hrot_sub_pi (t : ℝ) :
      (↑(rotation (t - Real.pi)) : PSL(2, ℝ)) = ↑(rotation t) := by
    rw [← hrot_add_pi (t - Real.pi), sub_add_cancel]
  have hex_θ : ∃ θ : ℝ, |θ| ≤ Real.pi / 2 ∧
      geodesicBetween UpperHalfPlane.I C' = ↑(rotation θ) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    let k : ℤ := ⌊(θ₁ + Real.pi / 2) / Real.pi⌋
    have hk_le : (k : ℝ) ≤ (θ₁ + Real.pi / 2) / Real.pi := Int.floor_le _
    have hlt_k : (θ₁ + Real.pi / 2) / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
    refine ⟨θ₁ - (k : ℝ) * Real.pi, ?_, ?_⟩
    · rw [abs_le]
      rw [le_div_iff₀ hpi] at hk_le
      rw [div_lt_iff₀ hpi] at hlt_k
      constructor <;> linarith
    · rw [hθ₁]
      clear hθ₁ hk_le hlt_k
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at ih ⊢
        rw [show θ₁ - ((n : ℝ) + 1) * Real.pi = (θ₁ - (n : ℝ) * Real.pi) - Real.pi by ring,
          hrot_sub_pi, ih]
      | pred n ih =>
        simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at ih ⊢
        rw [show θ₁ - (-(n : ℝ) - 1) * Real.pi = (θ₁ - -(n : ℝ) * Real.pi) + Real.pi by ring,
          hrot_add_pi, ih]
  obtain ⟨θ, hθ_le, hθ⟩ := hex_θ
  have hgb_B' : geodesicBetween UpperHalfPlane.I B' = 1 :=
    hB' ▸ geodesicBetween_I_geodesicLine_one (dist_pos.mpr hAB)
  have hang_eq : UpperHalfPlane.interiorAngle A B C = 2 * |θ| := by
    rw [hang, UpperHalfPlane.interiorAngle_def, hgb_B', hθ, geodesicAngle_one_rotation hθ_le]
  have hcos_eq2 : Real.cos (UpperHalfPlane.interiorAngle A B C) = Real.cos (2 * θ) := by
    rw [hang_eq, show 2 * |θ| = |2 * θ| by rw [abs_mul, abs_two], Real.cos_abs]
  have hB'_mk : B' = UpperHalfPlane.mk ⟨0, Real.exp (dist A B)⟩ (Real.exp_pos _) := by
    rw [hB', geodesicLine_one_apply]
  have hC'_mk : C' = rotation θ • UpperHalfPlane.mk ⟨0, Real.exp (dist A C)⟩ (Real.exp_pos _) := by
    have hc := geodesicLine_geodesicBetween_dist UpperHalfPlane.I C'
    rw [hθ, hd_AC, geodesicLine_def, UpperHalfPlane.pslMk_smul] at hc
    exact hc.symm
  rw [← hd_BC, hB'_mk, hC'_mk, cosh_dist_vertical_rotation, ← hcos_eq2, h90,
    Real.cos_pi_div_two, mul_zero, sub_zero]

/-- For an `n`-gon (`[NeZero n]`), the index `i + ⌊n / 2⌋` of the side opposite to `vertex i`. -/
def oppSideIdx (n : ℕ) [NeZero n] (i : Fin n) : Fin n :=
  i + ⟨n / 2, Nat.div_lt_self (NeZero.pos n) (by decide)⟩

/-- Unfolded definition of `oppSideIdx`. -/
theorem oppSideIdx_def (n : ℕ) [NeZero n] (i : Fin n) :
    oppSideIdx n i = i + ⟨n / 2, Nat.div_lt_self (NeZero.pos n) (by decide)⟩ := by
  rfl

/-- When `n` is odd, stepping twice to the opposite side and advancing by one returns to `i`:
`(i + (n - 1) / 2) + 1 + (n - 1) / 2 = i` in `Fin n`. -/
theorem oppSideIdx_oppSideIdx_add_one {n : ℕ} [NeZero n] (hn : Odd n) (i : Fin n) :
    oppSideIdx n (oppSideIdx n i + 1) = i := by
  ext
  obtain ⟨k, rfl⟩ := hn
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp only [oppSideIdx_def, Fin.val_add, hdiv, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
  rw [show i.val + k + 1 + k = i.val + (2 * k + 1) by ring, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

end UpperHalfPlane

namespace TauCeti.UpperHalfPlane.CompactConvexPolygon

open UpperHalfPlane

/-- A compact convex hyperbolic `n`-gon `P` is an *ordinary reduced polygon of thickness `w`* if
`0 < w`, `n` is odd, and for every vertex `P.vertex i`, its orthogonal projection `t_i` onto the
opposite side `P.side (oppSideIdx n i)` lies in the relative interior of that side and has
geodesic distance `w` from `P.vertex i`. -/
def IsOrdinaryReduced {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) (w : ℝ) : Prop :=
  0 < w ∧ Odd n ∧ ∀ i : Fin n,
    ∃ t ∈ P.side (oppSideIdx n i),
      t ≠ P.vertex (oppSideIdx n i) ∧
      t ≠ P.vertex (oppSideIdx n i + 1) ∧
      UpperHalfPlane.interiorAngle t (P.vertex i) (P.vertex (oppSideIdx n i)) = Real.pi / 2 ∧
      dist (P.vertex i) t = w

/-- Unfolded definition of `IsOrdinaryReduced`. -/
theorem isOrdinaryReduced_def {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) (w : ℝ) :
    P.IsOrdinaryReduced w =
      (0 < w ∧ Odd n ∧ ∀ i : Fin n,
        ∃ t ∈ P.side (oppSideIdx n i),
          t ≠ P.vertex (oppSideIdx n i) ∧
          t ≠ P.vertex (oppSideIdx n i + 1) ∧
          UpperHalfPlane.interiorAngle t (P.vertex i) (P.vertex (oppSideIdx n i)) = Real.pi / 2 ∧
          dist (P.vertex i) t = w) := by
  rfl

/-- Equivalence characterization of `IsOrdinaryReduced`. -/
@[simp]
theorem isOrdinaryReduced_iff {n : ℕ} [NeZero n] {P : CompactConvexPolygon n} {w : ℝ} :
    P.IsOrdinaryReduced w ↔
      0 < w ∧ Odd n ∧ ∀ i : Fin n,
        ∃ t ∈ P.side (oppSideIdx n i),
          t ≠ P.vertex (oppSideIdx n i) ∧
          t ≠ P.vertex (oppSideIdx n i + 1) ∧
          UpperHalfPlane.interiorAngle t (P.vertex i) (P.vertex (oppSideIdx n i)) = Real.pi / 2 ∧
          dist (P.vertex i) t = w :=
  Iff.rfl

/-- The thickness parameter `w` of an ordinary reduced polygon is strictly positive. -/
theorem IsOrdinaryReduced.pos_width {n : ℕ} [NeZero n] {P : CompactConvexPolygon n} {w : ℝ}
    (h : P.IsOrdinaryReduced w) : 0 < w :=
  h.1

/-- An ordinary reduced polygon has an odd number of vertices. -/
theorem IsOrdinaryReduced.odd {n : ℕ} [NeZero n] {P : CompactConvexPolygon n} {w : ℝ}
    (h : P.IsOrdinaryReduced w) : Odd n :=
  h.2.1

/-- Orientation-preserving hyperbolic isometries preserve ordinary reduced polygons. -/
theorem IsOrdinaryReduced.smul {n : ℕ} [NeZero n] {P : CompactConvexPolygon n}
    {w : ℝ} (h : P.IsOrdinaryReduced w) (g : PSL(2, ℝ)) : (g • P).IsOrdinaryReduced w := by
  refine ⟨h.1, h.2.1, fun i ↦ ?_⟩
  obtain ⟨t, ht_side, ht_ne₁, ht_ne₂, ht_ang, ht_dist⟩ := h.2.2 i
  have hv_ne : t ≠ P.vertex i := fun h0 ↦ h.1.ne' (by rw [← ht_dist, h0, dist_self])
  refine ⟨g • t, ?_, ?_, ?_, ?_, ?_⟩
  · rw [side_smul]
    exact Set.smul_mem_smul_set ht_side
  · rw [vertex_smul]
    exact (MulAction.injective g).ne ht_ne₁
  · rw [vertex_smul]
    exact (MulAction.injective g).ne ht_ne₂
  · rw [vertex_smul, vertex_smul,
      TauCeti.UpperHalfPlane.interiorAngle_smul g hv_ne ht_ne₁]
    exact ht_ang
  · rw [vertex_smul, (isometry_smul ℍ g).dist_eq]
    exact ht_dist

/-- Unconditional strict lower bound on the diameter of an ordinary reduced hyperbolic polygon:
since each vertex `v_0` has distance `w` to the relative interior point `t_0` of the opposite side
and `∠ v_0 t_0 v_{⌊n/2⌋} = π / 2`, the hyperbolic Pythagorean theorem gives
`w < dist v_0 v_{⌊n/2⌋} ≤ diam(P)`. -/
theorem IsOrdinaryReduced.width_lt_diam {n : ℕ} [NeZero n] {P : CompactConvexPolygon n} {w : ℝ}
    (h : P.IsOrdinaryReduced w) : w < Metric.diam P.carrier := by
  obtain ⟨hw, _, hproj⟩ := h
  obtain ⟨t, _, ht_ne, _, ht_ang, ht_dist⟩ := hproj 0
  have hv_ne : t ≠ P.vertex 0 := fun h0 ↦ hw.ne' (by rw [← ht_dist, h0, dist_self])
  have hpyth := cosh_dist_eq_mul_of_interiorAngle_eq_pi_div_two hv_ne ht_ne ht_ang
  have hx_pos : 0 < dist t (P.vertex (oppSideIdx n 0)) := dist_pos.2 ht_ne
  have hcosh_gt : 1 < Real.cosh (dist t (P.vertex (oppSideIdx n 0))) :=
    Real.one_lt_cosh.2 hx_pos.ne'
  have hcosh_w_pos : 0 < Real.cosh w := Real.cosh_pos w
  have hcosh_lt : Real.cosh w < Real.cosh (dist (P.vertex 0) (P.vertex (oppSideIdx n 0))) := by
    rw [hpyth, dist_comm t (P.vertex 0), ht_dist]
    nlinarith
  have hdist_gt : w < dist (P.vertex 0) (P.vertex (oppSideIdx n 0)) := by
    by_contra! hle
    have habs : |dist (P.vertex 0) (P.vertex (oppSideIdx n 0))| ≤ |w| := by
      rw [abs_of_nonneg dist_nonneg, abs_of_pos hw]
      exact hle
    have hmono := Real.cosh_le_cosh.2 habs
    linarith
  have hdist_le : dist (P.vertex 0) (P.vertex (oppSideIdx n 0)) ≤ Metric.diam P.carrier :=
    Metric.dist_le_diam_of_mem P.isCompact_carrier.isBounded
      (P.vertex_mem_carrier 0) (P.vertex_mem_carrier (oppSideIdx n 0))
  exact lt_of_lt_of_le hdist_gt hdist_le

end TauCeti.UpperHalfPlane.CompactConvexPolygon
