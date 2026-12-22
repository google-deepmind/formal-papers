module

public import PaperLib.RingTheory.CoreInverse.StarDMP
public import PaperLib.RingTheory.CoreInverse.DrazinMoorePenrose
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Strongly EP (SEP) Elements and Equational Criteria in Rings with Involution

This module builds on `PaperLib.RingTheory.CoreInverse.StarDMP` (`StarRing.IsEP`), exposes the
EP alias `StarRing.IsEPElem` for downstream compatibility, proves core/dual-core Moore–Penrose
coincidence for EP elements, defines strongly EP elements (`StarRing.IsSEPElem`) in involutive
monoids and `StarRing`s, proves their equivalence with EP partial isometries and involution
invariance, establishes standard textbook characterizations due to Mosić (2018), Zhao–Wei (2022),
and Zhang–Wang–Chen–Wei (2022), and supplies explicit 2 × 2 matrix separation and sharpness
witnesses.

## Main declarations

- `StarRing.IsEP.coreInverse_eq_moorePenroseInverse`,
  `StarRing.IsEP.dualCoreInverse_eq_moorePenroseInverse`.
- `StarRing.IsEPElem` (alias for `StarRing.IsEP`), `StarRing.isEPElem_def`,
  `StarRing.isEPElem_iff`, `StarRing.IsEPElem.isGroupInvertible`,
  `StarRing.IsEPElem.isMoorePenroseInvertible`,
  `StarRing.IsEPElem.drazinInverse_eq_moorePenroseInverse`,
  `StarRing.IsEPElem.isCoreInvertible`, `StarRing.IsEPElem.coreInverse_eq_moorePenroseInverse`,
  `StarRing.IsEPElem.dualCoreInverse_eq_moorePenroseInverse`, `StarRing.isEPElem_star_iff`.
- `StarRing.IsSEPElem`, `StarRing.isSEPElem_def`, `StarRing.isSEPElem_iff`,
  `StarRing.IsSEPElem.isEP`, `StarRing.IsSEPElem.isEPElem`,
  `StarRing.isSEPElem_iff_isEP_and_isPartialIsometry`,
  `StarRing.isSEPElem_iff_isEPElem_and_isPartialIsometry`, `StarRing.isSEPElem_star_iff`.
- `StarRing.isEP_iff_isStarProjection_drazinInverse_mul` (Mosić Theorem 1.1.3),
  `StarRing.isEP_iff_drazinInverse_eq_drazinInverse_mul_moorePenroseInverse`
  (Mosić Theorem 1.2.1),
  `StarRing.isEP_iff_eq_moorePenroseInverse_mul_sq`,
  `StarRing.moorePenroseInverse_mul_eq_of_sq_mul_eq` (Zhao–Wei Lemma 2.11),
  `StarRing.isPartialIsometry_of_star_mul_moorePenroseInverse_eq` (Zhao–Wei Corollary 2.10),
  `StarRing.isSEPElem_iff_moorePenroseInverse_eq_star_mul_moorePenroseInverse_mul`
  (Mosić Theorem 1.5.3),
  `StarRing.isSEPElem_iff_mul_star_drazinInverse_mul_moorePenroseInverse_eq`
  (Zhang–Wang–Chen–Wei Theorem 2.3).
- Matrix separation and sharpness witnesses: `StarRing.isSEPElem_projMatQ`,
  `StarRing.isEP_not_isSEPElem_twoProjMatQ`,
  `StarRing.isPartialIsometry_not_isGroupInvertible_nilpPiMatZ`,
  `StarRing.isPartialIsometry_and_isGroupInvertible_not_isEP_piNotEpMatQ`,
  `StarRing.isGroupInvertible_and_isMoorePenrose_neither_ep_nor_pi`,
  `StarRing.isMoorePenroseInvertible_zmod5NilpMat_not_isPartialIsometry`.

## References

* Hua Yao, Junchao Wei, *One sided a_idempotent, one sided a_equivalent and SEP elements in a
  ring with involution*, arXiv:2309.13642 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace StarRing

section EPElements

/-- Alias for `StarRing.IsEP`: an element `a` is an **EP element** if it is both group
invertible and Moore–Penrose invertible with `drazinInverse a = moorePenroseInverse a`. -/
abbrev IsEPElem {R : Type*} [Monoid R] [Zero R] [Star R] (a : R) : Prop :=
  IsEP a

/-- Definitional equality for `StarRing.IsEPElem`. -/
theorem isEPElem_def {R : Type*} [Monoid R] [Zero R] [Star R] (a : R) :
    IsEPElem a = (IsGroupInvertible a ∧ IsMoorePenroseInvertible a ∧
      drazinInverse a = moorePenroseInverse a) := rfl

/-- Definitional equivalence for `StarRing.IsEPElem`. -/
theorem isEPElem_iff {R : Type*} [Monoid R] [Zero R] [Star R] {a : R} :
    IsEPElem a ↔ IsGroupInvertible a ∧ IsMoorePenroseInvertible a ∧
      drazinInverse a = moorePenroseInverse a := Iff.rfl

/-- Every EP element is group invertible. -/
theorem IsEPElem.isGroupInvertible {R : Type*} [Monoid R] [Zero R] [Star R] {a : R}
    (h : IsEPElem a) : IsGroupInvertible a := h.1

/-- Every EP element is Moore–Penrose invertible. -/
theorem IsEPElem.isMoorePenroseInvertible {R : Type*} [Monoid R] [Zero R] [Star R] {a : R}
    (h : IsEPElem a) : IsMoorePenroseInvertible a := h.2.1

/-- For any EP element `a`, `drazinInverse a = moorePenroseInverse a`. -/
theorem IsEPElem.drazinInverse_eq_moorePenroseInverse {R : Type*} [Monoid R] [Zero R] [Star R]
    {a : R} (h : IsEPElem a) : drazinInverse a = moorePenroseInverse a := h.2.2

/-- Every EP element is core invertible. -/
theorem IsEPElem.isCoreInvertible {R : Type*} [Monoid R] [Zero R] [StarMul R] {a : R}
    (h : IsEPElem a) : IsCoreInvertible a :=
  (isEP_iff_isCoreInvertible_and_eq.mp h).1

/-- For any EP element `a`, `coreInverse a = moorePenroseInverse a`. -/
theorem IsEP.coreInverse_eq_moorePenroseInverse {R : Type*} [Monoid R] [Zero R] [StarMul R]
    {a : R} (h : IsEP a) : coreInverse a = moorePenroseInverse a :=
  (isEP_iff_isCoreInvertible_and_eq.mp h).2.trans h.2.2

/-- For any EP element `a`, `coreInverse a = moorePenroseInverse a`. -/
theorem IsEPElem.coreInverse_eq_moorePenroseInverse {R : Type*} [Monoid R] [Zero R] [StarMul R]
    {a : R} (h : IsEPElem a) : coreInverse a = moorePenroseInverse a :=
  IsEP.coreInverse_eq_moorePenroseInverse h

/-- For any EP element `a`, `dualCoreInverse a = moorePenroseInverse a`. -/
theorem IsEP.dualCoreInverse_eq_moorePenroseInverse {R : Type*} [Monoid R] [Zero R] [StarMul R]
    {a : R} (h : IsEP a) : dualCoreInverse a = moorePenroseInverse a := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse h.2.1
  have hdc : IsDualCoreInvertible a :=
    isDualCoreInvertible_iff_isGroupInvertible_and_isOneFourInvertible.mpr
      ⟨h.1, ⟨moorePenroseInverse a, hmp.isOneFourInverse⟩⟩
  rw [hdc.dualCoreInverse_eq_mul_drazinInverse_of_isOneFourInverse hmp.isOneFourInverse,
    h.2.2, hmp.2.1]

/-- For any EP element `a`, `dualCoreInverse a = moorePenroseInverse a`. -/
theorem IsEPElem.dualCoreInverse_eq_moorePenroseInverse {R : Type*} [Monoid R] [Zero R] [StarMul R]
    {a : R} (h : IsEPElem a) : dualCoreInverse a = moorePenroseInverse a :=
  IsEP.dualCoreInverse_eq_moorePenroseInverse h

/-- Involution invariance of `IsEPElem`. -/
theorem isEPElem_star_iff {R : Type*} [Monoid R] [Zero R] [StarMul R] (h0 : star (0 : R) = 0)
    {a : R} : IsEPElem (star a) ↔ IsEPElem a := by
  rw [isEPElem_iff, isEPElem_iff, isGroupInvertible_star_iff, isMoorePenroseInvertible_star_iff,
    drazinInverse_star h0, moorePenroseInverse_star h0]
  exact ⟨fun ⟨hg, hm, he⟩ ↦ ⟨hg, hm, star_injective he⟩,
    fun ⟨hg, hm, he⟩ ↦ ⟨hg, hm, congrArg star he⟩⟩

/-- An element `a` is a **strongly EP (SEP) element** if `a ∈ R# ∩ R†` and
`star a = moorePenroseInverse a = drazinInverse a`. -/
@[expose] def IsSEPElem {R : Type*} [Monoid R] [Zero R] [Star R] (a : R) : Prop :=
  IsGroupInvertible a ∧ IsMoorePenroseInvertible a ∧
    star a = moorePenroseInverse a ∧ moorePenroseInverse a = drazinInverse a

/-- Definitional equality for `StarRing.IsSEPElem`. -/
theorem isSEPElem_def {R : Type*} [Monoid R] [Zero R] [Star R] (a : R) :
    IsSEPElem a = (IsGroupInvertible a ∧ IsMoorePenroseInvertible a ∧
      star a = moorePenroseInverse a ∧ moorePenroseInverse a = drazinInverse a) := rfl

theorem isSEPElem_iff {R : Type*} [Monoid R] [Zero R] [Star R] {a : R} :
    IsSEPElem a ↔ IsGroupInvertible a ∧ IsMoorePenroseInvertible a ∧
      star a = moorePenroseInverse a ∧ moorePenroseInverse a = drazinInverse a := Iff.rfl

theorem IsSEPElem.isGroupInvertible {R : Type*} [Monoid R] [Zero R] [Star R] {a : R}
    (h : IsSEPElem a) : IsGroupInvertible a := h.1

theorem IsSEPElem.isMoorePenroseInvertible {R : Type*} [Monoid R] [Zero R] [Star R] {a : R}
    (h : IsSEPElem a) : IsMoorePenroseInvertible a := h.2.1

theorem IsSEPElem.star_eq_moorePenroseInverse {R : Type*} [Monoid R] [Zero R] [Star R] {a : R}
    (h : IsSEPElem a) : star a = moorePenroseInverse a := h.2.2.1

theorem IsSEPElem.star_eq_drazinInverse {R : Type*} [Monoid R] [Zero R] [Star R] {a : R}
    (h : IsSEPElem a) : star a = drazinInverse a := h.2.2.1.trans h.2.2.2

theorem IsSEPElem.isEP {R : Type*} [Monoid R] [Zero R] [Star R] {a : R} (h : IsSEPElem a) :
    IsEP a := ⟨h.1, h.2.1, h.2.2.2.symm⟩

/-- Every SEP element is an EP element (`IsEPElem`). -/
theorem IsSEPElem.isEPElem {R : Type*} [Monoid R] [Zero R] [Star R] {a : R} (h : IsSEPElem a) :
    IsEPElem a := h.isEP

/-- An element is SEP if and only if it is both EP and a partial isometry. -/
theorem isSEPElem_iff_isEP_and_isPartialIsometry
    {R : Type*} [Monoid R] [Zero R] [StarMul R] {a : R} :
    IsSEPElem a ↔ IsEP a ∧ IsStarPartialIsometry a := by
  refine ⟨fun h ↦ ⟨h.isEP, ?_⟩, fun ⟨hep, hpi⟩ ↦ ?_⟩
  · rw [isPartialIsometry_iff_isMoorePenroseInvertible_and_star_eq]
    exact ⟨h.2.1, h.2.2.1⟩
  · rw [isPartialIsometry_iff_isMoorePenroseInvertible_and_star_eq] at hpi
    exact ⟨hep.1, hep.2.1, hpi.2, hep.2.2.symm⟩

/-- An element is SEP if and only if it is both EP (`IsEPElem`) and a partial isometry. -/
theorem isSEPElem_iff_isEPElem_and_isPartialIsometry
    {R : Type*} [Monoid R] [Zero R] [StarMul R] {a : R} :
    IsSEPElem a ↔ IsEPElem a ∧ IsStarPartialIsometry a :=
  isSEPElem_iff_isEP_and_isPartialIsometry

theorem IsSEPElem.isPartialIsometry {R : Type*} [Monoid R] [Zero R] [StarMul R] {a : R}
    (h : IsSEPElem a) : IsStarPartialIsometry a :=
  (isSEPElem_iff_isEP_and_isPartialIsometry.mp h).2

/-- Involution invariance of `IsSEPElem`. -/
theorem isSEPElem_star_iff {R : Type*} [Monoid R] [Zero R] [StarMul R] (h0 : star (0 : R) = 0)
    {a : R} : IsSEPElem (star a) ↔ IsSEPElem a := by
  rw [isSEPElem_iff, isSEPElem_iff, isGroupInvertible_star_iff, isMoorePenroseInvertible_star_iff,
    drazinInverse_star h0, moorePenroseInverse_star h0, star_star]
  exact ⟨fun ⟨hg, hm, hs, he⟩ ↦
      ⟨hg, hm, (congrArg star hs).trans (star_star _), star_injective he⟩,
    fun ⟨hg, hm, hs, he⟩ ↦
      ⟨hg, hm, (star_star a).symm.trans (congrArg star hs), congrArg star he⟩⟩

end EPElements

section TextbookCharacterizations

variable {R : Type*} [Ring R] [StarRing R]

/-- For `a ∈ R# ∩ R†`, `a` is an EP element if and only if `drazinInverse a * a` is a star
projection (Mosić, 2018). -/
theorem isEP_iff_isStarProjection_drazinInverse_mul {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsEP a ↔ IsStarProjection (drazinInverse a * a) := by
  refine ⟨fun hep ↦ ?_, fun hproj ↦ ?_⟩
  · rw [hep.2.2]
    exact (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse
      hm).isOneFourInverse.isStarProjection_mul
  · have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
    have hspan_left :
        Submodule.span R ({drazinInverse a * a} : Set R) =
          Submodule.span R ({moorePenroseInverse a * a} : Set R) := by
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        refine ⟨drazinInverse a * a, ?_⟩
        calc (drazinInverse a * a) • (moorePenroseInverse a * a)
            = (drazinInverse a * a) * (moorePenroseInverse a * a) := smul_eq_mul _ _
          _ = drazinInverse a * (a * moorePenroseInverse a * a) := by simp only [mul_assoc]
          _ = drazinInverse a * a := by rw [hmp.1]
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        refine ⟨moorePenroseInverse a * a, ?_⟩
        calc (moorePenroseInverse a * a) • (drazinInverse a * a)
            = (moorePenroseInverse a * a) * (drazinInverse a * a) := smul_eq_mul _ _
          _ = moorePenroseInverse a * (a * drazinInverse a * a) := by simp only [mul_assoc]
          _ = moorePenroseInverse a * a := by rw [IsGroupInvertible.mul_drazinInverse_mul hg]
    have hleft_eq : drazinInverse a * a = moorePenroseInverse a * a :=
      eq_of_isStarProjection_of_span_left_eq hproj hmp.isOneFourInverse.isStarProjection_mul
        hspan_left
    have hproj' : IsStarProjection (a * drazinInverse a) := by
      rwa [IsGroupInvertible.mul_drazinInverse_eq hg]
    have hspan_right :
        Submodule.span Rᵐᵒᵖ ({a * drazinInverse a} : Set R) =
          Submodule.span Rᵐᵒᵖ ({a * moorePenroseInverse a} : Set R) := by
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        refine ⟨MulOpposite.op (a * drazinInverse a), ?_⟩
        calc MulOpposite.op (a * drazinInverse a) • (a * moorePenroseInverse a)
            = (a * moorePenroseInverse a) * (a * drazinInverse a) := rfl
          _ = (a * moorePenroseInverse a * a) * drazinInverse a := by simp only [mul_assoc]
          _ = a * drazinInverse a := by rw [hmp.1]
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        refine ⟨MulOpposite.op (a * moorePenroseInverse a), ?_⟩
        calc MulOpposite.op (a * moorePenroseInverse a) • (a * drazinInverse a)
            = (a * drazinInverse a) * (a * moorePenroseInverse a) := rfl
          _ = (a * drazinInverse a * a) * moorePenroseInverse a := by simp only [mul_assoc]
          _ = a * moorePenroseInverse a := by rw [IsGroupInvertible.mul_drazinInverse_mul hg]
    have hright_eq : a * drazinInverse a = a * moorePenroseInverse a :=
      eq_of_isStarProjection_of_span_right_eq hproj' hmp.isOneThreeInverse.isStarProjection_mul
        hspan_right
    refine ⟨hg, hm, ?_⟩
    calc drazinInverse a = (drazinInverse a * a) * drazinInverse a :=
          (IsGroupInvertible.drazinInverse_mul_drazinInverse hg).symm
      _ = (moorePenroseInverse a * a) * drazinInverse a := by rw [hleft_eq]
      _ = moorePenroseInverse a * (a * drazinInverse a) := mul_assoc _ _ _
      _ = moorePenroseInverse a * (a * moorePenroseInverse a) := by rw [hright_eq]
      _ = moorePenroseInverse a := by rw [← mul_assoc, hmp.2.1]

/-- For `a ∈ R# ∩ R†`, `a` is an EP element (`IsEPElem`) if and only if `drazinInverse a * a` is a
star projection (Mosić, 2018). -/
theorem isEPElem_iff_isStarProjection_drazinInverse_mul {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsEPElem a ↔ IsStarProjection (drazinInverse a * a) :=
  isEP_iff_isStarProjection_drazinInverse_mul hg hm

/-- For `a ∈ R# ∩ R†`, `a` is an EP element if and only if `a# = a# * a * a†` (Mosić, 2018). -/
theorem isEP_iff_drazinInverse_eq_drazinInverse_mul_moorePenroseInverse {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsEP a ↔ drazinInverse a = drazinInverse a * a * moorePenroseInverse a := by
  refine ⟨fun hep ↦ ?_, fun heq ↦ ?_⟩
  · rw [← hep.2.2, IsGroupInvertible.drazinInverse_mul_drazinInverse hg]
  · have hprod : drazinInverse a * a = a * moorePenroseInverse a := by
      calc drazinInverse a * a = a * drazinInverse a :=
            (IsGroupInvertible.mul_drazinInverse_eq hg).symm
        _ = a * (drazinInverse a * a * moorePenroseInverse a) := by rw [← heq]
        _ = (a * drazinInverse a * a) * moorePenroseInverse a := by simp only [mul_assoc]
        _ = a * moorePenroseInverse a := by rw [IsGroupInvertible.mul_drazinInverse_mul hg]
    exact (isEP_iff_isStarProjection_drazinInverse_mul hg hm).mpr
      (hprod ▸ (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse
        hm).isOneThreeInverse.isStarProjection_mul)

/-- For `a ∈ R# ∩ R†`, `a` is an EP element (`IsEPElem`) if and only if `a# = a# * a * a†`
(Mosić, 2018). -/
theorem isEPElem_iff_drazinInverse_eq_drazinInverse_mul_moorePenroseInverse {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsEPElem a ↔ drazinInverse a = drazinInverse a * a * moorePenroseInverse a :=
  isEP_iff_drazinInverse_eq_drazinInverse_mul_moorePenroseInverse hg hm

/-- Characterization of EP elements via `a = a† * a ^ 2`. -/
theorem isEP_iff_eq_moorePenroseInverse_mul_sq {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsEP a ↔ a = moorePenroseInverse a * a ^ 2 := by
  refine ⟨fun hep ↦ ?_, fun ha ↦ ?_⟩
  · rw [← hep.2.2, IsGroupInvertible.drazinInverse_mul_sq hg]
  · have hprod : drazinInverse a * a = moorePenroseInverse a * a := by
      calc drazinInverse a * a = a * drazinInverse a :=
            (IsGroupInvertible.mul_drazinInverse_eq hg).symm
        _ = (moorePenroseInverse a * a ^ 2) * drazinInverse a :=
            congrArg (· * drazinInverse a) ha
        _ = moorePenroseInverse a * (a ^ 2 * drazinInverse a) := mul_assoc _ _ _
        _ = moorePenroseInverse a * a := by rw [IsGroupInvertible.sq_mul_drazinInverse hg]
    exact (isEP_iff_isStarProjection_drazinInverse_mul hg hm).mpr
      (hprod ▸ (IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse
        hm).isOneFourInverse.isStarProjection_mul)

/-- Characterization of EP elements (`IsEPElem`) via `a = a† * a ^ 2`. -/
theorem isEPElem_iff_eq_moorePenroseInverse_mul_sq {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsEPElem a ↔ a = moorePenroseInverse a * a ^ 2 :=
  isEP_iff_eq_moorePenroseInverse_mul_sq hg hm

/-- When `a ∈ R# ∩ R†`, `a†` satisfies left square-cancellation:
`a† * a† * x = a† * a† * y` implies `a† * x = a† * y` (Zhao–Wei, 2022). -/
theorem moorePenroseInverse_mul_eq_of_sq_mul_eq {a x y : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a)
    (h : moorePenroseInverse a * moorePenroseInverse a * x =
      moorePenroseInverse a * moorePenroseInverse a * y) :
    moorePenroseInverse a * x = moorePenroseInverse a * y := by
  have hd := isGroupInvertible_moorePenroseInverse hg hm
  have h1 := IsGroupInvertible.drazinInverse_mul_sq hd
  have hcongr := congrArg (fun z ↦ drazinInverse (moorePenroseInverse a) * z) h
  have hlhs : drazinInverse (moorePenroseInverse a) *
      (moorePenroseInverse a * moorePenroseInverse a * x) = moorePenroseInverse a * x := by
    calc drazinInverse (moorePenroseInverse a) *
          (moorePenroseInverse a * moorePenroseInverse a * x)
        = (drazinInverse (moorePenroseInverse a) * moorePenroseInverse a ^ 2) * x := by
          rw [sq]; simp only [mul_assoc]
      _ = moorePenroseInverse a * x := by rw [h1]
  have hrhs : drazinInverse (moorePenroseInverse a) *
      (moorePenroseInverse a * moorePenroseInverse a * y) = moorePenroseInverse a * y := by
    calc drazinInverse (moorePenroseInverse a) *
          (moorePenroseInverse a * moorePenroseInverse a * y)
        = (drazinInverse (moorePenroseInverse a) * moorePenroseInverse a ^ 2) * y := by
          rw [sq]; simp only [mul_assoc]
      _ = moorePenroseInverse a * y := by rw [h1]
  rw [hlhs, hrhs] at hcongr
  exact hcongr

/-- For `a ∈ R# ∩ R†`, if `star a * a† = a† * a†`, then `a` is a partial isometry (`star a = a†`;
Zhao–Wei, 2022). -/
theorem isPartialIsometry_of_star_mul_moorePenroseInverse_eq {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a)
    (h : star a * moorePenroseInverse a = moorePenroseInverse a * moorePenroseInverse a) :
    IsStarPartialIsometry a := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  have h1 : star a * (moorePenroseInverse a * a) =
      moorePenroseInverse a * (moorePenroseInverse a * a) := by
    calc star a * (moorePenroseInverse a * a)
        = (star a * moorePenroseInverse a) * a := (mul_assoc _ _ _).symm
      _ = (moorePenroseInverse a * moorePenroseInverse a) * a := by rw [h]
      _ = moorePenroseInverse a * (moorePenroseInverse a * a) := mul_assoc _ _ _
  have h2 : (moorePenroseInverse a * a) * a =
      (moorePenroseInverse a * a) * star (moorePenroseInverse a) := by
    have hst := congrArg star h1
    simp only [star_mul, star_star] at hst
    rw [← star_mul (moorePenroseInverse a) a, hmp.2.2.2] at hst
    exact hst
  have h3 : a * a = a * star (moorePenroseInverse a) := by
    calc a * a = (a * (moorePenroseInverse a * a)) * a := by rw [← mul_assoc, hmp.1]
      _ = a * ((moorePenroseInverse a * a) * a) := mul_assoc _ _ _
      _ = a * ((moorePenroseInverse a * a) * star (moorePenroseInverse a)) := by rw [h2]
      _ = (a * moorePenroseInverse a * a) * star (moorePenroseInverse a) := by simp only [mul_assoc]
      _ = a * star (moorePenroseInverse a) := by rw [hmp.1]
  have h4 : a = (a * drazinInverse a) * star (moorePenroseInverse a) := by
    calc a = drazinInverse a * a ^ 2 := (IsGroupInvertible.drazinInverse_mul_sq hg).symm
      _ = drazinInverse a * (a * a) := by rw [sq]
      _ = drazinInverse a * (a * star (moorePenroseInverse a)) := by rw [h3]
      _ = (drazinInverse a * a) * star (moorePenroseInverse a) := (mul_assoc _ _ _).symm
      _ = (a * drazinInverse a) * star (moorePenroseInverse a) := by
          rw [IsGroupInvertible.mul_drazinInverse_eq hg]
  have h5 : star a = moorePenroseInverse a * star (a * drazinInverse a) := by
    simpa only [star_mul, star_star] using congrArg star h4
  rw [hm.isPartialIsometry_iff_star_eq, h5]
  exact moorePenroseInverse_mul_star_mul_drazinInverse hg hm

/-- For `a ∈ R# ∩ R†`, `a` is an SEP element if and only if `a† = a* * a† * a` (Mosić, 2018). -/
theorem isSEPElem_iff_moorePenroseInverse_eq_star_mul_moorePenroseInverse_mul {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔ moorePenroseInverse a = star a * moorePenroseInverse a * a := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  refine ⟨fun hsep ↦ ?_, fun heq ↦ ?_⟩
  · rw [hsep.star_eq_moorePenroseInverse, mul_assoc]
    calc moorePenroseInverse a
        = moorePenroseInverse a * (a * moorePenroseInverse a) := by rw [← mul_assoc, hmp.2.1]
      _ = moorePenroseInverse a * (a * drazinInverse a) := by rw [hsep.2.2.2]
      _ = moorePenroseInverse a * (drazinInverse a * a) := by
          rw [IsGroupInvertible.mul_drazinInverse_eq hg]
      _ = moorePenroseInverse a * (moorePenroseInverse a * a) := by rw [← hsep.2.2.2]
  · have hpi_eq :
        star a * moorePenroseInverse a = moorePenroseInverse a * moorePenroseInverse a := by
      calc star a * moorePenroseInverse a
          = star a * (moorePenroseInverse a * a * moorePenroseInverse a) := by rw [hmp.2.1]
        _ = (star a * moorePenroseInverse a * a) * moorePenroseInverse a := by simp only [mul_assoc]
        _ = moorePenroseInverse a * moorePenroseInverse a := by rw [← heq]
    have hpi : IsStarPartialIsometry a :=
      isPartialIsometry_of_star_mul_moorePenroseInverse_eq hg hm hpi_eq
    have hsa : star a = moorePenroseInverse a :=
      hm.isPartialIsometry_iff_star_eq.mp hpi
    have hda : moorePenroseInverse a = moorePenroseInverse a * (moorePenroseInverse a * a) := by
      simpa only [hsa, mul_assoc] using heq
    have hcomm :
        a * moorePenroseInverse a = (moorePenroseInverse a * a) * (a * moorePenroseInverse a) := by
      have h1 : a * moorePenroseInverse a =
          (a * moorePenroseInverse a) * (moorePenroseInverse a * a) := by
        calc a * moorePenroseInverse a
            = a * (moorePenroseInverse a * (moorePenroseInverse a * a)) :=
              congrArg (a * ·) hda
          _ = (a * moorePenroseInverse a) * (moorePenroseInverse a * a) := by
              simp only [mul_assoc]
      have hst := congrArg star h1
      simp only [star_mul] at hst
      rw [← star_mul a (moorePenroseInverse a), ← star_mul (moorePenroseInverse a) a,
        hmp.2.2.1, hmp.2.2.2] at hst
      exact hst
    have hep : IsEP a := by
      refine (isEP_iff_eq_moorePenroseInverse_mul_sq hg hm).mpr ?_
      calc a = (a * moorePenroseInverse a) * a := hmp.1.symm
        _ = ((moorePenroseInverse a * a) * (a * moorePenroseInverse a)) * a :=
            congrArg (· * a) hcomm
        _ = (moorePenroseInverse a * a) * (a * moorePenroseInverse a * a) := by
            simp only [mul_assoc]
        _ = moorePenroseInverse a * a ^ 2 := by rw [hmp.1, sq, mul_assoc]
    exact isSEPElem_iff_isEP_and_isPartialIsometry.mpr ⟨hep, hpi⟩

/-- For `a ∈ R# ∩ R†`, `a` is an SEP element if and only if `a * (a#)* * a† = a† * a ^ 2`
(Zhang–Wang–Chen–Wei, 2022). -/
theorem isSEPElem_iff_mul_star_drazinInverse_mul_moorePenroseInverse_eq {a : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) :
    IsSEPElem a ↔
      a * star (drazinInverse a) * moorePenroseInverse a = moorePenroseInverse a * a ^ 2 := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  refine ⟨fun hsep ↦ ?_, fun heq ↦ ?_⟩
  · rw [← hsep.star_eq_drazinInverse, star_star, hsep.2.2.2, ← sq,
      IsGroupInvertible.sq_mul_drazinInverse hg,
      IsGroupInvertible.drazinInverse_mul_sq hg]
  · set e := a * star (drazinInverse a) * moorePenroseInverse a * drazinInverse a
    have he_eq : e = moorePenroseInverse a * a := by
      calc e = (a * star (drazinInverse a) * moorePenroseInverse a) * drazinInverse a := rfl
        _ = (moorePenroseInverse a * a ^ 2) * drazinInverse a := by rw [heq]
        _ = moorePenroseInverse a * (a ^ 2 * drazinInverse a) := mul_assoc _ _ _
        _ = moorePenroseInverse a * a := by rw [IsGroupInvertible.sq_mul_drazinInverse hg]
    have he_proj : IsStarProjection e := by
      rw [he_eq]
      exact hmp.isOneFourInverse.isStarProjection_mul
    have he_exp :
        a * star (drazinInverse a) * moorePenroseInverse a * drazinInverse a =
          (star (drazinInverse a) * star (moorePenroseInverse a) * drazinInverse a * star a) *
            (a * star (drazinInverse a) * moorePenroseInverse a * drazinInverse a) := by
      calc e = e * e := he_proj.isIdempotentElem.eq.symm
        _ = star e * e := by rw [he_proj.isSelfAdjoint.star_eq]
        _ = (star (drazinInverse a) * star (moorePenroseInverse a) * drazinInverse a * star a) *
              (a * star (drazinInverse a) * moorePenroseInverse a * drazinInverse a) := by
            simp only [e, star_mul, star_star, mul_assoc]
    have ha_eq : a =
        star (drazinInverse a) * star (moorePenroseInverse a) * drazinInverse a * star a * a := by
      have hm_r := congrArg (fun z ↦ z * (a ^ 2 * star a * moorePenroseInverse a * a)) he_exp
      have hst_mp : (moorePenroseInverse a * a) * star a = star a := by
        have hst := congrArg star hmp.1
        rw [star_mul, star_mul, ← mul_assoc, ← star_mul, hmp.2.2.2] at hst
        exact hst
      have hlhs :
          (a * star (drazinInverse a) * moorePenroseInverse a * drazinInverse a) *
            (a ^ 2 * star a * moorePenroseInverse a * a) = a := by
        calc (a * star (drazinInverse a) * moorePenroseInverse a * drazinInverse a) *
              (a ^ 2 * star a * moorePenroseInverse a * a)
            = a * star (drazinInverse a) * moorePenroseInverse a *
                (drazinInverse a * a ^ 2) * star a * moorePenroseInverse a * a := by
              simp only [mul_assoc]
          _ = a * star (drazinInverse a) * (moorePenroseInverse a * a * star a) *
                moorePenroseInverse a * a := by
              rw [IsGroupInvertible.drazinInverse_mul_sq hg]; simp only [mul_assoc]
          _ = a * (star (drazinInverse a) * star a) * moorePenroseInverse a * a := by
              rw [hst_mp]; simp only [mul_assoc]
          _ = a * (star (a * drazinInverse a) * moorePenroseInverse a) * a := by
              rw [← star_mul]; simp only [mul_assoc]
          _ = a * moorePenroseInverse a * a := by
              rw [star_mul_drazinInverse_mul_moorePenroseInverse hg hm]
          _ = a := hmp.1
      have hrhs :
          (star (drazinInverse a) * star (moorePenroseInverse a) * drazinInverse a * star a) *
            (a * star (drazinInverse a) * moorePenroseInverse a * drazinInverse a) *
            (a ^ 2 * star a * moorePenroseInverse a * a) =
            star (drazinInverse a) * star (moorePenroseInverse a) *
              drazinInverse a * star a * a := by
        calc (star (drazinInverse a) * star (moorePenroseInverse a) * drazinInverse a * star a) *
              (a * star (drazinInverse a) * moorePenroseInverse a * drazinInverse a) *
              (a ^ 2 * star a * moorePenroseInverse a * a)
            = (star (drazinInverse a) * star (moorePenroseInverse a) * drazinInverse a * star a) *
                ((a * star (drazinInverse a) * moorePenroseInverse a * drazinInverse a) *
                  (a ^ 2 * star a * moorePenroseInverse a * a)) := by simp only [mul_assoc]
          _ = star (drazinInverse a) * star (moorePenroseInverse a) *
                drazinInverse a * star a * a := by rw [hlhs]
      rw [hlhs, hrhs] at hm_r
      exact hm_r
    have ha_ep_eq : a = moorePenroseInverse a * a ^ 2 := by
      have hmid : (moorePenroseInverse a * a) * star (drazinInverse a) = star (drazinInverse a) :=
        moorePenroseInverse_mul_mul_star_drazinInverse hg hm
      calc a = star (drazinInverse a) * star (moorePenroseInverse a) *
                drazinInverse a * star a * a := ha_eq
        _ = ((moorePenroseInverse a * a) * star (drazinInverse a)) * star (moorePenroseInverse a) *
              drazinInverse a * star a * a := by rw [hmid]
        _ = moorePenroseInverse a *
              (a * (star (drazinInverse a) * star (moorePenroseInverse a) *
                drazinInverse a * star a * a)) := by simp only [mul_assoc]
        _ = moorePenroseInverse a * (a * a) := by rw [← ha_eq]
        _ = moorePenroseInverse a * a ^ 2 := by rw [sq]
    have hep : IsEP a := (isEP_iff_eq_moorePenroseInverse_mul_sq hg hm).mpr ha_ep_eq
    have hdag_star : star (moorePenroseInverse a) =
        star (drazinInverse a) * star (moorePenroseInverse a) * drazinInverse a := by
      have h1 : (a * moorePenroseInverse a) * star (moorePenroseInverse a) =
          star (moorePenroseInverse a) := by
        have hst := congrArg star hmp.2.1
        simp only [star_mul] at hst
        rw [← mul_assoc, ← star_mul a (moorePenroseInverse a), hmp.2.2.1] at hst
        exact hst
      have h2 : star a * star (moorePenroseInverse a) = moorePenroseInverse a * a := by
        rw [← star_mul, hmp.2.2.2]
      calc star (moorePenroseInverse a)
          = (a * moorePenroseInverse a) * star (moorePenroseInverse a) := h1.symm
        _ = ((star (drazinInverse a) * star (moorePenroseInverse a) * drazinInverse a *
              star a * a) * moorePenroseInverse a) * star (moorePenroseInverse a) := by
            rw [← ha_eq]
        _ = star (drazinInverse a) * star (moorePenroseInverse a) * drazinInverse a *
              (star a * (a * moorePenroseInverse a * star (moorePenroseInverse a))) := by
            simp only [mul_assoc]
        _ = star (drazinInverse a) * star (moorePenroseInverse a) * drazinInverse a *
              (moorePenroseInverse a * a) := by rw [h1, h2]
        _ = star (drazinInverse a) * star (moorePenroseInverse a) *
              (drazinInverse a * (moorePenroseInverse a * a)) := by simp only [mul_assoc]
        _ = star (drazinInverse a) * star (moorePenroseInverse a) * drazinInverse a := by
            rw [drazinInverse_mul_moorePenroseInverse_mul hg hm]
    have hdag_star_a : star (moorePenroseInverse a) * a =
        star (drazinInverse a) * star (moorePenroseInverse a) := by
      have h3s : star (moorePenroseInverse a) * (moorePenroseInverse a * a) =
          star (moorePenroseInverse a) := by
        have hst := congrArg star hmp.2.1
        rw [star_mul, hmp.2.2.2] at hst
        exact hst
      calc star (moorePenroseInverse a) * a
          = (star (drazinInverse a) * star (moorePenroseInverse a) * drazinInverse a) * a := by
            rw [← hdag_star]
        _ = star (drazinInverse a) * (star (moorePenroseInverse a) * (drazinInverse a * a)) := by
            simp only [mul_assoc]
        _ = star (drazinInverse a) *
              (star (moorePenroseInverse a) * (moorePenroseInverse a * a)) := by
            rw [hep.2.2]
        _ = star (drazinInverse a) * star (moorePenroseInverse a) := by rw [h3s]
    have hpi_eq :
        star a * moorePenroseInverse a = moorePenroseInverse a * moorePenroseInverse a := by
      have hst := congrArg star hdag_star_a
      simpa only [star_mul, star_star, hep.2.2] using hst
    exact isSEPElem_iff_isEP_and_isPartialIsometry.mpr
      ⟨hep, isPartialIsometry_of_star_mul_moorePenroseInverse_eq hg hm hpi_eq⟩

end TextbookCharacterizations

section Witnesses

/-- Orthogonal rank-`1` projection `diag(1, 0)` over `ℚ`. -/
@[expose] def projMatQ : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Scaled diagonal matrix `diag(2, 0)` over `ℚ` (EP but not a partial isometry). -/
@[expose] def twoProjMatQ : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0

/-- Nilpotent matrix unit `e₁₂` over `ℤ` (partial isometry but not group invertible). -/
@[expose] def nilpPiMatZ : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Rank-`1` skew idempotent `[[1, 1], [0, 0]]` over `ℚ` (in `R# ∩ R†`, neither EP nor partial
isometry). -/
@[expose] def skewIdemMatQ : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Column-unit matrix `[[3/5, 0], [4/5, 0]]` over `ℚ` (in `R# ∩ R†` and a partial isometry,
not EP). -/
@[expose] def piNotEpMatQ : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 3 / 5 else 4 / 5) else 0

/-- Nilpotent matrix `[[0, 0], [2, 0]]` over `ZMod 5`. -/
@[expose] def zmod5NilpMat : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 2 else 0

/-- Positive non-unit witness on `Matrix (Fin 2) (Fin 2) ℚ`: `diag(1, 0)` is SEP. -/
theorem isSEPElem_projMatQ : IsSEPElem projMatQ ∧ ¬ IsUnit projMatQ := by
  have hsq : projMatQ * projMatQ = projMatQ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [projMatQ, Matrix.mul_apply]
  have hsa : star projMatQ = projMatQ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [projMatQ]
  have hpi : IsStarPartialIsometry projMatQ :=
    IsStarProjection.isStarPartialIsometry ⟨hsq, hsa⟩
  have hd_of : IsDrazinInverseOf projMatQ projMatQ 1 :=
    ⟨Commute.refl projMatQ, by rw [hsq, hsq], by rw [pow_one, hsq, hsq]⟩
  have hep : IsEP projMatQ := by
    refine ⟨⟨projMatQ, hd_of⟩, ?_, ?_⟩
    · exact (isPartialIsometry_iff_isMoorePenroseInvertible_and_star_eq.mp hpi).1
    · have hm : star projMatQ = moorePenroseInverse projMatQ :=
        (isPartialIsometry_iff_isMoorePenroseInvertible_and_star_eq.mp hpi).2
      rw [← hd_of.eq_drazinInverse, ← hm, hsa]
  have hnot_unit : ¬ IsUnit projMatQ := by
    rintro ⟨u, hu⟩
    have h1 := congrArg (fun M ↦ (M * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℚ)) 1 1) hu
    simp only [Units.mul_inv] at h1
    have hmul : (projMatQ * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℚ)) 1 1 = 0 := by
      simp [projMatQ, Matrix.mul_apply]
    rw [hmul] at h1
    norm_num at h1
  exact ⟨isSEPElem_iff_isEP_and_isPartialIsometry.mpr ⟨hep, hpi⟩, hnot_unit⟩

/-- Separation witness: `diag(2, 0)` over `ℚ` is EP without being a partial isometry
(hence not SEP). -/
theorem isEP_not_isSEPElem_twoProjMatQ :
    IsEP twoProjMatQ ∧ ¬ IsStarPartialIsometry twoProjMatQ ∧ ¬ IsSEPElem twoProjMatQ := by
  let inv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 / 2 else 0
  have hcomm : twoProjMatQ * inv = inv * twoProjMatQ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoProjMatQ, inv, Matrix.mul_apply]
  have h1 : twoProjMatQ * inv * twoProjMatQ = twoProjMatQ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoProjMatQ, inv, Matrix.mul_apply]
  have h2 : inv * twoProjMatQ * inv = inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoProjMatQ, inv, Matrix.mul_apply]
  have h3 : star (twoProjMatQ * inv) = twoProjMatQ * inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoProjMatQ, inv, Matrix.mul_apply]
  have h4 : star (inv * twoProjMatQ) = inv * twoProjMatQ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoProjMatQ, inv, Matrix.mul_apply]
  have hd : IsDrazinInverseOf twoProjMatQ inv 1 := ⟨hcomm, h2, by simpa only [pow_one] using h1⟩
  have hmp : IsMoorePenroseInverse twoProjMatQ inv :=
    isMoorePenroseInverse_iff.mpr ⟨h1, h2, h3, h4⟩
  have hep : IsEP twoProjMatQ :=
    ⟨⟨inv, hd⟩, hmp.isMoorePenroseInvertible,
      hd.eq_drazinInverse.symm.trans hmp.eq_moorePenroseInverse⟩
  have hnot_pi : ¬ IsStarPartialIsometry twoProjMatQ := by
    intro hpi
    have hentry := congrArg (fun M ↦ M 0 0) hpi.mul_star_mul_self
    simp [twoProjMatQ, Matrix.mul_apply] at hentry
    norm_num at hentry
  exact ⟨hep, hnot_pi, fun h ↦ hnot_pi h.isPartialIsometry⟩

/-- Separation witness (`IsEPElem` alias): `diag(2, 0)` over `ℚ` is EP without being a partial
isometry (hence not SEP). -/
theorem isEPElem_not_isSEPElem_twoProjMatQ :
    IsEPElem twoProjMatQ ∧ ¬ IsStarPartialIsometry twoProjMatQ ∧ ¬ IsSEPElem twoProjMatQ :=
  isEP_not_isSEPElem_twoProjMatQ

/-- Separation witness: `e₁₂` over `ℤ` is a partial isometry that is not group invertible
(hence neither EP nor SEP). -/
theorem isPartialIsometry_not_isGroupInvertible_nilpPiMatZ :
    IsStarPartialIsometry nilpPiMatZ ∧ ¬ IsGroupInvertible nilpPiMatZ ∧
      ¬ IsEP nilpPiMatZ ∧ ¬ IsSEPElem nilpPiMatZ := by
  have hpi : IsStarPartialIsometry nilpPiMatZ := by
    rw [isStarPartialIsometry_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [nilpPiMatZ, Matrix.mul_apply]
  have hsq : nilpPiMatZ ^ 2 = 0 := by
    rw [sq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [nilpPiMatZ, Matrix.mul_apply]
  have hne : nilpPiMatZ ≠ 0 := by
    intro h
    have h01 := congrArg (fun M ↦ M 0 1) h
    simp [nilpPiMatZ] at h01
  have hnot_grp : ¬ IsGroupInvertible nilpPiMatZ := by
    rintro ⟨x, hx⟩
    have h1 := hx.mul_pow_succ_eq_pow le_rfl
    rw [pow_one] at h1
    change x * nilpPiMatZ ^ 2 = nilpPiMatZ at h1
    rw [hsq, mul_zero] at h1
    exact hne h1.symm
  exact ⟨hpi, hnot_grp, fun h ↦ hnot_grp h.1, fun h ↦ hnot_grp h.1⟩

/-- Separation witness: `[[3/5, 0], [4/5, 0]]` over `ℚ` lies in `R# ∩ R†` and is a partial
isometry, yet is neither EP nor SEP. -/
theorem isPartialIsometry_and_isGroupInvertible_not_isEP_piNotEpMatQ :
    IsGroupInvertible piNotEpMatQ ∧ IsMoorePenroseInvertible piNotEpMatQ ∧
      IsStarPartialIsometry piNotEpMatQ ∧ ¬ IsEP piNotEpMatQ ∧ ¬ IsSEPElem piNotEpMatQ := by
  have hpi : IsStarPartialIsometry piNotEpMatQ := by
    rw [isStarPartialIsometry_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [piNotEpMatQ, Matrix.mul_apply] <;> norm_num
  have hmp : IsMoorePenroseInvertible piNotEpMatQ :=
    (isPartialIsometry_iff_isMoorePenroseInvertible_and_star_eq.mp hpi).1
  let g : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 5 / 3 else 20 / 9) else 0
  have hcomm : piNotEpMatQ * g = g * piNotEpMatQ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [piNotEpMatQ, g, Matrix.mul_apply]; norm_num
  have hg1 : piNotEpMatQ * g * piNotEpMatQ = piNotEpMatQ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [piNotEpMatQ, g, Matrix.mul_apply]; norm_num
  have hg2 : g * piNotEpMatQ * g = g := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [piNotEpMatQ, g, Matrix.mul_apply]; norm_num
  have hd : IsDrazinInverseOf piNotEpMatQ g 1 := ⟨hcomm, hg2, by simpa only [pow_one] using hg1⟩
  have hg : IsGroupInvertible piNotEpMatQ := ⟨g, hd⟩
  have hnot_ep : ¬ IsEP piNotEpMatQ := by
    intro hep
    have heq := hep.2.2
    rw [← hd.eq_drazinInverse,
      ← (isPartialIsometry_iff_isMoorePenroseInvertible_and_star_eq.mp hpi).2] at heq
    have h01 := congrArg (fun M ↦ M 0 1) heq
    simp [g, piNotEpMatQ] at h01
    norm_num at h01
  exact ⟨hg, hmp, hpi, hnot_ep, fun h ↦ hnot_ep h.isEP⟩

/-- Separation witness (`IsEPElem` alias): `[[3/5, 0], [4/5, 0]]` over `ℚ` lies in `R# ∩ R†`
and is a partial isometry, yet is neither EP nor SEP. -/
theorem isPartialIsometry_and_isGroupInvertible_not_isEPElem_piNotEpMatQ :
    IsGroupInvertible piNotEpMatQ ∧ IsMoorePenroseInvertible piNotEpMatQ ∧
      IsStarPartialIsometry piNotEpMatQ ∧ ¬ IsEPElem piNotEpMatQ ∧ ¬ IsSEPElem piNotEpMatQ :=
  isPartialIsometry_and_isGroupInvertible_not_isEP_piNotEpMatQ

/-- Separation witness in `R# ∩ R†` that is neither EP nor a partial isometry
(`[[1, 1], [0, 0]]` over `ℚ`). -/
theorem isGroupInvertible_and_isMoorePenrose_neither_ep_nor_pi :
    IsGroupInvertible skewIdemMatQ ∧ IsMoorePenroseInvertible skewIdemMatQ ∧
      ¬ IsEP skewIdemMatQ ∧ ¬ IsStarPartialIsometry skewIdemMatQ ∧
      ¬ IsSEPElem skewIdemMatQ := by
  have hsq : skewIdemMatQ * skewIdemMatQ = skewIdemMatQ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [skewIdemMatQ, Matrix.mul_apply]
  have hd : IsDrazinInverseOf skewIdemMatQ skewIdemMatQ 1 :=
    ⟨Commute.refl _, by rw [hsq, hsq], by rw [pow_one, hsq, hsq]⟩
  let mp : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if j = 0 then 1 / 2 else 0
  have h1 : skewIdemMatQ * mp * skewIdemMatQ = skewIdemMatQ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [skewIdemMatQ, mp, Matrix.mul_apply]
  have h2 : mp * skewIdemMatQ * mp = mp := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [skewIdemMatQ, mp, Matrix.mul_apply]
  have h3 : star (skewIdemMatQ * mp) = skewIdemMatQ * mp := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [skewIdemMatQ, mp, Matrix.mul_apply]
  have h4 : star (mp * skewIdemMatQ) = mp * skewIdemMatQ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [skewIdemMatQ, mp, Matrix.mul_apply]
  have hmp : IsMoorePenroseInverse skewIdemMatQ mp :=
    isMoorePenroseInverse_iff.mpr ⟨h1, h2, h3, h4⟩
  have hnot_ep : ¬ IsEP skewIdemMatQ := by
    intro hep
    have heq := hep.2.2
    rw [← hd.eq_drazinInverse, ← hmp.eq_moorePenroseInverse] at heq
    have h01 := congrArg (fun M ↦ M 0 1) heq
    simp [skewIdemMatQ, mp] at h01
  have hnot_pi : ¬ IsStarPartialIsometry skewIdemMatQ := by
    intro hpi
    have h01 := congrArg (fun M ↦ M 0 1) hpi.mul_star_mul_self
    simp [skewIdemMatQ, Matrix.mul_apply] at h01
  exact ⟨⟨skewIdemMatQ, hd⟩, hmp.isMoorePenroseInvertible, hnot_ep, hnot_pi,
    fun h ↦ hnot_ep h.isEP⟩

/-- Sharpness witness for `isPartialIsometry_of_star_mul_moorePenroseInverse_eq`: over
`M₂(ℤ/5ℤ)` with transpose involution, `[[0, 0], [2, 0]]` is Moore–Penrose invertible and
satisfies `star a * a† = a† * a† = 0`, yet is not a partial isometry (since it is not group
invertible). -/
theorem isMoorePenroseInvertible_zmod5NilpMat_not_isPartialIsometry :
    let _ : StarRing (ZMod 5) := starRingOfComm
    IsMoorePenroseInvertible zmod5NilpMat ∧
      star zmod5NilpMat * moorePenroseInverse zmod5NilpMat =
        moorePenroseInverse zmod5NilpMat * moorePenroseInverse zmod5NilpMat ∧
      ¬ IsStarPartialIsometry zmod5NilpMat := by
  let _ : StarRing (ZMod 5) := starRingOfComm
  let b : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 3 else 0
  have h1 : zmod5NilpMat * b * zmod5NilpMat = zmod5NilpMat := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h2 : b * zmod5NilpMat * b = b := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h3 : star (zmod5NilpMat * b) = zmod5NilpMat * b := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h4 : star (b * zmod5NilpMat) = b * zmod5NilpMat := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hmp : IsMoorePenroseInverse zmod5NilpMat b := isMoorePenroseInverse_iff.mpr ⟨h1, h2, h3, h4⟩
  have hdag : moorePenroseInverse zmod5NilpMat = b := hmp.eq_moorePenroseInverse.symm
  have heq : star zmod5NilpMat * moorePenroseInverse zmod5NilpMat =
      moorePenroseInverse zmod5NilpMat * moorePenroseInverse zmod5NilpMat := by
    rw [hdag]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hnot_pi : ¬ IsStarPartialIsometry zmod5NilpMat := by
    intro hpi
    have h0 := congrArg (fun M ↦ M 1 0) hpi.mul_star_mul_self
    revert h0; decide
  exact ⟨hmp.isMoorePenroseInvertible, heq, hnot_pi⟩

end Witnesses

end StarRing
