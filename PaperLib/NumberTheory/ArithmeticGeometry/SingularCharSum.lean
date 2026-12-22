module

public import PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.Varieties
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Subschemes, Singular Dimension, and Homogeneous Character-Sum Ratios

This module develops scheme-theoretic carriers, singular-dimension invariants, homogeneous
rational ratios on projective space, and unconditional base-case evaluations and sharpness
witnesses for multiplicative character sums over projective schemes over finite fields:

1. **Projective closed and intersection subschemes (`MvPolynomial`, `HomogeneousIdeal`)**:
   given homogeneous polynomials `G : Fin r → MvPolynomial (Fin (N + 1)) R` of degrees
   `a : Fin r → ℕ`,
   `MvPolynomial.homogeneousSpanIdeal hG` and `MvPolynomial.projectiveClosedSubscheme hG` construct
   `Proj (R[X_0, …, X_N] ⧸ (G_0, …, G_{r-1}))` as a proper quasi-compact scheme over `Spec R`;
   intersecting with two homogeneous forms `H` (degree `d`) and `Z` (degree `e`) yields
   `MvPolynomial.homogeneousIntersectionIdeal hG hH hZ` and
   `MvPolynomial.projectiveIntersectionSubscheme hG hH hZ`. Standard dehomogenized chart open
   covers (`HomogeneousIdeal.chartOpenCover`) reduce pure-dimensionality and singular-locus Krull
   dimension to the affine coordinate quotients `R[Y_0, …, Y_{N-1}] ⧸ I|_{X_j = 1}`.
2. **Singular locus and singular Krull dimension (`AlgebraicGeometry.Scheme`)**:
   reusing `PaperLib.AlgebraicGeometry.Scheme.nonRegularLocus` from
   `PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.Varieties` (the set of points with
   non-regular local ring), `AlgebraicGeometry.Scheme.singularDim W : ℤ` sends `⊥` to `-1` and
   `((k : ℕ) : ℕ∞)` to `(k : ℤ)`, guarded by finiteness of
   `topologicalKrullDim ↥(PaperLib.AlgebraicGeometry.Scheme.nonRegularLocus W)` for quasi-compact
   schemes locally of finite type over a field (`topologicalKrullDim_singularLocus_ne_top`).
3. **Ambient projective space (`r = 0`) regularity and pure dimension**:
   for `r = 0`, `MvPolynomial.projectiveClosedSubscheme` is unconditionally `Nonempty` (over any
   nontrivial commutative ring), `IsRegular` and hence `IsCohenMacaulay` (over any regular ring),
   and `TauCeti.IsPureDimensional N` (over any field).
4. **Open projective complement and homogeneous rational ratios (`MvPolynomial`)**:
   `MvPolynomial.projectiveOpenComplSet F G H Z` and `MvPolynomial.projHomogeneousRatio H Z d e`
   with full representative-independence theorems `mem_projectiveOpenComplSet_mk_iff` and
   `projHomogeneousRatio_mk`.
5. **Base-case evaluations and sharpness witnesses**:
   exact evaluation `q * χ(-1)` (norm `q > 0`) and unconditional Rojas-León inequality on `ℙ²_F`
   for the smooth conic `X_1 X_2 - X_0^2` and secant `X_0`; failure of the `q^{3/2}` bound at
   `χ = 1` on `GaloisField 3 16`; and failure of the smooth (`δ = -1`) bound on the scheme-theoretic
   double-point intersection `V(X_1^2, X_0) ⊆ ℙ²_F` (`singularDim = 0`) with complexified
   `quadraticChar F` on `GaloisField 3 16`.

## Main declarations

* `HomogeneousIdeal.chartOpenCover`, `HomogeneousIdeal.isPureDimensional_proj_iff`,
  `HomogeneousIdeal.topologicalKrullDim_singularLocus_proj_eq_iSup`,
  `HomogeneousIdeal.topologicalKrullDim_singularLocus_proj_ne_top`.
* `MvPolynomial.homogeneousSpanIdeal`, `MvPolynomial.projectiveClosedSubscheme`,
  `MvPolynomial.homogeneousIntersectionIdeal`, `MvPolynomial.projectiveIntersectionSubscheme`,
  `MvPolynomial.instNonemptyProjectiveClosedSubschemeZero`,
  `MvPolynomial.instIsRegularProjectiveClosedSubschemeZero`,
  `MvPolynomial.isCohenMacaulay_projectiveClosedSubscheme_zero`,
  `MvPolynomial.isPureDimensional_projectiveClosedSubscheme_zero`.
* `AlgebraicGeometry.Scheme.singularDim`,
  `AlgebraicGeometry.Scheme.topologicalKrullDim_singularLocus_ne_top`,
  `AlgebraicGeometry.Scheme.neg_one_le_singularDim`,
  `AlgebraicGeometry.Scheme.singularDim_eq_neg_one_iff_singularLocus_eq_empty`,
  `AlgebraicGeometry.Scheme.singularDim_eq_neg_one_iff_isRegular`,
  `AlgebraicGeometry.Scheme.singularDim_eq_natCast_iff` (reusing
  `PaperLib.AlgebraicGeometry.Scheme.nonRegularLocus` from
  `PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.Varieties`).
* `MvPolynomial.projectiveOpenComplSet`, `MvPolynomial.projHomogeneousRatio`,
  `MvPolynomial.mem_projectiveOpenComplSet_mk_iff`, `MvPolynomial.projHomogeneousRatio_mk`.
* `AlgebraicGeometry.sum_projHomogeneousRatio_conic_eq`,
  `AlgebraicGeometry.norm_sum_projHomogeneousRatio_conic_eq_card`,
  `AlgebraicGeometry.rojasLeon_base_case_conic_le`,
  `AlgebraicGeometry.exists_not_rojasLeon_bound_of_trivialChar`,
  `AlgebraicGeometry.exists_not_smooth_rojasLeon_bound_doubleLine`.

## References

* Shamil Asgarli, Chi Hoi Yip, *Mutual position of two smooth quadrics over finite fields*,
  arXiv:2404.06754 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-! ### 1. Homogeneous span ideals, projective subschemes, and standard open covers -/

namespace HomogeneousIdeal

section ChartCover
variable {R : Type u} [CommRing R] {N : ℕ}
  (I : HomogeneousIdeal (homogeneousSubmodule (Fin (N + 1)) R))

/-- `Proj (R[X_0, …, X_N] ⧸ I)` is quasi-compact (`CompactSpace`) over any commutative ring `R`,
since its structure morphism to `Spec (.of R)` is proper and hence quasi-compact. -/
instance instCompactSpaceProjQuotientGrading : CompactSpace (Proj I.quotientGrading) :=
  QuasiCompact.compactSpace_of_compactSpace (Proj I.quotientGrading ↘ Spec (.of R))

/-- Over a Noetherian commutative ring `R`, `Proj (R[X_0, …, X_N] ⧸ I)` is locally Noetherian. -/
instance instIsLocallyNoetherianProjQuotientGrading [IsNoetherianRing R] :
    IsLocallyNoetherian (Proj I.quotientGrading) :=
  LocallyOfFiniteType.isLocallyNoetherian (Proj I.quotientGrading ↘ Spec (.of R))

/-- Standard affine open cover of `Proj (R[X_0, …, X_N] ⧸ I)` indexed by `Fin (N + 1)`, whose `j`-th
chart is `Spec (.of (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X j))))`. -/
noncomputable def chartOpenCover : (Proj I.quotientGrading).AffineOpenCover where
  I₀ := Fin (N + 1)
  X j := .of (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X j)))
  f j := Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X j))
    (I.mk_X_mem_quotientGrading j) one_pos
  idx x := (TopologicalSpace.Opens.mem_iSup.mp
    (I.iSup_basicOpen_eq_top.ge (TopologicalSpace.Opens.mem_top x))).choose
  covers x := by
    change x ∈ (Proj.awayι I.quotientGrading _ _ _).opensRange
    rw [Proj.opensRange_awayι]
    exact (TopologicalSpace.Opens.mem_iSup.mp
      (I.iSup_basicOpen_eq_top.ge (TopologicalSpace.Opens.mem_top x))).choose_spec

end ChartCover

end HomogeneousIdeal

namespace MvPolynomial

section HomogeneousSubschemes
variable {R : Type u} [CommRing R] {N r d e : ℕ} {a : Fin r → ℕ}
  {G : Fin r → MvPolynomial (Fin (N + 1)) R}
  {H Z : MvPolynomial (Fin (N + 1)) R}

/-- The homogeneous ideal `(G_0, …, G_{r-1})` of `R[X_0, …, X_N]` generated by a family `G` of
homogeneous polynomials of degrees `a : Fin r → ℕ`. -/
noncomputable def homogeneousSpanIdeal (hG : ∀ i, (G i).IsHomogeneous (a i)) :
    HomogeneousIdeal (homogeneousSubmodule (Fin (N + 1)) R) where
  toSubmodule := Ideal.span (Set.range G)
  is_homogeneous' := Ideal.homogeneous_span _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨a i, hG i⟩)

/-- Definitional unfolding of `MvPolynomial.homogeneousSpanIdeal`. -/
theorem homogeneousSpanIdeal_def (hG : ∀ i, (G i).IsHomogeneous (a i)) :
    homogeneousSpanIdeal hG =
      ⟨Ideal.span (Set.range G),
        Ideal.homogeneous_span _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨a i, hG i⟩)⟩ := rfl

@[simp, grind =] theorem toIdeal_homogeneousSpanIdeal (hG : ∀ i, (G i).IsHomogeneous (a i)) :
    (homogeneousSpanIdeal hG).toIdeal = Ideal.span (Set.range G) := rfl

@[simp] theorem homogeneousSpanIdeal_zero {a₀ : Fin 0 → ℕ}
    {G₀ : Fin 0 → MvPolynomial (Fin (N + 1)) R} (hG₀ : ∀ i, (G₀ i).IsHomogeneous (a₀ i)) :
    homogeneousSpanIdeal hG₀ = ⊥ := by
  apply HomogeneousIdeal.toIdeal_injective
  simp [Set.range_eq_empty]

/-- Dehomogenizing `homogeneousSpanIdeal hG` at `X_j = 1` yields the ideal generated by the
dehomogenizations `TauCeti.dehomogenize j (G i)`. -/
theorem map_dehomogenize_homogeneousSpanIdeal (hG : ∀ i, (G i).IsHomogeneous (a i))
    (j : Fin (N + 1)) :
    (homogeneousSpanIdeal hG).toIdeal.map (TauCeti.dehomogenize (R := R) j) =
      Ideal.span (Set.range fun i ↦ TauCeti.dehomogenize j (G i)) := by
  rw [toIdeal_homogeneousSpanIdeal, Ideal.map_span, ← Set.range_comp]
  rfl

/-- The closed projective subscheme `Proj (R[X_0, …, X_N] ⧸ (G_0, …, G_{r-1}))` over `Spec (.of R)`
cut out by a family `G` of homogeneous polynomials, automatically inheriting
`.Over (Spec (.of R))`, `IsProper`, and `CompactSpace`. -/
noncomputable abbrev projectiveClosedSubscheme (hG : ∀ i, (G i).IsHomogeneous (a i)) :
    Scheme.{u} :=
  Proj (homogeneousSpanIdeal hG).quotientGrading

/-- Definitional unfolding of `MvPolynomial.projectiveClosedSubscheme`. -/
theorem projectiveClosedSubscheme_def (hG : ∀ i, (G i).IsHomogeneous (a i)) :
    projectiveClosedSubscheme hG = Proj (homogeneousSpanIdeal hG).quotientGrading := rfl

/-- The homogeneous ideal `(G_0, …, G_{r-1}, H, Z)` of `R[X_0, …, X_N]` spanned by `Set.range G`
together with two homogeneous polynomials `H` (degree `d`) and `Z` (degree `e`). -/
noncomputable def homogeneousIntersectionIdeal
    (hG : ∀ i, (G i).IsHomogeneous (a i)) (hH : H.IsHomogeneous d) (hZ : Z.IsHomogeneous e) :
    HomogeneousIdeal (homogeneousSubmodule (Fin (N + 1)) R) where
  toSubmodule := Ideal.span (Set.range G ∪ {H, Z})
  is_homogeneous' := Ideal.homogeneous_span _ _ (by
    rintro _ (⟨i, rfl⟩ | rfl | rfl)
    · exact ⟨a i, hG i⟩
    · exact ⟨d, hH⟩
    · exact ⟨e, hZ⟩)

/-- Definitional unfolding of `MvPolynomial.homogeneousIntersectionIdeal`. -/
theorem homogeneousIntersectionIdeal_def
    (hG : ∀ i, (G i).IsHomogeneous (a i)) (hH : H.IsHomogeneous d) (hZ : Z.IsHomogeneous e) :
    homogeneousIntersectionIdeal hG hH hZ =
      ⟨Ideal.span (Set.range G ∪ {H, Z}), Ideal.homogeneous_span _ _ (by
        rintro _ (⟨i, rfl⟩ | rfl | rfl)
        · exact ⟨a i, hG i⟩
        · exact ⟨d, hH⟩
        · exact ⟨e, hZ⟩)⟩ := rfl

@[simp, grind =] theorem toIdeal_homogeneousIntersectionIdeal
    (hG : ∀ i, (G i).IsHomogeneous (a i)) (hH : H.IsHomogeneous d) (hZ : Z.IsHomogeneous e) :
    (homogeneousIntersectionIdeal hG hH hZ).toIdeal = Ideal.span (Set.range G ∪ {H, Z}) := rfl

/-- Dehomogenizing `homogeneousIntersectionIdeal hG hH hZ` at `X_j = 1` yields the ideal generated
by the dehomogenized family together with `dehomogenize j H` and `dehomogenize j Z`. -/
theorem map_dehomogenize_homogeneousIntersectionIdeal
    (hG : ∀ i, (G i).IsHomogeneous (a i)) (hH : H.IsHomogeneous d) (hZ : Z.IsHomogeneous e)
    (j : Fin (N + 1)) :
    (homogeneousIntersectionIdeal hG hH hZ).toIdeal.map (TauCeti.dehomogenize (R := R) j) =
      Ideal.span ((Set.range fun i ↦ TauCeti.dehomogenize j (G i)) ∪
        {TauCeti.dehomogenize j H, TauCeti.dehomogenize j Z}) := by
  rw [toIdeal_homogeneousIntersectionIdeal, Ideal.map_span, Set.image_union, ← Set.range_comp,
    Set.image_insert_eq, Set.image_singleton]
  rfl

/-- For `r = 0`, dehomogenizing `homogeneousIntersectionIdeal` at `X_j = 1` yields the two-generator
ideal `(dehomogenize j H, dehomogenize j Z)`. -/
theorem map_dehomogenize_homogeneousIntersectionIdeal_zero {a₀ : Fin 0 → ℕ}
    {G₀ : Fin 0 → MvPolynomial (Fin (N + 1)) R} (hG₀ : ∀ i, (G₀ i).IsHomogeneous (a₀ i))
    (hH : H.IsHomogeneous d) (hZ : Z.IsHomogeneous e) (j : Fin (N + 1)) :
    (homogeneousIntersectionIdeal hG₀ hH hZ).toIdeal.map (TauCeti.dehomogenize (R := R) j) =
      Ideal.span {TauCeti.dehomogenize j H, TauCeti.dehomogenize j Z} := by
  rw [map_dehomogenize_homogeneousIntersectionIdeal, Set.range_eq_empty, Set.empty_union]

/-- The scheme-theoretic projective intersection `Proj (R[X_0, …, X_N] ⧸ (G_0, …, G_{r-1}, H, Z))`
cut out by `G`, `H`, and `Z`, automatically inheriting `.Over (Spec (.of R))`, `IsProper`, and
`CompactSpace`. -/
noncomputable abbrev projectiveIntersectionSubscheme
    (hG : ∀ i, (G i).IsHomogeneous (a i)) (hH : H.IsHomogeneous d) (hZ : Z.IsHomogeneous e) :
    Scheme.{u} :=
  Proj (homogeneousIntersectionIdeal hG hH hZ).quotientGrading

/-- Definitional unfolding of `MvPolynomial.projectiveIntersectionSubscheme`. -/
theorem projectiveIntersectionSubscheme_def
    (hG : ∀ i, (G i).IsHomogeneous (a i)) (hH : H.IsHomogeneous d) (hZ : Z.IsHomogeneous e) :
    projectiveIntersectionSubscheme hG hH hZ =
      Proj (homogeneousIntersectionIdeal hG hH hZ).quotientGrading := rfl

end HomogeneousSubschemes

end MvPolynomial

/-! ### 2. Singular locus and singular Krull dimension of a scheme -/

section
open PaperLib.AlgebraicGeometry.Scheme
  (nonRegularLocus nonRegularLocus_def mem_nonRegularLocus_iff nonRegularLocus_eq_empty_iff)

namespace AlgebraicGeometry.Scheme

/-- Compatibility alias for `PaperLib.AlgebraicGeometry.Scheme.mem_nonRegularLocus_iff`. -/
-- Compat shim (since := "2026-11-23")
theorem mem_singularLocus_iff {W : Scheme.{u}} {w : W} :
    w ∈ nonRegularLocus W ↔ ¬ IsRegularLocalRing (W.presheaf.stalk w) :=
  mem_nonRegularLocus_iff

/-- Pulling back `nonRegularLocus` along an open immersion `f : X ⟶ Y` recovers
`nonRegularLocus X`. -/
theorem preimage_singularLocus_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] :
    f ⁻¹' nonRegularLocus Y = nonRegularLocus X := by
  ext x
  simp only [Set.mem_preimage, mem_nonRegularLocus_iff]
  exact not_congr (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion f x)

/-- On an affine scheme `Spec R`, `nonRegularLocus` is the complement of
`TauCeti.Excellence.regularLocus R`. -/
theorem singularLocus_Spec (R : CommRingCat.{u}) :
    nonRegularLocus (Spec R) = (TauCeti.Excellence.regularLocus R)ᶜ := by
  rw [nonRegularLocus_def, regularLocus_Spec]; rfl

/-- A locally Noetherian scheme has empty singular locus if and only if it is regular. -/
theorem singularLocus_eq_empty_iff_isRegular {W : Scheme.{u}} [IsLocallyNoetherian W] :
    nonRegularLocus W = ∅ ↔ TauCeti.AlgebraicGeometry.IsRegular W :=
  nonRegularLocus_eq_empty_iff

/-- The *singular Krull dimension* `δ(W) : ℤ` of a scheme `W`, equal to `-1` when
`topologicalKrullDim ↥(nonRegularLocus W) = ⊥` (empty singular locus) and `(k : ℤ)` when
`topologicalKrullDim ↥(nonRegularLocus W) = ((k : ℕ) : ℕ∞)` (with `0` on the unreachable `⊤`
branch). -/
noncomputable def singularDim (W : Scheme.{u}) : ℤ :=
  match topologicalKrullDim ↥(nonRegularLocus W) with
  | ⊥ => -1
  | (d : ℕ∞) => if d = ⊤ then 0 else (d.toNat : ℤ)

/-- Definitional unfolding of `AlgebraicGeometry.Scheme.singularDim`. -/
theorem singularDim_def (W : Scheme.{u}) :
    W.singularDim =
      match topologicalKrullDim ↥(nonRegularLocus W) with
      | ⊥ => -1
      | (d : ℕ∞) => if d = ⊤ then 0 else (d.toNat : ℤ) := rfl

/-- The Krull dimension of `nonRegularLocus W` never exceeds `topologicalKrullDim W`. -/
theorem topologicalKrullDim_singularLocus_le (W : Scheme.{u}) :
    topologicalKrullDim ↥(nonRegularLocus W) ≤ topologicalKrullDim W :=
  topologicalKrullDim_subspace_le W (nonRegularLocus W)

/-- **Totalized-value guard (morphism form)**: for any quasi-compact scheme `W` locally of finite
type over a field `F`, `topologicalKrullDim ↥(nonRegularLocus W)` is never `⊤`. -/
theorem topologicalKrullDim_singularLocus_ne_top_of_hom {F : Type u} [Field F] {W : Scheme.{u}}
    (f : W ⟶ Spec (.of F)) [LocallyOfFiniteType f] [CompactSpace W] :
    topologicalKrullDim ↥(nonRegularLocus W) ≠ ⊤ :=
  ne_top_of_le_ne_top
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType f)
    W.topologicalKrullDim_singularLocus_le

/-- **Totalized-value guard (`Scheme.Over` form)**: for any quasi-compact scheme `W` locally of
finite type over `Spec (.of F)` (`F` a field), `topologicalKrullDim ↥(nonRegularLocus W) ≠ ⊤`. -/
theorem topologicalKrullDim_singularLocus_ne_top (F : Type u) [Field F] (W : Scheme.{u})
    [W.Over (Spec (.of F))] [LocallyOfFiniteType (W ↘ Spec (.of F))] [CompactSpace W] :
    topologicalKrullDim ↥(nonRegularLocus W) ≠ ⊤ :=
  topologicalKrullDim_singularLocus_ne_top_of_hom (W ↘ Spec (.of F))

/-- Unconditional lower bound `-1 ≤ W.singularDim` for every scheme `W`. -/
theorem neg_one_le_singularDim (W : Scheme.{u}) : -1 ≤ W.singularDim := by
  rw [singularDim_def]
  cases topologicalKrullDim ↥(nonRegularLocus W) with
  | bot => exact le_rfl
  | coe d =>
    dsimp only
    split_ifs
    · norm_num
    · linarith [Int.natCast_nonneg d.toNat]

/-- `W.singularDim = -1` holds if and only if
`topologicalKrullDim ↥(nonRegularLocus W) = ⊥`. -/
theorem singularDim_eq_neg_one_iff_topologicalKrullDim_eq_bot (W : Scheme.{u}) :
    W.singularDim = -1 ↔ topologicalKrullDim ↥(nonRegularLocus W) = ⊥ := by
  rw [singularDim_def]
  cases topologicalKrullDim ↥(nonRegularLocus W) with
  | bot => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | coe d =>
    refine ⟨fun h ↦ ?_, fun h ↦ nomatch h⟩
    dsimp only at h
    by_cases hd : d = ⊤
    · have h0 : (if d = ⊤ then (0 : ℤ) else (d.toNat : ℤ)) = 0 := by simp [hd]
      rw [h0] at h
      norm_num at h
    · have h0 : (if d = ⊤ then (0 : ℤ) else (d.toNat : ℤ)) = (d.toNat : ℤ) := by simp [hd]
      rw [h0] at h
      linarith [Int.natCast_nonneg d.toNat]

/-- `W.singularDim = -1` holds if and only if `nonRegularLocus W = ∅`. -/
theorem singularDim_eq_neg_one_iff_singularLocus_eq_empty (W : Scheme.{u}) :
    W.singularDim = -1 ↔ nonRegularLocus W = ∅ := by
  rw [singularDim_eq_neg_one_iff_topologicalKrullDim_eq_bot, TauCeti.topologicalKrullDim_eq_bot_iff,
    Set.isEmpty_coe_sort]

/-- For a locally Noetherian scheme `W`, `W.singularDim = -1` if and only if `W` is regular. -/
theorem singularDim_eq_neg_one_iff_isRegular {W : Scheme.{u}} [IsLocallyNoetherian W] :
    W.singularDim = -1 ↔ TauCeti.AlgebraicGeometry.IsRegular W :=
  (singularDim_eq_neg_one_iff_singularLocus_eq_empty W).trans singularLocus_eq_empty_iff_isRegular

/-- Whenever `topologicalKrullDim ↥(nonRegularLocus W) ≠ ⊤`, `W.singularDim = (k : ℤ)` if and
only if `topologicalKrullDim ↥(nonRegularLocus W) = k`. -/
theorem singularDim_eq_natCast_iff {W : Scheme.{u}}
    (h : topologicalKrullDim ↥(nonRegularLocus W) ≠ ⊤) (k : ℕ) :
    W.singularDim = (k : ℤ) ↔ topologicalKrullDim ↥(nonRegularLocus W) = k := by
  rw [singularDim_def]
  cases hd : topologicalKrullDim ↥(nonRegularLocus W) with
  | bot =>
    exact ⟨fun h0 ↦ absurd h0 (by linarith [Int.natCast_nonneg k]), fun hb ↦ nomatch hb⟩
  | coe d =>
    have hd_ne : d ≠ ⊤ := fun htop ↦ h (by rw [hd, htop]; rfl)
    lift d to ℕ using hd_ne
    have hite : (if (d : ℕ∞) = ⊤ then (0 : ℤ) else ((d : ℕ∞).toNat : ℤ)) = (d : ℤ) := by
      simp [ENat.natCast_ne_top]
    dsimp only
    rw [hite, Int.ofNat_inj, ← WithBot.coe_natCast, WithBot.coe_inj, Nat.cast_inj]

/-- Over a field `F`, for any quasi-compact scheme `W` locally of finite type over `Spec (.of F)`
and any `k : ℕ`, `W.singularDim = (k : ℤ) ↔ topologicalKrullDim ↥(nonRegularLocus W) = k`. -/
theorem singularDim_eq_natCast_iff_of_locallyOfFiniteType (F : Type u) [Field F] {W : Scheme.{u}}
    [W.Over (Spec (.of F))] [LocallyOfFiniteType (W ↘ Spec (.of F))] [CompactSpace W] (k : ℕ) :
    W.singularDim = (k : ℤ) ↔ topologicalKrullDim ↥(nonRegularLocus W) = k :=
  singularDim_eq_natCast_iff (topologicalKrullDim_singularLocus_ne_top F W) k

/-- Whenever `topologicalKrullDim ↥(nonRegularLocus W) ≠ ⊤`, `W.singularDim ≤ (k : ℤ)` if and only
if `topologicalKrullDim ↥(nonRegularLocus W) ≤ k`. -/
theorem singularDim_le_natCast_iff {W : Scheme.{u}}
    (h : topologicalKrullDim ↥(nonRegularLocus W) ≠ ⊤) (k : ℕ) :
    W.singularDim ≤ (k : ℤ) ↔ topologicalKrullDim ↥(nonRegularLocus W) ≤ k := by
  rw [singularDim_def]
  cases hd : topologicalKrullDim ↥(nonRegularLocus W) with
  | bot =>
    exact ⟨fun _ ↦ bot_le, fun _ ↦ by linarith [Int.natCast_nonneg k]⟩
  | coe d =>
    have hd_ne : d ≠ ⊤ := fun htop ↦ h (by rw [hd, htop]; rfl)
    lift d to ℕ using hd_ne
    have hite : (if (d : ℕ∞) = ⊤ then (0 : ℤ) else ((d : ℕ∞).toNat : ℤ)) = (d : ℤ) := by
      simp [ENat.natCast_ne_top]
    dsimp only
    rw [hite, Int.ofNat_le, ← WithBot.coe_natCast, WithBot.coe_le_coe, Nat.cast_le]

end AlgebraicGeometry.Scheme

namespace HomogeneousIdeal

/-- For any homogeneous ideal `I` of `F[X_0, …, X_N]` over a field `F`, the singular locus of
`Proj I.quotientGrading` has finite topological Krull dimension (`≠ ⊤`). -/
theorem topologicalKrullDim_singularLocus_proj_ne_top {F : Type u} [Field F] {N : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (N + 1)) F)) :
    topologicalKrullDim ↥(nonRegularLocus (Proj I.quotientGrading)) ≠ ⊤ :=
  Scheme.topologicalKrullDim_singularLocus_ne_top F (Proj I.quotientGrading)

/-- Over a field `F`, `Proj I.quotientGrading` is pure-dimensional of dimension `m` if and only if
every standard dehomogenized chart `Spec (F[Y_0, …, Y_{N-1}] ⧸ I|_{X_j = 1})` is pure-dimensional
of dimension `m`. -/
theorem isPureDimensional_proj_iff {F : Type u} [Field F] {N m : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (N + 1)) F)) :
    TauCeti.IsPureDimensional m (Proj I.quotientGrading) ↔
      ∀ j : Fin (N + 1), TauCeti.IsPureDimensional m
        (PrimeSpectrum (MvPolynomial (Fin N) F ⧸
          I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := F) j)))) := by
  let ι (j : Fin (N + 1)) := Proj.awayι I.quotientGrading
    (Ideal.Quotient.mk I.toIdeal (X j)) (I.mk_X_mem_quotientGrading j) one_pos
  have hcov (x : Proj I.quotientGrading) : ∃ j : Fin (N + 1), x ∈ Set.range (ι j) := by
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (I.iSup_basicOpen_eq_top.ge (TopologicalSpace.Opens.mem_top x))
    have hr : (ι j).opensRange =
        Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X j)) :=
      Proj.opensRange_awayι _ _ _ _
    exact ⟨j, by rwa [← hr] at hj⟩
  rw [TauCeti.isPureDimensional_iff_forall_of_isOpenEmbedding
    (fun Z hZ _ hU hZU ↦
      TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType
        (Proj I.quotientGrading ↘ Spec (.of F)) hZ.1
        (isClosed_of_mem_irreducibleComponents Z hZ) hU hZU)
    (fun j : Fin (N + 1) ↦ ι j) (fun j ↦ (ι j).isOpenEmbedding) hcov]
  refine forall_congr' fun j ↦ ?_
  exact (PrimeSpectrum.homeomorphOfRingEquiv (I.awayEquivDehomogenize j).toRingEquiv
    |>.isPureDimensional_iff)

/-- For any homogeneous ideal `I` of `R[X_0, …, X_N]`, the topological Krull dimension of the
singular locus of `Proj I.quotientGrading` equals the supremum over `j : Fin (N + 1)` of the
Krull dimensions of the complements of `regularLocus` in `R[Y_0, …, Y_{N-1}] ⧸ I|_{X_j = 1}`. -/
theorem topologicalKrullDim_singularLocus_proj_eq_iSup {R : Type u} [CommRing R] {N : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (N + 1)) R)) :
    topologicalKrullDim ↥(nonRegularLocus (Proj I.quotientGrading)) =
      ⨆ j : Fin (N + 1), topologicalKrullDim
        ↥(TauCeti.Excellence.regularLocus (MvPolynomial (Fin N) R ⧸
          I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) j))))ᶜ := by
  let W := Proj I.quotientGrading
  let Aj (j : Fin (N + 1)) := Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X j))
  let ι (j : Fin (N + 1)) : Spec (.of (Aj j)) ⟶ W :=
    Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X j))
      (I.mk_X_mem_quotientGrading j) one_pos
  have hpre (j : Fin (N + 1)) :
      ι j ⁻¹' nonRegularLocus W = nonRegularLocus (Spec (.of (Aj j))) :=
    Scheme.preimage_singularLocus_of_isOpenImmersion (ι j)
  let g (j : Fin (N + 1)) : ↥(nonRegularLocus (Spec (.of (Aj j)))) → ↥(nonRegularLocus W) :=
    fun y ↦ ⟨ι j y.val, by rw [← Set.mem_preimage, hpre]; exact y.property⟩
  have hg (j : Fin (N + 1)) : Topology.IsOpenEmbedding (g j) := by
    have hemb := (ι j).isOpenEmbedding.restrictPreimage (nonRegularLocus W)
    exact hemb.comp (Homeomorph.setCongr (hpre j)).symm.isOpenEmbedding
  have hcov : ∀ z : ↥(nonRegularLocus W), ∃ j : Fin (N + 1), z ∈ Set.range (g j) := by
    intro ⟨z, hz⟩
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (I.iSup_basicOpen_eq_top.ge (TopologicalSpace.Opens.mem_top z))
    have hr : (ι j).opensRange =
        Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X j)) :=
      Proj.opensRange_awayι _ _ _ _
    rw [← hr] at hj
    obtain ⟨y, hyz⟩ := hj
    have hy : y ∈ nonRegularLocus (Spec (.of (Aj j))) := by
      rw [← hpre j, Set.mem_preimage, hyz]
      exact hz
    exact ⟨j, ⟨y, hy⟩, Subtype.ext hyz⟩
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding g hg hcov]
  refine iSup_congr fun j ↦ ?_
  let Rj := MvPolynomial (Fin N) R ⧸
    I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) j))
  let e : Aj j ≃+* Rj := (I.awayEquivDehomogenize j).toRingEquiv
  have hspec :
      nonRegularLocus (Spec (.of (Aj j))) = (TauCeti.Excellence.regularLocus (Aj j))ᶜ :=
    Scheme.singularLocus_Spec _
  have hhomeo :
      {p : PrimeSpectrum Rj // p ∈ (TauCeti.Excellence.regularLocus Rj)ᶜ} ≃ₜ
        {q : PrimeSpectrum (Aj j) // q ∈ (TauCeti.Excellence.regularLocus (Aj j))ᶜ} := by
    refine Homeomorph.subtype (PrimeSpectrum.homeomorphOfRingEquiv e.symm) fun p ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_compl_iff]
    exact not_congr (Set.ext_iff.mp (TauCeti.Excellence.regularLocus_ringEquiv e) p).symm
  rw [show topologicalKrullDim ↥(nonRegularLocus (Spec (.of (Aj j)))) =
      topologicalKrullDim ↥(TauCeti.Excellence.regularLocus (Aj j))ᶜ from
    (Homeomorph.setCongr hspec).isHomeomorph.topologicalKrullDim_eq]
  exact hhomeo.symm.isHomeomorph.topologicalKrullDim_eq

end HomogeneousIdeal

end

/-! ### 3. Ambient projective space (`r = 0`) under standard Lean axioms -/

namespace MvPolynomial

section ProjectiveSpaceZero

/-- Standard chart `R`-algebra equivalence identifying the `j`-th open chart of
`projectiveClosedSubscheme hG` for `r = 0` with `MvPolynomial (Fin N) R`. -/
private noncomputable def chartAwayZeroAlgEquiv {R : Type u} [CommRing R] {N : ℕ}
    {a : Fin 0 → ℕ} {G : Fin 0 → MvPolynomial (Fin (N + 1)) R}
    (hG : ∀ i, (G i).IsHomogeneous (a i)) (j : Fin (N + 1)) :
    Away (homogeneousSpanIdeal hG).quotientGrading
        (Ideal.Quotient.mk (homogeneousSpanIdeal hG).toIdeal (X j)) ≃ₐ[R]
      MvPolynomial (Fin N) R :=
  ((homogeneousSpanIdeal hG).awayEquivDehomogenize j).trans <|
    (Ideal.quotientEquivAlgOfEq R (by
      rw [map_dehomogenize_homogeneousSpanIdeal, Set.range_eq_empty, Ideal.span_empty])).trans
      (AlgEquiv.quotientBot R (MvPolynomial (Fin N) R))

/-- Over any nontrivial commutative ring `R`, the ambient projective space
`projectiveClosedSubscheme hG` (`r = 0`) is nonempty. -/
instance instNonemptyProjectiveClosedSubschemeZero {R : Type u} [CommRing R] [Nontrivial R]
    {N : ℕ} {a : Fin 0 → ℕ} {G : Fin 0 → MvPolynomial (Fin (N + 1)) R}
    (hG : ∀ i, (G i).IsHomogeneous (a i)) :
    Nonempty (projectiveClosedSubscheme hG) := by
  let I := homogeneousSpanIdeal hG
  let ι0 := Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0))
    (I.mk_X_mem_quotientGrading 0) one_pos
  have : Nontrivial (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0))) :=
    (chartAwayZeroAlgEquiv hG 0).toRingEquiv.toEquiv.nontrivial
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum
      (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0)))) := inferInstance
  exact ⟨ι0 p⟩

/-- Over any regular ring `R` (in particular any field `F`), the ambient projective space
`projectiveClosedSubscheme hG` (`r = 0`) is a regular scheme, and hence Cohen–Macaulay via
`AlgebraicGeometry.Scheme.IsCohenMacaulay.of_isRegular`. -/
instance instIsRegularProjectiveClosedSubschemeZero {R : Type u} [CommRing R] [IsRegularRing R]
    {N : ℕ} {a : Fin 0 → ℕ} {G : Fin 0 → MvPolynomial (Fin (N + 1)) R}
    (hG : ∀ i, (G i).IsHomogeneous (a i)) :
    TauCeti.AlgebraicGeometry.IsRegular (projectiveClosedSubscheme hG) := by
  let I := homogeneousSpanIdeal hG
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (I.iSup_basicOpen_eq_top.ge (TopologicalSpace.Opens.mem_top x))
  let ιj := Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X j))
    (I.mk_X_mem_quotientGrading j) one_pos
  have hr : ιj.opensRange =
      Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X j)) :=
    Proj.opensRange_awayι _ _ _ _
  rw [← hr] at hj
  obtain ⟨y, rfl⟩ := hj
  have : IsRegularRing (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X j))) :=
    IsRegularRing.of_ringEquiv (chartAwayZeroAlgEquiv hG j).symm.toRingEquiv
  exact (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion ιj y).mpr
    inferInstance

/-- Over any regular ring `R` (in particular any field `F`), `projectiveClosedSubscheme hG` for
`r = 0` is Cohen–Macaulay. -/
theorem isCohenMacaulay_projectiveClosedSubscheme_zero {R : Type u} [CommRing R] [IsRegularRing R]
    {N : ℕ} {a : Fin 0 → ℕ} {G : Fin 0 → MvPolynomial (Fin (N + 1)) R}
    (hG : ∀ i, (G i).IsHomogeneous (a i)) :
    (projectiveClosedSubscheme hG).IsCohenMacaulay :=
  inferInstance

/-- Over any field `F`, the ambient projective space `projectiveClosedSubscheme hG` (`r = 0`) is
pure-dimensional of dimension `N`. -/
theorem isPureDimensional_projectiveClosedSubscheme_zero {F : Type u} [Field F] {N : ℕ}
    {a : Fin 0 → ℕ} {G : Fin 0 → MvPolynomial (Fin (N + 1)) F}
    (hG : ∀ i, (G i).IsHomogeneous (a i)) :
    TauCeti.IsPureDimensional N (projectiveClosedSubscheme hG) := by
  rw [(homogeneousSpanIdeal hG).isPureDimensional_proj_iff]
  intro j
  have heq : (homogeneousSpanIdeal hG).toIdeal.map
      (RingHomClass.toRingHom (TauCeti.dehomogenize (R := F) j)) = ⊥ := by
    rw [map_dehomogenize_homogeneousSpanIdeal, Set.range_eq_empty, Ideal.span_empty]
  rw [(PrimeSpectrum.homeomorphOfRingEquiv
      ((Ideal.quotEquivOfEq heq).trans (RingEquiv.quotientBot (MvPolynomial (Fin N) F)))
      |>.isPureDimensional_iff),
    TauCeti.isPureDimensional_primeSpectrum_iff]
  intro P hP
  have hbot : (⊥ : Ideal (MvPolynomial (Fin N) F)).IsPrime :=
    ⟨bot_ne_top, fun {x y} hxy ↦ by simpa using hxy⟩
  have hPbot : P = ⊥ := le_bot_iff.mp (hP.2 ⟨hbot, bot_le⟩ bot_le)
  subst hPbot
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (MvPolynomial (Fin N) F)),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

end ProjectiveSpaceZero

/-! ### 4. Projective open complement and degree-`0` homogeneous ratios -/

section ProjectiveRatio
variable (F : Type*) [Field F] {N r : ℕ}

/-- The projective open locus `V_{G, H, Z}(F) ⊆ ℙ^N(F)` of points `P` whose coordinate
representative vanishes on every `G i` while `H` and `Z` do not vanish at `P`. -/
def projectiveOpenComplSet (G : Fin r → MvPolynomial (Fin (N + 1)) F)
    (H Z : MvPolynomial (Fin (N + 1)) F) :
    Set (Projectivization F (Fin (N + 1) → F)) :=
  {P | (∀ i, eval P.rep (G i) = 0) ∧ eval P.rep H ≠ 0 ∧ eval P.rep Z ≠ 0}

/-- Definitional unfolding of `MvPolynomial.projectiveOpenComplSet`. -/
theorem projectiveOpenComplSet_def (G : Fin r → MvPolynomial (Fin (N + 1)) F)
    (H Z : MvPolynomial (Fin (N + 1)) F) :
    projectiveOpenComplSet F G H Z =
      {P | (∀ i, eval P.rep (G i) = 0) ∧ eval P.rep H ≠ 0 ∧ eval P.rep Z ≠ 0} := rfl

variable {F}

@[simp, grind =] theorem mem_projectiveOpenComplSet_iff
    {G : Fin r → MvPolynomial (Fin (N + 1)) F} {H Z : MvPolynomial (Fin (N + 1)) F}
    {P : Projectivization F (Fin (N + 1) → F)} :
    P ∈ projectiveOpenComplSet F G H Z ↔
      (∀ i, eval P.rep (G i) = 0) ∧ eval P.rep H ≠ 0 ∧ eval P.rep Z ≠ 0 := Iff.rfl

/-- The degree-`0` homogeneous rational ratio `H(P)^e / Z(P)^d` on `ℙ^N(F)`. -/
noncomputable def projHomogeneousRatio (H Z : MvPolynomial (Fin (N + 1)) F) (d e : ℕ)
    (P : Projectivization F (Fin (N + 1) → F)) : F :=
  eval P.rep H ^ e / eval P.rep Z ^ d

/-- Definitional unfolding of `MvPolynomial.projHomogeneousRatio`. -/
theorem projHomogeneousRatio_def (H Z : MvPolynomial (Fin (N + 1)) F) (d e : ℕ)
    (P : Projectivization F (Fin (N + 1) → F)) :
    projHomogeneousRatio H Z d e P = eval P.rep H ^ e / eval P.rep Z ^ d := rfl

/-- **Representative independence of `projectiveOpenComplSet`**: when each `G i`, `H`, and `Z` is
homogeneous, membership of `Projectivization.mk F v hv` in `projectiveOpenComplSet F G H Z`
depends only on the values of `G i`, `H`, and `Z` at `v`. -/
theorem mem_projectiveOpenComplSet_mk_iff {a : Fin r → ℕ} {d e : ℕ}
    {G : Fin r → MvPolynomial (Fin (N + 1)) F} {H Z : MvPolynomial (Fin (N + 1)) F}
    (hG : ∀ i, (G i).IsHomogeneous (a i)) (hH : H.IsHomogeneous d) (hZ : Z.IsHomogeneous e)
    {v : Fin (N + 1) → F} (hv : v ≠ 0) :
    Projectivization.mk F v hv ∈ projectiveOpenComplSet F G H Z ↔
      (∀ i, eval v (G i) = 0) ∧ eval v H ≠ 0 ∧ eval v Z ≠ 0 := by
  rw [mem_projectiveOpenComplSet_iff]
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  have hrep : (Projectivization.mk F v hv).rep = (c : F) • v := by rw [← hc, Units.smul_def]
  have hev {k : ℕ} {Q : MvPolynomial (Fin (N + 1)) F} (hQ : Q.IsHomogeneous k) :
      eval (Projectivization.mk F v hv).rep Q = (c : F) ^ k * eval v Q := by
    rw [hrep, ← aeval_eq_eval, hQ.aeval_smul, aeval_eq_eval, smul_eq_mul]
  refine and_congr (forall_congr' fun i ↦ ?_) (and_congr ?_ ?_)
  · rw [hev (hG i), mul_eq_zero, or_iff_right (pow_ne_zero _ c.ne_zero)]
  · rw [hev hH, ne_eq, mul_eq_zero, not_or]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨pow_ne_zero _ c.ne_zero, h⟩⟩
  · rw [hev hZ, ne_eq, mul_eq_zero, not_or]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨pow_ne_zero _ c.ne_zero, h⟩⟩

/-- **Representative independence of `projHomogeneousRatio`**: when `H` is homogeneous of degree `d`
and `Z` is homogeneous of degree `e`, evaluating `projHomogeneousRatio H Z d e` at
`Projectivization.mk F v hv` equals `eval v H ^ e / eval v Z ^ d` for every nonzero `v`. -/
theorem projHomogeneousRatio_mk {d e : ℕ} {H Z : MvPolynomial (Fin (N + 1)) F}
    (hH : H.IsHomogeneous d) (hZ : Z.IsHomogeneous e) {v : Fin (N + 1) → F} (hv : v ≠ 0) :
    projHomogeneousRatio H Z d e (Projectivization.mk F v hv) =
      eval v H ^ e / eval v Z ^ d := by
  rw [projHomogeneousRatio_def]
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  have hrep : (Projectivization.mk F v hv).rep = (c : F) • v := by rw [← hc, Units.smul_def]
  have hHe : eval (Projectivization.mk F v hv).rep H ^ e = (c : F) ^ (d * e) * eval v H ^ e := by
    rw [hrep, ← aeval_eq_eval, hH.aeval_smul, aeval_eq_eval, smul_eq_mul, mul_pow, ← pow_mul]
  have hZd : eval (Projectivization.mk F v hv).rep Z ^ d = (c : F) ^ (d * e) * eval v Z ^ d := by
    rw [hrep, ← aeval_eq_eval, hZ.aeval_smul, aeval_eq_eval, smul_eq_mul, mul_pow, ← pow_mul,
      mul_comm e d]
  rw [hHe, hZd, mul_div_mul_left _ _ (pow_ne_zero (d * e) c.ne_zero)]

end ProjectiveRatio

end MvPolynomial

/-! ### 5. Base-Case Evaluations and Hypothesis-Sharpness Counterexamples -/

namespace AlgebraicGeometry

section CharacterSumBenchmarks

private def affChartVec {F : Type*} [Field F] (p : F × F) : Fin 3 → F :=
  ![1, p.1, p.2]

private lemma affChartVec_ne_zero {F : Type*} [Field F] (p : F × F) :
    affChartVec p ≠ 0 := fun h ↦ by
  have h0 : affChartVec p 0 = 1 := rfl
  rw [h] at h0
  exact one_ne_zero h0.symm

private noncomputable def affChartPoint {F : Type*} [Field F] (p : F × F) :
    Projectivization F (Fin 3 → F) :=
  Projectivization.mk F (affChartVec p) (affChartVec_ne_zero p)

private lemma affChartPoint_injective {F : Type*} [Field F] :
    Function.Injective (affChartPoint (F := F)) := by
  intro p q h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _
    (affChartVec_ne_zero p) (affChartVec_ne_zero q)).mp h
  have hc1 : (c : F) = 1 := by
    have h0 := congr_fun hc 0
    change (c : F) * 1 = 1 at h0
    simpa using h0
  have hp1 : q.1 = p.1 := by
    have h1 := congr_fun hc 1
    change (c : F) * q.1 = p.1 at h1
    simpa [hc1] using h1
  have hp2 : q.2 = p.2 := by
    have h2 := congr_fun hc 2
    change (c : F) * q.2 = p.2 at h2
    simpa [hc1] using h2
  exact Prod.ext hp1.symm hp2.symm

private lemma exists_affChartPoint_eq_of_rep_zero_ne_zero {F : Type*} [Field F]
    {P : Projectivization F (Fin 3 → F)} (hP : P.rep 0 ≠ 0) :
    ∃ p : F × F, affChartPoint p = P := by
  refine ⟨(P.rep 1 / P.rep 0, P.rep 2 / P.rep 0), Eq.symm ?_⟩
  conv_lhs => rw [← P.mk_rep]
  rw [affChartPoint, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (P.rep 0) hP, funext fun j ↦ ?_⟩
  fin_cases j
  · change P.rep 0 * 1 = P.rep 0
    exact mul_one _
  · change P.rep 0 * (P.rep 1 / P.rep 0) = P.rep 1
    exact mul_div_cancel₀ _ hP
  · change P.rep 0 * (P.rep 2 / P.rep 0) = P.rep 2
    exact mul_div_cancel₀ _ hP

private lemma finsum_projectiveOpenComplSet_X_zero_eq {F : Type*} [Field F] [Fintype F]
    {d : ℕ} {H : MvPolynomial (Fin 3) F} (hH : H.IsHomogeneous d) (χ : MulChar F ℂ) :
    (∑ᶠ P ∈ MvPolynomial.projectiveOpenComplSet F
        (Fin.elim0 : Fin 0 → MvPolynomial (Fin 3) F) H (X 0),
        χ (MvPolynomial.projHomogeneousRatio H (X 0) d 1 P)) =
      ∑ u : F, ∑ v : F, χ (eval ![1, u, v] H) := by
  classical
  let S := MvPolynomial.projectiveOpenComplSet F
    (Fin.elim0 : Fin 0 → MvPolynomial (Fin 3) F) H (X 0)
  have hfin : S.Finite := Set.toFinite S
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hZ : (X (0 : Fin 3) : MvPolynomial (Fin 3) F).IsHomogeneous 1 := isHomogeneous_X F 0
  have hG0 : ∀ i : Fin 0,
      ((Fin.elim0 : Fin 0 → MvPolynomial (Fin 3) F) i).IsHomogeneous (Fin.elim0 i) :=
    fun i ↦ i.elim0
  let A : Finset (F × F) := Finset.univ.filter fun p ↦ eval (affChartVec p) H ≠ 0
  have hbij :
      (∑ p ∈ A, χ (eval (affChartVec p) H)) =
        ∑ P ∈ hfin.toFinset, χ (MvPolynomial.projHomogeneousRatio H (X 0) d 1 P) := by
    refine Finset.sum_nbij affChartPoint (fun p hp ↦ ?_) affChartPoint_injective.injOn
      (fun P hP ↦ ?_) (fun p _ ↦ ?_)
    · rw [Set.Finite.mem_toFinset]
      rw [Finset.mem_filter] at hp
      rw [affChartPoint, MvPolynomial.mem_projectiveOpenComplSet_mk_iff hG0 hH hZ]
      refine ⟨fun i ↦ i.elim0, hp.2, ?_⟩
      simp [affChartVec]
    · rw [Finset.mem_coe, Set.Finite.mem_toFinset,
        MvPolynomial.mem_projectiveOpenComplSet_iff] at hP
      have hP0 : P.rep 0 ≠ 0 := by simpa using hP.2.2
      obtain ⟨p, hpP⟩ := exists_affChartPoint_eq_of_rep_zero_ne_zero hP0
      refine ⟨p, ?_, hpP⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ p, ?_⟩
      have hmem : affChartPoint p ∈ S :=
        hpP.symm ▸ (MvPolynomial.mem_projectiveOpenComplSet_iff.mpr hP)
      exact ((MvPolynomial.mem_projectiveOpenComplSet_mk_iff hG0 hH hZ (affChartVec_ne_zero p)).mp
        hmem).2.1
    · rw [affChartPoint, MvPolynomial.projHomogeneousRatio_mk hH hZ]
      simp [affChartVec]
  rw [← hbij, Finset.sum_filter]
  have hunfilter :
      (∑ p : F × F, if eval (affChartVec p) H ≠ 0 then χ (eval (affChartVec p) H) else 0) =
        ∑ p : F × F, χ (eval (affChartVec p) H) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : eval (affChartVec p) H ≠ 0
    · simp [hp]
    · push Not at hp
      simp [hp, MulChar.map_zero]
  rw [hunfilter, Fintype.sum_prod_type]
  rfl

private lemma isHomogeneous_conicForm (F : Type*) [Field F] :
    ((X 1 * X 2 - X 0 ^ 2 : MvPolynomial (Fin 3) F)).IsHomogeneous 2 := by
  have h12 : ((X 1 * X 2 : MvPolynomial (Fin 3) F)).IsHomogeneous 2 :=
    (isHomogeneous_X F 1).mul (isHomogeneous_X F 2)
  have h00 : ((X 0 ^ 2 : MvPolynomial (Fin 3) F)).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X F 0).pow 2
  exact h12.sub h00

/-- **standard Lean axioms Base Case (Exact Evaluation)**: over any finite field `F`, on `ℙ²_F` (`N
  = 2, r = 0`)
with smooth conic `H = X 1 * X 2 - X 0 ^ 2` (`d = 2`), secant line `Z = X 0` (`e = 1`), and any
nontrivial multiplicative character `χ : MulChar F ℂ` (`χ ≠ 1`), the character sum over
`projectiveOpenComplSet` evaluates in closed form to `(Nat.card F : ℂ) * χ (-1)`. -/
theorem sum_projHomogeneousRatio_conic_eq {F : Type u} [Field F] [Finite F]
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) :
    (∑ᶠ P ∈ MvPolynomial.projectiveOpenComplSet F
        (Fin.elim0 : Fin 0 → MvPolynomial (Fin 3) F) (X 1 * X 2 - X 0 ^ 2) (X 0),
        χ (MvPolynomial.projHomogeneousRatio (X 1 * X 2 - X 0 ^ 2) (X 0) 2 1 P)) =
      (Nat.card F : ℂ) * χ (-1) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [finsum_projectiveOpenComplSet_X_zero_eq (isHomogeneous_conicForm F) χ]
  have hev (u v : F) :
      eval ![1, u, v] (X 1 * X 2 - X 0 ^ 2 : MvPolynomial (Fin 3) F) = u * v - 1 := by
    simp
  simp_rw [hev]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  have hzero : (∑ v : F, χ (0 * v - 1)) = (Nat.card F : ℂ) * χ (-1) := by
    simp [Nat.card_eq_fintype_card]
  have hrest : ∑ u ∈ Finset.univ.erase (0 : F), ∑ v : F, χ (u * v - 1) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    let eqv : F ≃ F := (Equiv.mulLeft₀ u hu0).trans (Equiv.subRight 1)
    have hperm : (∑ v : F, χ (u * v - 1)) = ∑ w : F, χ w :=
      Fintype.sum_equiv eqv _ _ fun v ↦ rfl
    rw [hperm, MulChar.sum_eq_zero_of_ne_one hχ]
  rw [hzero, hrest, add_zero]

/-- **standard Lean axioms Base Case (Exact Nonzero Norm)**: under the hypotheses of
`sum_projHomogeneousRatio_conic_eq`, the norm of the character sum equals `Nat.card F > 0`. -/
theorem norm_sum_projHomogeneousRatio_conic_eq_card {F : Type u} [Field F] [Finite F]
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) :
    ‖∑ᶠ P ∈ MvPolynomial.projectiveOpenComplSet F
        (Fin.elim0 : Fin 0 → MvPolynomial (Fin 3) F) (X 1 * X 2 - X 0 ^ 2) (X 0),
        χ (MvPolynomial.projHomogeneousRatio (X 1 * X 2 - X 0 ^ 2) (X 0) 2 1 P)‖ =
      (Nat.card F : ℝ) ∧ 0 < (Nat.card F : ℝ) := by
  have hsq : χ (-1) ^ 2 = 1 := by
    rw [← map_pow, neg_one_sq, MulChar.map_one]
  have hnorm_sq : ‖χ (-1)‖ ^ 2 = 1 := by
    rw [← norm_pow, hsq, norm_one]
  have hnorm_neg_one : ‖χ (-1)‖ = 1 := by
    rcases sq_eq_one_iff.mp hnorm_sq with h1 | hneg1
    · exact h1
    · linarith [norm_nonneg (χ (-1))]
  refine ⟨?_, by exact_mod_cast (Nat.card_pos (α := F))⟩
  rw [sum_projHomogeneousRatio_conic_eq hχ, norm_mul, Complex.norm_natCast, hnorm_neg_one, mul_one]

/-- **standard Lean axioms Base Case (Unconditional Rojas-León Bound)**: over any finite field `F`
  and for any
nontrivial `χ : MulChar F ℂ`, the smooth conic–secant character sum on `ℙ²_F` unconditionally
satisfies Rojas-León's bound `3 * 6 ^ 4 * (Nat.card F) ^ (3 / 2)` under standard Lean axioms. -/
theorem rojasLeon_base_case_conic_le {F : Type u} [Field F] [Finite F]
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) :
    ‖∑ᶠ P ∈ MvPolynomial.projectiveOpenComplSet F
        (Fin.elim0 : Fin 0 → MvPolynomial (Fin 3) F) (X 1 * X 2 - X 0 ^ 2) (X 0),
        χ (MvPolynomial.projHomogeneousRatio (X 1 * X 2 - X 0 ^ 2) (X 0) 2 1 P)‖ ≤
      3 * (6 : ℝ) ^ 4 * (Nat.card F : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [(norm_sum_projHomogeneousRatio_conic_eq_card hχ).1]
  have hq1 : (1 : ℝ) ≤ (Nat.card F : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := F)).ne')
  have hpow : (Nat.card F : ℝ) ≤ (Nat.card F : ℝ) ^ ((3 : ℝ) / 2) := by
    conv_lhs => rw [← Real.rpow_one (Nat.card F : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  have hc : (1 : ℝ) ≤ 3 * (6 : ℝ) ^ 4 := by norm_num
  calc (Nat.card F : ℝ)
      = 1 * (Nat.card F : ℝ) := (one_mul _).symm
    _ ≤ (3 * (6 : ℝ) ^ 4) * (Nat.card F : ℝ) ^ ((3 : ℝ) / 2) :=
        mul_le_mul hc hpow (by positivity) (by positivity)

/-- Closed-form evaluation at the trivial character `χ = 1` on `ℙ²_F` with `H = X 1` (`d = 1`) and
`Z = X 0` (`e = 1`): the sum over `projectiveOpenComplSet` equals `q * (q - 1)`. -/
theorem sum_projHomogeneousRatio_trivialChar_eq (F : Type u) [Field F] [Finite F] :
    (∑ᶠ P ∈ MvPolynomial.projectiveOpenComplSet F
        (Fin.elim0 : Fin 0 → MvPolynomial (Fin 3) F) (X 1) (X 0),
        (1 : MulChar F ℂ) (MvPolynomial.projHomogeneousRatio (X 1) (X 0) 1 1 P)) =
      ((Nat.card F * (Nat.card F - 1) : ℕ) : ℂ) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [finsum_projectiveOpenComplSet_X_zero_eq (isHomogeneous_X F 1) (1 : MulChar F ℂ)]
  have hev (u v : F) : eval ![1, u, v] (X 1 : MvPolynomial (Fin 3) F) = u := by simp
  simp_rw [hev]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  have h0 : (∑ _v : F, (1 : MulChar F ℂ) (0 : F)) = 0 := by
    simp [MulChar.map_zero (1 : MulChar F ℂ)]
  have hrest :
      (∑ u ∈ Finset.univ.erase (0 : F), ∑ _v : F, (1 : MulChar F ℂ) u) =
        ((Nat.card F * (Nat.card F - 1) : ℕ) : ℂ) := by
    have hval : ∀ u ∈ Finset.univ.erase (0 : F),
        (∑ _v : F, (1 : MulChar F ℂ) u) = (Fintype.card F : ℂ) := by
      intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      simp [MulChar.one_apply hu0.isUnit]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    push_cast
    ring
  rw [h0, zero_add, hrest]

private lemma galoisField_three_sixteen_exceeds :
    (3 : ℝ) * (6 : ℝ) ^ 4 * ((3 ^ 16 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) <
      ((3 ^ 16 * (3 ^ 16 - 1) : ℕ) : ℝ) := by
  have hrpow : (((3 ^ 16 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) = (3 : ℝ) ^ (24 : ℕ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hrpow]
  norm_num

/-- **standard Lean axioms Sharpness Counterexample 1 (Dropping `χ ≠ 1`)**: there exists a finite
  field `F`
(`GaloisField 3 16`, `q = 3 ^ 16`) such that on `ℙ²_F` with `H = X 1` (`d = 1`), `Z = X 0`
(`e = 1`), and the trivial character `χ = 1`, the Rojas-León smooth bound
`3 * 5 ^ 4 * q ^ (3 / 2)` fails strictly. -/
theorem exists_not_rojasLeon_bound_of_trivialChar :
    ∃ (F : Type) (_ : Field F) (_ : Finite F),
      ¬ (‖∑ᶠ P ∈ MvPolynomial.projectiveOpenComplSet F
            (Fin.elim0 : Fin 0 → MvPolynomial (Fin 3) F) (X 1) (X 0),
            (1 : MulChar F ℂ) (MvPolynomial.projHomogeneousRatio (X 1) (X 0) 1 1 P)‖ ≤
          3 * (5 : ℝ) ^ 4 * (Nat.card F : ℝ) ^ ((3 : ℝ) / 2)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let F := GaloisField 3 16
  refine ⟨F, inferInstance, inferInstance, ?_⟩
  rw [sum_projHomogeneousRatio_trivialChar_eq F, Complex.norm_natCast]
  have hcard : Nat.card F = 3 ^ 16 := GaloisField.card 3 16 (by decide)
  rw [hcard, not_le]
  have hle : (3 : ℝ) * (5 : ℝ) ^ 4 * ((3 ^ 16 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤
      (3 : ℝ) * (6 : ℝ) ^ 4 * ((3 ^ 16 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
    gcongr
    norm_num
  exact hle.trans_lt galoisField_three_sixteen_exceeds

private noncomputable def doubleLineQuotEquiv (F : Type u) [Field F] :
    (MvPolynomial (Fin 2) F ⧸
      Ideal.span ({(X 1 : MvPolynomial (Fin 2) F) ^ 2, X 0} : Set (MvPolynomial (Fin 2) F))) ≃+*
      TrivSqZeroExt F F := by
  let φ : MvPolynomial (Fin 2) F →ₐ[F] TrivSqZeroExt F F :=
    MvPolynomial.aeval ![0, TrivSqZeroExt.inr 1]
  have hinr_sq : (TrivSqZeroExt.inr (1 : F) : TrivSqZeroExt F F) ^ 2 = 0 := by
    ext <;> simp [sq]
  have hsurj : Function.Surjective φ := by
    intro z
    refine ⟨C z.fst + C z.snd * X 1, ?_⟩
    ext <;> simp [φ, TrivSqZeroExt.algebraMap_eq_inl]
  have hker : RingHom.ker φ.toRingHom =
      Ideal.span ({(X 1 : MvPolynomial (Fin 2) F) ^ 2, X 0} : Set (MvPolynomial (Fin 2) F)) := by
    refine le_antisymm (fun p hp ↦ ?_) ?_
    · let I := Ideal.span ({(X 1 : MvPolynomial (Fin 2) F) ^ 2, X 0} : Set (MvPolynomial (Fin 2) F))
      let r : MvPolynomial (Fin 2) F := C (p.coeff 0) + C (p.coeff (Finsupp.single 1 1)) * X 1
      have hmem_sub : p - r ∈ I := by
        rw [p.as_sum]
        have hr_eq : r = monomial 0 (p.coeff 0) +
            monomial (Finsupp.single 1 1) (p.coeff (Finsupp.single 1 1)) := by
          change C (p.coeff 0) + C (p.coeff (Finsupp.single 1 1)) * X 1 = _
          rw [← monomial_zero', X, monomial_mul_monomial, zero_add, mul_one]
        have hsum_mem : ∀ s ∈ p.support,
            s ≠ 0 → s ≠ Finsupp.single 1 1 → monomial s (p.coeff s) ∈ I := by
          intro s _ hs0 hs1
          by_cases h0 : s 0 = 0
          · have hs1_ge : 2 ≤ s 1 := by
              by_contra! hlt
              interval_cases h1 : s 1
              · exact hs0 (by ext j; fin_cases j <;> simp [h0, h1])
              · exact hs1 (by ext j; fin_cases j <;> simp [h0, h1])
            have hmul : monomial s (p.coeff s) = (X 1 : MvPolynomial (Fin 2) F) ^ 2 *
                monomial (s - Finsupp.single 1 2) (p.coeff s) := by
              rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (by
                intro j; fin_cases j <;> simp [hs1_ge])]
            rw [hmul]
            exact Ideal.mul_mem_right _ I (Ideal.subset_span (Set.mem_insert _ _))
          · have hs0_ge : 1 ≤ s 0 := Nat.one_le_iff_ne_zero.mpr h0
            have hmul : monomial s (p.coeff s) = (X 0 : MvPolynomial (Fin 2) F) *
                monomial (s - Finsupp.single 0 1) (p.coeff s) := by
              rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (by
                intro j; fin_cases j <;> simp [hs0_ge])]
            rw [hmul]
            exact Ideal.mul_mem_right _ I (Ideal.subset_span (by simp))
        have hdecomp : (∑ s ∈ p.support, monomial s (p.coeff s)) - r =
            ∑ s ∈ (p.support.erase 0).erase (Finsupp.single 1 1), monomial s (p.coeff s) := by
          classical
          rw [hr_eq]
          have hsub0 : ∑ s ∈ p.support, monomial s (p.coeff s) - monomial 0 (p.coeff 0) =
              ∑ s ∈ p.support.erase 0, monomial s (p.coeff s) := by
            by_cases h0mem : (0 : Fin 2 →₀ ℕ) ∈ p.support
            · rw [← Finset.add_sum_erase _ _ h0mem, add_sub_cancel_left]
            · rw [notMem_support_iff.mp h0mem, map_zero, sub_zero, Finset.erase_eq_of_notMem h0mem]
          have hne10 : (Finsupp.single (1 : Fin 2) 1) ≠ 0 := by
            intro h
            simpa using DFunLike.congr_fun h 1
          rw [sub_add_eq_sub_sub, hsub0]
          by_cases h1mem : Finsupp.single (1 : Fin 2) 1 ∈ p.support.erase 0
          · rw [← Finset.add_sum_erase _ _ h1mem, add_sub_cancel_left]
          · have h1not : Finsupp.single (1 : Fin 2) 1 ∉ p.support := fun hm ↦
              h1mem (Finset.mem_erase.mpr ⟨hne10, hm⟩)
            rw [notMem_support_iff.mp h1not, map_zero, sub_zero, Finset.erase_eq_of_notMem h1mem]
        rw [hdecomp]
        refine Ideal.sum_mem I fun s hs ↦ ?_
        have hs1 : s ≠ Finsupp.single 1 1 := (Finset.mem_erase.mp hs).1
        have hs0 : s ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        have hsp : s ∈ p.support := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2
        exact hsum_mem s hsp hs0 hs1
      have hI_ker : I ≤ RingHom.ker φ.toRingHom := by
        rw [Ideal.span_le]
        rintro _ (rfl | rfl) <;> simp [RingHom.mem_ker, φ, hinr_sq]
      have hφr : φ r = 0 := by
        have hsub0 : φ (p - r) = 0 := hI_ker hmem_sub
        rw [map_sub, show φ p = 0 from hp, zero_sub, neg_eq_zero] at hsub0
        exact hsub0
      have hc0 : p.coeff 0 = 0 := by
        simpa [r, φ, TrivSqZeroExt.algebraMap_eq_inl] using congrArg TrivSqZeroExt.fst hφr
      have hc1 : p.coeff (Finsupp.single 1 1) = 0 := by
        simpa [r, φ, TrivSqZeroExt.algebraMap_eq_inl] using congrArg TrivSqZeroExt.snd hφr
      have hr0 : r = 0 := by simp [r, hc0, hc1]
      simpa [hr0] using hmem_sub
    · rw [Ideal.span_le]
      rintro _ (rfl | rfl) <;> simp [RingHom.mem_ker, φ, hinr_sq]
  exact (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := φ.toRingHom) hsurj)

private lemma subsingleton_primeSpectrum_trivSqZeroExt (F : Type u) [Field F] :
    Subsingleton (PrimeSpectrum (TrivSqZeroExt F F)) := by
  refine ⟨fun P Q ↦ PrimeSpectrum.ext (Ideal.ext fun z ↦ ?_)⟩
  have hmem (I : PrimeSpectrum (TrivSqZeroExt F F)) : z ∈ I.asIdeal ↔ z.fst = 0 := by
    let ε : TrivSqZeroExt F F := TrivSqZeroExt.inr 1
    have hε : ε ∈ I.asIdeal :=
      I.isPrime.mem_of_pow_mem 2 (by
        have hsq : ε ^ 2 = 0 := by ext <;> simp [ε, sq]
        simp [hsq])
    have hz_eq : z = TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inl z.snd * ε := by
      ext <;> simp [ε]
    refine ⟨fun hz ↦ ?_, fun h0 ↦ ?_⟩
    · by_contra hne
      have hsub : z - TrivSqZeroExt.inl z.snd * ε = TrivSqZeroExt.inl z.fst := by
        ext <;> simp [ε]
      have ha : TrivSqZeroExt.inl z.fst ∈ I.asIdeal := by
        have := I.asIdeal.sub_mem hz (I.asIdeal.mul_mem_left (TrivSqZeroExt.inl z.snd) hε)
        rwa [hsub] at this
      rw [← TrivSqZeroExt.algebraMap_eq_inl] at ha
      exact I.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ ha (Ne.isUnit hne |>.map _))
    · rw [hz_eq, h0, TrivSqZeroExt.inl_zero, zero_add]
      exact I.asIdeal.mul_mem_left (TrivSqZeroExt.inl z.snd) hε
  rw [hmem P, hmem Q]

private lemma doubleLine_geometry (F : Type u) [Field F] :
    let hG0 : ∀ i : Fin 0,
        ((Fin.elim0 : Fin 0 → MvPolynomial (Fin 3) F) i).IsHomogeneous (Fin.elim0 i) :=
      fun i ↦ i.elim0
    let hH : ((X 1 : MvPolynomial (Fin 3) F) ^ 2).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X F 1).pow 2
    let hZ : (X 0 : MvPolynomial (Fin 3) F).IsHomogeneous 1 := isHomogeneous_X F 0
    let W := MvPolynomial.projectiveIntersectionSubscheme hG0 hH hZ
    Nonempty W ∧ TauCeti.IsPureDimensional 0 W ∧ W.singularDim = 0 := by
  intro hG0 hH hZ W
  let I := MvPolynomial.homogeneousIntersectionIdeal hG0 hH hZ
  let J (j : Fin 3) : Ideal (MvPolynomial (Fin 2) F) :=
    I.toIdeal.map (TauCeti.dehomogenize (R := F) j)
  have hI0 : J 0 = ⊤ := by
    dsimp only [J]
    rw [MvPolynomial.map_dehomogenize_homogeneousIntersectionIdeal_zero, Ideal.eq_top_iff_one]
    exact Ideal.subset_span (by simp)
  have hI1 : J 1 = ⊤ := by
    dsimp only [J]
    rw [MvPolynomial.map_dehomogenize_homogeneousIntersectionIdeal_zero, Ideal.eq_top_iff_one]
    exact Ideal.subset_span (by simp)
  have hI2 : J 2 =
      Ideal.span ({(X 1 : MvPolynomial (Fin 2) F) ^ 2, X 0} : Set (MvPolynomial (Fin 2) F)) := by
    dsimp only [J]
    rw [MvPolynomial.map_dehomogenize_homogeneousIntersectionIdeal_zero]
    have hd1 : TauCeti.dehomogenize (2 : Fin 3) ((X 1 : MvPolynomial (Fin 3) F) ^ 2) =
        (X 1 : MvPolynomial (Fin 2) F) ^ 2 := by
      rw [map_pow, TauCeti.dehomogenize_X]
      rfl
    have hd0 : TauCeti.dehomogenize (2 : Fin 3) (X 0 : MvPolynomial (Fin 3) F) =
        (X 0 : MvPolynomial (Fin 2) F) := by
      rw [TauCeti.dehomogenize_X]
      rfl
    rw [hd1, hd0]
  have _ : Subsingleton (PrimeSpectrum (TrivSqZeroExt F F)) :=
    subsingleton_primeSpectrum_trivSqZeroExt F
  have hne_triv : Nonempty (PrimeSpectrum (TrivSqZeroExt F F)) := inferInstance
  have hne : Nonempty W := by
    let ι2 := Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 2))
      (I.mk_X_mem_quotientGrading 2) one_pos
    have : Nontrivial (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 2))) :=
      ((I.awayEquivDehomogenize 2).toRingEquiv.trans
        ((Ideal.quotEquivOfEq hI2).trans (doubleLineQuotEquiv F))).toEquiv.nontrivial
    obtain ⟨p⟩ : Nonempty (PrimeSpectrum
        (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 2)))) := inferInstance
    exact ⟨ι2 p⟩
  have hpure : TauCeti.IsPureDimensional 0 W := by
    rw [I.isPureDimensional_proj_iff]
    intro j
    fin_cases j
    · change TauCeti.IsPureDimensional 0 (PrimeSpectrum (MvPolynomial (Fin 2) F ⧸ J 0))
      have : Subsingleton (MvPolynomial (Fin 2) F ⧸ J 0) :=
        Ideal.Quotient.subsingleton_iff.mpr hI0
      exact TauCeti.isPureDimensional_of_isEmpty 0 _
    · change TauCeti.IsPureDimensional 0 (PrimeSpectrum (MvPolynomial (Fin 2) F ⧸ J 1))
      have : Subsingleton (MvPolynomial (Fin 2) F ⧸ J 1) :=
        Ideal.Quotient.subsingleton_iff.mpr hI1
      exact TauCeti.isPureDimensional_of_isEmpty 0 _
    · change TauCeti.IsPureDimensional 0 (PrimeSpectrum (MvPolynomial (Fin 2) F ⧸ J 2))
      let e2 := (Ideal.quotEquivOfEq hI2).trans (doubleLineQuotEquiv F)
      rw [(PrimeSpectrum.homeomorphOfRingEquiv e2).isPureDimensional_iff]
      have : DiscreteTopology (PrimeSpectrum (TrivSqZeroExt F F)) := inferInstance
      exact TauCeti.isPureDimensional_zero_of_discreteTopology _
  have hsing : W.singularDim = 0 := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      Scheme.singularDim_eq_natCast_iff_of_locallyOfFiniteType F 0,
      I.topologicalKrullDim_singularLocus_proj_eq_iSup]
    let e2 := (Ideal.quotEquivOfEq hI2).trans (doubleLineQuotEquiv F)
    have hhomeo :
        {p : PrimeSpectrum (TrivSqZeroExt F F) //
          p ∈ (TauCeti.Excellence.regularLocus (TrivSqZeroExt F F))ᶜ} ≃ₜ
          {q : PrimeSpectrum (MvPolynomial (Fin 2) F ⧸ J 2) //
            q ∈ (TauCeti.Excellence.regularLocus (MvPolynomial (Fin 2) F ⧸ J 2))ᶜ} := by
      refine Homeomorph.subtype (PrimeSpectrum.homeomorphOfRingEquiv e2.symm) fun p ↦ ?_
      rw [Set.mem_compl_iff, Set.mem_compl_iff]
      exact not_congr (Set.ext_iff.mp (TauCeti.Excellence.regularLocus_ringEquiv e2) p).symm
    refine le_antisymm (iSup_le fun j ↦ ?_) ?_
    · fin_cases j
      · change topologicalKrullDim
            ↥(TauCeti.Excellence.regularLocus (MvPolynomial (Fin 2) F ⧸ J 0))ᶜ ≤ 0
        have : Subsingleton (MvPolynomial (Fin 2) F ⧸ J 0) :=
          Ideal.Quotient.subsingleton_iff.mpr hI0
        have he : IsEmpty
            ↥(TauCeti.Excellence.regularLocus (MvPolynomial (Fin 2) F ⧸ J 0))ᶜ :=
          inferInstance
        rw [TauCeti.topologicalKrullDim_eq_bot_iff.mpr he]
        exact bot_le
      · change topologicalKrullDim
            ↥(TauCeti.Excellence.regularLocus (MvPolynomial (Fin 2) F ⧸ J 1))ᶜ ≤ 0
        have : Subsingleton (MvPolynomial (Fin 2) F ⧸ J 1) :=
          Ideal.Quotient.subsingleton_iff.mpr hI1
        have he : IsEmpty
            ↥(TauCeti.Excellence.regularLocus (MvPolynomial (Fin 2) F ⧸ J 1))ᶜ :=
          inferInstance
        rw [TauCeti.topologicalKrullDim_eq_bot_iff.mpr he]
        exact bot_le
      · change topologicalKrullDim
            ↥(TauCeti.Excellence.regularLocus (MvPolynomial (Fin 2) F ⧸ J 2))ᶜ ≤ 0
        rw [← hhomeo.isHomeomorph.topologicalKrullDim_eq]
        have : DiscreteTopology ↥(TauCeti.Excellence.regularLocus (TrivSqZeroExt F F))ᶜ :=
          inferInstance
        exact topologicalKrullDim_zero_of_discreteTopology _
    · apply le_iSup_of_le (2 : Fin 3)
      rw [← hhomeo.isHomeomorph.topologicalKrullDim_eq]
      obtain ⟨p0⟩ := hne_triv
      have hp0_mem : p0 ∈ (TauCeti.Excellence.regularLocus (TrivSqZeroExt F F))ᶜ := by
        rw [TauCeti.Excellence.regularLocus_trivSqZeroExt_eq_empty F, Set.compl_empty]
        exact Set.mem_univ p0
      have : Nonempty (TopologicalSpace.IrreducibleCloseds
          ↥(TauCeti.Excellence.regularLocus (TrivSqZeroExt F F))ᶜ) :=
        ⟨⟨closure {⟨p0, hp0_mem⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      exact Order.krullDim_nonneg
  exact ⟨hne, hpure, hsing⟩

/-- Closed-form evaluation on the double-line locus `H = X 1 ^ 2` (`d = 2`), `Z = X 0` (`e = 1`) on
`ℙ²_F` for the complexified quadratic character: the sum equals `q * (q - 1)`. -/
theorem sum_projHomogeneousRatio_doubleLine_quadraticChar_eq
    (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    (∑ᶠ P ∈ MvPolynomial.projectiveOpenComplSet F
        (Fin.elim0 : Fin 0 → MvPolynomial (Fin 3) F) (X 1 ^ 2) (X 0),
        ((quadraticChar F).ringHomComp (Int.castRingHom ℂ))
          (MvPolynomial.projHomogeneousRatio (X 1 ^ 2) (X 0) 2 1 P)) =
      ((Fintype.card F * (Fintype.card F - 1) : ℕ) : ℂ) := by
  have hH : ((X 1 : MvPolynomial (Fin 3) F) ^ 2).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X F 1).pow 2
  let χ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  rw [finsum_projectiveOpenComplSet_X_zero_eq hH χ]
  have hev (u v : F) : eval ![1, u, v] ((X 1 : MvPolynomial (Fin 3) F) ^ 2) = u ^ 2 := by simp
  simp_rw [hev]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  have h0 : (∑ _v : F, χ ((0 : F) ^ 2)) = 0 := by simp [χ]
  have hrest :
      (∑ u ∈ Finset.univ.erase (0 : F), ∑ _v : F, χ (u ^ 2)) =
        ((Fintype.card F * (Fintype.card F - 1) : ℕ) : ℂ) := by
    have hval : ∀ u ∈ Finset.univ.erase (0 : F),
        (∑ _v : F, χ (u ^ 2)) = (Fintype.card F : ℂ) := by
      intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      simp [χ, quadraticChar_sq_one' hu0]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul]
    push_cast
    ring
  rw [h0, zero_add, hrest]

/-- **standard Lean axioms Sharpness Counterexample 2 (Necessity of Scheme-Theoretic
  `singularDim`)**:
there exist a finite field `F` (`GaloisField 3 16`, `q = 3 ^ 16`) of odd cardinality and a
complexified quadratic character `χ : MulChar F ℂ` (`χ ≠ 1`, `χ ^ 1 ≠ 1`) such that on `ℙ²_F` with
`H = X 1 ^ 2` (`d = 2`) and `Z = X 0` (`e = 1`), all hypotheses of
`rojasLeon_singular_mulChar_sum_le` hold with scheme-theoretic `W.singularDim = 0`, while
replacing `W.singularDim` by the smooth value `-1` (`3 * 6 ^ 4 * q ^ (3 / 2)`) is false. -/
theorem exists_not_smooth_rojasLeon_bound_doubleLine :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (χ : MulChar F ℂ),
      let hG0 : ∀ i : Fin 0,
          ((Fin.elim0 : Fin 0 → MvPolynomial (Fin 3) F) i).IsHomogeneous (Fin.elim0 i) :=
        fun i ↦ i.elim0
      let hH : ((X 1 : MvPolynomial (Fin 3) F) ^ 2).IsHomogeneous 2 := by
        simpa using (isHomogeneous_X F 1).pow 2
      let hZ : (X 0 : MvPolynomial (Fin 3) F).IsHomogeneous 1 := isHomogeneous_X F 0
      let W := MvPolynomial.projectiveIntersectionSubscheme hG0 hH hZ
      χ ≠ 1 ∧ χ ^ 1 ≠ 1 ∧ Nat.Coprime 2 1 ∧ Nat.Coprime 1 (ringChar F) ∧
        Nonempty W ∧ TauCeti.IsPureDimensional 0 W ∧ W.singularDim = 0 ∧
        ¬ (‖∑ᶠ P ∈ MvPolynomial.projectiveOpenComplSet F
              (Fin.elim0 : Fin 0 → MvPolynomial (Fin 3) F) (X 1 ^ 2) (X 0),
              χ (MvPolynomial.projHomogeneousRatio (X 1 ^ 2) (X 0) 2 1 P)‖ ≤
            3 * (6 : ℝ) ^ 4 * (Nat.card F : ℝ) ^ ((3 : ℝ) / 2)) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let F := GaloisField 3 16
  let _ : Fintype F := Fintype.ofFinite F
  let χ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hcard : Nat.card F = 3 ^ 16 := GaloisField.card 3 16 (by decide)
  have hchar3 : ringChar F = 3 := by
    have : CharP F 3 := inferInstance
    exact ringChar.eq F 3
  have hchar : ringChar F ≠ 2 := by omega
  have hχ : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hchar)
  obtain ⟨hne, hpure, hsing⟩ := doubleLine_geometry F
  refine ⟨F, inferInstance, inferInstance, χ, hχ, by simpa using hχ, by decide,
    Nat.coprime_one_left _, hne, hpure, hsing, ?_⟩
  rw [sum_projHomogeneousRatio_doubleLine_quadraticChar_eq F, Complex.norm_natCast,
    ← Nat.card_eq_fintype_card, hcard, not_le]
  exact galoisField_three_sixteen_exceeds

end CharacterSumBenchmarks

end AlgebraicGeometry
