module

public import Mathlib.Data.ZMod.Units
public import PaperLib.LowDimTopology.Heegaard.Splitting
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.LowDimTopology.DehnSurgery.Cosmetic
public import TauCeti.LowDimTopology.DehnSurgery.LensSpace
public import TauCeti.LowDimTopology.Heegaard.DehnFilling.Basic
public import TauCeti.LowDimTopology.Heegaard.DehnFilling.Diagram
public import TauCeti.LowDimTopology.Heegaard.DehnFilling.FirstHomology

import TauCeti.Geometry.Sphere.Connected

/-!
# Complete Unknot Surgery Classification and Cosmetic Surgery Sharpness

This module establishes the complete rational surgery classification and Heegaard genus / `S³`
recognition dichotomy on the standard unknot in `S³ ⊆ ℝ⁴`, proves homological orientation
compatibility of every `-1 / n`-surgery filling `TauCeti.unknotInvIntDehnFilling n`, relates the
degree of a homeomorphism between oriented manifolds to `HomologicalOrientation.comap`, constructs
an orientation-reversing hyperplane reflection of `S³`, and deduces that all `(1, -n)` slopes on
the unknot are simultaneously purely and chirally cosmetic — proving sharpness of the knot
nontriviality hypothesis in `TauCeti.CosmeticSurgeryConjecture`,
`TauCeti.NiWuCosmeticSurgeryTheorem`, and `TauCeti.HanselmanCosmeticSurgeryTheorem`.

## Main declarations

* `TauCeti.DehnFilling.changeSlope`, `TauCeti.unknotRatLensWeights`,
  `TauCeti.unknotRatLensDehnFilling`,
  `TauCeti.exists_torusHomeomorph_eq_unknotRatLensDehnFilling_gluing`,
  `TauCeti.DehnFilling.nonempty_homeomorph_lensSpace_of_unknot_rat`:
  slope reindexing and unified rational lens space realization and uniqueness for `r ≠ 0` in `ℚ`.
* `TauCeti.unknotInvIntSlope`, `TauCeti.value_unknotInvIntSlope`, `TauCeti.unknotInvIntSlope_inj`,
  `TauCeti.DehnFilling.nonempty_heegaardSplitting_of_unknot`,
  `TauCeti.DehnFilling.heegaardGenus_eq_zero_iff_of_unknot`,
  `TauCeti.DehnFilling.heegaardGenus_eq_one_iff_of_unknot`,
  `TauCeti.DehnFilling.nonempty_homeomorph_sphere_iff_of_unknot`:
  `(1, -n)` slope arithmetic and complete Heegaard genus and `S³`-recognition dichotomy.
* `TauCeti.unknotOpenExteriorHomeomorph`, `TauCeti.isOrientationCompatible_unknotInvIntDehnFilling`:
  open unknot exterior connectivity and orientation compatibility of `unknotInvIntDehnFilling n`.
* `TauCeti.HomologicalOrientation.comap_homeomorph_eq_neg_of_degree_eq_neg_one`,
  `TauCeti.sphereReflectionHomeomorph`, `TauCeti.degree_sphereReflectionHomeomorph`,
  `TauCeti.comap_sphereReflectionHomeomorph`, `TauCeti.exists_homeomorph_sphere_comap_eq_neg`,
  `TauCeti.isPurelyCosmetic_unknotInvIntSlope`, `TauCeti.isChirallyCosmetic_unknotInvIntSlope`,
  `TauCeti.exists_isPurelyCosmetic_unknot_not_eq_neg`:
  orientation reversal of `S³` and purely / chirally cosmetic slope families on the unknot.

## References

* Velibor Bojković, Jovana Nikolić, Mladen Zekić, *A note on rational surgeries on a Hopf link*,
  arXiv:2410.13014 (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Function Metric Module Set Topology
open scoped Manifold OnePoint

namespace TauCeti

/-! ### 1. Slope Reindexing and Unified Rational Lens Space Surgery on the Unknot -/

namespace DehnFilling

section ChangeSlope

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : Circle → X} {Φ : SolidTorus → X}
  {h : IsSolidTorusNeighborhood f Φ} {s s' : Slope h.framedBoundaryTorus.H}
  {Y : Type*} [TopologicalSpace Y]

/-- Reindex a `TauCeti.DehnFilling` along an equality of slopes `s = s'` while keeping the
underlying embeddings and boundary-torus gluing judgmentally unchanged. -/
def changeSlope (F : DehnFilling h s Y) (hs : s = s') : DehnFilling h s' Y where
  exteriorEmbedding := F.exteriorEmbedding
  isClosedEmbedding_exteriorEmbedding := F.isClosedEmbedding_exteriorEmbedding
  solidTorusEmbedding := F.solidTorusEmbedding
  isClosedEmbedding_solidTorusEmbedding := F.isClosedEmbedding_solidTorusEmbedding
  gluing := F.gluing
  exteriorEmbedding_exteriorBoundaryInclusion := F.exteriorEmbedding_exteriorBoundaryInclusion
  range_union_range := F.range_union_range
  range_inter_range_subset := F.range_inter_range_subset
  fillingSlope_gluing := F.fillingSlope_gluing.trans hs

/-- Definitional unfolding of `TauCeti.DehnFilling.changeSlope`. -/
theorem changeSlope_def (F : DehnFilling h s Y) (hs : s = s') :
    F.changeSlope hs =
      ⟨F.exteriorEmbedding, F.isClosedEmbedding_exteriorEmbedding, F.solidTorusEmbedding,
        F.isClosedEmbedding_solidTorusEmbedding, F.gluing,
        F.exteriorEmbedding_exteriorBoundaryInclusion, F.range_union_range,
        F.range_inter_range_subset, F.fillingSlope_gluing.trans hs⟩ := (rfl)

/-- Reindexing a Dehn filling along a slope equality preserves `exteriorEmbedding`. -/
@[simp, grind =]
theorem changeSlope_exteriorEmbedding (F : DehnFilling h s Y) (hs : s = s') :
    (F.changeSlope hs).exteriorEmbedding = F.exteriorEmbedding := (rfl)

/-- Reindexing a Dehn filling along a slope equality preserves `solidTorusEmbedding`. -/
@[simp, grind =]
theorem changeSlope_solidTorusEmbedding (F : DehnFilling h s Y) (hs : s = s') :
    (F.changeSlope hs).solidTorusEmbedding = F.solidTorusEmbedding := (rfl)

/-- Reindexing a Dehn filling along a slope equality preserves `gluing`. -/
@[simp, grind =]
theorem changeSlope_gluing (F : DehnFilling h s Y) (hs : s = s') :
    (F.changeSlope hs).gluing = F.gluing := (rfl)

/-- Reindexing a Dehn filling along a slope equality preserves `openExteriorEmbedding`. -/
@[simp, grind =]
theorem changeSlope_openExteriorEmbedding (F : DehnFilling h s Y) (hs : s = s') :
    (F.changeSlope hs).openExteriorEmbedding = F.openExteriorEmbedding := by ext x; simp

/-- Reindexing a Dehn filling along `rfl` is the identity. -/
@[simp]
theorem changeSlope_rfl (F : DehnFilling h s Y) : F.changeSlope rfl = F := (rfl)

end ChangeSlope

end DehnFilling

section RationalLensSurgery

/-- For a nonzero rational `r`, `(r.num.natAbs : ℤ)` and `r.num.sign * (r.den : ℤ)` are coprime. -/
theorem isCoprime_natAbs_num_sign_mul_den {r : ℚ} (hr : r ≠ 0) :
    IsCoprime (r.num.natAbs : ℤ) (r.num.sign * (r.den : ℤ)) := by
  have hcop : IsCoprime (r.num.natAbs : ℤ) (r.den : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]; exact r.reduced
  rcases lt_or_gt_of_ne (Rat.num_ne_zero.mpr hr) with hlt | hgt
  · simpa [Int.sign_eq_neg_one_of_neg hlt] using hcop.neg_right
  · simpa [Int.sign_eq_one_of_pos hgt] using hcop

/-- For `r ≠ 0` in `ℚ`, `((r.num.natAbs : ℤ), r.num.sign * (r.den : ℤ))` has slope value `r`. -/
theorem slopeValue_natAbs_num_sign_mul_den {r : ℚ} (hr : r ≠ 0) :
    slopeValue ((r.num.natAbs : ℤ), r.num.sign * (r.den : ℤ)) = (r : OnePoint ℚ) := by
  have hden : (r.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr r.den_ne_zero
  rcases lt_or_gt_of_ne (Rat.num_ne_zero.mpr hr) with hlt | hgt
  · have hpair : ((r.num.natAbs : ℤ), r.num.sign * (r.den : ℤ)) = -(r.num, (r.den : ℤ)) := by
      rw [Int.ofNat_natAbs_of_nonpos hlt.le, Int.sign_eq_neg_one_of_neg hlt, neg_one_mul]; rfl
    rw [hpair, slopeValue_neg, slopeValue_of_snd_ne_zero hden, Int.cast_natCast, Rat.num_div_den]
  · rw [Int.natAbs_of_nonneg hgt.le, Int.sign_eq_one_of_pos hgt, one_mul,
      slopeValue_of_snd_ne_zero hden, Int.cast_natCast, Rat.num_div_den]

/-- Unit weights `![ℓ₀, -(r.num.sign * r.den) * ℓ₀]` in `(ZMod r.num.natAbs)ˣ` realizing the lens
space `L(|p|; ℓ₀, -sgn(p) q ℓ₀)` of `r`-surgery on the standard unknot for any nonzero rational
`r = p / q : ℚ` and any unit `ℓ₀ : (ZMod r.num.natAbs)ˣ`. -/
def unknotRatLensWeights (r : ℚ) (hr : r ≠ 0) (ℓ₀ : (ZMod r.num.natAbs)ˣ) :
    Fin 2 → (ZMod r.num.natAbs)ˣ :=
  ![ℓ₀, -((ZMod.isUnit_intCast_iff_isCoprime (r.num.sign * (r.den : ℤ)) r.num.natAbs).mpr
    (isCoprime_natAbs_num_sign_mul_den hr)).unit * ℓ₀]

/-- Definitional unfolding of `TauCeti.unknotRatLensWeights`. -/
theorem unknotRatLensWeights_def (r : ℚ) (hr : r ≠ 0) (ℓ₀ : (ZMod r.num.natAbs)ˣ) :
    unknotRatLensWeights r hr ℓ₀ =
      ![ℓ₀, -((ZMod.isUnit_intCast_iff_isCoprime (r.num.sign * (r.den : ℤ)) r.num.natAbs).mpr
        (isCoprime_natAbs_num_sign_mul_den hr)).unit * ℓ₀] := (rfl)

/-- The `0`-th lens-space weight of `unknotRatLensWeights r hr ℓ₀` is `ℓ₀`. -/
@[simp, grind =]
theorem unknotRatLensWeights_zero (r : ℚ) (hr : r ≠ 0) (ℓ₀ : (ZMod r.num.natAbs)ˣ) :
    unknotRatLensWeights r hr ℓ₀ 0 = ℓ₀ := (rfl)

/-- The `1`-st lens-space weight of `unknotRatLensWeights r hr ℓ₀` in `ZMod r.num.natAbs` equals
`-(r.num.sign * r.den) * ℓ₀`. -/
@[simp, grind =]
theorem coe_unknotRatLensWeights_one (r : ℚ) (hr : r ≠ 0) (ℓ₀ : (ZMod r.num.natAbs)ˣ) :
    (unknotRatLensWeights r hr ℓ₀ 1 : ZMod r.num.natAbs) =
      -((r.num.sign * (r.den : ℤ) : ℤ) : ZMod r.num.natAbs) * (ℓ₀ : ZMod r.num.natAbs) := by
  simp [unknotRatLensWeights_def]

/-- Congruence relating the two lens-space weights of `unknotRatLensWeights r hr ℓ₀` modulo
`r.num.natAbs`. -/
theorem coe_unknotRatLensWeights_one_eq_neg_mul_zero (r : ℚ) (hr : r ≠ 0)
    (ℓ₀ : (ZMod r.num.natAbs)ˣ) :
    (unknotRatLensWeights r hr ℓ₀ 1 : ZMod r.num.natAbs) =
      -((r.num.sign * (r.den : ℤ) : ℤ) : ZMod r.num.natAbs) *
        (unknotRatLensWeights r hr ℓ₀ 0 : ZMod r.num.natAbs) := by
  rw [unknotRatLensWeights_zero, coe_unknotRatLensWeights_one]

/-- **Unified rational lens space Dehn filling of the unknot (`r ≠ 0`).** For every nonzero
rational `r : ℚ` and every unit `ℓ₀ : (ZMod r.num.natAbs)ˣ`,
`LensSpace r.num.natAbs (unknotRatLensWeights r hr ℓ₀)` carries an explicit matrix-glued Dehn
filling of the unknot exterior along `(r : OnePoint ℚ)`. -/
def unknotRatLensDehnFilling (r : ℚ) (hr : r ≠ 0) [NeZero r.num.natAbs]
    (ℓ₀ : (ZMod r.num.natAbs)ˣ) :
    DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
        (r : OnePoint ℚ))
      (LensSpace r.num.natAbs (unknotRatLensWeights r hr ℓ₀)) :=
  (unknotLensSpaceDehnFilling r.num.natAbs (unknotRatLensWeights r hr ℓ₀)
      (isCoprime_natAbs_num_sign_mul_den hr).choose_spec.choose_spec
      (coe_unknotRatLensWeights_one_eq_neg_mul_zero r hr ℓ₀)).changeSlope
    (congrArg isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
      (slopeValue_natAbs_num_sign_mul_den hr))

/-- Definitional unfolding of `TauCeti.unknotRatLensDehnFilling`. -/
theorem unknotRatLensDehnFilling_def (r : ℚ) (hr : r ≠ 0) [NeZero r.num.natAbs]
    (ℓ₀ : (ZMod r.num.natAbs)ˣ) :
    unknotRatLensDehnFilling r hr ℓ₀ =
      (unknotLensSpaceDehnFilling r.num.natAbs (unknotRatLensWeights r hr ℓ₀)
        (isCoprime_natAbs_num_sign_mul_den hr).choose_spec.choose_spec
        (coe_unknotRatLensWeights_one_eq_neg_mul_zero r hr ℓ₀)).changeSlope
        (congrArg isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
          (slopeValue_natAbs_num_sign_mul_den hr)) := (rfl)

/-- The boundary-torus gluing of `unknotRatLensDehnFilling r hr ℓ₀` is the determinant-one
`torusGluing` attached to the Bézout identity for `(|p|, sgn(p) q)`. -/
@[simp, grind =]
theorem unknotRatLensDehnFilling_gluing (r : ℚ) (hr : r ≠ 0) [NeZero r.num.natAbs]
    (ℓ₀ : (ZMod r.num.natAbs)ˣ) :
    (unknotRatLensDehnFilling r hr ℓ₀).gluing =
      torusGluing (r.num.natAbs : ℤ) (r.num.sign * (r.den : ℤ))
        (isCoprime_natAbs_num_sign_mul_den hr).choose
        (isCoprime_natAbs_num_sign_mul_den hr).choose_spec.choose
        (isCoprime_natAbs_num_sign_mul_den hr).choose_spec.choose_spec := by
  rw [unknotRatLensDehnFilling_def, DehnFilling.changeSlope_gluing,
    unknotLensSpaceDehnFilling_gluing]

/-- The gluing of `unknotRatLensDehnFilling r hr ℓ₀` is a matrix torus homeomorphism
`A.torusHomeomorph` for an explicit `A : GL (Fin 2) ℤ`. -/
theorem exists_torusHomeomorph_eq_unknotRatLensDehnFilling_gluing (r : ℚ) (hr : r ≠ 0)
    [NeZero r.num.natAbs] (ℓ₀ : (ZMod r.num.natAbs)ˣ) :
    ∃ A : GL (Fin 2) ℤ, (unknotRatLensDehnFilling r hr ℓ₀).gluing = A.torusHomeomorph := by
  obtain ⟨A, -, hA⟩ := exists_torusHomeomorph_eq_torusGluing (r.num.natAbs : ℤ)
    (r.num.sign * (r.den : ℤ)) (isCoprime_natAbs_num_sign_mul_den hr).choose
    (isCoprime_natAbs_num_sign_mul_den hr).choose_spec.choose
    (isCoprime_natAbs_num_sign_mul_den hr).choose_spec.choose_spec
  exact ⟨A, (unknotRatLensDehnFilling_gluing r hr ℓ₀).trans hA.symm⟩

/-- **Uniqueness of rational surgery on the unknot (`r ≠ 0`).** For every nonzero rational `r : ℚ`
and every unit `ℓ₀ : (ZMod r.num.natAbs)ˣ`, every matrix-isotopic Dehn filling of the unknot
exterior along `(r : OnePoint ℚ)` is homeomorphic to
`LensSpace r.num.natAbs (unknotRatLensWeights r hr ℓ₀)`. -/
theorem DehnFilling.nonempty_homeomorph_lensSpace_of_unknot_rat {r : ℚ} (hr : r ≠ 0)
    [NeZero r.num.natAbs] (ℓ₀ : (ZMod r.num.natAbs)ˣ) {Y : Type*} [TopologicalSpace Y]
    (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
        (r : OnePoint ℚ)) Y)
    {A : GL (Fin 2) ℤ}
    (hA : Isotopic F.gluing.toContinuousMap A.torusHomeomorph.toContinuousMap) :
    Nonempty (Y ≃ₜ LensSpace r.num.natAbs (unknotRatLensWeights r hr ℓ₀)) := by
  have hslope := congrArg
    isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
    (slopeValue_natAbs_num_sign_mul_den hr).symm
  exact (F.changeSlope hslope).nonempty_homeomorph_lensSpace_of_unknot_slopeValue
    (coe_unknotRatLensWeights_one_eq_neg_mul_zero r hr ℓ₀)
    (by simpa only [DehnFilling.changeSlope_gluing] using hA)

end RationalLensSurgery

/-! ### 2. The `(1, -n)` Slopes and Complete Heegaard Genus & `S³`-Recognition Dichotomy -/

section Dichotomy

/-- The slope on the boundary torus of `TauCeti.unknotSolidTorus` represented by the `(1, -n)`
curve, i.e. the filling slope of `TauCeti.unknotInvIntDehnFilling n`. -/
def unknotInvIntSlope (n : ℤ) :
    Slope isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.H :=
  Slope.mk
    (FramedBoundaryTorus.torusCurveClass
      isSolidTorusNeighborhood_unknotSolidTorus.exteriorFrontierHomeomorph 1 (-n))
    ((FramedBoundaryTorus.isPrimitive_torusCurveClass_iff _ 1 (-n)).2 isCoprime_one_left)

/-- Definitional unfolding of `TauCeti.unknotInvIntSlope`. -/
theorem unknotInvIntSlope_def (n : ℤ) :
    unknotInvIntSlope n =
      Slope.mk
        (FramedBoundaryTorus.torusCurveClass
          isSolidTorusNeighborhood_unknotSolidTorus.exteriorFrontierHomeomorph 1 (-n))
        ((FramedBoundaryTorus.isPrimitive_torusCurveClass_iff _ 1 (-n)).2 isCoprime_one_left) :=
  (rfl)

/-- The slope value of `unknotInvIntSlope n` on the standard unknot framing is
`slopeValue (1, -n)`. -/
@[simp, grind =]
theorem value_unknotInvIntSlope (n : ℤ) :
    isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.value (unknotInvIntSlope n) =
      slopeValue (1, -n) :=
  FramedBoundaryTorus.value_mk_torusCurveClass _ isCoprime_one_left

/-- At `n = 0`, `unknotInvIntSlope 0` is the meridian slope of `TauCeti.unknotSolidTorus`. -/
@[simp]
theorem unknotInvIntSlope_zero :
    unknotInvIntSlope 0 =
      isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.meridian := by
  apply isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.injective
  rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
    value_unknotInvIntSlope, FramedBoundaryTorus.value_meridian, neg_zero,
    slopeValue_of_snd_eq_zero rfl]

/-- Because `TauCeti.unknotSolidTorus` has framing number `0`, slope values in the preferred
framing coincide with slope values in `framedBoundaryTorus`. -/
theorem preferredFramedBoundaryTorus_unknotSolidTorus_value
    (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))
    (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))
    (s : Slope isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.H) :
    (isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus h₁ h₂).value s =
      isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.value s := by
  change (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.shiftLongitude
      (-isSolidTorusNeighborhood_unknotSolidTorus.framingNumber h₁ h₂)).value s = _
  rw [framingNumber_unknotSolidTorus, neg_zero, FramedBoundaryTorus.value_shiftLongitude]
  cases isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.value s <;> simp

/-- **Injectivity of `(1, -n)` slopes**: `unknotInvIntSlope m = unknotInvIntSlope n ↔ m = n`. -/
@[simp, grind =]
theorem unknotInvIntSlope_inj {m n : ℤ} :
    unknotInvIntSlope m = unknotInvIntSlope n ↔ m = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hval := congrArg isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.value h
  rw [value_unknotInvIntSlope, value_unknotInvIntSlope] at hval
  by_cases hm : m = 0
  · subst hm; by_contra h0n
    rw [neg_zero, slopeValue_of_snd_eq_zero rfl,
      slopeValue_of_snd_ne_zero (neg_ne_zero.mpr (Ne.symm h0n))] at hval
    exact OnePoint.coe_ne_infty _ hval.symm
  · have hm' : (-m : ℤ) ≠ 0 := neg_ne_zero.mpr hm
    have hn : n ≠ 0 := fun hn0 ↦ by
      rw [hn0, neg_zero, slopeValue_of_snd_eq_zero (v := (1, 0)) rfl,
        slopeValue_of_snd_ne_zero hm'] at hval
      exact OnePoint.coe_ne_infty _ hval
    have hn' : (-n : ℤ) ≠ 0 := neg_ne_zero.mpr hn
    rw [slopeValue_of_snd_ne_zero hm', slopeValue_of_snd_ne_zero hn', OnePoint.coe_eq_coe] at hval
    have hcast : ((-m : ℤ) : ℚ) = ((-n : ℤ) : ℚ) := by
      field_simp [Int.cast_ne_zero.mpr hm', Int.cast_ne_zero.mpr hn'] at hval; exact hval.symm
    exact neg_injective (Int.cast_injective hcast)

/-- An extended rational `x : OnePoint ℚ` equals `slopeValue (1, n)` for some `n : ℤ` if and only
if `x = ∞` or `x = ((n : ℚ)⁻¹ : ℚ)` for some nonzero `n : ℤ`. -/
theorem exists_eq_slopeValue_one_iff {x : OnePoint ℚ} :
    (∃ n : ℤ, x = slopeValue (1, n)) ↔
      x = ∞ ∨ ∃ n : ℤ, n ≠ 0 ∧ x = (((n : ℚ)⁻¹ : ℚ) : OnePoint ℚ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    by_cases hn : n = 0
    · exact Or.inl (by simp [hn])
    · exact Or.inr ⟨n, hn, by simp [hn]⟩
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · exact ⟨0, (slopeValue_of_snd_eq_zero rfl).symm⟩
    · exact ⟨n, by simp [hn]⟩

/-- For `r ≠ 0` in `ℚ`, `r.num.natAbs = 1` iff `(r : OnePoint ℚ) = slopeValue (1, n)` for some
`n : ℤ`. -/
theorem natAbs_num_eq_one_iff_exists_slopeValue {r : ℚ} (hr : r ≠ 0) :
    r.num.natAbs = 1 ↔ ∃ n : ℤ, (r : OnePoint ℚ) = slopeValue (1, n) := by
  refine ⟨fun habs ↦ ⟨r.num.sign * (r.den : ℤ), ?_⟩, ?_⟩
  · have h := (slopeValue_natAbs_num_sign_mul_den hr).symm
    rwa [habs, Nat.cast_one] at h
  · rw [exists_eq_slopeValue_one_iff]
    rintro (hinf | ⟨n, hn, hcoe⟩)
    · exact (OnePoint.coe_ne_infty r hinf).elim
    · have hr' : r = (n : ℚ)⁻¹ := OnePoint.coe_eq_coe.mp hcoe
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · set k : ℕ := (-n).toNat
        have hpos : 0 < k := by omega
        have hn_eq : n = -(k : ℤ) := by omega
        rw [hr', hn_eq, Int.cast_neg, Int.cast_natCast, inv_neg, Rat.neg_num, Int.natAbs_neg,
          Rat.inv_natCast_num_of_pos hpos]; rfl
      · set k : ℕ := n.toNat
        have hpos : 0 < k := by omega
        have hn_eq : n = (k : ℤ) := by omega
        rw [hr', hn_eq, Int.cast_natCast, Rat.inv_natCast_num_of_pos hpos]; rfl

namespace DehnFilling

/-- Every Dehn filling `Y` of the standard unknot admits a Heegaard splitting (its canonical
genus-one splitting into the unknot exterior and the filling solid torus). -/
theorem nonempty_heegaardSplitting_of_unknot {Y : Type*} [TopologicalSpace Y]
    {s : Slope isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.H}
    (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus s Y) :
    Nonempty (HeegaardSplitting Y) :=
  ⟨F.heegaardSplitting unknotExteriorHomeomorph fun q ↦
    ⟨q.swap, (unknotExteriorHomeomorph_exteriorBoundaryInclusion q).symm⟩⟩

private theorem nonempty_homeomorph_sphere_of_slopeValue_one {Y : Type*} [TopologicalSpace Y]
    (n : ℤ)
    (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
        (slopeValue (1, n))) Y)
    {A : GL (Fin 2) ℤ}
    (hA : Isotopic F.gluing.toContinuousMap A.torusHomeomorph.toContinuousMap) :
    Nonempty (Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hslope : isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
      (slopeValue (1, n)) = unknotInvIntSlope (-n) := by
    apply isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.injective
    rw [Equiv.apply_symm_apply, FramedBoundaryTorus.slopeEquiv_apply, value_unknotInvIntSlope,
      neg_neg]
  have htrans : Isotopic (unknotInvIntDehnFilling (-n)).gluing.toContinuousMap
      (Matrix.GeneralLinearGroup.transvection 1 0 (by decide) (- -n)
        ).torusHomeomorph.toContinuousMap := by
    rw [unknotInvIntDehnFilling_gluing]
    exact Isotopic.refl _
      (Matrix.GeneralLinearGroup.transvection 1 0 (by decide) (- -n)).torusHomeomorph.isEmbedding
  obtain ⟨e, -⟩ := (F.changeSlope hslope).exists_homeomorph_of_isotopic_torusHomeomorph
    (unknotInvIntDehnFilling (-n)) (by simpa only [changeSlope_gluing] using hA) htrans
  exact ⟨e⟩

/-- **Complete Heegaard genus zero dichotomy on the unknot.**
For every `x : OnePoint ℚ` and every matrix-isotopic Dehn filling `F` of the unknot along `x`,
`heegaardGenus Y = 0` if and only if `x = slopeValue (1, n)` for some `n : ℤ`. -/
theorem heegaardGenus_eq_zero_iff_of_unknot {Y : Type*} [TopologicalSpace Y]
    [Nonempty (HeegaardSplitting Y)] {x : OnePoint ℚ}
    (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm x) Y)
    {A : GL (Fin 2) ℤ}
    (hA : Isotopic F.gluing.toContinuousMap A.torusHomeomorph.toContinuousMap) :
    heegaardGenus Y = 0 ↔ ∃ n : ℤ, x = slopeValue (1, n) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨fun hg0 ↦ ?_, ?_⟩
  · induction x with
    | infty => exact ⟨0, (slopeValue_of_snd_eq_zero rfl).symm⟩
    | coe r =>
      by_cases hr : r = 0
      · subst hr
        have hlong : isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
            ((0 : ℚ) : OnePoint ℚ) =
            isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.longitude := by
          apply isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.injective
          rw [Equiv.apply_symm_apply, FramedBoundaryTorus.slopeEquiv_apply,
            FramedBoundaryTorus.value_longitude]
        obtain ⟨e⟩ :=
          (F.changeSlope hlong).nonempty_homeomorph_circle_prod_sphere_of_unknot_longitude
            (by simpa only [changeSlope_gluing] using hA)
        exact absurd (hg0.symm.trans ((heegaardGenus_congr e).trans
          heegaardGenus_circle_prod_sphere)) Nat.zero_ne_one
      · have : NeZero r.num.natAbs := ⟨Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hr)⟩
        obtain ⟨e⟩ := F.nonempty_homeomorph_lensSpace_of_unknot_rat hr
          (1 : (ZMod r.num.natAbs)ˣ) hA
        refine (natAbs_num_eq_one_iff_exists_slopeValue hr).mp ?_
        rw [← LensSpace.heegaardGenus_eq_zero_iff r.num.natAbs
          (unknotRatLensWeights r hr (1 : (ZMod r.num.natAbs)ˣ)), ← heegaardGenus_congr e]
        exact hg0
  · rintro ⟨n, rfl⟩
    obtain ⟨e⟩ := F.nonempty_homeomorph_sphere_of_slopeValue_one n hA
    exact (heegaardGenus_congr e).trans heegaardGenus_sphere

/-- **Complete Heegaard genus one dichotomy on the unknot.**
For every `x : OnePoint ℚ` and every matrix-isotopic Dehn filling `F` of the unknot along `x`,
`heegaardGenus Y = 1` if and only if `x` is not of the form `slopeValue (1, n)` (`n : ℤ`). -/
theorem heegaardGenus_eq_one_iff_of_unknot {Y : Type*} [TopologicalSpace Y]
    [Nonempty (HeegaardSplitting Y)] {x : OnePoint ℚ}
    (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm x) Y)
    {A : GL (Fin 2) ℤ}
    (hA : Isotopic F.gluing.toContinuousMap A.torusHomeomorph.toContinuousMap) :
    heegaardGenus Y = 1 ↔ ¬ ∃ n : ℤ, x = slopeValue (1, n) := by
  have hle : heegaardGenus Y ≤ 1 := F.heegaardGenus_le_one_of_unknot
  rw [← F.heegaardGenus_eq_zero_iff_of_unknot hA]; omega

/-- **Complete `S³`-recognition theorem for surgeries on the unknot
(Gordon–Luecke unknot case).** A matrix-isotopic Dehn filling
`Y` of the standard unknot along `x : OnePoint ℚ` is homeomorphic to `S³` if and only if
`x = slopeValue (1, n)` for some `n : ℤ`. -/
theorem nonempty_homeomorph_sphere_iff_of_unknot {Y : Type*} [TopologicalSpace Y] {x : OnePoint ℚ}
    (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm x) Y)
    {A : GL (Fin 2) ℤ}
    (hA : Isotopic F.gluing.toContinuousMap A.torusHomeomorph.toContinuousMap) :
    Nonempty (Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      ∃ n : ℤ, x = slopeValue (1, n) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨finrank_euclideanSpace_fin⟩
  have : Nonempty (HeegaardSplitting Y) := F.nonempty_heegaardSplitting_of_unknot
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · rw [← F.heegaardGenus_eq_zero_iff_of_unknot hA, heegaardGenus_congr e]
    exact heegaardGenus_sphere
  · subst hn; exact F.nonempty_homeomorph_sphere_of_slopeValue_one n hA

end DehnFilling

end Dichotomy

/-! ### 3. Open Exterior Connectivity and Orientation Compatibility of `-1 / n`-Surgery -/

section OrientationCompatibility

private theorem symm_unknotExteriorHomeomorph_mem_openExterior_iff (p : SolidTorus) :
    (unknotExteriorHomeomorph.symm p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        isSolidTorusNeighborhood_unknotSolidTorus.openExterior ↔
      ‖(p.1 : ℂ)‖ < 1 := by
  rw [IsSolidTorusNeighborhood.mem_openExterior, ← mem_compl_iff,
    ← knotExterior_sdiff_range unknotSolidTorus, mem_sdiff]
  refine ⟨fun ⟨_, hnot⟩ ↦ ?_, fun hlt ↦ ⟨(unknotExteriorHomeomorph.symm p).property, ?_⟩⟩
  · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.property) fun hnorm ↦ hnot ?_
    obtain ⟨q, rfl⟩ := SolidTorus.range_boundaryInclusion.symm.subset hnorm
    exact ⟨q.swap, (unknotExteriorHomeomorph_symm_boundaryInclusion q).symm⟩
  · rintro ⟨q, hq⟩
    have heq : (unknotExteriorHomeomorph.symm p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        unknotExteriorHomeomorph.symm (SolidTorus.boundaryInclusion q.swap) := by
      rw [unknotExteriorHomeomorph_symm_boundaryInclusion, Prod.swap_swap]; exact hq.symm
    rw [unknotExteriorHomeomorph.symm.injective (Subtype.ext heq),
      SolidTorus.coe_boundaryInclusion_fst, Circle.norm_coe] at hlt
    exact lt_irrefl 1 hlt

/-- The open exterior of the standard solid torus neighbourhood of the unknot is homeomorphic to
the open solid torus `ball (0 : ℂ) 1 × Circle`. -/
def unknotOpenExteriorHomeomorph :
    ↥isSolidTorusNeighborhood_unknotSolidTorus.openExterior ≃ₜ ↥(ball (0 : ℂ) 1) × Circle :=
  let e₁ : ↥isSolidTorusNeighborhood_unknotSolidTorus.openExterior ≃ₜ
      ↥{x : knotExterior (Φ := unknotSolidTorus) |
        (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
          (isSolidTorusNeighborhood_unknotSolidTorus.openExterior :
            Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))} :=
    ⟨⟨fun x ↦ ⟨⟨x.val, isSolidTorusNeighborhood_unknotSolidTorus.openExterior_subset_knotExterior
          x.property⟩, x.property⟩,
      fun y ↦ ⟨y.val.val, y.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      (continuous_subtypeVal.subtype_mk _).subtype_mk _,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  let e₂ : ↥{p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} ≃ₜ ↥(ball (0 : ℂ) 1) × Circle :=
    ⟨⟨fun p ↦ (⟨p.val.1, mem_ball_zero_iff.mpr p.property⟩, p.val.2),
      fun q ↦ ⟨(⟨q.1, ball_subset_closedBall q.1.property⟩, q.2), mem_ball_zero_iff.mp
          q.1.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩,
      ((continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)).subtype_mk
        _).prodMk (continuous_snd.comp continuous_subtypeVal),
      (((continuous_subtypeVal.comp continuous_fst).subtype_mk _).prodMk
        continuous_snd).subtype_mk _⟩
  (e₁.trans (unknotExteriorHomeomorph.subtype fun x ↦ by
    conv_lhs => rw [← unknotExteriorHomeomorph.symm_apply_apply x]
    exact symm_unknotExteriorHomeomorph_mem_openExterior_iff (unknotExteriorHomeomorph x))).trans e₂

/-- The first coordinate of `unknotOpenExteriorHomeomorph x` agrees with that of
`unknotExteriorHomeomorph x`. -/
@[simp, grind =]
theorem coe_unknotOpenExteriorHomeomorph_apply_fst
    (x : isSolidTorusNeighborhood_unknotSolidTorus.openExterior) :
    ((unknotOpenExteriorHomeomorph x).1 : ℂ) =
      ((unknotExteriorHomeomorph
        ⟨x.val, isSolidTorusNeighborhood_unknotSolidTorus.openExterior_subset_knotExterior
            x.property⟩).1 :
        ℂ) := (rfl)

/-- The second coordinate of `unknotOpenExteriorHomeomorph x` agrees with that of
`unknotExteriorHomeomorph x`. -/
@[simp, grind =]
theorem unknotOpenExteriorHomeomorph_apply_snd
    (x : isSolidTorusNeighborhood_unknotSolidTorus.openExterior) :
    (unknotOpenExteriorHomeomorph x).2 =
      (unknotExteriorHomeomorph
        ⟨x.val, isSolidTorusNeighborhood_unknotSolidTorus.openExterior_subset_knotExterior
            x.property⟩).2 :=
  (rfl)

/-- As a point of `S³`, `unknotOpenExteriorHomeomorph.symm q` coincides with
`unknotExteriorHomeomorph.symm` on `q`. -/
@[simp, grind =]
theorem coe_unknotOpenExteriorHomeomorph_symm_apply (q : ↥(ball (0 : ℂ) 1) × Circle) :
    (unknotOpenExteriorHomeomorph.symm q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      (unknotExteriorHomeomorph.symm (⟨q.1, ball_subset_closedBall q.1.property⟩, q.2) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := (rfl)

/-- The open exterior of the standard unknot is path-connected (hence connected). -/
instance instPathConnectedSpaceOpenExteriorUnknot :
    PathConnectedSpace isSolidTorusNeighborhood_unknotSolidTorus.openExterior := by
  have : PathConnectedSpace ↥(ball (0 : ℂ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_ball (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩)
  exact unknotOpenExteriorHomeomorph.symm.surjective.pathConnectedSpace
    unknotOpenExteriorHomeomorph.symm.continuous

/-- The open exterior of the standard unknot is nontrivial. -/
instance instNontrivialOpenExteriorUnknot :
    Nontrivial isSolidTorusNeighborhood_unknotSolidTorus.openExterior := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  refine ⟨unknotOpenExteriorHomeomorph.symm (⟨0, h0⟩, 1),
    unknotOpenExteriorHomeomorph.symm (⟨0, h0⟩, -1), fun h ↦ ?_⟩
  have h'' := congrArg (Subtype.val : Circle → ℂ)
    (congrArg Prod.snd (unknotOpenExteriorHomeomorph.symm.injective h))
  norm_num at h''

private theorem isOpenEmbedding_circleExp_domRestrict_Ioo :
    IsOpenEmbedding ((Ioo (-1 : ℝ) 1).domRestrict Circle.exp) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (Circle.exp.continuous.comp continuous_subtypeVal)
    (injOn_iff_injective.mp
      (Circle.bijOn_exp_Ioo_centeredArc (le_trans (by norm_num) Real.two_le_pi)).injOn)
    (isLocalHomeomorph_circleExp.isOpenMap.domRestrict isOpen_Ioo)

private def unknotCoreChart :
    ↥(ball (0 : ℂ) 1) × ↥(Ioo (-1 : ℝ) 1) →
      isSolidTorusNeighborhood_unknotSolidTorus.openExterior :=
  unknotOpenExteriorHomeomorph.symm ∘ Prod.map id ((Ioo (-1 : ℝ) 1).domRestrict Circle.exp)

private theorem isOpenEmbedding_unknotCoreChart : IsOpenEmbedding unknotCoreChart :=
  unknotOpenExteriorHomeomorph.symm.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap isOpenEmbedding_circleExp_domRestrict_Ioo)

private theorem unknotExteriorHomeomorph_unknotCoreChart
    (p : ↥(ball (0 : ℂ) 1) × ↥(Ioo (-1 : ℝ) 1)) :
    unknotExteriorHomeomorph
        ⟨unknotCoreChart p,
          isSolidTorusNeighborhood_unknotSolidTorus.openExterior_subset_knotExterior
            (unknotCoreChart p).property⟩ =
      (⟨p.1, ball_subset_closedBall p.1.property⟩, Circle.exp p.2) := by
  have hcoe : (⟨unknotCoreChart p,
      isSolidTorusNeighborhood_unknotSolidTorus.openExterior_subset_knotExterior
        (unknotCoreChart p).property⟩ : knotExterior (Φ := unknotSolidTorus)) =
      unknotExteriorHomeomorph.symm
          (⟨p.1, ball_subset_closedBall p.1.property⟩, Circle.exp p.2) := by
    ext1; exact coe_unknotOpenExteriorHomeomorph_symm_apply _
  rw [hcoe, Homeomorph.apply_symm_apply]

private def coreOrigin : ↥(ball (0 : ℂ) 1) × ↥(Ioo (-1 : ℝ) 1) := (⟨0, by simp⟩, ⟨0, by norm_num⟩)

private def coreChartTwistMap (s : ℝ) (n : ℤ)
    (p : ↥(ball (0 : ℂ) 1) × ↥(Ioo (-1 : ℝ) 1)) :
    ↥(ball (0 : ℂ) 1) × ↥(Ioo (-1 : ℝ) 1) :=
  (⟨(p.1 : ℂ) * (Circle.exp (s * (n : ℝ) * (p.2 : ℝ)) : ℂ), by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one]
      exact mem_ball_zero_iff.mp p.1.property⟩, p.2)

private def coreChartTwist (n : ℤ) :
    C(↥(ball (0 : ℂ) 1) × ↥(Ioo (-1 : ℝ) 1), ↥(ball (0 : ℂ) 1) × ↥(Ioo (-1 : ℝ) 1)) where
  toFun p := coreChartTwistMap 1 n p
  continuous_toFun := by
    dsimp only [coreChartTwistMap]
    refine (Continuous.subtype_mk ?_ _).prodMk continuous_snd
    exact (continuous_subtypeVal.comp continuous_fst).mul
      (continuous_subtypeVal.comp (Circle.exp.continuous.comp
        ((continuous_const.mul (continuous_subtypeVal.comp continuous_snd)))))

private def coreChartTwistHomotopy (n : ℤ) :
    (ContinuousMap.id (↥(ball (0 : ℂ) 1) × ↥(Ioo (-1 : ℝ) 1))).Homotopy (coreChartTwist n) where
  toFun q := coreChartTwistMap (q.1 : ℝ) n q.2
  continuous_toFun := by
    dsimp only [coreChartTwistMap]
    refine (Continuous.subtype_mk ?_ _).prodMk (continuous_snd.comp continuous_snd)
    exact (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).mul
      (continuous_subtypeVal.comp (Circle.exp.continuous.comp
        (((continuous_subtypeVal.comp continuous_fst).mul continuous_const).mul
          (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))))
  map_zero_left _ := Prod.ext (Subtype.ext (by simp [coreChartTwistMap])) rfl
  map_one_left _ := Prod.ext (Subtype.ext (by simp [coreChartTwist, coreChartTwistMap])) rfl

private theorem coreChartTwistMap_mem_singleton_origin_iff (s : ℝ) (n : ℤ)
    (p : ↥(ball (0 : ℂ) 1) × ↥(Ioo (-1 : ℝ) 1)) :
    coreChartTwistMap s n p ∈ ({coreOrigin} : Set _) ↔ p ∈ ({coreOrigin} : Set _) := by
  simp only [mem_singleton_iff, coreOrigin, coreChartTwistMap, Prod.ext_iff, Subtype.ext_iff,
    mul_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_right (Circle.coe_ne_zero _), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩⟩

private theorem coreChartTwist_preimage_origin_subset (n : ℤ) :
    (coreChartTwist n) ⁻¹' ({coreOrigin} : Set _) ⊆ {coreOrigin} :=
  fun p hp ↦ (coreChartTwistMap_mem_singleton_origin_iff 1 n p).mp hp

private theorem localHomologyMap_coreChartTwist_origin {A : Type*} [Category A]
    [HasCoproducts.{0} A] [Abelian A] (R : A) (n : ℤ) (k : ℕ) :
    localHomologyMap R (coreChartTwist n) (coreChartTwist_preimage_origin_subset n) k =
      𝟙 (localHomology R ({coreOrigin} : Set _) k) := by
  have hid : ContinuousMap.id (↥(ball (0 : ℂ) 1) × ↥(Ioo (-1 : ℝ) 1)) ⁻¹'
      ({coreOrigin} : Set _) ⊆ {coreOrigin} := fun _ hp ↦ hp
  have hhom := localHomologyMap_eq_of_homotopy R (coreChartTwistHomotopy n)
    (S := {coreOrigin}) (T := {coreOrigin})
    (fun τ p hp hmem ↦ hp ((coreChartTwistMap_mem_singleton_origin_iff (τ : ℝ) n p).mp hmem))
    hid (coreChartTwist_preimage_origin_subset n) k
  rw [← hhom, localHomologyMap_id]
  exact localHomologyRestriction_refl R ({coreOrigin} : Set _) k

private theorem localOrientationEquiv_symm_eq_of_eq {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] [T1Space N] {j₁ j₂ : M → N} (hj₁ : IsOpenEmbedding j₁)
    (hj₂ : IsOpenEmbedding j₂) (h : j₁ = j₂) (x : M) (d : ℕ) (o : ∀ y : N, LocalOrientation N y d) :
    (hj₁.localOrientationEquiv x d).symm (o (j₁ x)) =
      (hj₂.localOrientationEquiv x d).symm (o (j₂ x)) := by subst h; rfl

/-- **Orientation compatibility of `-1 / n`-surgery on the unknot.** For every `n : ℤ` and every
homological orientation `o` of `S³ ⊆ ℝ⁴`, `TauCeti.unknotInvIntDehnFilling n` carries `(o, o)` as
compatible orientations: the meridian-disc twist of the open exterior preserves `o`. -/
theorem isOrientationCompatible_unknotInvIntDehnFilling (n : ℤ)
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3)) 3) :
    (unknotInvIntDehnFilling n).IsOrientationCompatible o o := by
  rw [DehnFilling.isOrientationCompatible_iff]
  let hU := isSolidTorusNeighborhood_unknotSolidTorus
  let jF := (unknotInvIntDehnFilling n).isOpenEmbedding_openExteriorEmbedding
  let jI := hU.openExterior.isOpenEmbedding'
  let hj₀ := isOpenEmbedding_unknotCoreChart
  refine HomologicalOrientation.eq_of_apply_eq (x := unknotCoreChart coreOrigin) ?_
  apply (hj₀.localOrientationEquiv coreOrigin 3).symm.injective
  have hcomapF : (hj₀.localOrientationEquiv coreOrigin 3).symm
      (o.comap jF (unknotCoreChart coreOrigin)) =
      ((jF.comp hj₀).localOrientationEquiv coreOrigin 3).symm
        (o ((unknotInvIntDehnFilling n).openExteriorEmbedding (unknotCoreChart coreOrigin))) := by
    rw [HomologicalOrientation.comap_apply, ← IsOpenEmbedding.localOrientationEquiv_trans hj₀ jF]
    rfl
  have hcomapI : (hj₀.localOrientationEquiv coreOrigin 3).symm
      (o.comap jI (unknotCoreChart coreOrigin)) =
      ((jI.comp hj₀).localOrientationEquiv coreOrigin 3).symm
        (o ((unknotCoreChart coreOrigin : hU.openExterior) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [HomologicalOrientation.comap_apply, ← IsOpenEmbedding.localOrientationEquiv_trans hj₀ jI]
    rfl
  rw [hcomapF, hcomapI]
  have hinv : ∀ m : ℤ, Function.LeftInverse (coreChartTwist (-m)) (coreChartTwist m) := fun m p ↦
    Prod.ext (Subtype.ext <| by
      simp only [coreChartTwist, coreChartTwistMap, ContinuousMap.coe_mk, one_mul,
        Int.cast_neg, neg_mul, Circle.exp_neg, Circle.coe_inv]
      exact mul_inv_cancel_right₀ (Circle.coe_ne_zero _) (p.1 : ℂ)) rfl
  have htw : IsOpenEmbedding (coreChartTwist n) :=
    Homeomorph.isOpenEmbedding
      { toFun := coreChartTwist n, invFun := coreChartTwist (-n),
        left_inv := hinv n, right_inv := fun p ↦ by simpa only [neg_neg] using hinv (-n) p,
        continuous_toFun := (coreChartTwist n).continuous,
        continuous_invFun := (coreChartTwist (-n)).continuous }
  have hfun : (unknotInvIntDehnFilling n).openExteriorEmbedding ∘ unknotCoreChart =
      ((Subtype.val : hU.openExterior → _) ∘ unknotCoreChart) ∘ coreChartTwist n := by
    ext p : 1
    change (unknotInvIntDehnFilling n).openExteriorEmbedding (unknotCoreChart p) =
      (unknotCoreChart (coreChartTwist n p) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    rw [DehnFilling.openExteriorEmbedding_apply, unknotInvIntDehnFilling_exteriorEmbedding_apply]
    have hq : (unknotCoreChart (coreChartTwist n p) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        (⟨unknotCoreChart (coreChartTwist n p),
          hU.openExterior_subset_knotExterior (unknotCoreChart (coreChartTwist n p)).property⟩ :
          knotExterior (Φ := unknotSolidTorus)) := rfl
    rw [hq]
    refine congrArg Subtype.val (unknotExteriorHomeomorph.injective ?_)
    rw [Homeomorph.apply_symm_apply, unknotExteriorHomeomorph_unknotCoreChart p,
      unknotExteriorHomeomorph_unknotCoreChart (coreChartTwist n p)]
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [SolidTorus.coe_twist_apply_fst, coreChartTwist, coreChartTwistMap,
        ContinuousMap.coe_mk, one_mul, ← Circle.exp_intCast_mul]
    · simp [SolidTorus.twist_apply_snd, coreChartTwist, coreChartTwistMap]
  change ((jF.comp hj₀).localOrientationEquiv coreOrigin 3).symm
      (o (((unknotInvIntDehnFilling n).openExteriorEmbedding ∘ unknotCoreChart) coreOrigin)) = _
  rw [localOrientationEquiv_symm_eq_of_eq (jF.comp hj₀) ((jI.comp hj₀).comp htw) hfun
    coreOrigin 3 (fun y ↦ o y), ← IsOpenEmbedding.localOrientationEquiv_trans htw (jI.comp hj₀)]
  have horig : coreChartTwist n coreOrigin = coreOrigin :=
    Prod.ext (Subtype.ext (by simp [coreChartTwist, coreChartTwistMap, coreOrigin])) rfl
  apply (htw.localOrientationEquiv coreOrigin 3).injective
  rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom]
  have hpre : (⟨coreChartTwist n, htw.continuous⟩ : C(_, _)) ⁻¹' {coreChartTwist n coreOrigin} ⊆
      {coreOrigin} := by
    rw [ContinuousMap.coe_mk, ← image_singleton, htw.injective.preimage_image]
  have hid := localHomologyMap_coreChartTwist_origin (ModuleCat.of ℤ (ULift.{0} ℤ)) n 3
  let z₀ := ((jI.comp hj₀).localOrientationEquiv coreOrigin 3).symm
    (o ((unknotCoreChart coreOrigin : hU.openExterior) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have hstep : ∀ {q : ↥(ball (0 : ℂ) 1) × ↥(Ioo (-1 : ℝ) 1)} (hq : coreOrigin = q)
      (hpre' : (⟨coreChartTwist n, htw.continuous⟩ : C(_, _)) ⁻¹' {q} ⊆ {coreOrigin}),
      (((jI.comp hj₀).localOrientationEquiv q 3).symm
        (o (((Subtype.val : hU.openExterior → _) ∘ unknotCoreChart) q))).val =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨coreChartTwist n, htw.continuous⟩ hpre' 3
        z₀.val := by
    rintro _ rfl _; exact (ConcreteCategory.congr_hom hid z₀.val).symm
  exact hstep horig.symm hpre

end OrientationCompatibility

/-! ### 4. Homeomorphism Degree, Reflection on `S³`, and Cosmetic Surgery Sharpness -/

section DegreeAndCosmeticSharpness

namespace HomologicalOrientation

/-- Pulling back `o'` along a homeomorphism `e : M ≃ₜ N` gives a source orientation with respect
to which `e` has local index `1` at every point. -/
theorem localIndex_comap_homeomorph {M N E : Type}
    [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [ChartedSpace E N] {n : ℕ}
    (o' : HomologicalOrientation N E n) (hE : finrank ℝ E = n) (e : M ≃ₜ N) (x : M) :
    (o'.comap e.isOpenEmbedding).localIndex o' e.toContinuousMap x = 1 := by
  have hfib : ∀ z ∈ (univ : Set M), e.toContinuousMap z = e x → z = x :=
    fun _ _ hz ↦ e.injective hz
  rw [(o'.comap e.isOpenEmbedding).localIndex_eq_iff o' hE e.toContinuousMap rfl isOpen_univ
    (mem_univ x) hfib, one_zsmul]
  have hu : (isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv
      (⟨x, mem_univ x⟩ : (univ : Set M)) n).symm (o'.comap e.isOpenEmbedding x) =
      ((e.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal).localOrientationEquiv
        ⟨x, mem_univ x⟩ n).symm (o' (e x)) := by
    rw [HomologicalOrientation.comap_apply,
      ← IsOpenEmbedding.localOrientationEquiv_trans isOpen_univ.isOpenEmbedding_subtypeVal
        e.isOpenEmbedding]
    rfl
  rw [hu]
  exact (e.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
    ).localHomologyMap_localOrientationEquiv_symm ⟨x, mem_univ x⟩ (o' (e x)) _

/-- Pulling back `o'` along a homeomorphism `e : M ≃ₜ N` of connected `n`-manifolds gives an
orientation with respect to which `e` has degree `1`. -/
theorem degree_comap_homeomorph {M N E : Type}
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace N] [T2Space N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [ChartedSpace E N] {n : ℕ}
    (o' : HomologicalOrientation N E n) (hE : finrank ℝ E = n) (e : M ≃ₜ N) :
    (o'.comap e.isOpenEmbedding).degree o' hE e.toContinuousMap = 1 := by
  have : ConnectedSpace N := e.surjective.connectedSpace e.continuous
  obtain ⟨x⟩ := ConnectedSpace.toNonempty (α := M)
  have hfib : e.toContinuousMap ⁻¹' {e x} = {x} := by ext z; simp
  rw [← (o'.comap e.isOpenEmbedding).localDegree_eq_degree o' hE hE e.isProperMap (e x),
    (o'.comap e.isOpenEmbedding).localDegree_eq_localIndex o' hE hE e.toContinuousMap hfib,
    o'.localIndex_comap_homeomorph hE e x]

/-- If a homeomorphism `e : M ≃ₜ N` between connected oriented `n`-manifolds has degree `-1` with
respect to `o` and `o'`, then `o'.comap e.isOpenEmbedding = -o`. -/
theorem comap_homeomorph_eq_neg_of_degree_eq_neg_one {M N E : Type}
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace N] [T2Space N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [ChartedSpace E N] {n : ℕ}
    {o : HomologicalOrientation M E n} {o' : HomologicalOrientation N E n}
    (hE : finrank ℝ E = n) {e : M ≃ₜ N}
    (hdeg : o.degree o' hE e.toContinuousMap = -1) :
    o'.comap e.isOpenEmbedding = -o := by
  rcases HomologicalOrientation.eq_or_eq_neg hE o (o'.comap e.isOpenEmbedding) with hpos | hneg
  · exfalso; have h1 := o'.degree_comap_homeomorph hE e; rw [hpos, hdeg] at h1; omega
  · exact hneg

end HomologicalOrientation

/-- The hyperplane reflection of the unit `(n + 1)`-sphere `S^{n+1} ⊆ ℝ^{n+2}` across the
hyperplane orthogonal to the first standard basis vector `EuclideanSpace.single 0 1`. -/
def sphereReflectionHomeomorph (n : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
  (LinearIsometryEquiv.unitSphereIsometryEquiv
    (ℝ ∙ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 2))))ᗮ.reflection
    ).toHomeomorph

/-- Definitional unfolding of `TauCeti.sphereReflectionHomeomorph`. -/
theorem sphereReflectionHomeomorph_def (n : ℕ) :
    sphereReflectionHomeomorph n =
      (LinearIsometryEquiv.unitSphereIsometryEquiv
        (ℝ ∙ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 2))))ᗮ.reflection
        ).toHomeomorph := (rfl)

/-- As a vector in `ℝ^{n+2}`, `sphereReflectionHomeomorph n x` applies hyperplane reflection
across `(ℝ ∙ e₀)ᗮ` to `x`. -/
@[simp, grind =]
theorem coe_sphereReflectionHomeomorph_apply (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    (sphereReflectionHomeomorph n x : EuclideanSpace ℝ (Fin (n + 2))) =
      (ℝ ∙ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 2))))ᗮ.reflection x :=
  LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply _ x

/-- The hyperplane reflection `sphereReflectionHomeomorph n` is an involution. -/
@[simp]
theorem sphereReflectionHomeomorph_symm (n : ℕ) :
    (sphereReflectionHomeomorph n).symm = sphereReflectionHomeomorph n := by
  ext1 x; apply (sphereReflectionHomeomorph n).injective; rw [Homeomorph.apply_symm_apply]; ext1
  simp only [coe_sphereReflectionHomeomorph_apply]
  exact (Submodule.reflection_reflection
    (ℝ ∙ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 2))))ᗮ
    (x : EuclideanSpace ℝ (Fin (n + 2)))).symm

/-- Hyperplane reflection on `S^{n+1} ⊆ ℝ^{n+2}` has homological degree `-1` with respect to any
homological orientation `o`. -/
@[simp]
theorem degree_sphereReflectionHomeomorph (n : ℕ)
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
      (EuclideanSpace ℝ (Fin (n + 1))) (n + 1)) :
    o.degree o finrank_euclideanSpace_fin
      (sphereReflectionHomeomorph n).toContinuousMap = -1 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    connectedSpace_euclideanSphere (by rw [Fintype.card_fin]; omega)
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let v : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 0 1
  have hv : v ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 2)) ↦ w 0) h0; simp [v] at h00
  have hrefl := reducedSingularHomologyFunctor_map_reflection_unitSphereMap R
    (E := EuclideanSpace ℝ (Fin (n + 2))) (n := n + 1) finrank_euclideanSpace_fin hv
  let ρC : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    (sphereReflectionHomeomorph n).toContinuousMap
  have hcomm := (reducedSingularHomologySuccIso R n).hom.naturality (TopCat.ofHom ρC)
  have hfun : TopCat.ofHom ρC =
      TopCat.ofHom ⟨(ℝ ∙ v)ᗮ.reflection.toLinearIsometry.unitSphereMap,
        (ℝ ∙ v)ᗮ.reflection.toLinearIsometry.continuous_unitSphereMap⟩ := by
    refine TopCat.ext fun x ↦ Subtype.ext ?_
    change (sphereReflectionHomeomorph n x : EuclideanSpace ℝ (Fin (n + 2))) =
      ((ℝ ∙ v)ᗮ.reflection.toLinearIsometry.unitSphereMap x : EuclideanSpace ℝ (Fin (n + 2)))
    rw [coe_sphereReflectionHomeomorph_apply, LinearIsometry.coe_unitSphereMap_apply]; rfl
  rw [hfun, hrefl, Preadditive.neg_comp, Category.id_comp] at hcomm
  have hmap_neg : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj R
      ).map (TopCat.ofHom ρC)) = -𝟙 _ := by
    rw [hfun, ← cancel_epi ((reducedSingularHomologySuccIso R n).app
      (TopCat.of ↥(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))).hom]
    rw [Iso.app_hom, Preadditive.comp_neg, Category.comp_id]
    exact hcomm.symm
  let μ := o.fundamentalClass (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))
  have hact := o.singularHomologyMap_eq_degree_smul finrank_euclideanSpace_fin ρC μ
  have hneg_act : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj R
      ).map (TopCat.ofHom ρC)).hom μ = (-1 : ℤ) • μ := by
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hmap_neg) μ
    rw [ModuleCat.hom_neg, ModuleCat.hom_id] at h1
    exact h1.trans (neg_one_zsmul μ).symm
  rw [hneg_act] at hact
  refine (o.fundamentalClassEquiv finrank_euclideanSpace_fin).injective ?_
  rw [HomologicalOrientation.fundamentalClassEquiv_apply,
    HomologicalOrientation.fundamentalClassEquiv_apply]
  exact hact.symm

/-- Pulling back any homological orientation `o` of `S^{n+1} ⊆ ℝ^{n+2}` along the hyperplane
reflection `TauCeti.sphereReflectionHomeomorph n` yields `-o`. -/
@[simp]
theorem comap_sphereReflectionHomeomorph (n : ℕ)
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
      (EuclideanSpace ℝ (Fin (n + 1))) (n + 1)) :
    o.comap (sphereReflectionHomeomorph n).isOpenEmbedding = -o := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    connectedSpace_euclideanSphere (by rw [Fintype.card_fin]; omega)
  exact HomologicalOrientation.comap_homeomorph_eq_neg_of_degree_eq_neg_one
    finrank_euclideanSpace_fin (degree_sphereReflectionHomeomorph n o)

/-- Every homological orientation `o` of `S³ ⊆ ℝ⁴` is reversed by an explicit homeomorphism of
`S³` (namely `TauCeti.sphereReflectionHomeomorph 2`). -/
theorem exists_homeomorph_sphere_comap_eq_neg
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3)) 3) :
    ∃ e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      o.comap e.isOpenEmbedding = -o :=
  ⟨sphereReflectionHomeomorph 2, comap_sphereReflectionHomeomorph 2 o⟩

/-- **All `(1, -n)` slopes on the standard unknot are purely cosmetic.** For every homological
orientation `o` of `S³` and all `m, n : ℤ`, `unknotInvIntSlope m` and `unknotInvIntSlope n` are
purely cosmetic on `TauCeti.unknotSolidTorus`. -/
theorem isPurelyCosmetic_unknotInvIntSlope
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3)) 3)
    (m n : ℤ) :
    isSolidTorusNeighborhood_unknotSolidTorus.IsPurelyCosmetic o
      (unknotInvIntSlope m) (unknotInvIntSlope n) :=
  IsSolidTorusNeighborhood.IsPurelyCosmetic.intro
    (unknotInvIntDehnFilling m) (unknotInvIntDehnFilling n)
    (isOrientationCompatible_unknotInvIntDehnFilling m o)
    (isOrientationCompatible_unknotInvIntDehnFilling n o)
    (Homeomorph.refl _)
    ((o.comap_congr _ IsOpenEmbedding.id (Homeomorph.refl_apply _)).trans o.comap_id)

/-- **All `(1, -n)` slopes on the standard unknot are chirally cosmetic.** For every homological
orientation `o` of `S³` and all `m, n : ℤ`, `unknotInvIntSlope m` and `unknotInvIntSlope n` are
chirally cosmetic on `TauCeti.unknotSolidTorus` via `TauCeti.sphereReflectionHomeomorph 2`. -/
theorem isChirallyCosmetic_unknotInvIntSlope
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3)) 3)
    (m n : ℤ) :
    isSolidTorusNeighborhood_unknotSolidTorus.IsChirallyCosmetic o
      (unknotInvIntSlope m) (unknotInvIntSlope n) :=
  IsSolidTorusNeighborhood.IsChirallyCosmetic.intro
    (unknotInvIntDehnFilling m) (unknotInvIntDehnFilling n)
    (isOrientationCompatible_unknotInvIntDehnFilling m o)
    (isOrientationCompatible_unknotInvIntDehnFilling n o)
    (sphereReflectionHomeomorph 2)
    (comap_sphereReflectionHomeomorph 2 o)

/-- **Sharpness of the knot-nontriviality hypothesis in cosmetic surgery.** On the standard unknot
in `S³`, for every homological orientation `o`, the slopes `s₁ = unknotInvIntSlope 1` (preferred
surgery coefficient `-1`) and `s₂ = unknotInvIntSlope 2` (preferred surgery coefficient `-1 / 2`)
are distinct and purely cosmetic, yet their preferred coefficients are not opposite (`∀ r : ℚ,
¬ (v(s₁) = r ∧ v(s₂) = -r)`), showing that `¬ SmoothAmbientIsotopic K unknot` cannot be omitted from
`TauCeti.CosmeticSurgeryConjecture`, `TauCeti.NiWuCosmeticSurgeryTheorem`, or
`TauCeti.HanselmanCosmeticSurgeryTheorem`. -/
theorem exists_isPurelyCosmetic_unknot_not_eq_neg
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3)) 3) :
    ∃ s₁ s₂ : Slope isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.H,
      isSolidTorusNeighborhood_unknotSolidTorus.IsPurelyCosmetic o s₁ s₂ ∧
      s₁ ≠ s₂ ∧
      (isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus
        (isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four _)
        (isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four _)).value s₁ =
          ((-1 : ℚ) : OnePoint ℚ) ∧
      (isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus
        (isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four _)
        (isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four _)).value s₂ =
          ((-1 / 2 : ℚ) : OnePoint ℚ) ∧
      ∀ r : ℚ, ¬ ((isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus
          (isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four _)
          (isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four _)).value s₁ =
            (r : OnePoint ℚ) ∧
        (isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus
          (isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four _)
          (isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four _)).value s₂ =
            ((-r : ℚ) : OnePoint ℚ)) := by
  refine ⟨unknotInvIntSlope 1, unknotInvIntSlope 2,
    isPurelyCosmetic_unknotInvIntSlope o 1 2, ?_, ?_, ?_, ?_⟩
  · rw [ne_eq, unknotInvIntSlope_inj]; decide
  · rw [preferredFramedBoundaryTorus_unknotSolidTorus_value, value_unknotInvIntSlope,
      slopeValue_of_snd_ne_zero (by decide)]
    norm_num
  · rw [preferredFramedBoundaryTorus_unknotSolidTorus_value, value_unknotInvIntSlope,
      slopeValue_of_snd_ne_zero (by decide)]
    norm_num
  · rintro r ⟨hr1, hr2⟩
    rw [preferredFramedBoundaryTorus_unknotSolidTorus_value, value_unknotInvIntSlope,
      slopeValue_of_snd_ne_zero (by decide), OnePoint.coe_eq_coe] at hr1
    rw [preferredFramedBoundaryTorus_unknotSolidTorus_value, value_unknotInvIntSlope,
      slopeValue_of_snd_ne_zero (by decide), OnePoint.coe_eq_coe] at hr2
    linarith

end DegreeAndCosmeticSharpness

end TauCeti
