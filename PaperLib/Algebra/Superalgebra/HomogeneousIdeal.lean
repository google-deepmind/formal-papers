module

public import PaperLib.Algebra.Superalgebra.Basic
public import PaperLib.Algebra.Superalgebra.Supercommutative
public import TauCeti.RingTheory.GradedAlgebra.Quotient

import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Maximal Homogeneous Ideals, Graded-Local Rings, and Body-Ideal Correspondence

This module develops the lattice and localization-adjacent ideal theory of graded rings and
supercommutative `ZMod 2`-graded algebras:

1. **Maximal homogeneous ideals and graded Krull's theorem**: coatoms
   `PaperLib.HomogeneousIdeal.IsMaximal` of `HomogeneousIdeal 𝒜`, compactness of `⊤`,
   coatomicity of `HomogeneousIdeal 𝒜`, the unbundled predicate
   `PaperLib.Ideal.IsMaximalHomogeneous`, and the canonical equivalence
   `PaperLib.HomogeneousIdeal.maximalEquiv`.
2. **Graded-local rings (`PaperLib.GradedRing.IsLocal`)**: graded rings possessing a unique
   maximal homogeneous ideal `PaperLib.GradedRing.maximalHomogeneousIdeal 𝒜`, bridges to
   `IsLocalRing` when the classical maximal ideal is homogeneous, and characterization of
   homogeneous nonunits.
3. **Purely even bridges and `[Nontrivial]` witnesses**: equivalence of homogeneous and ordinary
   maximality/locality under `Superalgebra.purelyEvenGrading`, together with positive and negative
   witnesses over fields, `ℤ`, and nontrivial product rings `R × R`.
4. **Supercommutative homogeneous ideals and lattice correspondence above `bodyIdeal 𝒜`**:
   two-sidedness of homogeneous ideals, quotient supercommutativity on
   `TauCeti.GradedAlgebra.quotientPiece`, contraction `PaperLib.Superalgebra.idealEvenPart` and
   lifting `PaperLib.Superalgebra.liftEvenIdeal`, and the order isomorphisms
   `PaperLib.Superalgebra.idealAboveBodyOrderIso` and
   `PaperLib.Superalgebra.idealAboveBodyEquivBodyQuotient`.

## Main definitions

- `PaperLib.HomogeneousIdeal.IsMaximal`: bundled coatom predicate for maximal homogeneous ideals.
- `PaperLib.Ideal.IsMaximalHomogeneous`: unbundled maximal homogeneous ideal predicate.
- `PaperLib.HomogeneousIdeal.maximalEquiv`: equivalence between bundled and unbundled maximal
  homogeneous ideals.
- `PaperLib.GradedRing.IsLocal`, `PaperLib.GradedRing.maximalHomogeneousIdeal`: graded-local
  semirings and their unique maximal homogeneous ideal.
- `PaperLib.Superalgebra.idealEvenPart`, `PaperLib.Superalgebra.liftEvenIdeal`,
  `PaperLib.Superalgebra.idealAboveBodyOrderIso`,
  `PaperLib.Superalgebra.idealAboveBodyEquivBodyQuotient`: contraction, lifting, and order
  isomorphisms among ideals of `A` above `bodyIdeal 𝒜`, ideals of `↥(𝒜 0)` above
  `evenOddIdeal 𝒜`, and ideals of `A ⧸ bodyIdeal 𝒜`.

## Main results

- `PaperLib.HomogeneousIdeal.isCompactElement_top`,
  `PaperLib.HomogeneousIdeal.instIsCoatomic`, `PaperLib.HomogeneousIdeal.exists_le_maximal`,
  `PaperLib.HomogeneousIdeal.exists_maximal`: compactness of `⊤`, coatomicity, and graded
  Krull's theorem.
- `PaperLib.HomogeneousIdeal.isMaximal_iff_isMaximalHomogeneous`,
  `PaperLib.Ideal.IsMaximal.isMaximalHomogeneous`,
  `PaperLib.Ideal.IsHomogeneous.exists_le_isMaximalHomogeneous`: bridges between bundled and
  unbundled maximal homogeneous ideals.
- `PaperLib.GradedRing.mem_maximalHomogeneousIdeal_iff_not_isUnit_of_mem`,
  `PaperLib.GradedRing.isLocal_of_isLocalRing_of_isHomogeneous`: unit criterion and local-ring
  bridges.
- `PaperLib.Superalgebra.isHomogeneous_purelyEvenGrading`,
  `PaperLib.Superalgebra.isMaximalHomogeneous_purelyEvenGrading_iff`,
  `PaperLib.Superalgebra.isLocal_purelyEvenGrading_iff`: purely even grading bridges and concrete
  witnesses.
- `PaperLib.Superalgebra.isTwoSided_of_isHomogeneous`,
  `PaperLib.Superalgebra.instIsSuperCommutativeQuotientPiece`,
  `PaperLib.Superalgebra.isHomogeneous_of_bodyIdeal_le`,
  `PaperLib.Superalgebra.isTwoSided_of_bodyIdeal_le`: two-sidedness of homogeneous ideals and
  supercommutativity of graded quotients.

## References

- V. S. Varadarajan, *Supersymmetry for Mathematicians: An Introduction*, Courant Lecture Notes
  in Mathematics 11, AMS, 2004 (DOI: `10.1090/cln/011`).
- C. Bartocci, U. Bruzzo, and D. Hernández Ruipérez, *The Geometry of Supermanifolds*, Kluwer
  Academic Publishers, 1991 (DOI: `10.1007/978-94-011-3504-7`).
- Yu. I. Manin, *Gauge Field Theory and Complex Geometry* (2nd ed.), Grundlehren der
  mathematischen Wissenschaften 289, Springer, 1997 (DOI: `10.1007/978-3-662-07386-5`).
- D. A. Leites, *Introduction to the theory of supermanifolds*, Russian Mathematical Surveys
  (1980) (DOI: `10.1070/rm1980v035n01abeh001545`).
- N. Bourbaki, *Algebra I. Chapters 1–3*, Elements of Mathematics, Springer, 1998
  (ISBN `3-540-64243-9`).
-/

public section

namespace PaperLib

/-! ### Maximal homogeneous ideals and graded Krull's theorem -/

namespace HomogeneousIdeal

section Semiring
variable {ι σ A : Type*} [Semiring A] [DecidableEq ι] [AddMonoid ι]
  [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ι → σ} [GradedRing 𝒜]

/-- A homogeneous ideal `I : HomogeneousIdeal 𝒜` is maximal if it is a coatom in the complete
lattice of homogeneous ideals of `A`. -/
class IsMaximal (I : HomogeneousIdeal 𝒜) : Prop where
  /-- A maximal homogeneous ideal is a coatom in the lattice `HomogeneousIdeal 𝒜`. -/
  out : IsCoatom I

/-- Definitional characterization of `PaperLib.HomogeneousIdeal.IsMaximal` via `IsCoatom`. -/
theorem isMaximal_def {I : HomogeneousIdeal 𝒜} : IsMaximal I ↔ IsCoatom I :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- Unfolded characterization of `PaperLib.HomogeneousIdeal.IsMaximal`: `I ≠ ⊤` and every
strictly larger homogeneous ideal equals `⊤`. -/
@[grind =]
theorem isMaximal_iff {I : HomogeneousIdeal 𝒜} :
    IsMaximal I ↔ I ≠ ⊤ ∧ ∀ (J : HomogeneousIdeal 𝒜), I < J → J = ⊤ :=
  isMaximal_def

/-- A maximal homogeneous ideal is proper (`I ≠ ⊤`). -/
theorem IsMaximal.ne_top {I : HomogeneousIdeal 𝒜} (h : IsMaximal I) : I ≠ ⊤ :=
  h.out.1

/-- A maximal homogeneous ideal is strictly below `⊤`. -/
theorem IsMaximal.lt_top {I : HomogeneousIdeal 𝒜} (h : IsMaximal I) : I < ⊤ :=
  h.ne_top.lt_top

/-- Any homogeneous ideal strictly containing a maximal homogeneous ideal equals `⊤`. -/
theorem IsMaximal.eq_top_of_lt {I J : HomogeneousIdeal 𝒜} (h : IsMaximal I) (hIJ : I < J) :
    J = ⊤ :=
  h.out.2 J hIJ

/-- If `I` is maximal homogeneous and `I ≤ J` for a proper homogeneous ideal `J ≠ ⊤`, then
`I = J`. -/
theorem IsMaximal.eq_of_le {I J : HomogeneousIdeal 𝒜} (hI : IsMaximal I) (hJ : J ≠ ⊤)
    (hIJ : I ≤ J) : I = J :=
  eq_iff_le_not_lt.mpr ⟨hIJ, fun hlt ↦ hJ (hI.eq_top_of_lt hlt)⟩

/-- A maximal homogeneous ideal `I` equals a proper homogeneous ideal `J ≠ ⊤` if and only if
`I ≤ J`. -/
theorem IsMaximal.eq_iff_le {I J : HomogeneousIdeal 𝒜} (hI : IsMaximal I) (hJ : J ≠ ⊤) :
    I = J ↔ I ≤ J :=
  ⟨fun h ↦ h.le, hI.eq_of_le hJ⟩

/-- Distinct maximal homogeneous ideals are coprime (`M ⊔ M' = ⊤`). -/
theorem IsMaximal.coprime_of_ne {M M' : HomogeneousIdeal 𝒜} (hM : IsMaximal M)
    (hM' : IsMaximal M') (hne : M ≠ M') : M ⊔ M' = ⊤ := by
  by_contra h
  exact hne (hM.eq_of_le hM'.ne_top (le_sup_left.trans_eq (hM'.eq_of_le h le_sup_right).symm))

/-- The top homogeneous ideal `⊤ : HomogeneousIdeal 𝒜` is a compact element of the complete lattice
`HomogeneousIdeal 𝒜`. -/
theorem isCompactElement_top : IsCompactElement (⊤ : HomogeneousIdeal 𝒜) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  intro s hs hdir htop
  have h1 : (1 : A) ∈ (sSup s).toIdeal := by
    rw [top_le_iff.mp htop, _root_.HomogeneousIdeal.toIdeal_top]
    exact Submodule.mem_top
  rw [_root_.HomogeneousIdeal.toIdeal_sSup, ← iSup_subtype''] at h1
  have : Nonempty s := hs.to_subtype
  have hdir' : Directed (· ≤ ·) (fun I : s ↦ (I : HomogeneousIdeal 𝒜).toIdeal) :=
    fun ⟨I, hI⟩ ⟨J, hJ⟩ ↦
      let ⟨K, hKs, hIK, hJK⟩ := hdir I hI J hJ
      ⟨⟨K, hKs⟩, hIK, hJK⟩
  obtain ⟨⟨I, hIs⟩, h1I⟩ := (Submodule.mem_iSup_of_directed _ hdir').mp h1
  exact ⟨I, hIs,
    top_le_iff.mpr
      (_root_.HomogeneousIdeal.toIdeal_eq_top.mp ((I.toIdeal.eq_top_iff_one).mpr h1I))⟩

/-- The complete lattice `HomogeneousIdeal 𝒜` of homogeneous left ideals is coatomic. -/
scoped instance instIsCoatomic : IsCoatomic (HomogeneousIdeal 𝒜) :=
  CompleteLattice.coatomic_of_top_compact isCompactElement_top

/-- **Graded Krull's theorem**: every proper homogeneous ideal `I ≠ ⊤` is contained in a maximal
homogeneous ideal. -/
theorem exists_le_maximal (I : HomogeneousIdeal 𝒜) (hI : I ≠ ⊤) :
    ∃ M : HomogeneousIdeal 𝒜, IsMaximal M ∧ I ≤ M := by
  obtain ⟨M, hM, hIM⟩ := (eq_top_or_exists_le_coatom I).resolve_left hI
  exact ⟨M, ⟨hM⟩, hIM⟩

end Semiring

/-- Every nontrivial graded semiring possesses at least one maximal homogeneous ideal. -/
theorem exists_maximal {ι σ A : Type*} [Semiring A] [DecidableEq ι] [AddMonoid ι]
    [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜] [Nontrivial A] :
    ∃ M : HomogeneousIdeal 𝒜, IsMaximal M := by
  have hbot : (⊥ : HomogeneousIdeal 𝒜) ≠ ⊤ :=
    fun h ↦ bot_ne_top (congr_arg _root_.HomogeneousIdeal.toIdeal h)
  obtain ⟨M, hM, -⟩ := exists_le_maximal (⊥ : HomogeneousIdeal 𝒜) hbot
  exact ⟨M, hM⟩

end HomogeneousIdeal

/-! ### Unbundled maximal homogeneous ideals -/

namespace Ideal

section Semiring
variable {ι σ A : Type*} [Semiring A] [DecidableEq ι] [AddMonoid ι]
  [SetLike σ A] [AddSubmonoidClass σ A]

/-- An ideal `I : Ideal A` is maximal among proper `𝒜`-homogeneous ideals if `I ≠ ⊤`, `I` is
`𝒜`-homogeneous, and every `𝒜`-homogeneous ideal strictly containing `I` equals `⊤`. -/
@[expose]
def IsMaximalHomogeneous (𝒜 : ι → σ) [GradedRing 𝒜] (I : Ideal A) : Prop :=
  I ≠ ⊤ ∧ I.IsHomogeneous 𝒜 ∧ ∀ ⦃J : Ideal A⦄, J.IsHomogeneous 𝒜 → I < J → J = ⊤

/-- Definitional unfolding of `PaperLib.Ideal.IsMaximalHomogeneous`. -/
theorem isMaximalHomogeneous_def (𝒜 : ι → σ) [GradedRing 𝒜] (I : Ideal A) :
    IsMaximalHomogeneous 𝒜 I =
      (I ≠ ⊤ ∧ I.IsHomogeneous 𝒜 ∧ ∀ ⦃J : Ideal A⦄, J.IsHomogeneous 𝒜 → I < J → J = ⊤) := rfl

section ImplicitGrading
variable {𝒜 : ι → σ} [GradedRing 𝒜]

/-- Equivalence unfolding `PaperLib.Ideal.IsMaximalHomogeneous` with explicit quantification over
`J`. -/
@[grind =]
theorem isMaximalHomogeneous_iff {I : Ideal A} :
    IsMaximalHomogeneous 𝒜 I ↔
      I ≠ ⊤ ∧ I.IsHomogeneous 𝒜 ∧ ∀ (J : Ideal A), J.IsHomogeneous 𝒜 → I < J → J = ⊤ :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun J hJ hIJ ↦ h3 (J := J) hJ hIJ⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun J hJ hIJ ↦ h3 J hJ hIJ⟩⟩

/-- Every maximal homogeneous ideal is proper (`I ≠ ⊤`). -/
theorem IsMaximalHomogeneous.ne_top {I : Ideal A} (h : IsMaximalHomogeneous 𝒜 I) : I ≠ ⊤ :=
  h.1

/-- Every maximal homogeneous ideal is `𝒜`-homogeneous. -/
theorem IsMaximalHomogeneous.isHomogeneous {I : Ideal A} (h : IsMaximalHomogeneous 𝒜 I) :
    I.IsHomogeneous 𝒜 :=
  h.2.1

/-- Any `𝒜`-homogeneous ideal strictly containing a maximal homogeneous ideal equals `⊤`. -/
theorem IsMaximalHomogeneous.eq_top_of_lt {I J : Ideal A} (h : IsMaximalHomogeneous 𝒜 I)
    (hJ : J.IsHomogeneous 𝒜) (hIJ : I < J) : J = ⊤ :=
  h.2.2 hJ hIJ

/-- If `I` is maximal homogeneous and `I ≤ J` for a proper `𝒜`-homogeneous ideal `J`, then
`I = J`. -/
theorem IsMaximalHomogeneous.eq_of_le {I J : Ideal A} (hI : IsMaximalHomogeneous 𝒜 I)
    (hJ : J.IsHomogeneous 𝒜) (hne : J ≠ ⊤) (hIJ : I ≤ J) : I = J :=
  eq_iff_le_not_lt.mpr ⟨hIJ, fun hlt ↦ hne (hI.eq_top_of_lt hJ hlt)⟩

end ImplicitGrading
end Semiring
end Ideal

namespace HomogeneousIdeal

section Semiring
variable {ι σ A : Type*} [Semiring A] [DecidableEq ι] [AddMonoid ι]
  [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ι → σ} [GradedRing 𝒜]

/-- A bundled homogeneous ideal `I` is maximal if and only if its underlying ideal `I.toIdeal`
satisfies `PaperLib.Ideal.IsMaximalHomogeneous 𝒜`. -/
@[grind =]
theorem isMaximal_iff_isMaximalHomogeneous (I : HomogeneousIdeal 𝒜) :
    IsMaximal I ↔ Ideal.IsMaximalHomogeneous 𝒜 I.toIdeal := by
  rw [isMaximal_iff, Ideal.isMaximalHomogeneous_iff]
  refine ⟨fun ⟨hne, hmax⟩ ↦ ⟨(_root_.HomogeneousIdeal.toIdeal_eq_top (I := I)).not.mpr hne,
      I.isHomogeneous, fun J hJ hlt ↦ ?_⟩,
    fun ⟨hne, _, hmax⟩ ↦ ⟨(_root_.HomogeneousIdeal.toIdeal_eq_top (I := I)).not.mp hne,
      fun J hlt ↦ ?_⟩⟩
  · have hlt' : I < ⟨J, hJ⟩ := lt_of_le_of_ne hlt.le fun h ↦ hlt.ne (congr_arg _ h)
    exact (_root_.HomogeneousIdeal.toIdeal_eq_top (I := ⟨J, hJ⟩)).mpr (hmax ⟨J, hJ⟩ hlt')
  · have hlt' : I.toIdeal < J.toIdeal :=
      lt_of_le_of_ne hlt.le fun h ↦ hlt.ne (_root_.HomogeneousIdeal.ext h)
    exact _root_.HomogeneousIdeal.toIdeal_eq_top.mp (hmax J.toIdeal J.isHomogeneous hlt')

end Semiring
end HomogeneousIdeal

namespace Ideal

section Semiring
variable {ι σ A : Type*} [Semiring A] [DecidableEq ι] [AddMonoid ι]
  [SetLike σ A] [AddSubmonoidClass σ A]

section ImplicitGrading
variable {𝒜 : ι → σ} [GradedRing 𝒜]

/-- Any ordinary maximal ideal that happens to be `𝒜`-homogeneous is maximal homogeneous. -/
theorem IsMaximal.isMaximalHomogeneous {I : Ideal A} [hmax : I.IsMaximal]
    (hhom : I.IsHomogeneous 𝒜) : IsMaximalHomogeneous 𝒜 I :=
  ⟨hmax.ne_top, hhom, fun _ _ hlt ↦ hmax.out.2 _ hlt⟩

/-- Every proper `𝒜`-homogeneous ideal is contained in a maximal homogeneous ideal. -/
theorem IsHomogeneous.exists_le_isMaximalHomogeneous {I : Ideal A} (hhom : I.IsHomogeneous 𝒜)
    (hne : I ≠ ⊤) : ∃ M : Ideal A, IsMaximalHomogeneous 𝒜 M ∧ I ≤ M := by
  obtain ⟨M, hM, hIM⟩ := HomogeneousIdeal.exists_le_maximal ⟨I, hhom⟩
    ((_root_.HomogeneousIdeal.toIdeal_eq_top (I := ⟨I, hhom⟩)).not.mp hne)
  exact ⟨M.toIdeal, (HomogeneousIdeal.isMaximal_iff_isMaximalHomogeneous M).mp hM, hIM⟩

end ImplicitGrading

/-- Every nontrivial graded semiring possesses an unbundled maximal homogeneous ideal. -/
theorem exists_isMaximalHomogeneous (𝒜 : ι → σ) [GradedRing 𝒜] [Nontrivial A] :
    ∃ M : Ideal A, IsMaximalHomogeneous 𝒜 M := by
  obtain ⟨M, hM⟩ := HomogeneousIdeal.exists_maximal 𝒜
  exact ⟨M.toIdeal, (HomogeneousIdeal.isMaximal_iff_isMaximalHomogeneous M).mp hM⟩

end Semiring
end Ideal

namespace HomogeneousIdeal

section Semiring
variable {ι σ A : Type*} [Semiring A] [DecidableEq ι] [AddMonoid ι]
  [SetLike σ A] [AddSubmonoidClass σ A]

/-- Canonical bijection between bundled maximal homogeneous ideals of `𝒜` and unbundled ideals
satisfying `PaperLib.Ideal.IsMaximalHomogeneous 𝒜`. -/
@[expose]
def maximalEquiv (𝒜 : ι → σ) [GradedRing 𝒜] :
    {I : HomogeneousIdeal 𝒜 // IsMaximal I} ≃ {I : Ideal A // Ideal.IsMaximalHomogeneous 𝒜 I} where
  toFun I := ⟨I.val.toIdeal, (isMaximal_iff_isMaximalHomogeneous I.val).mp I.property⟩
  invFun I := ⟨⟨I.val, I.property.isHomogeneous⟩,
    (isMaximal_iff_isMaximalHomogeneous ⟨I.val, I.property.isHomogeneous⟩).mpr I.property⟩
  left_inv I := Subtype.ext (_root_.HomogeneousIdeal.ext (rfl : I.val.toIdeal = I.val.toIdeal))
  right_inv I := Subtype.ext (rfl : I.val = I.val)

/-- Definitional unfolding of `PaperLib.HomogeneousIdeal.maximalEquiv`. -/
theorem maximalEquiv_def (𝒜 : ι → σ) [GradedRing 𝒜] :
    maximalEquiv 𝒜 =
      { toFun := fun I ↦
          ⟨I.val.toIdeal, (isMaximal_iff_isMaximalHomogeneous I.val).mp I.property⟩
        invFun := fun I ↦ ⟨⟨I.val, I.property.isHomogeneous⟩,
          (isMaximal_iff_isMaximalHomogeneous ⟨I.val, I.property.isHomogeneous⟩).mpr I.property⟩
        left_inv := fun I ↦
          Subtype.ext (_root_.HomogeneousIdeal.ext (rfl : I.val.toIdeal = I.val.toIdeal))
        right_inv := fun I ↦ Subtype.ext (rfl : I.val = I.val) } := rfl

section MaximalEquivSimp
variable {𝒜 : ι → σ} [GradedRing 𝒜]

/-- Underlying ideal of `PaperLib.HomogeneousIdeal.maximalEquiv 𝒜 I` is `I.1.toIdeal`. -/
@[simp, grind =]
theorem coe_maximalEquiv_apply
    (I : {I : HomogeneousIdeal 𝒜 // IsMaximal I}) :
    ((maximalEquiv 𝒜 I : {I : Ideal A // Ideal.IsMaximalHomogeneous 𝒜 I}) : Ideal A) =
      I.val.toIdeal := rfl

/-- Underlying ideal of `(PaperLib.HomogeneousIdeal.maximalEquiv 𝒜).symm I` is `I.1`. -/
@[simp, grind =]
theorem toIdeal_maximalEquiv_symm_apply
    (I : {I : Ideal A // Ideal.IsMaximalHomogeneous 𝒜 I}) :
    ((maximalEquiv 𝒜).symm I : HomogeneousIdeal 𝒜).toIdeal = I.val := rfl

end MaximalEquivSimp

end Semiring

end HomogeneousIdeal

/-! ### Graded-local rings and their unique maximal homogeneous ideal -/

namespace GradedRing

section Semiring
variable {ι σ A : Type*} [Semiring A] [DecidableEq ι] [AddMonoid ι]
  [SetLike σ A] [AddSubmonoidClass σ A]

/-- A graded semiring `(A, 𝒜)` is graded-local if it admits a unique maximal homogeneous left
ideal. -/
class IsLocal (𝒜 : ι → σ) [GradedRing 𝒜] : Prop where
  /-- Existence and uniqueness of a maximal homogeneous ideal. -/
  existsUnique_isMaximal : ∃! I : HomogeneousIdeal 𝒜, HomogeneousIdeal.IsMaximal I

/-- Characterization of `PaperLib.GradedRing.IsLocal` via unique existence in
`HomogeneousIdeal 𝒜`. -/
theorem isLocal_iff_existsUnique_isMaximal (𝒜 : ι → σ) [GradedRing 𝒜] :
    GradedRing.IsLocal 𝒜 ↔ ∃! I : HomogeneousIdeal 𝒜, HomogeneousIdeal.IsMaximal I :=
  ⟨fun h ↦ h.existsUnique_isMaximal, fun h ↦ ⟨h⟩⟩

/-- Characterization of `PaperLib.GradedRing.IsLocal` via unique existence of an unbundled maximal
homogeneous ideal. -/
theorem isLocal_iff_existsUnique_isMaximalHomogeneous (𝒜 : ι → σ) [GradedRing 𝒜] :
    GradedRing.IsLocal 𝒜 ↔ ∃! I : Ideal A, Ideal.IsMaximalHomogeneous 𝒜 I := by
  rw [isLocal_iff_existsUnique_isMaximal]
  refine ⟨fun ⟨M, hM, huniq⟩ ↦ ⟨M.toIdeal,
      (HomogeneousIdeal.isMaximal_iff_isMaximalHomogeneous M).mp hM, fun J hJ ↦ ?_⟩,
    fun ⟨M, hM, huniq⟩ ↦ ⟨⟨M, hM.isHomogeneous⟩,
      (HomogeneousIdeal.isMaximal_iff_isMaximalHomogeneous ⟨M, hM.isHomogeneous⟩).mpr hM,
      fun J hJ ↦ ?_⟩⟩
  · have hJ' : HomogeneousIdeal.IsMaximal ⟨J, hJ.isHomogeneous⟩ :=
      (HomogeneousIdeal.isMaximal_iff_isMaximalHomogeneous ⟨J, hJ.isHomogeneous⟩).mpr hJ
    exact congr_arg _root_.HomogeneousIdeal.toIdeal (huniq ⟨J, hJ.isHomogeneous⟩ hJ')
  · exact _root_.HomogeneousIdeal.ext
      (huniq J.toIdeal ((HomogeneousIdeal.isMaximal_iff_isMaximalHomogeneous J).mp hJ))

/-- Every graded-local semiring is nontrivial (`0 ≠ 1`). -/
theorem IsLocal.nontrivial (𝒜 : ι → σ) [GradedRing 𝒜] [hloc : GradedRing.IsLocal 𝒜] :
    Nontrivial A := by
  obtain ⟨M, hM, -⟩ := hloc.existsUnique_isMaximal
  refine nontrivial_of_ne (0 : A) 1 fun h01 ↦ hM.ne_top ?_
  rw [← _root_.HomogeneousIdeal.toIdeal_eq_top, _root_.Ideal.eq_top_iff_one, ← h01]
  exact M.toIdeal.zero_mem

/-- The unique maximal homogeneous ideal of a graded-local semiring. -/
noncomputable def maximalHomogeneousIdeal (𝒜 : ι → σ) [GradedRing 𝒜]
    [hloc : GradedRing.IsLocal 𝒜] : HomogeneousIdeal 𝒜 :=
  hloc.existsUnique_isMaximal.choose

section ImplicitGrading
variable {𝒜 : ι → σ} [GradedRing 𝒜]

/-- The distinguished `maximalHomogeneousIdeal 𝒜` of a graded-local semiring is maximal
homogeneous. -/
instance instIsMaximalMaximalHomogeneousIdeal [hloc : GradedRing.IsLocal 𝒜] :
    HomogeneousIdeal.IsMaximal (maximalHomogeneousIdeal 𝒜) :=
  hloc.existsUnique_isMaximal.choose_spec.1

/-- The underlying ideal of `maximalHomogeneousIdeal 𝒜` satisfies
`PaperLib.Ideal.IsMaximalHomogeneous`. -/
theorem isMaximalHomogeneous_toIdeal_maximalHomogeneousIdeal [GradedRing.IsLocal 𝒜] :
    Ideal.IsMaximalHomogeneous 𝒜 (maximalHomogeneousIdeal 𝒜).toIdeal :=
  (HomogeneousIdeal.isMaximal_iff_isMaximalHomogeneous (maximalHomogeneousIdeal 𝒜)).mp
    inferInstance

end ImplicitGrading

/-- In a graded-local semiring, `maximalHomogeneousIdeal 𝒜` is proper (`≠ ⊤`). -/
theorem maximalHomogeneousIdeal_ne_top (𝒜 : ι → σ) [GradedRing 𝒜] [GradedRing.IsLocal 𝒜] :
    maximalHomogeneousIdeal 𝒜 ≠ ⊤ :=
  (inferInstance : HomogeneousIdeal.IsMaximal (maximalHomogeneousIdeal 𝒜)).ne_top

/-- In a graded-local semiring, `(maximalHomogeneousIdeal 𝒜).toIdeal` is proper (`≠ ⊤`). -/
theorem toIdeal_maximalHomogeneousIdeal_ne_top (𝒜 : ι → σ) [GradedRing 𝒜]
    [GradedRing.IsLocal 𝒜] : (maximalHomogeneousIdeal 𝒜).toIdeal ≠ ⊤ :=
  (_root_.HomogeneousIdeal.toIdeal_eq_top (I := maximalHomogeneousIdeal 𝒜)).not.mpr
    (maximalHomogeneousIdeal_ne_top 𝒜)

variable {𝒜 : ι → σ} [GradedRing 𝒜]

/-- Every maximal homogeneous ideal of a graded-local semiring coincides with
`maximalHomogeneousIdeal 𝒜`. -/
theorem eq_maximalHomogeneousIdeal [hloc : GradedRing.IsLocal 𝒜] {I : HomogeneousIdeal 𝒜}
    (hI : HomogeneousIdeal.IsMaximal I) : I = maximalHomogeneousIdeal 𝒜 :=
  hloc.existsUnique_isMaximal.choose_spec.2 I hI

/-- Every unbundled maximal homogeneous ideal of a graded-local semiring equals
`(maximalHomogeneousIdeal 𝒜).toIdeal`. -/
theorem eq_toIdeal_maximalHomogeneousIdeal [GradedRing.IsLocal 𝒜] {I : Ideal A}
    (hI : Ideal.IsMaximalHomogeneous 𝒜 I) : I = (maximalHomogeneousIdeal 𝒜).toIdeal := by
  have hmax : HomogeneousIdeal.IsMaximal ⟨I, hI.isHomogeneous⟩ :=
    (HomogeneousIdeal.isMaximal_iff_isMaximalHomogeneous ⟨I, hI.isHomogeneous⟩).mpr hI
  exact congr_arg _root_.HomogeneousIdeal.toIdeal (eq_maximalHomogeneousIdeal hmax)

/-- Every proper homogeneous ideal of a graded-local semiring is contained in
`maximalHomogeneousIdeal 𝒜`. -/
theorem le_maximalHomogeneousIdeal [GradedRing.IsLocal 𝒜] {I : HomogeneousIdeal 𝒜}
    (hI : I ≠ ⊤) : I ≤ maximalHomogeneousIdeal 𝒜 := by
  obtain ⟨M, hM, hIM⟩ := HomogeneousIdeal.exists_le_maximal I hI
  exact eq_maximalHomogeneousIdeal hM ▸ hIM

/-- Every proper unbundled `𝒜`-homogeneous ideal of a graded-local semiring is contained in
`(maximalHomogeneousIdeal 𝒜).toIdeal`. -/
theorem le_toIdeal_maximalHomogeneousIdeal [GradedRing.IsLocal 𝒜] {I : Ideal A}
    (hhom : I.IsHomogeneous 𝒜) (hne : I ≠ ⊤) : I ≤ (maximalHomogeneousIdeal 𝒜).toIdeal :=
  le_maximalHomogeneousIdeal (I := ⟨I, hhom⟩)
    ((_root_.HomogeneousIdeal.toIdeal_eq_top (I := ⟨I, hhom⟩)).not.mp hne)

/-- If a proper homogeneous ideal `M` contains every proper homogeneous ideal, then `𝒜` is
graded-local. -/
theorem IsLocal.of_isGreatest_proper {M : HomogeneousIdeal 𝒜} (hne : M ≠ ⊤)
    (hmax : ∀ I : HomogeneousIdeal 𝒜, I ≠ ⊤ → I ≤ M) : GradedRing.IsLocal 𝒜 := by
  have hM : HomogeneousIdeal.IsMaximal M := HomogeneousIdeal.isMaximal_iff.mpr
    ⟨hne, fun J hMJ ↦ by_contra fun hJ ↦ (not_le_of_gt hMJ) (hmax J hJ)⟩
  exact ⟨⟨M, hM, fun I hI ↦ hI.eq_of_le hne (hmax I hI.ne_top)⟩⟩

end Semiring

section CommSemiring
variable {ι σ : Type*} [DecidableEq ι] [AddMonoid ι]

/-- Any commutative local semiring whose maximal ideal is `𝒜`-homogeneous is graded-local. -/
theorem isLocal_of_isLocalRing_of_isHomogeneous {A : Type*} [CommSemiring A] [IsLocalRing A]
    [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]
    (hhom : (IsLocalRing.maximalIdeal A).IsHomogeneous 𝒜) : GradedRing.IsLocal 𝒜 :=
  IsLocal.of_isGreatest_proper (M := ⟨IsLocalRing.maximalIdeal A, hhom⟩)
    ((_root_.HomogeneousIdeal.toIdeal_eq_top (I := ⟨IsLocalRing.maximalIdeal A, hhom⟩)).not.mp
      (IsLocalRing.maximalIdeal.isMaximal A).ne_top)
    fun I hI ↦ IsLocalRing.le_maximalIdeal
      ((_root_.HomogeneousIdeal.toIdeal_eq_top (I := I)).not.mpr hI)

/-- When the maximal ideal of a commutative local semiring `A` is `𝒜`-homogeneous, the unique
maximal homogeneous ideal coincides with `IsLocalRing.maximalIdeal A`. -/
theorem toIdeal_maximalHomogeneousIdeal_eq_maximalIdeal {A : Type*} [CommSemiring A]
    [IsLocalRing A] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [GradedRing 𝒜]
    [GradedRing.IsLocal 𝒜] (hhom : (IsLocalRing.maximalIdeal A).IsHomogeneous 𝒜) :
    (maximalHomogeneousIdeal 𝒜).toIdeal = IsLocalRing.maximalIdeal A :=
  (eq_toIdeal_maximalHomogeneousIdeal
    (Ideal.IsMaximal.isMaximalHomogeneous (hmax := IsLocalRing.maximalIdeal.isMaximal A) hhom)).symm

/-- In a commutative graded-local semiring, a homogeneous element `x ∈ 𝒜 i` belongs to
`maximalHomogeneousIdeal 𝒜` if and only if `x` is not a unit in `A`. -/
theorem mem_maximalHomogeneousIdeal_iff_not_isUnit_of_mem {A : Type*} [CommSemiring A]
    [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ι → σ} [GradedRing 𝒜] [GradedRing.IsLocal 𝒜]
    {i : ι} {x : A} (hx : x ∈ 𝒜 i) :
    x ∈ maximalHomogeneousIdeal 𝒜 ↔ ¬ IsUnit x := by
  refine ⟨fun hxM hunit ↦ toIdeal_maximalHomogeneousIdeal_ne_top 𝒜
      ((maximalHomogeneousIdeal 𝒜).toIdeal.eq_top_of_isUnit_mem hxM hunit),
    fun hnotunit ↦ ?_⟩
  have hle : _root_.Ideal.span ({x} : Set A) ≤ (maximalHomogeneousIdeal 𝒜).toIdeal :=
    le_toIdeal_maximalHomogeneousIdeal (_root_.Ideal.isHomogeneous_span_singleton 𝒜 ⟨i, hx⟩)
      (_root_.Ideal.span_singleton_ne_top hnotunit)
  exact hle (_root_.Ideal.subset_span (Set.mem_singleton x))

end CommSemiring

end GradedRing

/-! ### Superalgebra ideal theory, purely even bridges, and body-ideal lattice correspondence -/

namespace Superalgebra

open _root_.Superalgebra

section PurelyEvenBridges

/-- Every ideal of an `R`-algebra `A` is homogeneous under `purelyEvenGrading R A`. -/
@[simp, grind ←]
theorem isHomogeneous_purelyEvenGrading (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    (I : Ideal A) : I.IsHomogeneous (purelyEvenGrading R A) := by
  intro i x hx
  rw [← proj_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rwa [proj_purelyEvenGrading_zero]
  · rw [proj_purelyEvenGrading_one]
    exact I.zero_mem

/-- An ideal of `A` is maximal homogeneous under `purelyEvenGrading R A` if and only if it is
maximal in `A`. -/
@[simp, grind =]
theorem isMaximalHomogeneous_purelyEvenGrading_iff (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] (I : Ideal A) :
    Ideal.IsMaximalHomogeneous (purelyEvenGrading R A) I ↔ I.IsMaximal := by
  rw [Ideal.isMaximalHomogeneous_iff, _root_.Ideal.isMaximal_def, IsCoatom]
  exact ⟨fun ⟨hne, _, hmax⟩ ↦ ⟨hne, fun J hIJ ↦ hmax J (isHomogeneous_purelyEvenGrading R A J) hIJ⟩,
    fun ⟨hne, hmax⟩ ↦ ⟨hne, isHomogeneous_purelyEvenGrading R A I, fun J _ hIJ ↦ hmax J hIJ⟩⟩

/-- A commutative `R`-algebra `A` is graded-local under `purelyEvenGrading R A` if and only if
`A` is a local ring. -/
@[grind =]
theorem isLocal_purelyEvenGrading_iff (R A : Type*) [CommSemiring R] [CommSemiring A]
    [Algebra R A] : GradedRing.IsLocal (purelyEvenGrading R A) ↔ IsLocalRing A := by
  rw [GradedRing.isLocal_iff_existsUnique_isMaximalHomogeneous]
  simp_rw [isMaximalHomogeneous_purelyEvenGrading_iff]
  exact ⟨IsLocalRing.of_unique_max_ideal, fun _ ↦ IsLocalRing.maximal_ideal_unique A⟩

/-- Positive witness: every commutative local semiring is graded-local under its purely even
superalgebra grading. -/
theorem isLocal_purelyEvenGrading_of_isLocalRing (R A : Type*) [CommSemiring R] [CommSemiring A]
    [Algebra R A] [IsLocalRing A] : GradedRing.IsLocal (purelyEvenGrading R A) :=
  (isLocal_purelyEvenGrading_iff R A).mpr inferInstance

/-- Negative witness: over any nontrivial commutative ring `R`, the product algebra `R × R` is not
graded-local under `purelyEvenGrading R (R × R)`. -/
theorem not_isLocal_purelyEvenGrading_prod (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ GradedRing.IsLocal (purelyEvenGrading R (R × R)) := by
  rw [isLocal_purelyEvenGrading_iff]
  intro hloc
  have hsum : ((1 : R), (0 : R)) + ((0 : R), (1 : R)) = 1 := by ext <;> simp
  rcases hloc.isUnit_or_isUnit_of_add_one hsum with ⟨u, hu⟩ | ⟨u, hu⟩
  · have h2 := congr_arg Prod.snd u.val_inv
    rw [Prod.snd_mul, Prod.snd_one, hu, zero_mul] at h2
    exact zero_ne_one h2
  · have h1 := congr_arg Prod.fst u.val_inv
    rw [Prod.fst_mul, Prod.fst_one, hu, zero_mul] at h1
    exact zero_ne_one h1

/-- Positive witness: over any field `K`, the zero ideal `(⊥ : Ideal K)` is maximal homogeneous
under `purelyEvenGrading K K`. -/
theorem isMaximalHomogeneous_bot_purelyEvenGrading_field (K : Type*) [Field K] :
    Ideal.IsMaximalHomogeneous (purelyEvenGrading K K) (⊥ : Ideal K) :=
  (isMaximalHomogeneous_purelyEvenGrading_iff K K ⊥).mpr _root_.Ideal.bot_isMaximal

/-- Negative witness: in `ℤ`, the zero ideal `(⊥ : Ideal ℤ)` is not maximal homogeneous under
`purelyEvenGrading ℤ ℤ`. -/
theorem not_isMaximalHomogeneous_bot_purelyEvenGrading_int :
    ¬ Ideal.IsMaximalHomogeneous (purelyEvenGrading ℤ ℤ) (⊥ : Ideal ℤ) := by
  rw [isMaximalHomogeneous_purelyEvenGrading_iff]
  intro hmax
  have h2mem : (2 : ℤ) ∈ _root_.Ideal.span ({(2 : ℤ)} : Set ℤ) :=
    _root_.Ideal.subset_span (Set.mem_singleton 2)
  have hlt : (⊥ : Ideal ℤ) < _root_.Ideal.span ({(2 : ℤ)} : Set ℤ) :=
    lt_of_le_of_ne bot_le fun h ↦ by
      have h0 : (2 : ℤ) = 0 := _root_.Ideal.mem_bot.mp (h ▸ h2mem)
      omega
  have htop : _root_.Ideal.span ({(2 : ℤ)} : Set ℤ) = ⊤ := hmax.out.2 _ hlt
  have h1 : (1 : ℤ) ∈ _root_.Ideal.span ({(2 : ℤ)} : Set ℤ) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨k, hk⟩ := _root_.Ideal.mem_span_singleton'.mp h1
  omega

end PurelyEvenBridges

section TwoSidedAndQuotient

/-- In a supercommutative `R`-superalgebra, every `ZMod 2`-homogeneous left ideal is two-sided. -/
theorem isTwoSided_of_isHomogeneous {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜] {I : Ideal A}
    (hI : I.IsHomogeneous 𝒜) : I.IsTwoSided := by
  refine ⟨fun {x} b hx ↦ ?_⟩
  have hx0 : proj 𝒜 0 x ∈ I := by
    rw [proj_apply]
    exact hI 0 hx
  have hx1 : proj 𝒜 1 x ∈ I := by
    rw [proj_apply]
    exact hI 1 hx
  rw [← proj_zero_add_proj_one 𝒜 x, add_mul,
    (commute_of_mem_zero (proj_mem 𝒜 0 x) b).eq]
  refine I.add_mem (I.mul_mem_left b hx0) ?_
  rw [← proj_zero_add_proj_one 𝒜 b, mul_add,
    ← (commute_of_mem_zero (proj_mem 𝒜 0 b) (proj 𝒜 1 x)).eq,
    odd_mul_odd_comm (proj_mem 𝒜 1 x) (proj_mem 𝒜 1 b)]
  exact I.add_mem (I.mul_mem_left _ hx1) (I.neg_mem (I.mul_mem_left _ hx1))

/-- Quotient pieces `TauCeti.GradedAlgebra.quotientPiece 𝒜 I` modulo any two-sided ideal `I` of a
supercommutative `R`-superalgebra inherit Koszul supercommutativity. -/
instance instIsSuperCommutativeQuotientPiece {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [IsSuperCommutative 𝒜] (I : Ideal A) [I.IsTwoSided] :
    IsSuperCommutative (TauCeti.GradedAlgebra.quotientPiece 𝒜 I) where
  mul_comm_koszul i j _ _ ha hb := by
    obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp ha
    obtain ⟨y, hy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp hb
    rw [← map_mul, IsSuperCommutative.mul_comm_koszul hx hy]
    rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h, ← map_mul]

/-- Every left ideal containing `bodyIdeal 𝒜` in an `R`-superalgebra ring is automatically
`ZMod 2`-homogeneous. -/
theorem isHomogeneous_of_bodyIdeal_le {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] {I : Ideal A} (hI : bodyIdeal 𝒜 ≤ I) :
    I.IsHomogeneous 𝒜 := by
  intro i x hx
  rw [← proj_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · have hsub : x - proj 𝒜 0 x ∈ I := hI (sub_proj_zero_mem_bodyIdeal 𝒜 x)
    simpa only [sub_sub_cancel] using I.sub_mem hx hsub
  · exact hI (proj_one_mem_bodyIdeal 𝒜 x)

/-- Every left ideal containing `bodyIdeal 𝒜` in a supercommutative `R`-superalgebra is
two-sided. -/
theorem isTwoSided_of_bodyIdeal_le {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜] {I : Ideal A}
    (hI : bodyIdeal 𝒜 ≤ I) : I.IsTwoSided :=
  isTwoSided_of_isHomogeneous (isHomogeneous_of_bodyIdeal_le hI)

end TwoSidedAndQuotient

/-! ### Contraction, lifting, and lattice correspondence above `bodyIdeal 𝒜` -/

section IdealCorrespondence
variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- Contraction `I ∩ 𝒜 0` of a left ideal `I : Ideal A` to a left ideal of the even subring
`↥(𝒜 0)`. -/
@[expose]
def idealEvenPart (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜]
    (I : Ideal A) : Ideal ↥(𝒜 0) :=
  I.comap (SetLike.GradeZero.subalgebra 𝒜).val.toRingHom

/-- Definitional unfolding of `idealEvenPart`. -/
theorem idealEvenPart_def (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜] (I : Ideal A) :
    idealEvenPart 𝒜 I = I.comap (SetLike.GradeZero.subalgebra 𝒜).val.toRingHom := rfl

/-- Membership in the contracted even ideal `idealEvenPart 𝒜 I`. -/
@[simp, grind =]
theorem mem_idealEvenPart_iff {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedMonoid 𝒜]
    {I : Ideal A} {a : ↥(𝒜 0)} :
    a ∈ idealEvenPart 𝒜 I ↔ (a : A) ∈ I := Iff.rfl

/-- The even contraction of `bodyIdeal 𝒜` is `evenOddIdeal 𝒜`. -/
@[simp, grind =]
theorem idealEvenPart_bodyIdeal (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜] :
    idealEvenPart 𝒜 (bodyIdeal 𝒜) = evenOddIdeal 𝒜 :=
  (evenOddIdeal_def 𝒜).symm

/-- The even contraction of the zero ideal is the zero ideal. -/
@[simp, grind =]
theorem idealEvenPart_bot (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜] :
    idealEvenPart 𝒜 ⊥ = ⊥ :=
  _root_.Ideal.comap_bot_of_injective
    ((SetLike.GradeZero.subalgebra 𝒜).val.toRingHom : ↥(𝒜 0) →+* A) Subtype.val_injective

/-- The even contraction of the top ideal is the top ideal. -/
@[simp, grind =]
theorem idealEvenPart_top (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜] :
    idealEvenPart 𝒜 ⊤ = ⊤ :=
  _root_.Ideal.comap_top

/-- Contraction to the even subring preserves binary intersections of ideals. -/
theorem idealEvenPart_inf (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜]
    (I J : Ideal A) :
    idealEvenPart 𝒜 (I ⊓ J) = idealEvenPart 𝒜 I ⊓ idealEvenPart 𝒜 J := rfl

/-- Contraction `idealEvenPart 𝒜` is monotone. -/
theorem idealEvenPart_mono (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜] :
    Monotone (idealEvenPart 𝒜) :=
  fun _ _ h ↦ _root_.Ideal.comap_mono h

/-- Lifting of a left ideal `m : Ideal ↥(𝒜 0)` of the even subring to the left ideal
`A · m ⊔ bodyIdeal 𝒜` of `A` containing `bodyIdeal 𝒜`. -/
@[expose]
def liftEvenIdeal (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜]
    (m : Ideal ↥(𝒜 0)) : Ideal A :=
  m.map (SetLike.GradeZero.subalgebra 𝒜).val.toRingHom ⊔ bodyIdeal 𝒜

/-- Definitional unfolding of `liftEvenIdeal`. -/
theorem liftEvenIdeal_def (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜]
    (m : Ideal ↥(𝒜 0)) :
    liftEvenIdeal 𝒜 m = m.map (SetLike.GradeZero.subalgebra 𝒜).val.toRingHom ⊔ bodyIdeal 𝒜 := rfl

/-- Lifting `liftEvenIdeal 𝒜` is monotone. -/
theorem liftEvenIdeal_mono (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜] :
    Monotone (liftEvenIdeal 𝒜) :=
  fun _ _ h ↦ sup_le_sup_right (_root_.Ideal.map_mono h) _

/-- Lifting the zero ideal of `↥(𝒜 0)` produces `bodyIdeal 𝒜`. -/
@[simp, grind =]
theorem liftEvenIdeal_bot (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜] :
    liftEvenIdeal 𝒜 ⊥ = bodyIdeal 𝒜 := by
  rw [liftEvenIdeal_def]
  change _root_.Ideal.map ((SetLike.GradeZero.subalgebra 𝒜).val.toRingHom : ↥(𝒜 0) →+* A) ⊥ ⊔ _ =
    _
  rw [_root_.Ideal.map_bot, bot_sup_eq]

/-- Lifting `evenOddIdeal 𝒜` produces `bodyIdeal 𝒜`. -/
@[simp, grind =]
theorem liftEvenIdeal_evenOddIdeal (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜] :
    liftEvenIdeal 𝒜 (evenOddIdeal 𝒜) = bodyIdeal 𝒜 := by
  rw [← idealEvenPart_bodyIdeal, liftEvenIdeal_def, idealEvenPart_def]
  exact sup_eq_right.mpr _root_.Ideal.map_comap_le

/-- Lifting the top ideal of `↥(𝒜 0)` produces the top ideal of `A`. -/
@[simp, grind =]
theorem liftEvenIdeal_top (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜] :
    liftEvenIdeal 𝒜 ⊤ = ⊤ := by
  rw [liftEvenIdeal_def]
  change _root_.Ideal.map ((SetLike.GradeZero.subalgebra 𝒜).val.toRingHom : ↥(𝒜 0) →+* A) ⊤ ⊔ _ =
    _
  rw [_root_.Ideal.map_top, top_sup_eq]

/-- Lifting commutes with binary suprema of ideals of `↥(𝒜 0)`. -/
theorem liftEvenIdeal_sup (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜]
    (m₁ m₂ : Ideal ↥(𝒜 0)) :
    liftEvenIdeal 𝒜 (m₁ ⊔ m₂) = liftEvenIdeal 𝒜 m₁ ⊔ liftEvenIdeal 𝒜 m₂ := by
  rw [liftEvenIdeal_def, liftEvenIdeal_def, liftEvenIdeal_def]
  let f : ↥(𝒜 0) →+* A := (SetLike.GradeZero.subalgebra 𝒜).val.toRingHom
  change _root_.Ideal.map f (m₁ ⊔ m₂) ⊔ _ =
    (_root_.Ideal.map f m₁ ⊔ _) ⊔ (_root_.Ideal.map f m₂ ⊔ _)
  rw [_root_.Ideal.map_sup, sup_sup_sup_comm, sup_idem]

/-- Every lifted ideal `liftEvenIdeal 𝒜 m` contains `bodyIdeal 𝒜`. -/
theorem bodyIdeal_le_liftEvenIdeal (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜]
    (m : Ideal ↥(𝒜 0)) :
    bodyIdeal 𝒜 ≤ liftEvenIdeal 𝒜 m :=
  le_sup_right

/-- Every lifted ideal `liftEvenIdeal 𝒜 m` in an `R`-superalgebra is `ZMod 2`-homogeneous. -/
theorem isHomogeneous_liftEvenIdeal (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (m : Ideal ↥(𝒜 0)) :
    (liftEvenIdeal 𝒜 m).IsHomogeneous 𝒜 :=
  isHomogeneous_of_bodyIdeal_le (bodyIdeal_le_liftEvenIdeal 𝒜 m)

/-- Every lifted ideal `liftEvenIdeal 𝒜 m` in a supercommutative `R`-superalgebra is two-sided. -/
theorem isTwoSided_liftEvenIdeal (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] (m : Ideal ↥(𝒜 0)) :
    (liftEvenIdeal 𝒜 m).IsTwoSided :=
  isTwoSided_of_bodyIdeal_le (bodyIdeal_le_liftEvenIdeal 𝒜 m)

/-- Every element `a ∈ m` of a left ideal of `↥(𝒜 0)` maps into `liftEvenIdeal 𝒜 m`. -/
theorem mem_liftEvenIdeal_of_mem {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedMonoid 𝒜]
    {m : Ideal ↥(𝒜 0)} {a : ↥(𝒜 0)} (ha : a ∈ m) :
    (a : A) ∈ liftEvenIdeal 𝒜 m :=
  Submodule.mem_sup_left
    (_root_.Ideal.mem_map_of_mem
      ((SetLike.GradeZero.subalgebra 𝒜).val.toRingHom : ↥(𝒜 0) →+* A) ha)

/-- When `evenOddIdeal 𝒜 ≤ m`, an element `x : A` belongs to `liftEvenIdeal 𝒜 m` if and only if
its even projection `evenProj 𝒜 x` belongs to `m`. -/
theorem mem_liftEvenIdeal_iff_of_evenOddIdeal_le {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] {m : Ideal ↥(𝒜 0)} (hm : evenOddIdeal 𝒜 ≤ m) (x : A) :
    x ∈ liftEvenIdeal 𝒜 m ↔ evenProj 𝒜 x ∈ m := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · let J : Ideal A :=
      { carrier := {y : A | evenProj 𝒜 y ∈ m}
        zero_mem' := by simp
        add_mem' := fun {u v} hu hv ↦ by
          change evenProj 𝒜 (u + v) ∈ m
          rw [map_add]
          exact m.add_mem hu hv
        smul_mem' := fun c u hu ↦ by
          change evenProj 𝒜 (c * u) ∈ m
          let d : ↥(𝒜 0) := evenProj 𝒜 (c * u - proj 𝒜 0 c * proj 𝒜 0 u)
          have hd : d ∈ evenOddIdeal 𝒜 :=
            mem_evenOddIdeal_iff.mpr
              (proj_zero_mem_bodyIdeal (mul_sub_proj_zero_mul_mem_bodyIdeal 𝒜 c u))
          have hprod : evenProj 𝒜 c * evenProj 𝒜 u ∈ m := m.mul_mem_left (evenProj 𝒜 c) hu
          have hsum : d + evenProj 𝒜 c * evenProj 𝒜 u = evenProj 𝒜 (c * u) := by
            apply Subtype.ext
            have hcoe : ((d + evenProj 𝒜 c * evenProj 𝒜 u : ↥(𝒜 0)) : A) =
                (d : A) + (proj 𝒜 0 c * proj 𝒜 0 u) := rfl
            have hmem : proj 𝒜 0 c * proj 𝒜 0 u ∈ 𝒜 0 :=
              (evenProj 𝒜 c * evenProj 𝒜 u).property
            rw [hcoe, coe_evenProj_apply, coe_evenProj_apply, map_sub,
              proj_of_mem_same 𝒜 hmem]
            exact sub_add_cancel (proj 𝒜 0 (c * u)) _
          rw [← hsum]
          exact m.add_mem (hm hd) hprod }
    have hle : liftEvenIdeal 𝒜 m ≤ J := by
      refine sup_le ?_ ?_
      · refine _root_.Ideal.span_le.mpr ?_
        rintro y ⟨a, ha, rfl⟩
        change evenProj 𝒜 ((⟨(a : A), a.property⟩ : ↥(𝒜 0)) : A) ∈ m
        rw [evenProj_coe]
        exact ha
      · intro z hz
        change evenProj 𝒜 z ∈ m
        exact hm (mem_evenOddIdeal_iff.mpr (proj_zero_mem_bodyIdeal hz))
    exact hle hx
  · have h0 : proj 𝒜 0 x ∈ liftEvenIdeal 𝒜 m := mem_liftEvenIdeal_of_mem hx
    have hsub : x - proj 𝒜 0 x ∈ liftEvenIdeal 𝒜 m :=
      bodyIdeal_le_liftEvenIdeal 𝒜 m (sub_proj_zero_mem_bodyIdeal 𝒜 x)
    simpa only [sub_add_cancel] using (liftEvenIdeal 𝒜 m).add_mem hsub h0

/-- Contracting `liftEvenIdeal 𝒜 m` recovers `m` whenever `evenOddIdeal 𝒜 ≤ m`. -/
@[simp, grind =]
theorem idealEvenPart_liftEvenIdeal {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] {m : Ideal ↥(𝒜 0)} (hm : evenOddIdeal 𝒜 ≤ m) :
    idealEvenPart 𝒜 (liftEvenIdeal 𝒜 m) = m := by
  ext a
  rw [mem_idealEvenPart_iff, mem_liftEvenIdeal_iff_of_evenOddIdeal_le hm, evenProj_coe]

/-- Any ideal `I : Ideal A` containing `bodyIdeal 𝒜` is recovered by lifting its even contraction
`idealEvenPart 𝒜 I`. -/
theorem liftEvenIdeal_idealEvenPart {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] {I : Ideal A} (hI : bodyIdeal 𝒜 ≤ I) :
    liftEvenIdeal 𝒜 (idealEvenPart 𝒜 I) = I := by
  have hm : evenOddIdeal 𝒜 ≤ idealEvenPart 𝒜 I :=
    idealEvenPart_bodyIdeal 𝒜 ▸ idealEvenPart_mono 𝒜 hI
  ext x
  rw [mem_liftEvenIdeal_iff_of_evenOddIdeal_le hm, mem_idealEvenPart_iff, coe_evenProj_apply]
  have hsub : x - proj 𝒜 0 x ∈ I := hI (sub_proj_zero_mem_bodyIdeal 𝒜 x)
  exact ⟨fun h0 ↦ by simpa only [sub_add_cancel] using I.add_mem hsub h0,
    fun hx ↦ by simpa only [sub_sub_cancel] using I.sub_mem hx hsub⟩

/-- Canonical order isomorphism between ideals of `A` containing `bodyIdeal 𝒜` and ideals of the
even subring `↥(𝒜 0)` containing `evenOddIdeal 𝒜`. -/
@[expose]
def idealAboveBodyOrderIso (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] :
    {I : Ideal A // bodyIdeal 𝒜 ≤ I} ≃o {m : Ideal ↥(𝒜 0) // evenOddIdeal 𝒜 ≤ m} where
  toFun I := ⟨idealEvenPart 𝒜 I.val, idealEvenPart_bodyIdeal 𝒜 ▸ idealEvenPart_mono 𝒜 I.property⟩
  invFun m := ⟨liftEvenIdeal 𝒜 m.val, bodyIdeal_le_liftEvenIdeal 𝒜 m.val⟩
  left_inv I := Subtype.ext (liftEvenIdeal_idealEvenPart I.property)
  right_inv m := Subtype.ext (idealEvenPart_liftEvenIdeal m.property)
  map_rel_iff' {I J} :=
    ⟨fun h ↦ by
      change I.val ≤ J.val
      rw [← liftEvenIdeal_idealEvenPart I.property, ← liftEvenIdeal_idealEvenPart J.property]
      exact liftEvenIdeal_mono 𝒜 h,
     fun h ↦ idealEvenPart_mono 𝒜 h⟩

/-- Definitional unfolding of `idealAboveBodyOrderIso`. -/
theorem idealAboveBodyOrderIso_def (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] :
    idealAboveBodyOrderIso 𝒜 =
      { toFun := fun I ↦
          ⟨idealEvenPart 𝒜 I.val, idealEvenPart_bodyIdeal 𝒜 ▸ idealEvenPart_mono 𝒜 I.property⟩
        invFun := fun m ↦ ⟨liftEvenIdeal 𝒜 m.val, bodyIdeal_le_liftEvenIdeal 𝒜 m.val⟩
        left_inv := fun I ↦ Subtype.ext (liftEvenIdeal_idealEvenPart I.property)
        right_inv := fun m ↦ Subtype.ext (idealEvenPart_liftEvenIdeal m.property)
        map_rel_iff' := fun {I J} ↦
          ⟨fun h ↦ by
            change I.val ≤ J.val
            rw [← liftEvenIdeal_idealEvenPart I.property, ← liftEvenIdeal_idealEvenPart J.property]
            exact liftEvenIdeal_mono 𝒜 h,
           fun h ↦ idealEvenPart_mono 𝒜 h⟩ } := rfl

/-- The forward map of `idealAboveBodyOrderIso 𝒜` contracts an ideal to `↥(𝒜 0)`. -/
@[simp, grind =]
theorem coe_idealAboveBodyOrderIso_apply (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] (I : {I : Ideal A // bodyIdeal 𝒜 ≤ I}) :
    (idealAboveBodyOrderIso 𝒜 I : Ideal ↥(𝒜 0)) = idealEvenPart 𝒜 I.val := rfl

/-- The inverse map of `idealAboveBodyOrderIso 𝒜` lifts an ideal from `↥(𝒜 0)`. -/
@[simp, grind =]
theorem coe_idealAboveBodyOrderIso_symm_apply (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    [IsSuperCommutative 𝒜] (m : {m : Ideal ↥(𝒜 0) // evenOddIdeal 𝒜 ≤ m}) :
    ((idealAboveBodyOrderIso 𝒜).symm m : Ideal A) = liftEvenIdeal 𝒜 m.val := rfl

/-- Canonical order isomorphism between ideals of `A` containing `bodyIdeal 𝒜` and ideals of the
commutative reduced body quotient `A ⧸ bodyIdeal 𝒜`. -/
@[expose]
def idealAboveBodyEquivBodyQuotient (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    [IsSuperCommutative 𝒜] :
    {I : Ideal A // bodyIdeal 𝒜 ≤ I} ≃o Ideal (A ⧸ bodyIdeal 𝒜) where
  toFun I := I.val.map (_root_.Ideal.Quotient.mk (bodyIdeal 𝒜))
  invFun J := ⟨J.comap (_root_.Ideal.Quotient.mk (bodyIdeal 𝒜)),
    fun x hx ↦ _root_.Ideal.mem_comap.mpr
      ((_root_.Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ J.zero_mem)⟩
  left_inv I := Subtype.ext <| _root_.Ideal.ext fun x ↦ by
    rw [_root_.Ideal.mem_comap, _root_.Ideal.mem_quotient_iff_mem I.property]
  right_inv J := _root_.Ideal.map_comap_of_surjective (_root_.Ideal.Quotient.mk (bodyIdeal 𝒜))
    _root_.Ideal.Quotient.mk_surjective J
  map_rel_iff' {I₁ I₂} :=
    ⟨fun h x hx ↦ (_root_.Ideal.mem_quotient_iff_mem I₂.property).mp
      (h (_root_.Ideal.mem_map_of_mem (_root_.Ideal.Quotient.mk (bodyIdeal 𝒜)) hx)),
     fun h ↦ _root_.Ideal.map_mono h⟩

/-- Definitional unfolding of `idealAboveBodyEquivBodyQuotient`. -/
theorem idealAboveBodyEquivBodyQuotient_def (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [IsSuperCommutative 𝒜] :
    idealAboveBodyEquivBodyQuotient 𝒜 =
      { toFun := fun I ↦ I.val.map (_root_.Ideal.Quotient.mk (bodyIdeal 𝒜))
        invFun := fun J ↦ ⟨J.comap (_root_.Ideal.Quotient.mk (bodyIdeal 𝒜)),
          fun x hx ↦ _root_.Ideal.mem_comap.mpr
            ((_root_.Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ J.zero_mem)⟩
        left_inv := fun I ↦ Subtype.ext <| _root_.Ideal.ext fun x ↦ by
          rw [_root_.Ideal.mem_comap, _root_.Ideal.mem_quotient_iff_mem I.property]
        right_inv := fun J ↦ _root_.Ideal.map_comap_of_surjective
          (_root_.Ideal.Quotient.mk (bodyIdeal 𝒜)) _root_.Ideal.Quotient.mk_surjective J
        map_rel_iff' := fun {I₁ I₂} ↦
          ⟨fun h x hx ↦ (_root_.Ideal.mem_quotient_iff_mem I₂.property).mp
            (h (_root_.Ideal.mem_map_of_mem (_root_.Ideal.Quotient.mk (bodyIdeal 𝒜)) hx)),
           fun h ↦ _root_.Ideal.map_mono h⟩ } := rfl

/-- The forward map of `idealAboveBodyEquivBodyQuotient 𝒜` maps an ideal into the body
quotient. -/
@[simp, grind =]
theorem idealAboveBodyEquivBodyQuotient_apply (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [IsSuperCommutative 𝒜] (I : {I : Ideal A // bodyIdeal 𝒜 ≤ I}) :
    idealAboveBodyEquivBodyQuotient 𝒜 I = I.val.map (_root_.Ideal.Quotient.mk (bodyIdeal 𝒜)) := rfl

/-- The inverse map of `idealAboveBodyEquivBodyQuotient 𝒜` pulls an ideal back along the body
quotient map. -/
@[simp, grind =]
theorem coe_idealAboveBodyEquivBodyQuotient_symm_apply (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [IsSuperCommutative 𝒜] (J : Ideal (A ⧸ bodyIdeal 𝒜)) :
    ((idealAboveBodyEquivBodyQuotient 𝒜).symm J : Ideal A) =
      J.comap (_root_.Ideal.Quotient.mk (bodyIdeal 𝒜)) := rfl

end IdealCorrespondence

end Superalgebra

end PaperLib
