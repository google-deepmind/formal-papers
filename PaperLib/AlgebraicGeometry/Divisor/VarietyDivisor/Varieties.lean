module

public import PaperLib.AlgebraicGeometry.Differential.Basic
public import PaperLib.AlgebraicGeometry.Differential.Defs
public import PaperLib.AlgebraicGeometry.RegularLocus.Basic
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
public import PaperLib.AlgebraicGeometry.WeilDivisor.QuadricCone
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.FrobeniusEndomorphism
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.GeneralLinear
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Translation
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Power
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.TangentSpace.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.RingTheory.Derivation.DifferentialOperator
public import TauCeti.RingTheory.Node.Basic

import PaperLib.AlgebraicGeometry.Normalization.NormalLocus
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Normal Varieties, Non-Regular and Non-Smooth Loci, and First Jet Bundles

Formalizes unconditionally under standard Lean axioms the normal variety hierarchy, non-regular
and non-smooth loci with Zariski tangent space criteria, algebraic first jet modules and first
jet sheaves, and concrete examples over `ℚ`.

## Main definitions

* `PaperLib.AlgebraicGeometry.Scheme.IsNormalVarietyOver`, `IsNormalProjectiveVarietyOver`,
  `IsNormalQuasiProjectiveVarietyOver`, and `nonRegularLocus`.
* `PaperLib.AlgebraicGeometry.Scheme.Hom.nonSmoothLocus`.
* `PaperLib.AlgebraicGeometry.JetBundle.DerivationJet`, `firstJetModule`, `presheafFirstJet`,
  `firstJetSheaf`, and `firstJetFiniteLocallyFree`.

## Main results

* `PaperLib.AlgebraicGeometry.Scheme.nonRegularLocus_eq_empty_iff`,
  `isClosed_nonRegularLocus_of_perfectField`, and `two_le_coheight_of_mem_nonRegularLocus`.
* `PaperLib.AlgebraicGeometry.JetBundle.rank_firstJetFiniteLocallyFree_apply`.
* `PaperLib.AlgebraicGeometry.Scheme.quadricCone_normal_singular_witness_rat`.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  doi:10.1007/978-1-4757-3849-0.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : IV. Étude locale des
  schémas et des morphismes de schémas, Quatrième partie*, Publ. Math. IHÉS **32** (1967),
  doi:10.1007/bf02732123.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002,
  doi:10.1093/oso/9780198502845.001.0001.
* D. Eisenbud, *Commutative Algebra: with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995, doi:10.1007/978-1-4612-5350-1.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace
open _root_.AlgebraicGeometry

universe u v w u' v' w'

/-! ### Part 1: Normal Variety Hierarchy over a Field -/

namespace PaperLib.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry.Scheme

section NormalHierarchy

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- A normal variety over `K` is an algebraic variety over `K` whose underlying scheme is normal. -/
class IsNormalVarietyOver (K : Type u) [Field K] [X.Over (Spec (.of K))] : Prop
    extends X.IsVarietyOver K where
  /-- The underlying scheme `X` is normal. -/
  toIsNormalScheme : IsNormalScheme X

/-- A normal projective variety over `K` is a normal variety over `K` that is projective. -/
class IsNormalProjectiveVarietyOver (K : Type u) [Field K] [X.Over (Spec (.of K))] : Prop
    extends IsNormalVarietyOver (X := X) K, X.IsProjectiveVarietyOver K

/-- A normal quasi-projective variety over `K` is a normal variety that is quasi-projective. -/
class IsNormalQuasiProjectiveVarietyOver (K : Type u) [Field K] [X.Over (Spec (.of K))] : Prop
    extends IsNormalVarietyOver (X := X) K, X.IsQuasiProjectiveVarietyOver K

/-- Every smooth variety over `K` is a normal variety over `K`. -/
instance IsSmoothVarietyOver.toIsNormalVarietyOver (K : Type u) {instK : Field K}
    {instO : X.Over (Spec (@CommRingCat.of K instK.toCommRing))}
    [hX : @IsSmoothVarietyOver X K instK instO] : @IsNormalVarietyOver X K instK instO := by
  let _ := instK; let _ := instO
  have : X.IsVarietyOver K := hX.toIsVarietyOver
  have : IsRegular X := hX.isRegular
  exact ⟨normalLocus_eq_univ_iff.mp <| Set.eq_univ_of_subset (regularLocus_subset_normalLocus X) <|
    by rw [regularLocus_eq_univ]⟩

/-- Every smooth projective variety over `K` is a normal projective variety over `K`. -/
instance IsSmoothProjectiveVarietyOver.toIsNormalProjectiveVarietyOver (K : Type u)
    {instK : Field K} {instO : X.Over (Spec (@CommRingCat.of K instK.toCommRing))}
    [hX : @IsSmoothProjectiveVarietyOver X K instK instO] :
    @IsNormalProjectiveVarietyOver X K instK instO := by
  let _ := instK; let _ := instO
  have : X.IsSmoothVarietyOver K := hX.toIsSmoothVarietyOver
  have : IsNormalVarietyOver (X := X) K := inferInstance
  have : X.IsProjectiveVarietyOver K := inferInstance; exact ⟨⟩

/-- Every normal projective variety over `K` is a normal quasi-projective variety over `K`. -/
instance IsNormalProjectiveVarietyOver.toIsNormalQuasiProjectiveVarietyOver (K : Type u)
    {instK : Field K} {instO : X.Over (Spec (@CommRingCat.of K instK.toCommRing))}
    [hX : @IsNormalProjectiveVarietyOver X K instK instO] :
    @IsNormalQuasiProjectiveVarietyOver X K instK instO := by
  let _ := instK; let _ := instO
  have : IsNormalVarietyOver (X := X) K := hX.toIsNormalVarietyOver
  have : X.IsProjectiveVarietyOver K := hX.toIsProjectiveVarietyOver
  exact ⟨(inferInstance : X.IsQuasiProjectiveVarietyOver K).exists_isImmersion⟩

section NormalAPI

variable (K : Type u) [Field K]

/-- `X` is a normal variety over `K` iff it is a variety over `K` and a normal scheme. -/
@[grind =] theorem isNormalVarietyOver_iff [X.Over (Spec (.of K))] :
    IsNormalVarietyOver (X := X) K ↔ X.IsVarietyOver K ∧ IsNormalScheme X :=
  ⟨fun h ↦ ⟨h.toIsVarietyOver, h.toIsNormalScheme⟩, fun ⟨_, hN⟩ ↦ ⟨hN⟩⟩

/-- `X` is a normal projective variety over `K` iff it is a normal variety and projective. -/
@[grind =] theorem isNormalProjectiveVarietyOver_iff [X.Over (Spec (.of K))] :
    IsNormalProjectiveVarietyOver (X := X) K ↔
      IsNormalVarietyOver (X := X) K ∧ X.IsProjectiveVarietyOver K :=
  ⟨fun h ↦ ⟨h.toIsNormalVarietyOver, h.toIsProjectiveVarietyOver⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- `X` is a normal quasi-projective variety over `K` iff it is normal and quasi-projective. -/
@[grind =] theorem isNormalQuasiProjectiveVarietyOver_iff [X.Over (Spec (.of K))] :
    IsNormalQuasiProjectiveVarietyOver (X := X) K ↔
      IsNormalVarietyOver (X := X) K ∧ X.IsQuasiProjectiveVarietyOver K :=
  ⟨fun h ↦ ⟨h.toIsNormalVarietyOver, h.toIsQuasiProjectiveVarietyOver⟩,
    fun ⟨_, hQ⟩ ↦ ⟨hQ.exists_isImmersion⟩⟩

/-- Normality of a `K`-variety is invariant under `K`-isomorphism. -/
theorem isNormalVarietyOver_iff_of_iso {X' : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    IsNormalVarietyOver (X := X') K ↔ IsNormalVarietyOver (X := X) K := by
  rw [isNormalVarietyOver_iff, isNormalVarietyOver_iff, isVarietyOver_iff_of_iso K e]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ have := h; IsNormalScheme.of_isOpenImmersion e.inv,
     fun h ↦ have := h; IsNormalScheme.of_isOpenImmersion e.hom⟩

/-- Normal projectivity of a `K`-variety is invariant under `K`-isomorphism. -/
theorem isNormalProjectiveVarietyOver_iff_of_iso {X' : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    IsNormalProjectiveVarietyOver (X := X') K ↔ IsNormalProjectiveVarietyOver (X := X) K := by
  rw [isNormalProjectiveVarietyOver_iff, isNormalProjectiveVarietyOver_iff,
    isNormalVarietyOver_iff_of_iso K e, isProjectiveVarietyOver_iff_of_iso K e]

/-- Normal quasi-projectivity of a `K`-variety is invariant under `K`-isomorphism. -/
theorem isNormalQuasiProjectiveVarietyOver_iff_of_iso {X' : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    IsNormalQuasiProjectiveVarietyOver (X := X') K ↔
      IsNormalQuasiProjectiveVarietyOver (X := X) K := by
  rw [isNormalQuasiProjectiveVarietyOver_iff, isNormalQuasiProjectiveVarietyOver_iff,
    isNormalVarietyOver_iff_of_iso K e, isQuasiProjectiveVarietyOver_iff_of_iso K e]

/-- A nonempty open subscheme of a normal variety over `K` is a normal variety over `K`. -/
theorem IsNormalVarietyOver.of_isOpenImmersion [Scheme.Over X (Spec (.of K))]
    [hX : IsNormalVarietyOver (X := X) K] {U : Scheme.{u}}
    [Scheme.Over U (Spec (.of K))] [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j]
    [Hom.IsOver j (Spec (.of K))] : IsNormalVarietyOver (X := U) K := by
  have : U.IsVarietyOver K := IsVarietyOver.of_isOpenImmersion K j
  have : IsNormalScheme X := hX.toIsNormalScheme
  exact ⟨IsNormalScheme.of_isOpenImmersion j⟩

/-- Every nonempty open subscheme `V : X.Opens` of a normal variety over `K` is normal. -/
instance instIsNormalVarietyOverOpens [X.Over (Spec (.of K))]
    [IsNormalVarietyOver (X := X) K] (V : X.Opens) [Nonempty V] :
    IsNormalVarietyOver (X := V.toScheme) K :=
  IsNormalVarietyOver.of_isOpenImmersion K V.ι

/-- A nonempty open subscheme of a normal quasi-projective variety is normal quasi-projective. -/
theorem IsNormalQuasiProjectiveVarietyOver.of_isOpenImmersion [Scheme.Over X (Spec (.of K))]
    [hX : IsNormalQuasiProjectiveVarietyOver (X := X) K] {U : Scheme.{u}}
    [Scheme.Over U (Spec (.of K))] [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j]
    [Hom.IsOver j (Spec (.of K))] : IsNormalQuasiProjectiveVarietyOver (X := U) K := by
  have : IsNormalVarietyOver (X := U) K := IsNormalVarietyOver.of_isOpenImmersion K j
  exact ⟨(IsQuasiProjectiveVarietyOver.of_isOpenImmersion K j).exists_isImmersion⟩

/-- Every nonempty open subscheme of a normal quasi-projective variety is normal
quasi-projective. -/
instance instIsNormalQuasiProjectiveVarietyOverOpens
    [X.Over (Spec (.of K))] [IsNormalQuasiProjectiveVarietyOver (X := X) K]
    (V : X.Opens) [Nonempty V] :
    IsNormalQuasiProjectiveVarietyOver (X := V.toScheme) K :=
  IsNormalQuasiProjectiveVarietyOver.of_isOpenImmersion K V.ι

/-- `Spec A` is a normal variety over `K` iff `A` is a f.g. integrally closed `K`-domain. -/
theorem isNormalVarietyOver_spec_iff (A : Type u) [CommRing A] [Algebra K A] :
    IsNormalVarietyOver (X := Spec (.of A)) K ↔
      IsDomain A ∧ Algebra.FiniteType K A ∧ IsIntegrallyClosed A := by
  rw [isNormalVarietyOver_iff, isVarietyOver_spec_iff]
  exact ⟨fun ⟨⟨hD, hFT⟩, hN⟩ ↦ ⟨hD, hFT, (isNormalScheme_Spec_iff (.of A)).mp hN⟩,
    fun ⟨hD, hFT, hIC⟩ ↦ ⟨⟨hD, hFT⟩, (isNormalScheme_Spec_iff (.of A)).mpr hIC⟩⟩

/-- `Spec A` is a normal variety over `K` for any f.g. integrally closed `K`-domain `A`. -/
instance instIsNormalVarietyOverSpec (A : Type u) [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] [IsIntegrallyClosed A] : IsNormalVarietyOver (X := Spec (.of A)) K :=
  (isNormalVarietyOver_spec_iff K A).mpr ⟨inferInstance, inferInstance, inferInstance⟩

end NormalAPI

end NormalHierarchy

/-! ### Part 2: Non-Regular Locus, Non-Smooth Locus, and Zariski Tangent Space Criterion -/

section NonRegularLocus

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The non-regular locus (classical singular locus over a perfect field) `X.regularLocusᶜ`. -/
def nonRegularLocus (X : Scheme.{u}) : Set X := X.regularLocusᶜ

/-- Definitional unfolding of `Scheme.nonRegularLocus`. -/
theorem nonRegularLocus_def (X : Scheme.{u}) : nonRegularLocus X = X.regularLocusᶜ := by rfl

/-- `x ∈ nonRegularLocus X` iff the stalk `𝒪_{X,x}` is not a regular local ring. -/
@[simp, grind =] theorem mem_nonRegularLocus_iff {x : X} :
    x ∈ nonRegularLocus X ↔ ¬ IsRegularLocalRing (X.presheaf.stalk x) := by
      simp [nonRegularLocus, Scheme.mem_regularLocus]

/-- Complement of `nonRegularLocus X` is `X.regularLocus`. -/
@[simp, grind =] theorem compl_nonRegularLocus (X : Scheme.{u}) :
    (nonRegularLocus X)ᶜ = X.regularLocus := compl_compl _

/-- Every regular scheme has empty non-regular locus. -/
@[simp] theorem nonRegularLocus_eq_empty_of_isRegular (X : Scheme.{u}) [IsRegular X] :
    nonRegularLocus X = ∅ := by rw [nonRegularLocus_def, regularLocus_eq_univ, Set.compl_univ]

/-- A locally Noetherian scheme is regular iff its non-regular locus is empty. -/
theorem nonRegularLocus_eq_empty_iff [IsLocallyNoetherian X] :
    nonRegularLocus X = ∅ ↔ IsRegular X := by
  rw [nonRegularLocus_def, Set.compl_empty_iff,
    ← TauCeti.AlgebraicGeometry.isRegular_iff_regularLocus_eq_univ]

/-- The generic point of an integral scheme is not in `nonRegularLocus X`. -/
theorem genericPoint_notMem_nonRegularLocus (X : Scheme.{u}) [IsIntegral X] :
    genericPoint X ∉ nonRegularLocus X := fun h ↦ h (genericPoint_mem_regularLocus X)

/-- `nonRegularLocus X` is stable under specialization. -/
theorem stableUnderSpecialization_nonRegularLocus (X : Scheme.{u}) :
    StableUnderSpecialization (nonRegularLocus X) :=
  stableUnderSpecialization_compl_regularLocus X

/-- For `X` locally of finite type over a perfect field `k`, `nonRegularLocus X` is closed. -/
theorem isClosed_nonRegularLocus_of_perfectField {k : Type u} [Field k] [PerfectField k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] : IsClosed (nonRegularLocus X) :=
  (Hom.isOpen_regularLocus_of_perfectField f).isClosed_compl

/-- On a locally Noetherian normal scheme, every non-regular point has coheight at least `2`. -/
theorem two_le_coheight_of_mem_nonRegularLocus [IsLocallyNoetherian X] [IsNormalScheme X]
    {x : X} (hx : x ∈ nonRegularLocus X) : 2 ≤ Order.coheight x :=
  two_le_coheight_of_notMem_regularLocus hx

/-- A normal variety of dimension at most `1` over a field `K` has empty non-regular locus. -/
theorem nonRegularLocus_eq_empty_of_normalVariety_dim_le_one (K : Type u) [Field K]
    [X.Over (Spec (.of K))] [hX : IsNormalVarietyOver (X := X) K]
    (hdim : have : IsIntegral X := hX.toIsIntegral; X.varietyDim K ≤ 1) :
    nonRegularLocus X = ∅ := by
  have : IsIntegral X := hX.toIsIntegral
  have : IsLocallyNoetherian X := hX.toIsVarietyOver.isNoetherian.toIsLocallyNoetherian
  have : IsNormalScheme X := hX.toIsNormalScheme
  ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
  exact absurd ((two_le_coheight_of_mem_nonRegularLocus hx).trans
    ((coheight_le_varietyDim K x).trans (Nat.cast_le.mpr hdim))) (by decide)

/-- Every normal variety of dimension at most `1` over a field `K` is regular. -/
theorem isRegular_of_normalVariety_dim_le_one (K : Type u) [Field K] [X.Over (Spec (.of K))]
    [hX : IsNormalVarietyOver (X := X) K]
    (hdim : have : IsIntegral X := hX.toIsIntegral; X.varietyDim K ≤ 1) : IsRegular X := by
  have : IsLocallyNoetherian X := hX.toIsVarietyOver.isNoetherian.toIsLocallyNoetherian
  exact nonRegularLocus_eq_empty_iff.mp
    (nonRegularLocus_eq_empty_of_normalVariety_dim_le_one K hdim)

/-- At any point with Noetherian stalk, `Order.coheight x ≤ finrank (ZariskiTangentSpace X x)`. -/
theorem coheight_le_finrank_zariskiTangentSpace (x : X)
    [IsNoetherianRing (X.presheaf.stalk x)] :
    Order.coheight x ≤ (Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk x))
      (ZariskiTangentSpace X x) : ℕ∞) := by
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal (X.presheaf.stalk x)
  rw [ringKrullDim_stalk_eq_coheight,
    IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
    ← Subspace.dual_finrank_eq] at h1
  exact WithBot.coe_le_coe.mp h1

section ZariskiTangentCriterion

variable (K : Type u) [Field K] [X.Over (Spec (.of K))] [IsIntegral X]
  [LocallyOfFiniteType (X ↘ Spec (.of K))]

/-- At any closed point `x`, `X.varietyDim K ≤ finrank (ZariskiTangentSpace X x)`. -/
theorem varietyDim_le_finrank_zariskiTangentSpace_of_isClosed {x : X}
    (hx : IsClosed ({x} : Set X)) :
    X.varietyDim K ≤ Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk x))
      (ZariskiTangentSpace X x) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have h := coheight_le_finrank_zariskiTangentSpace x
  rw [coheight_eq_varietyDim_of_isClosed K hx] at h; exact Nat.cast_le.mp h

/-- **Zariski tangent space regularity criterion:** a closed point `x` is regular iff its Zariski
tangent space dimension equals `X.varietyDim K`. -/
theorem notMem_nonRegularLocus_iff_finrank_zariskiTangentSpace_eq_varietyDim {x : X}
    (hx : IsClosed ({x} : Set X)) :
    x ∉ nonRegularLocus X ↔
      Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk x))
        (ZariskiTangentSpace X x) = X.varietyDim K := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  rw [mem_nonRegularLocus_iff, not_not,
    isRegularLocalRing_stalk_iff_finrank_zariskiTangentSpace_eq_coheight,
    coheight_eq_varietyDim_of_isClosed K hx, Nat.cast_inj]

/-- A closed point `x` lies in `nonRegularLocus X` iff its Zariski tangent space dimension
strictly exceeds `X.varietyDim K`. -/
theorem mem_nonRegularLocus_iff_varietyDim_lt_finrank_zariskiTangentSpace {x : X}
    (hx : IsClosed ({x} : Set X)) :
    x ∈ nonRegularLocus X ↔
      X.varietyDim K < Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk x))
        (ZariskiTangentSpace X x) := by
  have hle := varietyDim_le_finrank_zariskiTangentSpace_of_isClosed K hx
  rw [← not_iff_not, not_lt]
  exact (notMem_nonRegularLocus_iff_finrank_zariskiTangentSpace_eq_varietyDim K hx).trans
    ⟨le_of_eq, fun h ↦ le_antisymm h hle⟩

end ZariskiTangentCriterion

end NonRegularLocus

namespace Hom

variable {X S : Scheme.{u}}

/-- The non-smooth locus of a morphism `f : X ⟶ S` locally of finite presentation. -/
def nonSmoothLocus (f : X ⟶ S) [LocallyOfFinitePresentation f] : Set X := (f.smoothLocus : Set X)ᶜ

/-- Definitional unfolding of `Scheme.Hom.nonSmoothLocus`. -/
theorem nonSmoothLocus_def (f : X ⟶ S) [LocallyOfFinitePresentation f] :
    nonSmoothLocus f = (f.smoothLocus : Set X)ᶜ := by rfl

/-- Membership in `nonSmoothLocus f` is non-membership in `f.smoothLocus`. -/
@[simp, grind =] theorem mem_nonSmoothLocus_iff (f : X ⟶ S) [LocallyOfFinitePresentation f]
    {x : X} : x ∈ nonSmoothLocus f ↔ x ∉ f.smoothLocus := Iff.rfl

/-- The non-smooth locus of a morphism locally of finite presentation is closed. -/
theorem isClosed_nonSmoothLocus (f : X ⟶ S) [LocallyOfFinitePresentation f] :
    IsClosed (nonSmoothLocus f) := f.smoothLocus.isOpen.isClosed_compl

/-- Over a regular base `S`, `nonRegularLocus X ⊆ nonSmoothLocus f`. -/
theorem nonRegularLocus_subset_nonSmoothLocus (f : X ⟶ S) [LocallyOfFinitePresentation f]
    [TauCeti.AlgebraicGeometry.IsRegular S] : nonRegularLocus X ⊆ nonSmoothLocus f :=
  Set.compl_subset_compl.mpr f.smoothLocus_subset_regularLocus

/-- Over a perfect field `k`, `nonRegularLocus X = nonSmoothLocus f`. -/
theorem nonRegularLocus_eq_nonSmoothLocus_of_perfectField {k : Type u} [Field k] [PerfectField k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation f] :
    nonRegularLocus X = nonSmoothLocus f := by
  rw [nonRegularLocus_def, nonSmoothLocus_def, f.smoothLocus_eq_regularLocus_of_perfectField]

/-- A morphism locally of finite presentation is smooth iff its non-smooth locus is empty. -/
theorem nonSmoothLocus_eq_empty_iff_smooth (f : X ⟶ S) [LocallyOfFinitePresentation f] :
    nonSmoothLocus f = ∅ ↔ Smooth f := by
  rw [nonSmoothLocus_def, Set.compl_empty_iff, ← Opens.coe_top, SetLike.coe_set_eq,
    f.smoothLocus_eq_top_iff]

end Hom

end PaperLib.AlgebraicGeometry.Scheme

/-! ### Part 3: Algebraic First Jet Modules and First Jet Sheaves -/

namespace PaperLib.AlgebraicGeometry.JetBundle

open _root_.AlgebraicGeometry (Scheme)

/-! #### 3A. Ring-Theoretic First Principal Parts and First Jet Modules -/

section DerivationJet

variable {A : Type u} [CommRing A] {Ω : Type v} [AddCommGroup Ω] [Module A Ω]

/-- Twisted first jet module `DerivationJet d hd_add hd_mul M` of pairs `(m, η) ∈ M × (Ω ⊗[A] M)`
with `a • (m, η) = (a • m, a • η - d a ⊗ₜ m)`. -/
@[ext]
structure DerivationJet (d : A → Ω) (hd_add : ∀ a b : A, d (a + b) = d a + d b)
    (hd_mul : ∀ a b : A, d (a * b) = a • d b + b • d a)
    (M : Type w) [AddCommGroup M] [Module A M] where
  /-- The 0-jet (value) component in `M`. -/
  fst : M
  /-- The 1-jet (differential) component in `Ω ⊗[A] M`. -/
  snd : TensorProduct A Ω M

namespace DerivationJet

variable {d : A → Ω} {hd_add : ∀ a b : A, d (a + b) = d a + d b}
variable {hd_mul : ∀ a b : A, d (a * b) = a • d b + b • d a}
variable {M : Type w} [AddCommGroup M] [Module A M]

/-- Additive group structure on `DerivationJet` transported from `M × (Ω ⊗[A] M)`. -/
instance instAddCommGroup : AddCommGroup (DerivationJet d hd_add hd_mul M) :=
  (Equiv.mk (fun x : DerivationJet d hd_add hd_mul M ↦ (x.fst, x.snd))
    (fun p ↦ ⟨p.1, p.2⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)).addCommGroup

/-- `fst` of `0`. -/
@[simp, grind =] lemma zero_fst : (0 : DerivationJet d hd_add hd_mul M).fst = 0 := by rfl

/-- `snd` of `0`. -/
@[simp, grind =] lemma zero_snd : (0 : DerivationJet d hd_add hd_mul M).snd = 0 := by rfl

/-- `fst` of a sum. -/
@[simp, grind =] lemma add_fst (x y : DerivationJet d hd_add hd_mul M) :
    (x + y).fst = x.fst + y.fst := by rfl

/-- `snd` of a sum. -/
@[simp, grind =] lemma add_snd (x y : DerivationJet d hd_add hd_mul M) :
    (x + y).snd = x.snd + y.snd := by rfl

/-- `fst` of negation. -/
@[simp, grind =] lemma neg_fst (x : DerivationJet d hd_add hd_mul M) : (-x).fst = -x.fst := by rfl

/-- `snd` of negation. -/
@[simp, grind =] lemma neg_snd (x : DerivationJet d hd_add hd_mul M) : (-x).snd = -x.snd := by rfl

/-- `fst` of a difference. -/
@[simp, grind =] lemma sub_fst (x y : DerivationJet d hd_add hd_mul M) :
    (x - y).fst = x.fst - y.fst := by rfl

/-- `snd` of a difference. -/
@[simp, grind =] lemma sub_snd (x y : DerivationJet d hd_add hd_mul M) :
    (x - y).snd = x.snd - y.snd := by rfl

/-- Twisted `A`-module structure: `a • (m, η) = (a • m, a • η - d a ⊗ₜ m)`. -/
instance instModule : Module A (DerivationJet d hd_add hd_mul M) where
  smul a x := ⟨a • x.fst, a • x.snd - d a ⊗ₜ[A] x.fst⟩
  one_smul x := by
    have hd1 : d 1 = 0 := by
      have h := hd_mul 1 1; rw [mul_one, one_smul] at h; exact right_eq_add.mp h
    ext; · exact one_smul A x.fst
    · change (1 : A) • x.snd - d 1 ⊗ₜ[A] x.fst = x.snd
      rw [one_smul, hd1, TensorProduct.zero_tmul, sub_zero]
  mul_smul a b x := by
    ext; · exact mul_smul a b x.fst
    · change (a * b) • x.snd - d (a * b) ⊗ₜ[A] x.fst =
        a • (b • x.snd - d b ⊗ₜ[A] x.fst) - d a ⊗ₜ[A] (b • x.fst)
      rw [hd_mul a b, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', TensorProduct.smul_tmul,
        mul_smul, smul_sub]; abel
  smul_zero a := by
    ext; · exact smul_zero a
    · change a • (0 : TensorProduct A Ω M) - d a ⊗ₜ[A] (0 : M) = 0; simp
  smul_add a x y := by
    ext; · exact smul_add a x.fst y.fst
    · change a • (x.snd + y.snd) - d a ⊗ₜ[A] (x.fst + y.fst) =
        (a • x.snd - d a ⊗ₜ[A] x.fst) + (a • y.snd - d a ⊗ₜ[A] y.fst)
      rw [smul_add, TensorProduct.tmul_add]; abel
  add_smul a b x := by
    ext; · exact add_smul a b x.fst
    · change (a + b) • x.snd - d (a + b) ⊗ₜ[A] x.fst =
        (a • x.snd - d a ⊗ₜ[A] x.fst) + (b • x.snd - d b ⊗ₜ[A] x.fst)
      rw [add_smul, hd_add a b, TensorProduct.add_tmul]; abel
  zero_smul x := by
    have hd0 : d 0 = 0 := by have h := hd_add 0 0; rw [add_zero] at h; exact right_eq_add.mp h
    ext; · exact zero_smul A x.fst
    · change (0 : A) • x.snd - d 0 ⊗ₜ[A] x.fst = 0
      rw [zero_smul, hd0, TensorProduct.zero_tmul, sub_zero]

/-- `fst` of scalar multiplication. -/
@[simp, grind =] lemma smul_fst (a : A) (x : DerivationJet d hd_add hd_mul M) :
    (a • x).fst = a • x.fst := by rfl

/-- `snd` of scalar multiplication. -/
@[simp, grind =] lemma smul_snd (a : A) (x : DerivationJet d hd_add hd_mul M) :
    (a • x).snd = a • x.snd - d a ⊗ₜ[A] x.fst := by rfl

/-- Semilinear tensor map induced by `ρ`-semilinear maps `θ : Ω → Ω'` and `ψ : M → M'`. -/
noncomputable def semilinearTensorMap {B : Type u'} [CommRing B]
    {Ω' : Type v'} [AddCommGroup Ω'] [Module B Ω']
    {M' : Type w'} [AddCommGroup M'] [Module B M']
    (ρ : A →+* B) (θ : Ω →ₛₗ[ρ] Ω') (ψ : M →ₛₗ[ρ] M') :
    TensorProduct A Ω M →ₛₗ[ρ] TensorProduct B Ω' M' := by
  let _ : Module A (TensorProduct B Ω' M') := Module.compHom (TensorProduct B Ω' M') ρ
  let f := TensorProduct.lift (LinearMap.mk₂ A (fun ω m ↦ θ ω ⊗ₜ[B] ψ m)
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ by rw [map_smulₛₗ]; rfl)
    (fun _ _ _ ↦ by rw [map_add, TensorProduct.tmul_add])
    (fun a ω m ↦ by change θ ω ⊗ₜ[B] ψ (a • m) = ρ a • (θ ω ⊗ₜ[B] ψ m)
                    rw [map_smulₛₗ, TensorProduct.tmul_smul]))
  exact { toFun := f, map_add' := f.map_add', map_smul' := f.map_smul' }

/-- Action of `semilinearTensorMap` on a pure tensor. -/
@[simp, grind =] lemma semilinearTensorMap_tmul {B : Type u'} [CommRing B]
    {Ω' : Type v'} [AddCommGroup Ω'] [Module B Ω']
    {M' : Type w'} [AddCommGroup M'] [Module B M']
    (ρ : A →+* B) (θ : Ω →ₛₗ[ρ] Ω') (ψ : M →ₛₗ[ρ] M') (ω : Ω) (m : M) :
    semilinearTensorMap ρ θ ψ (ω ⊗ₜ[A] m) = θ ω ⊗ₜ[B] ψ m := by rfl

/-- Semilinear functoriality of `DerivationJet` along compatible maps. -/
noncomputable def semilinearMap {B : Type u'} [CommRing B]
    {Ω' : Type v'} [AddCommGroup Ω'] [Module B Ω']
    {d' : B → Ω'} {hd'_add : ∀ a b : B, d' (a + b) = d' a + d' b}
    {hd'_mul : ∀ a b : B, d' (a * b) = a • d' b + b • d' a}
    {M' : Type w'} [AddCommGroup M'] [Module B M']
    (ρ : A →+* B) (θ : Ω →ₛₗ[ρ] Ω') (ψ : M →ₛₗ[ρ] M') (hcomm : ∀ a : A, θ (d a) = d' (ρ a)) :
    DerivationJet d hd_add hd_mul M →ₛₗ[ρ] DerivationJet d' hd'_add hd'_mul M' where
  toFun x := ⟨ψ x.fst, semilinearTensorMap ρ θ ψ x.snd⟩
  map_add' _ _ := by ext <;> simp
  map_smul' a x := by
    ext; · exact map_smulₛₗ ψ a x.fst
    · change semilinearTensorMap ρ θ ψ (a • x.snd - d a ⊗ₜ[A] x.fst) =
        ρ a • semilinearTensorMap ρ θ ψ x.snd - d' (ρ a) ⊗ₜ[B] ψ x.fst
      rw [map_sub, map_smulₛₗ, semilinearTensorMap_tmul, hcomm a]

/-- `A`-linear functoriality of `DerivationJet` in the module `M`. -/
noncomputable def mapLinear {N : Type w'} [AddCommGroup N] [Module A N] (φ : M →ₗ[A] N) :
    DerivationJet d hd_add hd_mul M →ₗ[A] DerivationJet d hd_add hd_mul N :=
  semilinearMap (RingHom.id A) LinearMap.id φ (fun _ ↦ rfl)

/-- For `M = A`, `DerivationJet d hd_add hd_mul A ≃ₗ[A] A × Ω`, `(a, η) ↦ (a, d a + rid η)`. -/
noncomputable def selfEquiv : DerivationJet d hd_add hd_mul A ≃ₗ[A] A × Ω where
  toFun x := (x.fst, d x.fst + TensorProduct.rid A Ω x.snd)
  invFun p := ⟨p.1, (p.2 - d p.1) ⊗ₜ[A] (1 : A)⟩
  map_add' _ _ := by
    ext; · rfl
    · simp only [add_fst, add_snd, hd_add, map_add, Prod.snd_add]; abel
  map_smul' a x := by
    ext; · rfl
    · change d (a * x.fst) + TensorProduct.rid A Ω (a • x.snd - d a ⊗ₜ[A] x.fst) =
        a • (d x.fst + TensorProduct.rid A Ω x.snd)
      rw [hd_mul a x.fst, map_sub, map_smul, TensorProduct.rid_tmul, smul_add]; abel
  left_inv x := by
    ext; · rfl
    · change (d x.fst + TensorProduct.rid A Ω x.snd - d x.fst) ⊗ₜ[A] (1 : A) = x.snd
      rw [add_sub_cancel_left]; exact (TensorProduct.rid A Ω).symm_apply_apply x.snd
  right_inv p := by
    ext; · rfl
    · change d p.1 + TensorProduct.rid A Ω ((p.2 - d p.1) ⊗ₜ[A] (1 : A)) = p.2
      rw [TensorProduct.rid_tmul, one_smul, add_sub_cancel]

end DerivationJet

end DerivationJet

section FirstJetModule

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

section PrincipalPartsRing

variable [Module Aᵐᵒᵖ Ω[A⁄R]] [IsCentralScalar A Ω[A⁄R]]

/-- Right structure ring homomorphism `d₁ : A →+* TrivSqZeroExt A Ω[A⁄R]`, `a ↦ (a, d a)`. -/
noncomputable def jetRightHom : A →+* TrivSqZeroExt A Ω[A⁄R] where
  toFun a := TrivSqZeroExt.inl a + TrivSqZeroExt.inr (KaehlerDifferential.D R A a)
  map_one' := by simp
  map_mul' a b := by apply TrivSqZeroExt.ext <;> [simp; simp [TrivSqZeroExt.snd_mul, add_comm]]
  map_zero' := by simp
  map_add' a b := by apply TrivSqZeroExt.ext <;> simp

/-- Explicit formula for `jetRightHom R A`. -/
theorem jetRightHom_apply (a : A) :
    jetRightHom R A a =
      TrivSqZeroExt.inl a + TrivSqZeroExt.inr (KaehlerDifferential.D R A a) := by rfl

/-- `fst` of `jetRightHom R A a`. -/
@[simp, grind =] lemma jetRightHom_fst (a : A) : (jetRightHom R A a).fst = a := by
  simp [jetRightHom_apply]

/-- `snd` of `jetRightHom R A a`. -/
@[simp, grind =] lemma jetRightHom_snd (a : A) :
    (jetRightHom R A a).snd = KaehlerDifferential.D R A a := by simp [jetRightHom_apply]

/-- Right structure `R`-algebra homomorphism `d₁ : A →ₐ[R] TrivSqZeroExt A Ω[A⁄R]`. -/
noncomputable def jetRightAlgHom [IsScalarTower R Aᵐᵒᵖ Ω[A⁄R]] :
    A →ₐ[R] TrivSqZeroExt A Ω[A⁄R] :=
  { jetRightHom R A with
    commutes' r := by apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl'] }

/-- Explicit formula for `jetRightAlgHom R A`. -/
theorem jetRightAlgHom_apply [IsScalarTower R Aᵐᵒᵖ Ω[A⁄R]] (a : A) :
    jetRightAlgHom R A a =
      TrivSqZeroExt.inl a + TrivSqZeroExt.inr (KaehlerDifferential.D R A a) := by rfl

end PrincipalPartsRing

variable (M : Type w) [AddCommGroup M] [Module A M]

/-- Algebraic first jet module `J¹_{A/R}(M) ≃ₗ[A] (TrivSqZeroExt A Ω[A⁄R]) ⊗_{A, d₁} M`. -/
abbrev firstJetModule : Type (max v w) :=
  DerivationJet (fun a : A ↦ KaehlerDifferential.D R A a)
    (fun a b ↦ map_add (KaehlerDifferential.D R A) a b)
    (fun a b ↦ (KaehlerDifferential.D R A).leibniz a b) M

/-- Canonical `d₁`-balanced bilinear pairing `P¹_{A/R} × M → J¹_{A/R}(M)`. -/
noncomputable def firstJetPair (p : TrivSqZeroExt A Ω[A⁄R]) (m : M) : firstJetModule R A M :=
  ⟨p.fst • m, p.snd ⊗ₜ[A] m - KaehlerDifferential.D R A p.fst ⊗ₜ[A] m⟩

/-- Right `d₁`-balancing of `firstJetPair`. -/
@[simp, grind =] lemma firstJetPair_mul_jetRightHom [Module Aᵐᵒᵖ Ω[A⁄R]] [IsCentralScalar A Ω[A⁄R]]
    (p : TrivSqZeroExt A Ω[A⁄R]) (b : A) (m : M) :
    firstJetPair R A M (p * jetRightHom R A b) m = firstJetPair R A M p (b • m) := by
  ext; · simp [firstJetPair, mul_smul]
  · simp only [firstJetPair, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, jetRightHom_fst,
      jetRightHom_snd, op_smul_eq_smul, Derivation.leibniz, TensorProduct.add_tmul,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']; abel

/-- Left `inl`-linearity of `firstJetPair`. -/
@[simp, grind =] lemma firstJetPair_inl_mul [Module Aᵐᵒᵖ Ω[A⁄R]]
    (a : A) (p : TrivSqZeroExt A Ω[A⁄R]) (m : M) :
    firstJetPair R A M (TrivSqZeroExt.inl a * p) m = a • firstJetPair R A M p m := by
  ext; · simp [firstJetPair, mul_smul]
  · simp only [firstJetPair, DerivationJet.smul_snd, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero, add_zero, Derivation.leibniz,
      TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_sub]; abel

/-- Universal 1-jet additive map `j¹ : M →+ J¹_{A/R}(M)`, `m ↦ (m, 0)`. -/
noncomputable def jetMapAdd : M →+ firstJetModule R A M where
  toFun m := ⟨m, 0⟩; map_zero' := rfl; map_add' _ _ := by ext <;> simp

/-- Universal 1-jet `R`-linear map `j¹ : M →ₗ[R] RestrictScalars R A (J¹_{A/R}(M))`. -/
noncomputable def jetMap [Module R M] [IsScalarTower R A M] :
    M →ₗ[R] RestrictScalars R A (firstJetModule R A M) where
  toFun m := (RestrictScalars.addEquiv R A (firstJetModule R A M)).symm (jetMapAdd R A M m)
  map_add' m₁ m₂ := map_add (jetMapAdd R A M) m₁ m₂
  map_smul' r m := by
    change (⟨r • m, 0⟩ : firstJetModule R A M) = algebraMap R A r • ⟨m, 0⟩
    ext; · exact (algebraMap_smul A r m).symm
    · change (0 : TensorProduct A Ω[A⁄R] M) =
        algebraMap R A r • (0 : TensorProduct A Ω[A⁄R] M) -
          KaehlerDifferential.D R A (algebraMap R A r) ⊗ₜ[A] m; simp

/-- Canonical `A`-linear projection `π : J¹_{A/R}(M) →ₗ[A] M`. -/
noncomputable def jetProj : firstJetModule R A M →ₗ[A] M where
  toFun x := x.fst; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Canonical `A`-linear inclusion `ι : Ω[A⁄R] ⊗[A] M →ₗ[A] J¹_{A/R}(M)`. -/
noncomputable def jetIncl : TensorProduct A Ω[A⁄R] M →ₗ[A] firstJetModule R A M where
  toFun η := ⟨0, η⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- `fst` of `jetMapAdd`. -/
@[simp, grind =] lemma jetMapAdd_fst (m : M) : (jetMapAdd R A M m).fst = m := by rfl

/-- `snd` of `jetMapAdd`. -/
@[simp, grind =] lemma jetMapAdd_snd (m : M) : (jetMapAdd R A M m).snd = 0 := by rfl

/-- Evaluation of `jetProj`. -/
@[simp, grind =] lemma jetProj_apply (x : firstJetModule R A M) : jetProj R A M x = x.fst := by rfl

/-- `fst` of `jetIncl`. -/
@[simp, grind =] lemma jetIncl_fst (η : TensorProduct A Ω[A⁄R] M) :
    (jetIncl R A M η).fst = 0 := by rfl

/-- `snd` of `jetIncl`. -/
@[simp, grind =] lemma jetIncl_snd (η : TensorProduct A Ω[A⁄R] M) :
    (jetIncl R A M η).snd = η := by rfl

/-- `jetProj` splits `jetMapAdd`. -/
@[grind =] lemma jetProj_jetMapAdd (m : M) : jetProj R A M (jetMapAdd R A M m) = m := by rfl

/-- `jetProj` vanishes on `jetIncl`. -/
@[grind =] lemma jetProj_jetIncl (η : TensorProduct A Ω[A⁄R] M) :
    jetProj R A M (jetIncl R A M η) = 0 := by rfl

/-- `jetProj ∘ jetIncl = 0`. -/
@[simp, grind =] lemma jetProj_comp_jetIncl : (jetProj R A M).comp (jetIncl R A M) = 0 := by
  ext ω m; rfl

/-- `jetProj` is surjective for every `A`-module `M`. -/
theorem jetProj_surjective : Function.Surjective (jetProj R A M) :=
  fun m ↦ ⟨jetMapAdd R A M m, rfl⟩

/-- `jetIncl` is injective for every `A`-module `M`. -/
theorem jetIncl_injective : Function.Injective (jetIncl R A M) :=
  fun _ _ h ↦ congrArg DerivationJet.snd h

/-- Exactness of `0 → Ω[A⁄R] ⊗[A] M → J¹_{A/R}(M) → M → 0`. -/
theorem ker_jetProj_eq_range_jetIncl :
    LinearMap.ker (jetProj R A M) = LinearMap.range (jetIncl R A M) := by
  ext x; exact ⟨fun hx ↦ ⟨x.snd, DerivationJet.ext hx.symm rfl⟩, fun ⟨_, h⟩ ↦ h ▸ rfl⟩

/-- **Leibniz rule:** `j¹(a • m) = a • j¹(m) + ι(d a ⊗ₜ m)`. -/
theorem jetMapAdd_smul (a : A) (m : M) :
    jetMapAdd R A M (a • m) =
      a • jetMapAdd R A M m + jetIncl R A M (KaehlerDifferential.D R A a ⊗ₜ[A] m) := by
  ext <;> simp

/-- For `M = A`, `firstJetModule R A A ≃ₗ[A] A × Ω[A⁄R]`. -/
noncomputable def firstJetModuleSelfEquiv : firstJetModule R A A ≃ₗ[A] A × Ω[A⁄R] :=
  DerivationJet.selfEquiv

/-- Under `firstJetModuleSelfEquiv`, `j¹(a)` corresponds to `(a, d a)`. -/
@[simp, grind =] lemma firstJetModuleSelfEquiv_jetMapAdd (a : A) :
    firstJetModuleSelfEquiv R A (jetMapAdd R A A a) = (a, KaehlerDifferential.D R A a) := by
  ext <;> simp [firstJetModuleSelfEquiv, DerivationJet.selfEquiv]

/-- **Universal property of the first jet module:** `A`-linear maps `J¹_{A/R}(M) →ₗ[A] N`
correspond `R`-linearly to order-1 differential operators `TauCeti.differentialOperators`. -/
noncomputable def firstJetHomEquivDifferentialOperators (N : Type*) [AddCommGroup N] [Module A N]
    [Module R M] [IsScalarTower R A M] [Module R N] [IsScalarTower R A N] :
    (firstJetModule R A M →ₗ[A] N) ≃ₗ[R] TauCeti.differentialOperators R A M N 1 := by
  let fwd : (firstJetModule R A M →ₗ[A] N) →ₗ[R] (M →ₗ[R] N) :=
    { toFun F :=
        { toFun m := F (jetMapAdd R A M m), map_add' _ _ := by rw [map_add, map_add]
          map_smul' r m := by
            have h := jetMapAdd_smul R A M (algebraMap R A r) m
            simp only [algebraMap_smul, Derivation.map_algebraMap, TensorProduct.zero_tmul,
              map_zero, add_zero] at h
            rw [h, map_smul, algebraMap_smul]; rfl }
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
  have hfwd_mem : ∀ F, fwd F ∈ TauCeti.differentialOperators R A M N 1 := fun F ↦ by
    rw [TauCeti.mem_differentialOperators_succ_iff]; intro a
    rw [TauCeti.mem_differentialOperators_zero_iff]; intro b m
    simp only [TauCeti.smulCommutator_apply_apply]
    change F (jetMapAdd R A M (a • (b • m))) - a • F (jetMapAdd R A M (b • m)) =
      b • (F (jetMapAdd R A M (a • m)) - a • F (jetMapAdd R A M m))
    rw [jetMapAdd_smul R A M a (b • m), jetMapAdd_smul R A M a m, map_add, map_add, F.map_smul,
      F.map_smul, add_sub_cancel_left, add_sub_cancel_left, TensorProduct.tmul_smul, map_smul,
      map_smul]
  let bwd (D : TauCeti.differentialOperators R A M N 1) : firstJetModule R A M →ₗ[A] N := by
    let δ (m : M) : Derivation R A N :=
      { toFun a := TauCeti.smulCommutator R a (D : M →ₗ[R] N) m
        map_add' _ _ := by rw [TauCeti.smulCommutator_add]; rfl
        map_smul' _ _ := by rw [TauCeti.smulCommutator_smul]; rfl
        map_one_eq_zero' := by
          change TauCeti.smulCommutator R (1 : A) (D : M →ₗ[R] N) m = 0
          rw [TauCeti.smulCommutator_one]; rfl
        leibniz' a b := by
          have h0 := TauCeti.smulCommutator_eq_zero_of_mem_differentialOperators_zero
            (TauCeti.smulCommutator_mem_differentialOperators D.property a) b
          have hm := TauCeti.smulCommutator_mul a b (D : M →ₗ[R] N)
          rw [h0, add_zero] at hm; exact LinearMap.congr_fun hm m }
    let σ : TensorProduct A Ω[A⁄R] M →ₗ[A] N := TensorProduct.lift (LinearMap.mk₂ A
      (fun ω m ↦ (δ m).liftKaehlerDifferential ω)
      (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)
      (fun ω m₁ m₂ ↦ LinearMap.congr_fun (Derivation.liftKaehlerDifferential_unique
        (δ (m₁ + m₂)).liftKaehlerDifferential
        ((δ m₁).liftKaehlerDifferential + (δ m₂).liftKaehlerDifferential)
        (Derivation.ext fun a ↦ by simp [δ, LinearMap.compDer, map_add]; abel)) ω)
      (fun b ω m ↦ LinearMap.congr_fun (Derivation.liftKaehlerDifferential_unique
        (δ (b • m)).liftKaehlerDifferential (b • (δ m).liftKaehlerDifferential)
        (Derivation.ext fun a ↦ by
          simpa [δ, LinearMap.compDer] using (TauCeti.mem_differentialOperators_zero_iff.mp
            (TauCeti.smulCommutator_mem_differentialOperators D.property a)) b m)) ω))
    exact
      { toFun x := (D : M →ₗ[R] N) x.fst + σ x.snd
        map_add' _ _ := by simp only [DerivationJet.add_fst, DerivationJet.add_snd, map_add]; abel
        map_smul' a x := by
          simp only [DerivationJet.smul_fst, DerivationJet.smul_snd, map_sub, map_smul,
            RingHom.id_apply]
          have hσ : σ (KaehlerDifferential.D R A a ⊗ₜ[A] x.fst) =
              (D : M →ₗ[R] N) (a • x.fst) - a • (D : M →ₗ[R] N) x.fst :=
            (Derivation.liftKaehlerDifferential_comp_D (δ x.fst) a).trans
              (TauCeti.smulCommutator_apply_apply a (D : M →ₗ[R] N) x.fst)
          rw [hσ, smul_add]; abel }
  refine
    { toFun F := ⟨fwd F, hfwd_mem F⟩, invFun := bwd
      map_add' F G := Subtype.ext (map_add fwd F G), map_smul' r F := Subtype.ext (map_smul fwd r F)
      left_inv F := by
        ext x
        have hx : x = jetMapAdd R A M x.fst + jetIncl R A M x.snd := by ext <;> simp
        have h2 : ∀ t, (bwd ⟨fwd F, hfwd_mem F⟩) (jetIncl R A M t) = F (jetIncl R A M t) :=
          fun t ↦ TensorProduct.inductionOn t (fun ω m ↦ LinearMap.congr_fun
            (Derivation.liftKaehlerDifferential_unique
              (((bwd ⟨fwd F, hfwd_mem F⟩).comp (jetIncl R A M)).comp
                ((TensorProduct.mk A Ω[A⁄R] M).flip m))
              ((F.comp (jetIncl R A M)).comp ((TensorProduct.mk A Ω[A⁄R] M).flip m))
              (Derivation.ext fun a ↦ by
                change (fwd F) 0 + (Derivation.liftKaehlerDifferential _)
                    (KaehlerDifferential.D R A a) =
                  F (jetIncl R A M (KaehlerDifferential.D R A a ⊗ₜ[A] m))
                rw [map_zero, zero_add, Derivation.liftKaehlerDifferential_comp_D]
                have hF : F (jetIncl R A M (KaehlerDifferential.D R A a ⊗ₜ[A] m)) =
                    F (jetMapAdd R A M (a • m)) - a • F (jetMapAdd R A M m) := by
                  rw [jetMapAdd_smul R A M a m, map_add, F.map_smul, add_sub_cancel_left]
                exact (TauCeti.smulCommutator_apply_apply a (fwd F) m).trans hF.symm)) ω)
            (fun _ _ h₁ h₂ ↦ by simp only [map_add]; rw [h₁, h₂])
        have hsplit : (bwd ⟨fwd F, hfwd_mem F⟩) x =
            (bwd ⟨fwd F, hfwd_mem F⟩) (jetMapAdd R A M x.fst) +
              (bwd ⟨fwd F, hfwd_mem F⟩) (jetIncl R A M x.snd) := by
          conv_lhs => rw [hx]
          exact map_add _ _ _
        conv_rhs => rw [hx, map_add]
        rw [hsplit, h2 x.snd]; congr 1
        change (fwd F) x.fst + _ = _; simp only [jetMapAdd_snd, map_zero, add_zero]; rfl
      right_inv D := by
        ext m; change (D : M →ₗ[R] N) m + _ = (D : M →ₗ[R] N) m
        simp only [jetMapAdd_snd, map_zero, add_zero] }

end FirstJetModule

/-! #### 3B. Scheme-Theoretic First Jet Sheaf `J¹_{X/S}(L)` -/

section FirstJetSheaf

open TauCeti.AlgebraicGeometry TauCeti.SheafOfModules

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Sections of the first jet presheaf of `L` along `f` over an open `U : X.Opens`. -/
abbrev sectionJet (L : X.Modules) (U : X.Opens) : Type u :=
  DerivationJet (fun a ↦ f.universalDerivation.d (U := U) a)
    (fun a b ↦ map_add _ a b) (fun a b ↦ f.universalDerivation.d_mul a b) Γ(L, U)

private lemma semilinearTensorMap_id_eq {A : Type u} [CommRing A] {Ω : Type v} [AddCommGroup Ω]
    [Module A Ω] {M : Type w} [AddCommGroup M] [Module A M] (ρ : A →+* A) (θ : Ω →ₛₗ[ρ] Ω)
    (ψ : M →ₛₗ[ρ] M) (hθ : ∀ ω, θ ω = ω) (hψ : ∀ m, ψ m = m) (t : TensorProduct A Ω M) :
    DerivationJet.semilinearTensorMap ρ θ ψ t = t :=
  TensorProduct.inductionOn t (fun ω m ↦ by simp [hθ, hψ]) (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂])

private lemma semilinearTensorMap_comp_eq {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {Ω : Type v} [AddCommGroup Ω] [Module A Ω] {Ω' : Type v} [AddCommGroup Ω'] [Module B Ω']
    {Ω'' : Type v} [AddCommGroup Ω''] [Module C Ω''] {M : Type w} [AddCommGroup M] [Module A M]
    {M' : Type w} [AddCommGroup M'] [Module B M'] {M'' : Type w} [AddCommGroup M''] [Module C M'']
    (ρ₁ : A →+* B) (ρ₂ : B →+* C) (ρ₁₂ : A →+* C) (θ₁ : Ω →ₛₗ[ρ₁] Ω') (θ₂ : Ω' →ₛₗ[ρ₂] Ω'')
    (θ₁₂ : Ω →ₛₗ[ρ₁₂] Ω'') (ψ₁ : M →ₛₗ[ρ₁] M') (ψ₂ : M' →ₛₗ[ρ₂] M'') (ψ₁₂ : M →ₛₗ[ρ₁₂] M'')
    (hθ : ∀ ω, θ₁₂ ω = θ₂ (θ₁ ω)) (hψ : ∀ m, ψ₁₂ m = ψ₂ (ψ₁ m)) (t : TensorProduct A Ω M) :
    DerivationJet.semilinearTensorMap ρ₁₂ θ₁₂ ψ₁₂ t =
      DerivationJet.semilinearTensorMap ρ₂ θ₂ ψ₂ (DerivationJet.semilinearTensorMap ρ₁ θ₁ ψ₁ t) :=
  TensorProduct.inductionOn t (fun ω m ↦ by simp [hθ, hψ])
    (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add, h₁, h₂])

/-- Presheaf of first jets `U ↦ sectionJet f L U`. -/
noncomputable def presheafFirstJet (L : X.Modules) :
    PresheafOfModules.{u} X.ringCatSheaf.obj :=
  PresheafOfModulesOfCommRing.mk (R := X.presheaf)
    (fun U ↦ ModuleCat.of Γ(X, U.unop) (sectionJet f L U.unop))
    (fun {U V} i ↦
      let ρ : Γ(X, U.unop) →+* Γ(X, V.unop) := (X.presheaf.map i).hom
      let θ : Γ(f.differentials, U.unop) →ₛₗ[ρ] Γ(f.differentials, V.unop) :=
        { toFun := f.differentials.presheaf.map i, map_add' := map_add _,
          map_smul' a ω := f.differentials.val.map_smul i a ω }
      let ψ : Γ(L, U.unop) →ₛₗ[ρ] Γ(L, V.unop) :=
        { toFun := L.presheaf.map i, map_add' := map_add _, map_smul' a s := L.val.map_smul i a s }
      let φ := DerivationJet.semilinearMap ρ θ ψ
        (fun a ↦ (f.universalDerivation.d_map i.unop a).symm)
      ModuleCat.ofHom (R := Γ(X, U.unop))
        (X := ModuleCat.of Γ(X, U.unop) (sectionJet f L U.unop))
        (Y := (ModuleCat.restrictScalars ρ).obj (ModuleCat.of Γ(X, V.unop) (sectionJet f L V.unop)))
        { toFun := φ, map_add' := φ.map_add', map_smul' a x := φ.map_smul' a x })
    (fun U ↦ by
      ext x; apply DerivationJet.ext
      · exact ConcreteCategory.congr_hom (L.presheaf.map_id U) x.fst
      · exact semilinearTensorMap_id_eq (A := Γ(X, U.unop)) (Ω := Γ(f.differentials, U.unop))
          (M := Γ(L, U.unop)) _ _ _
          (fun ω ↦ ConcreteCategory.congr_hom (f.differentials.presheaf.map_id U) ω)
          (fun s ↦ ConcreteCategory.congr_hom (L.presheaf.map_id U) s) x.snd)
    (fun {U V W} i j ↦ by
      ext x; apply DerivationJet.ext
      · exact ConcreteCategory.congr_hom (L.presheaf.map_comp i j) x.fst
      · exact semilinearTensorMap_comp_eq (A := Γ(X, U.unop)) (B := Γ(X, V.unop))
          (C := Γ(X, W.unop)) (Ω := Γ(f.differentials, U.unop)) (Ω' := Γ(f.differentials, V.unop))
          (Ω'' := Γ(f.differentials, W.unop)) (M := Γ(L, U.unop)) (M' := Γ(L, V.unop))
          (M'' := Γ(L, W.unop)) _ _ _ _ _ _ _ _ _
          (fun ω ↦ ConcreteCategory.congr_hom (f.differentials.presheaf.map_comp i j) ω)
          (fun s ↦ ConcreteCategory.congr_hom (L.presheaf.map_comp i j) s) x.snd)

/-- The sheaf of first jets `J¹_{X/S}(L)` of `L : X.Modules` along `f : X ⟶ S`. -/
noncomputable def firstJetSheaf (L : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).obj
    (presheafFirstJet f L)

/-- Definitional unfolding of `firstJetSheaf`. -/
theorem firstJetSheaf_def (L : X.Modules) :
    firstJetSheaf f L =
      (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).obj
        (presheafFirstJet f L) := by rfl

/-- Presheaf-level projection `presheafFirstJet f L ⟶ L.val`. -/
noncomputable def presheafFirstJetProj (L : X.Modules) : presheafFirstJet f L ⟶ L.val where
  app U := ModuleCat.ofHom (R := Γ(X, U.unop))
    (X := ModuleCat.of Γ(X, U.unop) (sectionJet f L U.unop))
    (Y := ModuleCat.of Γ(X, U.unop) Γ(L, U.unop))
    { toFun x := x.fst, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  naturality _ := by ext x; rfl

/-- Presheaf-level inclusion `(f.differentials.val ⊗ L.val) ⟶ presheafFirstJet f L`. -/
noncomputable def presheafFirstJetIncl (L : X.Modules) :
    (f.differentials.val ⊗ L.val : PresheafOfModules.{u} X.ringCatSheaf.obj) ⟶
      presheafFirstJet f L where
  app U := ModuleCat.ofHom (R := Γ(X, U.unop))
    (X := ModuleCat.of Γ(X, U.unop)
      (TensorProduct Γ(X, U.unop) Γ(f.differentials, U.unop) Γ(L, U.unop)))
    (Y := ModuleCat.of Γ(X, U.unop) (sectionJet f L U.unop))
    { toFun η := ⟨0, η⟩
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp }
  naturality {U V} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext; intro ω s; apply DerivationJet.ext
    · change (0 : Γ(L, V.unop)) = L.presheaf.map i 0; exact (map_zero _).symm
    · rfl

/-- Canonical projection morphism `π : J¹_{X/S}(L) ⟶ L`. -/
noncomputable def firstJetProj (L : X.Modules) : firstJetSheaf f L ⟶ L :=
  (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).map
      (presheafFirstJetProj f L) ≫ (sheafificationIso X.ringCatSheaf L).hom

/-- Canonical inclusion morphism `ι : Ω_{X/S} ⊗ L ⟶ J¹_{X/S}(L)`. -/
noncomputable def firstJetIncl (L : X.Modules) : f.differentials ⊗ L ⟶ firstJetSheaf f L :=
  (SheafOfModules.tensorUnderlyingIso (R := X.sheaf) f.differentials L).hom ≫
    (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).map
      (presheafFirstJetIncl f L)

/-- The composite `Ω_{X/S} ⊗ L ⟶ J¹_{X/S}(L) ⟶ L` vanishes. -/
@[simp, grind =] theorem firstJetIncl_comp_firstJetProj (L : X.Modules) :
    firstJetIncl f L ≫ firstJetProj f L = 0 := by
  have hpre : presheafFirstJetIncl f L ≫ presheafFirstJetProj f L = 0 := by
    apply PresheafOfModules.hom_ext; intro U; apply ModuleCat.hom_ext; ext η; rfl
  let MΩ : SheafOfModules X.ringCatSheaf := f.differentials
  let ML : SheafOfModules X.ringCatSheaf := L
  change (MΩ.tensorUnderlyingIso ML).hom ≫
      (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).map
        (presheafFirstJetIncl f L) ≫
      (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).map
        (presheafFirstJetProj f L) ≫ (sheafificationIso X.ringCatSheaf ML).hom = 0
  rw [← CategoryTheory.Functor.map_comp_assoc, hpre, CategoryTheory.Functor.map_zero,
    zero_comp, comp_zero]

/-- `firstJetProj f L : J¹_{X/S}(L) ⟶ L` is an epimorphism in `X.Modules`. -/
instance epi_firstJetProj (L : X.Modules) : Epi (firstJetProj f L) := by
  have : Epi (presheafFirstJetProj f L) := ⟨fun {Z} g₁ g₂ hg ↦ by
    apply PresheafOfModules.hom_ext; intro U; apply ModuleCat.hom_ext; ext s
    exact congrArg (fun φ : presheafFirstJet f L ⟶ Z ↦ (φ.app U).hom ⟨s, 0⟩) hg⟩
  let adj := PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
  let ML : SheafOfModules X.ringCatSheaf := L
  have h1 : Epi ((PresheafOfModules.sheafification (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).map (presheafFirstJetProj f L)) :=
    ⟨fun {Z} g₁ g₂ hg ↦ (adj.homEquiv _ Z).injective <|
      (cancel_epi (presheafFirstJetProj f L)).mp <| by
        rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left, hg]⟩
  have h2 : Epi (sheafificationIso X.ringCatSheaf ML).hom := inferInstance
  have hcomp : Epi ((PresheafOfModules.sheafification (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).map (presheafFirstJetProj f L) ≫
        (sheafificationIso X.ringCatSheaf ML).hom) := epi_comp _ _
  exact hcomp

/-- Universal 1-jet section map `j¹ : Γ(L, U) →+ Γ(J¹_{X/S}(L), U)`. -/
noncomputable def firstJetSection (L : X.Modules) (U : X.Opens) :
    Γ(L, U) →+ Γ(firstJetSheaf f L, U) where
  toFun s := (((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).unit.app (presheafFirstJet f L)).app (op U)).hom
      (⟨s, 0⟩ : sectionJet f L U)
  map_zero' := map_zero (((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).unit.app (presheafFirstJet f L)).app (op U)).hom
  map_add' s₁ s₂ := by
    let fU := (((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).unit.app (presheafFirstJet f L)).app (op U)).hom
    have h : (⟨s₁ + s₂, 0⟩ : sectionJet f L U) = ⟨s₁, 0⟩ + ⟨s₂, 0⟩ := by ext <;> simp
    exact (congrArg fU h).trans (map_add fU _ _)

/-- The projection sends `firstJetSection f L U s` back to `s`. -/
@[simp, grind =] theorem firstJetProj_app_firstJetSection (L : X.Modules) (U : X.Opens)
    (s : Γ(L, U)) : (firstJetProj f L).app U (firstJetSection f L U s) = s :=
  congrArg (fun φ : presheafFirstJet f L ⟶ L.val ↦ (φ.app (op U)).hom ⟨s, 0⟩)
    (unit_comp_val_sheafification_map_comp_sheafificationIso_hom
      (R := X.ringCatSheaf) (M := (L : SheafOfModules X.ringCatSheaf)) (presheafFirstJetProj f L))

/-- `firstJetSection` commutes with restriction maps. -/
theorem firstJetSection_map (L : X.Modules) {U V : X.Opens} (i : U ⟶ V) (s : Γ(L, V)) :
    firstJetSection f L U (L.presheaf.map i.op s) =
      (firstJetSheaf f L).presheaf.map i.op (firstJetSection f L V s) :=
  congrArg (fun φ ↦ φ.hom (⟨s, 0⟩ : (presheafFirstJet f L).obj (op V)))
    (((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).unit.app (presheafFirstJet f L)).naturality i.op)

/-- Sectionwise tensor map `Γ(Ω_{X/S}, U) → Γ(L, U) → Γ(Ω_{X/S} ⊗ L, U)`. -/
noncomputable def tensorSection (L : X.Modules) (U : X.Opens)
    (ω : Γ(f.differentials, U)) (s : Γ(L, U)) : Γ(f.differentials ⊗ L, U) :=
  let η : TensorProduct Γ(X, U) Γ(f.differentials, U) Γ(L, U) := ω ⊗ₜ[Γ(X, U)] s
  (SheafOfModules.tensorUnderlyingIso (R := X.sheaf) f.differentials L).inv.val.app (op U)
    (((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).unit.app (f.differentials.val ⊗ L.val)).app (op U) η)

/-- **Sheaf-level Leibniz rule:** `j¹(a • s) = a • j¹(s) + ι(d a ⊗ s)`. -/
theorem firstJetSection_smul (L : X.Modules) (U : X.Opens) (a : Γ(X, U)) (s : Γ(L, U)) :
    firstJetSection f L U (a • s) =
      a • firstJetSection f L U s +
        (firstJetIncl f L).app U (tensorSection f L U (f.universalDerivation.d a) s) := by
  let adj := PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
  let t : TensorProduct Γ(X, U) Γ(f.differentials, U) Γ(L, U) :=
    f.universalDerivation.d a ⊗ₜ[Γ(X, U)] s
  let tJ : sectionJet f L U := ((presheafFirstJetIncl f L).app (op U)).hom t
  have htJ : tJ = ⟨0, t⟩ := rfl
  have hpre : (⟨a • s, 0⟩ : sectionJet f L U) = a • (⟨s, 0⟩ : sectionJet f L U) + tJ := by
    rw [htJ]; apply DerivationJet.ext
    · change a • s = a • s + 0; exact (add_zero _).symm
    · change 0 = a • (0 : TensorProduct Γ(X, U) Γ(f.differentials, U) Γ(L, U)) - t + t; simp
  have hnat := congrArg (fun φ ↦ (φ.app (op U)).hom t)
    (adj.unit.naturality (presheafFirstJetIncl f L))
  let eT := SheafOfModules.tensorUnderlyingIso (R := X.sheaf) f.differentials L
  let u := ((adj.unit.app (f.differentials.val ⊗ L.val)).app (op U)).hom t
  have hcancel : (eT.hom.val.app (op U)).hom ((eT.inv.val.app (op U)).hom u) = u :=
    congrArg (fun φ : _ ⟶ _ ↦ (φ.val.app (op U)).hom u) eT.inv_hom_id
  let fU : sectionJet f L U →ₗ[Γ(X, U)] Γ(firstJetSheaf f L, U) :=
    ((adj.unit.app (presheafFirstJet f L)).app (op U)).hom
  refine (congrArg fU hpre).trans ?_; rw [map_add fU, map_smul fU]; congr 1
  refine hnat.trans ?_
  change ((PresheafOfModules.sheafification (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).map (presheafFirstJetIncl f L)).val.app (op U) u =
    ((PresheafOfModules.sheafification (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).map (presheafFirstJetIncl f L)).val.app (op U)
      ((eT.hom.val.app (op U)).hom ((eT.inv.val.app (op U)).hom u))
  rw [hcancel]

/-- Canonical splitting `J¹_{X/S}(𝒪_X) ≅ 𝒪_X ⊞ Ω_{X/S}`. -/
noncomputable def firstJetSheafUnitIso :
    firstJetSheaf f (𝟙_ X.Modules) ≅ (𝟙_ X.Modules) ⊞ f.differentials := by
  let O : X.Modules := 𝟙_ X.Modules
  let O' : SheafOfModules X.ringCatSheaf := O
  let Ω' : SheafOfModules X.ringCatSheaf := f.differentials
  let B : X.Modules := (𝟙_ X.Modules) ⊞ f.differentials
  let B' : SheafOfModules X.ringCatSheaf := B
  let P := presheafFirstJet f O
  let Sh := PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
  let p₁ : P ⟶ O'.val := presheafFirstJetProj f O
  let p₂ : P ⟶ Ω'.val :=
    { app U := ModuleCat.ofHom (R := Γ(X, U.unop))
        (X := ModuleCat.of Γ(X, U.unop) (sectionJet f O U.unop))
        (Y := ModuleCat.of Γ(X, U.unop) Γ(f.differentials, U.unop))
        { toFun x := (DerivationJet.selfEquiv x).2
          map_add' x y := congrArg Prod.snd (map_add DerivationJet.selfEquiv x y)
          map_smul' a x := congrArg Prod.snd (map_smul DerivationJet.selfEquiv a x) }
      naturality {U V} i := by
        cases U with | op U => cases V with | op V =>
        let j : V ⟶ U := i.unop
        let ρ : Γ(X, U) →+* Γ(X, V) := (X.presheaf.map j.op).hom
        let θ : Γ(f.differentials, U) →ₛₗ[ρ] Γ(f.differentials, V) :=
          { toFun := f.differentials.presheaf.map j.op, map_add' := map_add _,
            map_smul' a ω := f.differentials.val.map_smul j.op a ω }
        let ψ : Γ(X, U) →ₛₗ[ρ] Γ(X, V) :=
          { toFun := ρ, map_add' := map_add ρ, map_smul' a s := map_mul ρ a s }
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro (x : sectionJet f O U)
        let s : TensorProduct Γ(X, U) Γ(f.differentials, U) Γ(X, U) := x.snd
        change f.universalDerivation.d (X.presheaf.map j.op x.fst) +
            TensorProduct.rid Γ(X, V) Γ(f.differentials, V)
              (DerivationJet.semilinearTensorMap ρ θ ψ s) =
          f.differentials.presheaf.map j.op
            (f.universalDerivation.d x.fst + TensorProduct.rid Γ(X, U) Γ(f.differentials, U) s)
        rw [map_add, f.universalDerivation.d_map j x.fst]; congr 1
        refine TensorProduct.inductionOn s
          (fun ω a ↦ (f.differentials.val.map_smul j.op a ω).symm)
          (fun t₁ t₂ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂]) }
  let i₁ : O'.val ⟶ P :=
    { app U := ModuleCat.ofHom (R := Γ(X, U.unop))
        (X := ModuleCat.of Γ(X, U.unop) Γ(X, U.unop))
        (Y := ModuleCat.of Γ(X, U.unop) (sectionJet f O U.unop))
        (let e := DerivationJet.selfEquiv (A := Γ(X, U.unop))
           (Ω := Γ(f.differentials, U.unop))
           (d := fun a ↦ f.universalDerivation.d (U := U.unop) a)
           (hd_add := fun a b ↦ map_add _ a b)
           (hd_mul := fun a b ↦ f.universalDerivation.d_mul a b)
         { toFun a := e.symm (a, 0)
           map_add' a b := by
             change e.symm (a + b, 0) = e.symm (a, 0) + e.symm (b, 0)
             rw [← map_add e.symm, Prod.mk_add_mk, add_zero]
           map_smul' r a := by
             change e.symm (r • a, 0) = r • e.symm (a, 0)
             rw [← map_smul e.symm, Prod.smul_mk, smul_zero] })
      naturality {U V} i := by
        cases U with | op U => cases V with | op V =>
        let j : V ⟶ U := i.unop
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro (a : Γ(X, U)); apply DerivationJet.ext
        · rfl
        · change ((0 : Γ(f.differentials, V)) - f.universalDerivation.d (X.presheaf.map j.op a))
              ⊗ₜ[Γ(X, V)] (1 : Γ(X, V)) =
            (f.differentials.presheaf.map j.op
              ((0 : Γ(f.differentials, U)) - f.universalDerivation.d a) : Γ(f.differentials, V))
              ⊗ₜ[Γ(X, V)] (X.presheaf.map j.op 1 : Γ(X, V))
          rw [zero_sub, zero_sub, map_neg, map_one, f.universalDerivation.d_map j a] }
  let i₂ : Ω'.val ⟶ P :=
    { app U := ModuleCat.ofHom (R := Γ(X, U.unop))
        (X := ModuleCat.of Γ(X, U.unop) Γ(f.differentials, U.unop))
        (Y := ModuleCat.of Γ(X, U.unop) (sectionJet f O U.unop))
        (let e := DerivationJet.selfEquiv (A := Γ(X, U.unop))
           (Ω := Γ(f.differentials, U.unop))
           (d := fun a ↦ f.universalDerivation.d (U := U.unop) a)
           (hd_add := fun a b ↦ map_add _ a b)
           (hd_mul := fun a b ↦ f.universalDerivation.d_mul a b)
         { toFun ω := e.symm (0, ω)
           map_add' ω₁ ω₂ := by
             change e.symm (0, ω₁ + ω₂) = e.symm (0, ω₁) + e.symm (0, ω₂)
             rw [← map_add e.symm, Prod.mk_add_mk, add_zero]
           map_smul' r ω := by
             change e.symm (0, r • ω) = r • e.symm (0, ω)
             rw [← map_smul e.symm, Prod.smul_mk, smul_zero] })
      naturality {U V} i := by
        cases U with | op U => cases V with | op V =>
        let j : V ⟶ U := i.unop
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro (ω : Γ(f.differentials, U))
        apply DerivationJet.ext
        · change (0 : Γ(X, V)) = X.presheaf.map j.op 0; exact (map_zero _).symm
        · change ((f.differentials.presheaf.map j.op ω : Γ(f.differentials, V)) -
              f.universalDerivation.d 0) ⊗ₜ[Γ(X, V)] (1 : Γ(X, V)) =
            (f.differentials.presheaf.map j.op (ω - f.universalDerivation.d 0) :
              Γ(f.differentials, V)) ⊗ₜ[Γ(X, V)] (X.presheaf.map j.op 1 : Γ(X, V))
          simp }
  have hi₁p₁ : i₁ ≫ p₁ = 𝟙 O'.val := by
    apply PresheafOfModules.hom_ext; intro U; apply ModuleCat.hom_ext; apply LinearMap.ext
    intro a; rfl
  have hi₁p₂ : i₁ ≫ p₂ = 0 := by
    apply PresheafOfModules.hom_ext; intro U; apply ModuleCat.hom_ext; apply LinearMap.ext
    intro (a : Γ(X, U.unop))
    exact congrArg Prod.snd
      (DerivationJet.selfEquiv.apply_symm_apply (a, (0 : Γ(f.differentials, U.unop))))
  have hi₂p₁ : i₂ ≫ p₁ = 0 := by
    apply PresheafOfModules.hom_ext; intro U; apply ModuleCat.hom_ext; apply LinearMap.ext
    intro ω; rfl
  have hi₂p₂ : i₂ ≫ p₂ = 𝟙 Ω'.val := by
    apply PresheafOfModules.hom_ext; intro U; apply ModuleCat.hom_ext; apply LinearMap.ext
    intro (ω : Γ(f.differentials, U.unop))
    exact congrArg Prod.snd (DerivationJet.selfEquiv.apply_symm_apply ((0 : Γ(X, U.unop)), ω))
  have hsum : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 P := by
    apply PresheafOfModules.hom_ext; intro U; apply ModuleCat.hom_ext; apply LinearMap.ext
    intro (x : sectionJet f O U.unop); apply DerivationJet.ext
    · change x.fst + 0 = x.fst; exact add_zero _
    · have hsp : DerivationJet.selfEquiv x =
          ((DerivationJet.selfEquiv x).1, 0) + (0, (DerivationJet.selfEquiv x).2) := by ext <;> simp
      have h' := (congrArg DerivationJet.selfEquiv.symm hsp).symm.trans
        (DerivationJet.selfEquiv.symm_apply_apply x)
      rw [map_add] at h'; exact congrArg DerivationJet.snd h'
  let inlV : O'.val ⟶ B'.val := (biprod.inl : O ⟶ B).val
  let inrV : Ω'.val ⟶ B'.val := (biprod.inr : f.differentials ⟶ B).val
  let fstV : B'.val ⟶ O'.val := (biprod.fst : B ⟶ O).val
  let sndV : B'.val ⟶ Ω'.val := (biprod.snd : B ⟶ f.differentials).val
  let preIso : P ≅ B'.val :=
    { hom := p₁ ≫ inlV + p₂ ≫ inrV
      inv := fstV ≫ i₁ + sndV ≫ i₂
      hom_inv_id := by
        have h11 : inlV ≫ fstV = 𝟙 O'.val :=
          congrArg SheafOfModules.Hom.val (biprod.inl_fst (X := O) (Y := f.differentials))
        have h12 : inlV ≫ sndV = 0 :=
          congrArg SheafOfModules.Hom.val (biprod.inl_snd (X := O) (Y := f.differentials))
        have h21 : inrV ≫ fstV = 0 :=
          congrArg SheafOfModules.Hom.val (biprod.inr_fst (X := O) (Y := f.differentials))
        have h22 : inrV ≫ sndV = 𝟙 Ω'.val :=
          congrArg SheafOfModules.Hom.val (biprod.inr_snd (X := O) (Y := f.differentials))
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
        rw [← Category.assoc inlV fstV, h11, Category.id_comp,
          ← Category.assoc inlV sndV, h12, zero_comp, comp_zero, zero_add,
          ← Category.assoc inrV fstV, h21, zero_comp, comp_zero, add_zero,
          ← Category.assoc inrV sndV, h22, Category.id_comp, hsum]
      inv_hom_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
        rw [← Category.assoc i₁ p₁, hi₁p₁, Category.id_comp,
          ← Category.assoc i₁ p₂, hi₁p₂, zero_comp, comp_zero, zero_add,
          ← Category.assoc i₂ p₁, hi₂p₁, zero_comp, comp_zero, add_zero,
          ← Category.assoc i₂ p₂, hi₂p₂, Category.id_comp]
        exact congrArg SheafOfModules.Hom.val (biprod.total (X := O) (Y := f.differentials)) }
  exact Sh.mapIso preIso ≪≫ sheafificationIso X.ringCatSheaf B'

/-- Local functoriality: `L₁.over U ≅ L₂.over U` induces
`(firstJetSheaf f L₁).over U ≅ (firstJetSheaf f L₂).over U`. -/
noncomputable def firstJetSheafOverIsoOfOverIso {L₁ L₂ : X.Modules} (U : X.Opens)
    (e : L₁.over U ≅ L₂.over U) :
    (firstJetSheaf f L₁).over U ≅ (firstJetSheaf f L₂).over U := by
  let R := X.ringCatSheaf
  let P_U := PresheafOfModules.pushforward (F := Over.forget U)
    (pushforwardRingIso (J := (Opens.grothendieckTopology X).over U)
      (K := Opens.grothendieckTopology X) (Over.forget U) R).inv
  let S_U := PresheafOfModules.sheafification (R := R.over U) (𝟙 (R.over U).obj)
  let app (W : (Over U)ᵒᵖ) :
      (P_U.obj (presheafFirstJet f L₁)).obj W ≅ (P_U.obj (presheafFirstJet f L₂)).obj W :=
    let φ : Γ(L₁, W.unop.left) →ₗ[Γ(X, W.unop.left)] Γ(L₂, W.unop.left) := (e.hom.val.app W).hom
    let ψ : Γ(L₂, W.unop.left) →ₗ[Γ(X, W.unop.left)] Γ(L₁, W.unop.left) := (e.inv.val.app W).hom
    have hψφ : ∀ s, ψ (φ s) = s := fun s ↦ ConcreteCategory.congr_hom
      (congrArg (fun g : L₁.over U ⟶ L₁.over U ↦ g.val.app W) e.hom_inv_id) s
    have hφψ : ∀ s, φ (ψ s) = s := fun s ↦ ConcreteCategory.congr_hom
      (congrArg (fun g : L₂.over U ⟶ L₂.over U ↦ g.val.app W) e.inv_hom_id) s
    ({ toFun := DerivationJet.mapLinear φ, invFun := DerivationJet.mapLinear ψ
       map_add' := map_add _, map_smul' := map_smul _
       left_inv x := by
         ext; · exact hψφ x.fst
         · exact (semilinearTensorMap_comp_eq _ _ (RingHom.id _) _ _ LinearMap.id _ _
             LinearMap.id (fun _ ↦ rfl) (fun s ↦ (hψφ s).symm) x.snd).symm.trans
             (semilinearTensorMap_id_eq _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) x.snd)
       right_inv y := by
         ext; · exact hφψ y.fst
         · exact (semilinearTensorMap_comp_eq _ _ (RingHom.id _) _ _ LinearMap.id _ _
             LinearMap.id (fun _ ↦ rfl) (fun s ↦ (hφψ s).symm) y.snd).symm.trans
             (semilinearTensorMap_id_eq _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) y.snd) } :
      sectionJet f L₁ W.unop.left ≃ₗ[Γ(X, W.unop.left)] sectionJet f L₂ W.unop.left).toModuleIso
  let preIso : P_U.obj (presheafFirstJet f L₁) ≅ P_U.obj (presheafFirstJet f L₂) :=
    PresheafOfModules.isoMk app fun W₁ W₂ g ↦ by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply DerivationJet.ext
      · exact congrArg (fun φ ↦ φ.hom x.fst) (e.hom.val.naturality g)
      · let i := (Over.forget U).map g.unop
        let ρ : Γ(X, W₁.unop.left) →+* Γ(X, W₂.unop.left) := (X.presheaf.map i.op).hom
        let θ : Γ(f.differentials, W₁.unop.left) →ₛₗ[ρ] Γ(f.differentials, W₂.unop.left) :=
          { toFun := f.differentials.presheaf.map i.op, map_add' := map_add _,
            map_smul' a ω := f.differentials.val.map_smul i.op a ω }
        let ψ₁ : Γ(L₁, W₁.unop.left) →ₛₗ[ρ] Γ(L₁, W₂.unop.left) :=
          { toFun := L₁.presheaf.map i.op, map_add' := map_add _,
            map_smul' a s := L₁.val.map_smul i.op a s }
        let ψ₂ : Γ(L₂, W₁.unop.left) →ₛₗ[ρ] Γ(L₂, W₂.unop.left) :=
          { toFun := L₂.presheaf.map i.op, map_add' := map_add _,
            map_smul' a s := L₂.val.map_smul i.op a s }
        let φ₁ : Γ(L₁, W₁.unop.left) →ₗ[Γ(X, W₁.unop.left)] Γ(L₂, W₁.unop.left) :=
          (e.hom.val.app W₁).hom
        let φ₂ : Γ(L₁, W₂.unop.left) →ₗ[Γ(X, W₂.unop.left)] Γ(L₂, W₂.unop.left) :=
          (e.hom.val.app W₂).hom
        change DerivationJet.semilinearTensorMap (RingHom.id _) LinearMap.id φ₂
            (DerivationJet.semilinearTensorMap ρ θ ψ₁ x.snd) =
          DerivationJet.semilinearTensorMap ρ θ ψ₂
            (DerivationJet.semilinearTensorMap (RingHom.id _) LinearMap.id φ₁ x.snd)
        refine TensorProduct.inductionOn x.snd (fun ω s ↦ ?_)
          (fun _ _ h₁ h₂ ↦ by simp only [map_add]; rw [h₁, h₂])
        change θ ω ⊗ₜ[Γ(X, W₂.unop.left)] φ₂ (ψ₁ s) =
          θ ω ⊗ₜ[Γ(X, W₂.unop.left)] ψ₂ (φ₁ s)
        exact congrArg (fun u ↦ θ ω ⊗ₜ[Γ(X, W₂.unop.left)] u)
          (congrArg (fun φ ↦ φ.hom s) (e.hom.val.naturality g))
  exact overSheafificationIso R (presheafFirstJet f L₁) U ≪≫ S_U.mapIso preIso ≪≫
    (overSheafificationIso R (presheafFirstJet f L₂) U).symm

/-- On any trivializing open `U` of `L`, `(firstJetSheaf f L).over U ≅ (𝒪_X ⊞ Ω_{X/S}).over U`. -/
noncomputable def firstJetSheafOverTrivialIso {L : X.Modules} (U : X.Opens)
    (t : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ L.over U) :
    (firstJetSheaf f L).over U ≅ ((𝟙_ X.Modules) ⊞ f.differentials).over U :=
  firstJetSheafOverIsoOfOverIso f (L₂ := 𝟙_ X.Modules) U
      (t.symm ≪≫ freePUnitIsoUnit (X.ringCatSheaf.over U)) ≪≫
    (SheafOfModules.overFunctor X.ringCatSheaf U).mapIso (firstJetSheafUnitIso f)

private noncomputable def firstJetPullbackTrivialIso [Smooth f] {L : X.Modules} (U : X.Opens)
    (t : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ L.over U) :
    (Scheme.Modules.pullback U.ι).obj (firstJetSheaf f L) ≅
      (Scheme.Modules.pullback U.ι).obj
        (((InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X) ⊞
          FiniteLocallyFreeSheaf.differentials f).obj) := by
  let O_FLF := (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X)
  let Ω_FLF := FiniteLocallyFreeSheaf.differentials f
  have : PreservesBinaryBiproduct O_FLF Ω_FLF
      (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)) :=
    preservesBinaryBiproduct_of_preservesBinaryProduct _
  let eB : (𝟙_ X.Modules) ⊞ f.differentials ≅ (O_FLF ⊞ Ω_FLF).obj :=
    biprod.mapIso ((freePUnitIsoUnit X.ringCatSheaf).symm ≪≫
        eqToIso (InvertibleSheaf.trivial_obj X).symm)
      (eqToIso (FiniteLocallyFreeSheaf.differentials_obj f).symm) ≪≫
      ((ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)).mapBiprod O_FLF Ω_FLF).symm
  exact ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app _).symm ≪≫
    ((Scheme.Modules.overFunctorEquiv U).app _).symm ≪≫
    (Scheme.Modules.overEquiv U).functor.mapIso (firstJetSheafOverTrivialIso f U t) ≪≫
    (Scheme.Modules.overFunctorEquiv U).app _ ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app _ ≪≫
    (Scheme.Modules.pullback U.ι).mapIso eB

/-- For smooth `f : X ⟶ S` and invertible `L`, `firstJetSheaf f L.obj` is finite locally free. -/
theorem isFiniteLocallyFree_firstJetSheaf [Smooth f] (L : InvertibleSheaf X) :
    Scheme.Modules.isFiniteLocallyFree X (firstJetSheaf f L.obj) := by
  choose V t hV using fun x : X ↦ Scheme.Modules.exists_mem_trivialization L.obj x
  let 𝒰 := X.openCoverOfIsOpenCover V (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hV x⟩)
  let B : FiniteLocallyFreeSheaf X :=
    (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X) ⊞
    FiniteLocallyFreeSheaf.differentials f
  exact (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰 _).mpr fun x ↦
    (Scheme.Modules.isFiniteLocallyFree (V x).toScheme).prop_of_iso
      (firstJetPullbackTrivialIso f (V x) (t x)).symm
      ((Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰 B.obj).mp B.property x)

/-- First jet bundle `J¹_{X/S}(L)` of invertible `L` along smooth `f` as a
`FiniteLocallyFreeSheaf X`. -/
noncomputable def firstJetFiniteLocallyFree [Smooth f] (L : InvertibleSheaf X) :
    FiniteLocallyFreeSheaf X := ⟨firstJetSheaf f L.obj, isFiniteLocallyFree_firstJetSheaf f L⟩

/-- The underlying `𝒪_X`-module of `firstJetFiniteLocallyFree f L` is `firstJetSheaf f L.obj`. -/
@[simp, grind =] lemma firstJetFiniteLocallyFree_obj [Smooth f] (L : InvertibleSheaf X) :
    (firstJetFiniteLocallyFree f L).obj = firstJetSheaf f L.obj := by rfl

/-- If `f : X ⟶ S` is smooth of relative dimension `n`, `J¹_{X/S}(L)` has rank `n + 1`. -/
theorem rank_firstJetFiniteLocallyFree_apply (n : ℕ) [SmoothOfRelativeDimension n f] [Smooth f]
    (L : InvertibleSheaf X) (x : X) : (firstJetFiniteLocallyFree f L).rank x = n + 1 := by
  obtain ⟨U, t, hxU⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  let B : FiniteLocallyFreeSheaf X :=
    (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X) ⊞
    FiniteLocallyFreeSheaf.differentials f
  let hU_iso : ((FiniteLocallyFreeSheaf.pullback U.ι).obj (firstJetFiniteLocallyFree f L)).obj ≅
      ((FiniteLocallyFreeSheaf.pullback U.ι).obj B).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj U.ι _) ≪≫
      firstJetPullbackTrivialIso f U t ≪≫
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj U.ι B)).symm
  have hrank := congrArg (fun r ↦ r (⟨x, hxU⟩ : U.toScheme))
    (FiniteLocallyFreeSheaf.rank_eq_of_iso hU_iso)
  rw [FiniteLocallyFreeSheaf.rank_pullback_apply U.ι (firstJetFiniteLocallyFree f L) ⟨x, hxU⟩,
    FiniteLocallyFreeSheaf.rank_pullback_apply U.ι B ⟨x, hxU⟩] at hrank
  change (firstJetFiniteLocallyFree f L).rank x = B.rank x at hrank
  rw [hrank, FiniteLocallyFreeSheaf.rank_biprod_apply,
    InvertibleSheaf.rank_toFiniteLocallyFree_apply,
    FiniteLocallyFreeSheaf.rank_differentials_apply f n x, add_comm]

end FirstJetSheaf

end PaperLib.AlgebraicGeometry.JetBundle

/-! ### Part 4: Concrete Non-Degenerate Intended-Domain Witnesses -/

namespace PaperLib.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry.Scheme

section Witnesses

open TauCeti.AlgebraicGeometry

/-- `Spec ℚ[X]` is a normal affine variety over `ℚ` with empty non-regular and non-smooth loci. -/
theorem isNormalVarietyOver_spec_polynomial_rat :
    IsNormalVarietyOver (X := Spec (.of (Polynomial ℚ))) ℚ ∧
      nonRegularLocus (Spec (.of (Polynomial ℚ))) = ∅ ∧
      Hom.nonSmoothLocus (Spec (.of (Polynomial ℚ)) ↘ Spec (.of ℚ)) = ∅ := by
  have hS : (Spec (.of (Polynomial ℚ))).IsSmoothVarietyOver ℚ := inferInstance
  have : IsRegular (Spec (.of (Polynomial ℚ))) := hS.isRegular
  exact ⟨inferInstance, nonRegularLocus_eq_empty_of_isRegular _,
    (Hom.nonSmoothLocus_eq_empty_iff_smooth _).mpr hS.toSmooth⟩

/-- `ℙ¹_ℚ` is a normal projective variety over `ℚ` with empty non-regular locus, and its first
jet bundle of the trivial line bundle has rank `2` at every point. -/
theorem isNormalProjectiveVarietyOver_projectiveLine_rat :
    IsNormalProjectiveVarietyOver (X := projectiveLine ℚ) ℚ ∧
      nonRegularLocus (projectiveLine ℚ) = ∅ ∧
      ∀ x : projectiveLine ℚ, (JetBundle.firstJetFiniteLocallyFree
        (projectiveLine ℚ ↘ Spec (.of ℚ)) (InvertibleSheaf.trivial _)).rank x = 2 := by
  have hSP : (projectiveLine ℚ).IsSmoothProjectiveVarietyOver ℚ := inferInstance
  have : IsRegular (projectiveLine ℚ) := hSP.toIsSmoothVarietyOver.isRegular
  exact ⟨inferInstance, nonRegularLocus_eq_empty_of_isRegular _, fun x ↦
    JetBundle.rank_firstJetFiniteLocallyFree_apply _ 1 _ x⟩

private lemma not_isRegularLocalRing_atPrime_vertex {S : Type} [CommRing S]
    [Algebra (QuadricConeRing ℚ) S] [IsLocalization.AtPrime S (vertexPrimeIdeal ℚ)]
    [IsRegularLocalRing S] : False := by
  have hUFD : UniqueFactorizationMonoid S :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
  have hle : rulingPrimeIdeal ℚ ≤ vertexPrimeIdeal ℚ := by
    rw [rulingPrimeIdeal_def, Ideal.span_le]; rintro r (rfl | rfl)
    · exact (mem_vertexPrimeIdeal_iff ℚ _).mpr (quadricConeAug_X0 ℚ)
    · exact (mem_vertexPrimeIdeal_iff ℚ _).mpr (quadricConeAug_X2 ℚ)
  have hdisj : Disjoint ((vertexPrimeIdeal ℚ).primeCompl : Set (QuadricConeRing ℚ))
      (rulingPrimeIdeal ℚ : Set (QuadricConeRing ℚ)) :=
    Set.disjoint_left.mpr fun _ hnot hr ↦ Ideal.mem_primeCompl_iff.mp hnot (hle hr)
  let pLoc := (rulingPrimeIdeal ℚ).map (algebraMap (QuadricConeRing ℚ) S)
  have hpPrime : pLoc.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint
    (vertexPrimeIdeal ℚ).primeCompl S _ inferInstance hdisj
  have hpHt : pLoc.height = 1 := by
    rw [IsLocalization.height_map_of_disjoint (vertexPrimeIdeal ℚ).primeCompl
        (rulingPrimeIdeal ℚ) hdisj, height_rulingPrimeIdeal ℚ]
  exact not_isPrincipal_atPrime_vertex ℚ
    (@UniqueFactorizationMonoid.isPrincipal_of_height_eq_one _ _ _ hUFD pLoc hpPrime hpHt)

/-- The affine quadric cone `Spec (ℚ[x₀, x₁, x₂] / (x₀ x₁ - x₂²))` is a normal variety over `ℚ`
whose vertex lies in the non-regular locus (hence normal, not smooth). -/
theorem quadricCone_normal_singular_witness_rat :
    IsNormalVarietyOver (X := quadricConeScheme ℚ) ℚ ∧
      (⟨vertexPrimeIdeal ℚ, inferInstance⟩ : quadricConeScheme ℚ) ∈
        nonRegularLocus (quadricConeScheme ℚ) ∧
      ¬ (quadricConeScheme ℚ).IsSmoothVarietyOver ℚ := by
  have hFT : Algebra.FiniteType ℚ (QuadricConeRing ℚ) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ _) Ideal.Quotient.mk_surjective
  have hNorm : IsNormalVarietyOver (X := quadricConeScheme ℚ) ℚ :=
    (isNormalVarietyOver_spec_iff ℚ _).mpr ⟨inferInstance, hFT, inferInstance⟩
  let v : quadricConeScheme ℚ := ⟨vertexPrimeIdeal ℚ, inferInstance⟩
  have hv : v ∈ nonRegularLocus (quadricConeScheme ℚ) := fun hreg ↦
    have : IsRegularLocalRing (Localization.AtPrime (vertexPrimeIdeal ℚ)) :=
      (isRegularLocalRing_stalk_Spec_iff _ v).mp (Scheme.mem_regularLocus.mp hreg)
    not_isRegularLocalRing_atPrime_vertex (S := Localization.AtPrime (vertexPrimeIdeal ℚ))
  exact ⟨hNorm, hv, fun hSm ↦ hv (mem_regularLocus.mpr (hSm.isRegularLocalRing_stalk (K := ℚ) v))⟩

/-- `Spec (NodeAlgebra ℚ 0)` has nonempty non-regular locus and is not a normal variety. -/
theorem nodeAlgebra_nonRegular_witness_rat :
    (nonRegularLocus (Spec (.of (TauCeti.NodeAlgebra ℚ 0)))).Nonempty ∧
      ¬ IsNormalVarietyOver (X := Spec (.of (TauCeti.NodeAlgebra ℚ 0))) ℚ := by
  have hne := normalLocus_spec_nodeAlgebra_rat_ne_univ
  have hnotNorm : ¬ IsNormalScheme (Spec (.of (TauCeti.NodeAlgebra ℚ 0))) :=
    fun h ↦ hne (normalLocus_eq_univ_iff.mpr h)
  have hreg_ne : (Spec (.of (TauCeti.NodeAlgebra ℚ 0))).regularLocus ≠ Set.univ :=
    fun h ↦ hne (Set.eq_univ_of_subset (regularLocus_subset_normalLocus _) h)
  exact ⟨Set.nonempty_compl.mpr hreg_ne, fun h ↦ hnotNorm h.toIsNormalScheme⟩

end Witnesses

end PaperLib.AlgebraicGeometry.Scheme

namespace PaperLib.AlgebraicGeometry.JetBundle

open _root_.AlgebraicGeometry (Scheme)

/-- On `ℚ[X]` over `ℚ`, `J¹_{ℚ[X]/ℚ}(ℚ[X])` is nontrivial of rank `2`, `j¹(X) ≠ 0`, and
`j¹(X²) - X • j¹(X) = ι(dX ⊗ₜ X)`. -/
private theorem firstJetModule_polynomial_rat_witness :
    Nontrivial (firstJetModule ℚ (Polynomial ℚ) (Polynomial ℚ)) ∧
      Module.rank (Polynomial ℚ) (firstJetModule ℚ (Polynomial ℚ) (Polynomial ℚ)) = 2 ∧
      jetMapAdd ℚ (Polynomial ℚ) (Polynomial ℚ) Polynomial.X ≠ 0 ∧
      jetMapAdd ℚ (Polynomial ℚ) (Polynomial ℚ) (Polynomial.X ^ 2) -
          (Polynomial.X : Polynomial ℚ) • jetMapAdd ℚ (Polynomial ℚ) (Polynomial ℚ) Polynomial.X =
        jetIncl ℚ (Polynomial ℚ) (Polynomial ℚ)
          (KaehlerDifferential.D ℚ (Polynomial ℚ) Polynomial.X ⊗ₜ[Polynomial ℚ] Polynomial.X) := by
  let e : firstJetModule ℚ (Polynomial ℚ) (Polynomial ℚ) ≃ₗ[Polynomial ℚ]
      Polynomial ℚ × Polynomial ℚ :=
    (firstJetModuleSelfEquiv ℚ (Polynomial ℚ)).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl (Polynomial ℚ) (Polynomial ℚ))
        (KaehlerDifferential.polynomialEquiv ℚ))
  have hrank : Module.rank (Polynomial ℚ) (firstJetModule ℚ (Polynomial ℚ) (Polynomial ℚ)) = 2 := by
    rw [e.rank_eq, rank_prod' (R := Polynomial ℚ), Module.rank_self (R := Polynomial ℚ),
      one_add_one_eq_two]
  have hX : jetMapAdd ℚ (Polynomial ℚ) (Polynomial ℚ) Polynomial.X ≠ 0 := fun h0 ↦
    Polynomial.X_ne_zero (congrArg DerivationJet.fst h0)
  have hsq : jetMapAdd ℚ (Polynomial ℚ) (Polynomial ℚ) (Polynomial.X ^ 2) -
      (Polynomial.X : Polynomial ℚ) • jetMapAdd ℚ (Polynomial ℚ) (Polynomial ℚ) Polynomial.X =
      jetIncl ℚ (Polynomial ℚ) (Polynomial ℚ)
        (KaehlerDifferential.D ℚ (Polynomial ℚ) Polynomial.X ⊗ₜ[Polynomial ℚ] Polynomial.X) := by
    rw [sq, ← smul_eq_mul, jetMapAdd_smul, add_sub_cancel_left]
  exact ⟨⟨⟨jetMapAdd ℚ (Polynomial ℚ) (Polynomial ℚ) Polynomial.X, 0, hX⟩⟩, hrank, hX, hsq⟩

end PaperLib.AlgebraicGeometry.JetBundle
