module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections

/-!
# Coordinate Projective Space, Global Regular Functions, and Coordinate Hyperplanes

For a commutative ring `R` and index type `ι`, this module constructs `coordProjectiveSpace R ι =
Proj R[Xᵢ | i ∈ ι]` over `Spec R`, compares it with `Proj (Sym_R (ι →₀ R))` and
`projectiveSpace R n`, computes its global regular functions `Γ(ℙ(ι; R), 𝒪) ≃+* R` and
nonemptiness criterion (`Nonempty ι ∧ Nontrivial R`), and establishes the coordinate hyperplane
closed immersions `coordHyperplaneι : ℙⁿ_R ↪ ℙⁿ⁺¹_R` together with their vanishing-locus images
and twisting-sheaf pullbacks.

## Main declarations

- `AlgebraicGeometry.coordProjectiveSpace`, `AlgebraicGeometry.coordProjectiveSpaceToSpec`,
  `AlgebraicGeometry.coordBasicOpen`, `AlgebraicGeometry.coordAwayι`.
- `AlgebraicGeometry.coordProjectiveSpaceIsoProjSymmetricAlgebra`,
  `AlgebraicGeometry.coordProjectiveSpaceFinIsoProjectiveSpace`,
  `AlgebraicGeometry.coordProjectiveSpaceFinIsoProjSymmetricAlgebra`.
- `AlgebraicGeometry.coordProjectiveSpaceGlobalSectionsRingEquiv`,
  `AlgebraicGeometry.projectiveSpaceGlobalSectionsRingEquiv`,
  `AlgebraicGeometry.nonempty_coordProjectiveSpace_iff`,
  `AlgebraicGeometry.isEmpty_coordProjectiveSpace_pempty`.
- `AlgebraicGeometry.coordHyperplaneEval`, `AlgebraicGeometry.coordHyperplaneGradedHom`,
  `AlgebraicGeometry.coordHyperplaneι`, `AlgebraicGeometry.range_coordHyperplaneι`,
  `AlgebraicGeometry.range_coordHyperplaneι_eq_compl_coordBasicOpen`,
  `AlgebraicGeometry.coordHyperplanePullbackTwistingSheafIso`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite HomogeneousLocalization
open scoped Pointwise

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

namespace AlgebraicGeometry

/-- Canonical scheme isomorphism `Spec B ≅ Spec A` induced by a ring equivalence `e : A ≃+* B`. -/
noncomputable def specRingEquivIso.{w} {A B : Type w} [CommRing A] [CommRing B]
    (e : A ≃+* B) : Spec (.of B) ≅ Spec (.of A) where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show e.toRingHom.comp e.symm.toRingHom = RingHom.id B from RingHom.ext e.apply_symm_apply,
      CommRingCat.ofHom_id, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show e.symm.toRingHom.comp e.toRingHom = RingHom.id A from RingHom.ext e.symm_apply_apply,
      CommRingCat.ofHom_id, Spec.map_id]

@[simp, grind =]
theorem specRingEquivIso_hom.{w} {A B : Type w} [CommRing A] [CommRing B] (e : A ≃+* B) :
    (specRingEquivIso e).hom = Spec.map (CommRingCat.ofHom e.toRingHom) := rfl

@[simp, grind =]
theorem specRingEquivIso_inv.{w} {A B : Type w} [CommRing A] [CommRing B] (e : A ≃+* B) :
    (specRingEquivIso e).inv = Spec.map (CommRingCat.ofHom e.symm.toRingHom) := rfl

section CoordProjectiveSpace

variable (R : Type (max u v)) [CommRing R] (ι : Type v)

/-- The `ι`-indexed coordinate projective space `ℙ(ι; R) = Proj R[Xᵢ | i ∈ ι]` over `R`. -/
noncomputable def coordProjectiveSpace : Scheme.{max u v} :=
  Proj (MvPolynomial.homogeneousSubmodule ι R)

/-- Unfolding equation for `coordProjectiveSpace`. -/
theorem coordProjectiveSpace_def :
    coordProjectiveSpace R ι = Proj (MvPolynomial.homogeneousSubmodule ι R) := rfl

/-- Structure morphism `π_{ι, R} : coordProjectiveSpace R ι ⟶ Spec (.of R)`. -/
noncomputable def coordProjectiveSpaceToSpec : coordProjectiveSpace R ι ⟶ Spec (.of R) :=
  Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι R)

/-- Unfolding equation for `coordProjectiveSpaceToSpec`. -/
theorem coordProjectiveSpaceToSpec_def :
    coordProjectiveSpaceToSpec R ι = Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι R) := rfl

/-- `coordProjectiveSpace R ι` is a scheme over `Spec (.of R)` via `coordProjectiveSpaceToSpec`. -/
noncomputable instance instOverCoordProjectiveSpace :
    (coordProjectiveSpace R ι).Over (Spec (.of R)) := ⟨coordProjectiveSpaceToSpec R ι⟩

/-- The canonical `Scheme.Over` morphism on `coordProjectiveSpace R ι` is
`coordProjectiveSpaceToSpec R ι`. -/
theorem over_coordProjectiveSpace :
    (coordProjectiveSpace R ι ↘ Spec (.of R)) = coordProjectiveSpaceToSpec R ι := rfl

/-- For any finite index type `ι`, `coordProjectiveSpaceToSpec R ι` is proper. -/
instance instIsProperCoordProjectiveSpaceToSpec [Finite ι] :
    IsProper (coordProjectiveSpaceToSpec R ι) := by
  have : Algebra.IsIntegral R (MvPolynomial.homogeneousSubmodule ι R 0) :=
    Algebra.isIntegral_of_surjective fun x ↦ ⟨x.val.coeff 0, Subtype.ext <| by
      rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
      exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        ((MvPolynomial.totalDegree_zero_iff_isHomogeneous ι).mpr
          ((MvPolynomial.mem_homogeneousSubmodule 0 x.val).mp x.property))).symm⟩
  exact Proj.isProper_toSpecCoeff (MvPolynomial.homogeneousSubmodule ι R)

/-- Every variable `Xᵢ` has homogeneous total degree `1` in `R[Xⱼ | j ∈ ι]`. -/
theorem X_mem_homogeneousSubmodule_one (i : ι) :
    (MvPolynomial.X i : MvPolynomial ι R) ∈ MvPolynomial.homogeneousSubmodule ι R 1 :=
  (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X R i)

/-- The `i`-th standard affine open `D₊(Xᵢ)` inside `coordProjectiveSpace R ι`. -/
noncomputable def coordBasicOpen (i : ι) : (coordProjectiveSpace R ι).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.X i)

/-- Unfolding equation for `coordBasicOpen`. -/
theorem coordBasicOpen_def (i : ι) :
    coordBasicOpen R ι i =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.X i) := rfl

/-- Standard affine chart open immersion `Spec (R[Xⱼ]_{(Xᵢ)}) ⟶ coordProjectiveSpace R ι`. -/
noncomputable def coordAwayι (i : ι) :
    Spec (.of (Away (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.X i))) ⟶
      coordProjectiveSpace R ι :=
  Proj.awayι (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.X i)
    (X_mem_homogeneousSubmodule_one R ι i) Nat.one_pos

/-- `coordAwayι R ι i` is an open immersion. -/
instance instIsOpenImmersionCoordAwayι (i : ι) : IsOpenImmersion (coordAwayι R ι i) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι _ (MvPolynomial.X i) _ Nat.one_pos))

@[simp, grind =]
theorem opensRange_coordAwayι (i : ι) : (coordAwayι R ι i).opensRange = coordBasicOpen R ι i :=
  Proj.opensRange_awayι _ _ (X_mem_homogeneousSubmodule_one R ι i) Nat.one_pos

@[reassoc (attr := simp)]
theorem coordAwayι_toSpec (i : ι) :
    coordAwayι R ι i ≫ coordProjectiveSpaceToSpec R ι =
      Spec.map (CommRingCat.ofHom
        (algebraMap R (Away (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.X i)))) :=
  Proj.awayι_toSpecCoeff _ (X_mem_homogeneousSubmodule_one R ι i) Nat.one_pos

/-- The standard degree-`1` coordinate opens `D₊(Xᵢ)` cover `coordProjectiveSpace R ι`. -/
theorem iSup_coordBasicOpen : ⨆ i : ι, coordBasicOpen R ι i = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' _ (fun i : ι ↦ MvPolynomial.X i)
    (fun i ↦ ⟨1, X_mem_homogeneousSubmodule_one R ι i⟩) (top_unique ?_)
  rintro p -
  induction p using MvPolynomial.induction_on with
  | C r =>
    exact Subalgebra.algebraMap_mem _ (algebraMap R (MvPolynomial.homogeneousSubmodule ι R 0) r)
  | add f g hf hg => exact add_mem hf hg
  | mul_X f i hf => exact mul_mem hf (Algebra.subset_adjoin ⟨i, rfl⟩)

private noncomputable def symToMvGradedHom :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R (ι →₀ R) →+*ᵍ
      MvPolynomial.homogeneousSubmodule ι R where
  toRingHom := (SymmetricAlgebra.equivMvPolynomial
    (Finsupp.basisSingleOne (R := R) (ι := ι))).toRingHom
  map_mem {d x} hx := (MvPolynomial.mem_homogeneousSubmodule d _).mpr
    ((SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R (ι →₀ R)
      Finsupp.basisSingleOne d x).mpr hx)

private noncomputable def mvToSymGradedHom :
    MvPolynomial.homogeneousSubmodule ι R →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R (ι →₀ R) where
  toRingHom := (SymmetricAlgebra.equivMvPolynomial
    (Finsupp.basisSingleOne (R := R) (ι := ι))).symm.toRingHom
  map_mem {d x} hx := (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R (ι →₀ R)
    Finsupp.basisSingleOne d _).mp <| by
      change (SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne
        ((SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne).symm x)).IsHomogeneous d
      rw [AlgEquiv.apply_symm_apply]; exact (MvPolynomial.mem_homogeneousSubmodule d x).mp hx

/-- Canonical `Spec R`-isomorphism `coordProjectiveSpace R ι ≅ Proj (Sym_R (ι →₀ R))` induced by
`Sym_R (R^(ι)) ≃ₐ[R] R[Xᵢ | i ∈ ι]` on the standard basis. -/
@[no_expose]
noncomputable def coordProjectiveSpaceIsoProjSymmetricAlgebra :
    coordProjectiveSpace R ι ≅ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (ι →₀ R)) :=
  Proj.mapIso (symToMvGradedHom R ι) (mvToSymGradedHom R ι)
    (SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne).apply_symm_apply
    (SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne).symm_apply_apply

/-- The forward morphism of `coordProjectiveSpaceIsoProjSymmetricAlgebra` is over `Spec (.of R)`. -/
instance instIsOverCoordProjectiveSpaceIsoProjSymmetricAlgebraHom :
    Scheme.Hom.IsOver (coordProjectiveSpaceIsoProjSymmetricAlgebra R ι).hom (Spec (.of R)) where
  comp_over := by
    have hr : Function.RightInverse (mvToSymGradedHom R ι) (symToMvGradedHom R ι) :=
      (SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne).apply_symm_apply
    have hl : Function.LeftInverse (mvToSymGradedHom R ι) (symToMvGradedHom R ι) :=
      (SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne).symm_apply_apply
    change (Proj.mapIso (symToMvGradedHom R ι) (mvToSymGradedHom R ι) hr hl).hom ≫
      TauCeti.SymmetricAlgebra.projToSpec R (ι →₀ R) = coordProjectiveSpaceToSpec R ι
    rw [TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def, Proj.mapIso_hom]
    exact Proj.map_toSpecCoeff _ (symToMvGradedHom R ι) _ fun r ↦
      Subtype.ext ((SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne).commutes r)

/-- The inverse morphism of `coordProjectiveSpaceIsoProjSymmetricAlgebra` is over `Spec (.of R)`. -/
instance instIsOverCoordProjectiveSpaceIsoProjSymmetricAlgebraInv :
    Scheme.Hom.IsOver (coordProjectiveSpaceIsoProjSymmetricAlgebra R ι).inv (Spec (.of R)) where
  comp_over := by
    rw [Iso.inv_comp_eq,
      ← comp_over (coordProjectiveSpaceIsoProjSymmetricAlgebra R ι).hom (Spec (.of R))]

end CoordProjectiveSpace

section FinModelComparison

variable (R : Type u) [CommRing R] (n : ℕ)

local notation3 "botHomIdeal" R:arg n:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))

private noncomputable def quotBotToMvGradedHom :
    (botHomIdeal R n).quotientGrading →+*ᵍ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R where
  toRingHom := (AlgEquiv.quotientBot R (MvPolynomial (Fin (n + 1)) R)).toRingHom
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    change ((AlgEquiv.quotientBot R (MvPolynomial (Fin (n + 1)) R))
      (Ideal.Quotient.mk ⊥ p)).IsHomogeneous d
    rw [AlgEquiv.quotientBot_mk]; exact (MvPolynomial.mem_homogeneousSubmodule d p).mp hp

private noncomputable def mvToQuotBotGradedHom :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R →+*ᵍ (botHomIdeal R n).quotientGrading where
  toRingHom := (AlgEquiv.quotientBot R (MvPolynomial (Fin (n + 1)) R)).symm.toRingHom
  map_mem {_ _} hx := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ ⊥ hx

/-- Canonical `Spec R`-isomorphism `Φ_{n, R} : coordProjectiveSpace R (Fin (n + 1)) ≅
projectiveSpace R n` induced by `R[X₀, …, Xₙ] ≃ₐ[R] R[X₀, …, Xₙ] ⧸ (0)`. -/
@[no_expose]
noncomputable def coordProjectiveSpaceFinIsoProjectiveSpace :
    coordProjectiveSpace R (Fin (n + 1)) ≅ projectiveSpace R n :=
  Proj.mapIso (quotBotToMvGradedHom R n) (mvToQuotBotGradedHom R n)
    (AlgEquiv.quotientBot R (MvPolynomial (Fin (n + 1)) R)).apply_symm_apply
    (AlgEquiv.quotientBot R (MvPolynomial (Fin (n + 1)) R)).symm_apply_apply

/-- The forward morphism of `coordProjectiveSpaceFinIsoProjectiveSpace` is over `Spec (.of R)`. -/
instance instIsOverCoordProjectiveSpaceFinIsoProjectiveSpaceHom :
    Scheme.Hom.IsOver (coordProjectiveSpaceFinIsoProjectiveSpace R n).hom (Spec (.of R)) where
  comp_over := by
    rw [over_projectiveSpace]
    have hr : Function.RightInverse (mvToQuotBotGradedHom R n) (quotBotToMvGradedHom R n) :=
      (AlgEquiv.quotientBot R (MvPolynomial (Fin (n + 1)) R)).apply_symm_apply
    have hl : Function.LeftInverse (mvToQuotBotGradedHom R n) (quotBotToMvGradedHom R n) :=
      (AlgEquiv.quotientBot R (MvPolynomial (Fin (n + 1)) R)).symm_apply_apply
    change (Proj.mapIso (quotBotToMvGradedHom R n) (mvToQuotBotGradedHom R n) hr hl).hom ≫
      Proj.toSpecCoeff (botHomIdeal R n).quotientGrading =
        coordProjectiveSpaceToSpec R (Fin (n + 1))
    rw [Proj.mapIso_hom]
    exact Proj.map_toSpecCoeff _ (quotBotToMvGradedHom R n) _
      fun r ↦ Subtype.ext ((AlgEquiv.quotientBot R (MvPolynomial (Fin (n + 1)) R)).commutes r)

/-- The inverse morphism of `coordProjectiveSpaceFinIsoProjectiveSpace` is over `Spec (.of R)`. -/
instance instIsOverCoordProjectiveSpaceFinIsoProjectiveSpaceInv :
    Scheme.Hom.IsOver (coordProjectiveSpaceFinIsoProjectiveSpace R n).inv (Spec (.of R)) where
  comp_over := by
    rw [Iso.inv_comp_eq,
      ← comp_over (coordProjectiveSpaceFinIsoProjectiveSpace R n).hom (Spec (.of R))]

/-- Three-way model comparison `coordProjectiveSpace R (Fin (n + 1)) ≅
Proj (Sym_R (Fin (n + 1) → R))` over `Spec (.of R)`. -/
@[no_expose]
noncomputable def coordProjectiveSpaceFinIsoProjSymmetricAlgebra :
    coordProjectiveSpace R (Fin (n + 1)) ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) :=
  coordProjectiveSpaceFinIsoProjectiveSpace R n ≪≫
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).symm

/-- The forward morphism of `coordProjectiveSpaceFinIsoProjSymmetricAlgebra` is over `Spec R`. -/
instance instIsOverCoordProjectiveSpaceFinIsoProjSymmetricAlgebraHom :
    Scheme.Hom.IsOver (coordProjectiveSpaceFinIsoProjSymmetricAlgebra R n).hom (Spec (.of R)) where
  comp_over := by
    change ((coordProjectiveSpaceFinIsoProjectiveSpace R n).hom ≫
      (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).inv) ≫ _ = _
    rw [Category.assoc,
      comp_over (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).inv
        (Spec (.of R)),
      comp_over (coordProjectiveSpaceFinIsoProjectiveSpace R n).hom (Spec (.of R))]

/-- The inverse morphism of `coordProjectiveSpaceFinIsoProjSymmetricAlgebra` is over `Spec R`. -/
instance instIsOverCoordProjectiveSpaceFinIsoProjSymmetricAlgebraInv :
    Scheme.Hom.IsOver (coordProjectiveSpaceFinIsoProjSymmetricAlgebra R n).inv (Spec (.of R)) where
  comp_over := by
    rw [Iso.inv_comp_eq,
      ← comp_over (coordProjectiveSpaceFinIsoProjSymmetricAlgebra R n).hom (Spec (.of R))]

end FinModelComparison

section GlobalSectionsAndNonemptiness

variable (R : Type (max u v)) [CommRing R] (ι : Type v)

/-- When `ι` is a subsingleton containing `i₀`, `coordBasicOpen R ι i₀ = ⊤`. -/
theorem coordBasicOpen_eq_top_of_subsingleton [Subsingleton ι] (i₀ : ι) :
    coordBasicOpen R ι i₀ = ⊤ := by
  have hsup := iSup_coordBasicOpen R ι
  have : Unique ι := ⟨⟨i₀⟩, fun j ↦ Subsingleton.elim j i₀⟩
  rwa [ciSup_unique, Subsingleton.elim (default : ι) i₀] at hsup

private theorem isIso_coordProjectiveSpaceToSpec_of_subsingleton [Subsingleton ι] (i₀ : ι) :
    IsIso (coordProjectiveSpaceToSpec R ι) := by
  let e : ι ≃ Fin 1 := ⟨fun _ ↦ 0, fun _ ↦ i₀, fun j ↦ Subsingleton.elim i₀ j,
    fun x ↦ Subsingleton.elim 0 x⟩
  let f : MvPolynomial.homogeneousSubmodule (Fin 1) R →+*ᵍ
      MvPolynomial.homogeneousSubmodule ι R :=
    { toRingHom := (MvPolynomial.renameEquiv R e.symm).toRingHom
      map_mem := fun {_ _} hx ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx).rename_isHomogeneous }
  let g : MvPolynomial.homogeneousSubmodule ι R →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 1) R :=
    { toRingHom := (MvPolynomial.renameEquiv R e).toRingHom
      map_mem := fun {_ _} hx ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx).rename_isHomogeneous }
  have hr : Function.RightInverse g f := (MvPolynomial.renameEquiv R e.symm).apply_symm_apply
  have hl : Function.LeftInverse g f := (MvPolynomial.renameEquiv R e.symm).symm_apply_apply
  let iso1 : coordProjectiveSpace R ι ≅ projectiveSpace R 0 :=
    Proj.mapIso f g hr hl ≪≫ coordProjectiveSpaceFinIsoProjectiveSpace R 0
  have hover1 : iso1.hom ≫ (projectiveSpace R 0 ↘ Spec (.of R)) =
      coordProjectiveSpaceToSpec R ι := by
    have hcomp : iso1.hom ≫ (projectiveSpace R 0 ↘ Spec (.of R)) =
        (Proj.mapIso f g hr hl).hom ≫ coordProjectiveSpaceToSpec R (Fin 1) := by
      dsimp only [iso1, Iso.trans_hom]
      exact (Category.assoc _ _ _).trans (congrArg ((Proj.mapIso f g hr hl).hom ≫ ·)
        (comp_over (coordProjectiveSpaceFinIsoProjectiveSpace R 0).hom (Spec (.of R))))
    rw [hcomp, coordProjectiveSpaceToSpec_def, coordProjectiveSpaceToSpec_def, Proj.mapIso_hom]
    exact Proj.map_toSpecCoeff _ f _ fun r ↦
      Subtype.ext ((MvPolynomial.renameEquiv R e.symm).commutes r)
  let j0 := projectiveSpaceChartι R 0 0
  have htop0 : projectiveSpaceBasicOpen R 0 0 = ⊤ := by
    have hsup := iSup_projectiveSpaceBasicOpen R 0
    let _ : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    rw [ciSup_unique] at hsup
    exact Subsingleton.elim (0 : Fin (0 + 1)) default ▸ hsup
  have hj0_range : Set.range j0 = Set.range (𝟙 (projectiveSpace R 0)) := by
    change (j0.opensRange : Set (projectiveSpace R 0)) = _
    rw [opensRange_projectiveSpaceChartι, htop0]
    exact Set.ext fun x ↦ ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ trivial⟩
  have hj0_eq : (IsOpenImmersion.isoOfRangeEq j0 (𝟙 _) hj0_range).hom = j0 := by
    have h := IsOpenImmersion.isoOfRangeEq_hom_fac j0 (𝟙 _) hj0_range
    rwa [Category.comp_id] at h
  have : IsIso j0 := hj0_eq ▸ inferInstance
  let eEmpty := specRingEquivIso (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv
  have hfac0 : (projectiveSpaceChartIsoSpec R 0 0).hom ≫ eEmpty.inv ≫
      Spec.map (CommRingCat.ofHom (RingHom.id R)) = j0 ≫ (projectiveSpace R 0 ↘ Spec (.of R)) := by
    rw [comp_over j0 (Spec (.of R)), ← comp_over (projectiveSpaceChartIsoSpec R 0 0).hom
      (Spec (.of R))]
    refine congrArg ((projectiveSpaceChartIsoSpec R 0 0).hom ≫ ·) ?_
    rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.commutes))
  have : IsIso (j0 ≫ (projectiveSpace R 0 ↘ Spec (.of R))) := by
    rw [← hfac0, CommRingCat.ofHom_id, Spec.map_id]; infer_instance
  have : IsIso (projectiveSpace R 0 ↘ Spec (.of R)) := IsIso.of_isIso_comp_left j0 _
  rw [← hover1]; infer_instance

private theorem bijective_appTop_coordProjectiveSpaceToSpec [Nonempty ι] :
    Function.Bijective
      (((Scheme.ΓSpecIso (.of R)).inv ≫ (coordProjectiveSpaceToSpec R ι).appTop).hom) := by
  by_cases hsub : Subsingleton ι
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have := isIso_coordProjectiveSpaceToSpec_of_subsingleton R ι i₀
    have : IsIso ((coordProjectiveSpaceToSpec R ι).appTop) :=
      inferInstanceAs (IsIso (Scheme.Hom.app (coordProjectiveSpaceToSpec R ι) ⊤))
    exact (ConcreteCategory.isIso_iff_bijective
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (coordProjectiveSpaceToSpec R ι).appTop)).mp inferInstance
  · have : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hsub
    let symHom := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (ι →₀ R)
    have hbij0 := TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_top 0
      (Finsupp.basisSingleOne (R := R) (ι := ι))
    have hsym : Function.Bijective (((Scheme.ΓSpecIso (.of R)).inv ≫
        (TauCeti.SymmetricAlgebra.projToSpec R (ι →₀ R)).appTop).hom) := by
      let φ : R →+* Γ(Proj symHom, ⊤) :=
        ((Scheme.ΓSpecIso (.of R)).inv ≫
          (TauCeti.SymmetricAlgebra.projToSpec R (ι →₀ R)).appTop).hom
      have hcomp : (Proj.sectionsLinearEquivTwistingSheafZero symHom ⊤) ∘ φ =
          (Proj.toTwistingSheaf symHom (rfl : (0 : ℤ) = 0) ⊤) ∘ algebraMap R (symHom 0) := by
        ext r : 1; refine Proj.twistingSheaf.ext fun x ↦ ?_
        change (((TauCeti.SymmetricAlgebra.projToSpec R (ι →₀ R)).appTop
          ((Scheme.ΓSpecIso (.of R)).inv r)).val x).val =
          Localization.mk ((algebraMap R (symHom 0) r : SymmetricAlgebra R (ι →₀ R))) 1
        rw [TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def,
          SetLike.GradeZero.coe_algebraMap]
        exact Proj.val_toSpecCoeff_appTop_apply symHom r x
      have halg : Function.Bijective (algebraMap R (symHom 0)) := by
        have h_eq : ⇑(TauCeti.SymmetricAlgebra.homogeneousSubmoduleZeroEquiv R (ι →₀ R)).symm =
            algebraMap R (symHom 0) := funext fun r ↦ Subtype.ext <| by
          simpa only [SetLike.GradeZero.coe_algebraMap] using
            TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleZeroEquiv_symm_apply R (ι →₀ R) r
        exact h_eq ▸
          (TauCeti.SymmetricAlgebra.homogeneousSubmoduleZeroEquiv R (ι →₀ R)).symm.bijective
      exact ((Proj.sectionsLinearEquivTwistingSheafZero symHom ⊤).bijective.of_comp_iff' φ).mp
        (hcomp ▸ hbij0.comp halg)
    have hover := comp_over (coordProjectiveSpaceIsoProjSymmetricAlgebra R ι).hom (Spec (.of R))
    rw [over_coordProjectiveSpace, TauCeti.SymmetricAlgebra.over_eq_projToSpec] at hover
    rw [← hover, Scheme.Hom.comp_appTop, ← Category.assoc, CommRingCat.hom_comp]
    have : IsIso ((coordProjectiveSpaceIsoProjSymmetricAlgebra R ι).hom.appTop) :=
      inferInstanceAs
        (IsIso (Scheme.Hom.app (coordProjectiveSpaceIsoProjSymmetricAlgebra R ι).hom ⊤))
    exact ((ConcreteCategory.isIso_iff_bijective
      (coordProjectiveSpaceIsoProjSymmetricAlgebra R ι).hom.appTop).mp inferInstance).comp hsym

/-- Whenever `ι` is nonempty, pullback along `coordProjectiveSpaceToSpec R ι` induces a ring
isomorphism `R ≃+* Γ(coordProjectiveSpace R ι, ⊤)`. -/
@[no_expose]
noncomputable def coordProjectiveSpaceGlobalSectionsRingEquiv [Nonempty ι] :
    R ≃+* Γ(coordProjectiveSpace R ι, ⊤) :=
  RingEquiv.ofBijective
    (((Scheme.ΓSpecIso (.of R)).inv ≫ (coordProjectiveSpaceToSpec R ι).appTop).hom)
    (bijective_appTop_coordProjectiveSpaceToSpec R ι)

@[simp, grind =]
theorem coordProjectiveSpaceGlobalSectionsRingEquiv_apply [Nonempty ι] (r : R) :
    coordProjectiveSpaceGlobalSectionsRingEquiv R ι r =
      (coordProjectiveSpaceToSpec R ι).appTop ((Scheme.ΓSpecIso (.of R)).inv r) := by
  dsimp [coordProjectiveSpaceGlobalSectionsRingEquiv]

/-- `coordProjectiveSpace R ι` is nonempty iff `ι` is nonempty and `R` is nontrivial. -/
theorem nonempty_coordProjectiveSpace_iff :
    Nonempty (coordProjectiveSpace R ι) ↔ Nonempty ι ∧ Nontrivial R := by
  constructor
  · rintro ⟨x⟩
    let P : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule ι R) := x
    refine ⟨?_, (PrimeSpectrum.nonempty_iff_nontrivial (R := R)).mp
      ⟨coordProjectiveSpaceToSpec R ι x⟩⟩
    by_contra hempty; have : IsEmpty ι := not_nonempty_iff.mp hempty
    apply P.not_irrelevant_le
    change (HomogeneousIdeal.irrelevant _).toIdeal ≤ P.asHomogeneousIdeal.toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]; intro d hd p hp
    have hp' := (MvPolynomial.mem_homogeneousSubmodule d p).mp hp
    have hp0 : p = 0 := by
      ext s; rw [show s = 0 from Finsupp.ext fun i ↦ isEmptyElim i]; change p.coeff 0 = 0
      by_contra hne; have hdeg := hp' hne; rw [map_zero] at hdeg; omega
    rw [hp0]; exact zero_mem _
  · rintro ⟨⟨i₀⟩, hnt⟩
    obtain ⟨q⟩ := (PrimeSpectrum.nonempty_iff_nontrivial (R := R)).mpr hnt
    classical
    let φ : MvPolynomial ι R →+* R := MvPolynomial.eval (Pi.single i₀ 1)
    have hunit : IsUnit (φ (MvPolynomial.X i₀)) := by
      change IsUnit (MvPolynomial.eval (Pi.single i₀ (1 : R)) (MvPolynomial.X i₀))
      rw [MvPolynomial.eval_X, Pi.single_eq_same]; exact isUnit_one
    exact ⟨(Spec.map (CommRingCat.ofHom (Away.lift (MvPolynomial.homogeneousSubmodule ι R)
      φ hunit)) ≫ coordAwayι R ι i₀) q⟩

end GlobalSectionsAndNonemptiness

/-- For every `n : ℕ`, pullback along `projectiveSpace R n ↘ Spec (.of R)` induces a ring
isomorphism `R ≃+* Γ(projectiveSpace R n, ⊤)`. -/
@[no_expose]
noncomputable def projectiveSpaceGlobalSectionsRingEquiv (R : Type u) [CommRing R] (n : ℕ) :
    R ≃+* Γ(projectiveSpace R n, ⊤) :=
  RingEquiv.ofBijective
    (((Scheme.ΓSpecIso (.of R)).inv ≫ (projectiveSpace R n ↘ Spec (.of R)).appTop).hom) <| by
      have hover : (coordProjectiveSpaceFinIsoProjectiveSpace R n).inv ≫
          coordProjectiveSpaceToSpec R (Fin (n + 1)) = (projectiveSpace R n ↘ Spec (.of R)) :=
        comp_over (coordProjectiveSpaceFinIsoProjectiveSpace R n).inv (Spec (.of R))
      rw [← hover, Scheme.Hom.comp_appTop, ← Category.assoc, CommRingCat.hom_comp]
      have : IsIso ((coordProjectiveSpaceFinIsoProjectiveSpace R n).inv.appTop) :=
        inferInstanceAs
          (IsIso (Scheme.Hom.app (coordProjectiveSpaceFinIsoProjectiveSpace R n).inv ⊤))
      exact ((ConcreteCategory.isIso_iff_bijective
        (coordProjectiveSpaceFinIsoProjectiveSpace R n).inv.appTop).mp inferInstance).comp
        (bijective_appTop_coordProjectiveSpaceToSpec R (Fin (n + 1)))

@[simp, grind =]
theorem projectiveSpaceGlobalSectionsRingEquiv_apply (R : Type u) [CommRing R] (n : ℕ) (r : R) :
    projectiveSpaceGlobalSectionsRingEquiv R n r =
      (projectiveSpace R n ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv r) := by
  dsimp [projectiveSpaceGlobalSectionsRingEquiv]

section CoordinateHyperplanes

variable (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 2))

/-- Surjective `R`-algebra evaluation homomorphism `εᵢ : R[X₀, …, Xₙ₊₁] →ₐ[R] R[Y₀, …, Yₙ]`
sending `Xᵢ ↦ 0` and `X_{i.succAbove j} ↦ Yⱼ`. -/
noncomputable def coordHyperplaneEval :
    MvPolynomial (Fin (n + 2)) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  MvPolynomial.aeval (i.insertNth 0 MvPolynomial.X)

/-- Unfolding equation for `coordHyperplaneEval`. -/
theorem coordHyperplaneEval_def :
    coordHyperplaneEval R n i = MvPolynomial.aeval (i.insertNth 0 MvPolynomial.X) := rfl

/-- Action of `coordHyperplaneEval R n i` on scalar polynomials `C r`. -/
@[grind =]
theorem coordHyperplaneEval_C (r : R) :
    coordHyperplaneEval R n i (MvPolynomial.C r) = MvPolynomial.C r := MvPolynomial.aeval_C _ r

@[simp, grind =]
theorem coordHyperplaneEval_X_self : coordHyperplaneEval R n i (MvPolynomial.X i) = 0 := by
  rw [coordHyperplaneEval_def, MvPolynomial.aeval_X, Fin.insertNth_apply_same]

@[simp, grind =]
theorem coordHyperplaneEval_X_succAbove (j : Fin (n + 1)) :
    coordHyperplaneEval R n i (MvPolynomial.X (i.succAbove j)) = MvPolynomial.X j := by
  rw [coordHyperplaneEval_def, MvPolynomial.aeval_X, Fin.insertNth_apply_succAbove]

/-- `coordHyperplaneEval R n i` is surjective, with section `MvPolynomial.rename i.succAbove`. -/
theorem surjective_coordHyperplaneEval : Function.Surjective (coordHyperplaneEval R n i) :=
  fun p ↦ ⟨MvPolynomial.rename i.succAbove p, by
    rw [coordHyperplaneEval_def, MvPolynomial.aeval_rename, Fin.insertNth_comp_succAbove,
      MvPolynomial.aeval_X_left_apply]⟩

/-- The kernel of `coordHyperplaneEval R n i` is the principal ideal `(Xᵢ)`. -/
theorem ker_coordHyperplaneEval :
    RingHom.ker (coordHyperplaneEval R n i).toRingHom = Ideal.span {MvPolynomial.X i} := by
  apply le_antisymm
  · intro p hp; rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp
    let s : MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin (n + 2)) R :=
      MvPolynomial.rename i.succAbove
    have hdiff : ∀ q, q - s (coordHyperplaneEval R n i q) ∈ Ideal.span {MvPolynomial.X i} := by
      intro q; induction q using MvPolynomial.induction_on with
      | C r => simp [s]
      | add f g hf hg =>
        rw [show f + g - s (coordHyperplaneEval R n i (f + g)) =
          (f - s (coordHyperplaneEval R n i f)) + (g - s (coordHyperplaneEval R n i g)) by
          rw [map_add, map_add]; ring]
        exact Ideal.add_mem _ hf hg
      | mul_X f k hf =>
        refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
        · simp only [map_mul, coordHyperplaneEval_X_self, mul_zero, map_zero, sub_zero]
          exact Ideal.mul_mem_left _ f (Ideal.subset_span (Set.mem_singleton _))
        · rw [show f * MvPolynomial.X (i.succAbove j) -
              s (coordHyperplaneEval R n i (f * MvPolynomial.X (i.succAbove j))) =
              (f - s (coordHyperplaneEval R n i f)) * MvPolynomial.X (i.succAbove j) by
            rw [map_mul, map_mul,
              show s (coordHyperplaneEval R n i (MvPolynomial.X (i.succAbove j))) =
                MvPolynomial.X (i.succAbove j) by simp [s], sub_mul]]
          exact Ideal.mul_mem_right _ _ hf
    simpa [hp] using hdiff p
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coordHyperplaneEval_X_self]

/-- Graded ring homomorphism `R[X₀, …, Xₙ₊₁] →+*ᵍ R[Y₀, …, Yₙ]` underlying
`coordHyperplaneEval R n i`. -/
noncomputable def coordHyperplaneGradedHom :
    MvPolynomial.homogeneousSubmodule (Fin (n + 2)) R →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R where
  toRingHom := (coordHyperplaneEval R n i).toRingHom
  map_mem {d p} hp := by
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
    change (MvPolynomial.eval₂ MvPolynomial.C (i.insertNth 0 MvPolynomial.X) p).IsHomogeneous d
    let vars : Fin (n + 2) → MvPolynomial (Fin (n + 1)) R :=
      Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin (n + 1)) R) i 0 MvPolynomial.X
    have hvars : ∀ k, (vars k).IsHomogeneous 1 := Fin.succAboveCases i
      (by dsimp [vars]; rw [Fin.insertNth_apply_same]; exact MvPolynomial.isHomogeneous_zero _ _ 1)
      (fun j ↦ by
        dsimp [vars]; rw [Fin.insertNth_apply_succAbove]; exact MvPolynomial.isHomogeneous_X R j)
    simpa only [one_mul] using hp.eval₂ MvPolynomial.C vars
      (fun r ↦ MvPolynomial.isHomogeneous_C _ r) hvars

/-- Unfolding equation for `(coordHyperplaneGradedHom R n i).toRingHom`. -/
theorem coordHyperplaneGradedHom_def :
    (coordHyperplaneGradedHom R n i).toRingHom = (coordHyperplaneEval R n i).toRingHom := rfl

@[simp, grind =]
theorem coordHyperplaneGradedHom_apply (p : MvPolynomial (Fin (n + 2)) R) :
    coordHyperplaneGradedHom R n i p = coordHyperplaneEval R n i p := rfl

/-- `coordHyperplaneGradedHom R n i` is surjective. -/
theorem surjective_coordHyperplaneGradedHom :
    Function.Surjective (coordHyperplaneGradedHom R n i) :=
  surjective_coordHyperplaneEval R n i

/-- The `i`-th coordinate hyperplane immersion
`η_{n, i} : coordProjectiveSpace R (Fin (n + 1)) ⟶ coordProjectiveSpace R (Fin (n + 2))`. -/
noncomputable def coordHyperplaneι :
    coordProjectiveSpace R (Fin (n + 1)) ⟶ coordProjectiveSpace R (Fin (n + 2)) :=
  Proj.map (coordHyperplaneGradedHom R n i)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (surjective_coordHyperplaneGradedHom R n i))

/-- Unfolding equation for `coordHyperplaneι`. -/
theorem coordHyperplaneι_def :
    coordHyperplaneι R n i = Proj.map (coordHyperplaneGradedHom R n i)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (surjective_coordHyperplaneGradedHom R n i)) := rfl

/-- Every coordinate hyperplane morphism `coordHyperplaneι R n i` is a closed immersion. -/
instance instIsClosedImmersionCoordHyperplaneι : IsClosedImmersion (coordHyperplaneι R n i) :=
  Proj.isClosedImmersion_map (coordHyperplaneGradedHom R n i) _
    (surjective_coordHyperplaneGradedHom R n i)

/-- Every coordinate hyperplane immersion `coordHyperplaneι R n i` is over `Spec (.of R)`. -/
instance instIsOverCoordHyperplaneι :
    Scheme.Hom.IsOver (coordHyperplaneι R n i) (Spec (.of R)) where
  comp_over := Proj.map_toSpecCoeff _ (coordHyperplaneGradedHom R n i) _ fun r ↦
    Subtype.ext ((coordHyperplaneEval R n i).commutes r)

/-- The set-theoretic image of `coordHyperplaneι R n i` equals `V₊(Xᵢ)`. -/
theorem range_coordHyperplaneι :
    Set.range (coordHyperplaneι R n i) =
      ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) R)
        {MvPolynomial.X i} := by
  ext x
  let P : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) R) := x
  change x ∈ Set.range (coordHyperplaneι R n i) ↔
    P ∈ ProjectiveSpectrum.zeroLocus _ {MvPolynomial.X i}
  rw [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  refine ⟨?_, fun hxi ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    change coordHyperplaneEval R n i (MvPolynomial.X i) ∈
      (y : ProjectiveSpectrum _).asHomogeneousIdeal
    rw [coordHyperplaneEval_X_self]; exact zero_mem _
  · let JH := P.asHomogeneousIdeal.map (coordHyperplaneGradedHom R n i)
    have hker_le : RingHom.ker (coordHyperplaneEval R n i).toRingHom ≤
        P.asHomogeneousIdeal.toIdeal := by
      rw [ker_coordHyperplaneEval, Ideal.span_singleton_le_iff_mem]; exact hxi
    have hcomap : Ideal.comap (coordHyperplaneEval R n i).toRingHom JH.toIdeal =
        P.asHomogeneousIdeal.toIdeal :=
      Ideal.comap_map_of_surjective (coordHyperplaneEval R n i).toRingHom
        (surjective_coordHyperplaneEval R n i) _ |>.trans (sup_eq_left.mpr hker_le)
    have hP_prime : P.asHomogeneousIdeal.toIdeal.IsPrime := P.isPrime
    have hJH_prime : JH.toIdeal.IsPrime :=
      Ideal.map_isPrime_of_surjective (surjective_coordHyperplaneEval R n i) hker_le
    have hJH_not_irrel : ¬ HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ≤ JH := fun hirr ↦
      P.not_irrelevant_le <| by
        change (HomogeneousIdeal.irrelevant _).toIdeal ≤ P.asHomogeneousIdeal.toIdeal
        rw [HomogeneousIdeal.toIdeal_irrelevant_le]; intro d hd p hp
        exact hcomap ▸ hirr (HomogeneousIdeal.mem_irrelevant_of_mem _ hd
          ((coordHyperplaneGradedHom R n i).map_mem hp))
    exact ⟨({ asHomogeneousIdeal := JH, isPrime := hJH_prime,
              not_irrelevant_le := hJH_not_irrel } :
      ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)),
      ProjectiveSpectrum.ext <| HomogeneousIdeal.ext hcomap⟩

/-- The set-theoretic image of `coordHyperplaneι R n i` is the complement of `D₊(Xᵢ)`. -/
theorem range_coordHyperplaneι_eq_compl_coordBasicOpen :
    Set.range (coordHyperplaneι R n i) =
      (coordBasicOpen R (Fin (n + 2)) i : Set (coordProjectiveSpace R (Fin (n + 2))))ᶜ := by
  rw [range_coordHyperplaneι]; ext x
  let P : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) R) := x
  change P ∈ ProjectiveSpectrum.zeroLocus _ {MvPolynomial.X i} ↔
    P ∉ ((ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) R)
      (MvPolynomial.X i) : TopologicalSpace.Opens _) : Set (ProjectiveSpectrum _))
  rw [ProjectiveSpectrum.basicOpen_eq_zeroLocus_compl, Set.mem_compl_iff, not_not]

/-- Canonical isomorphism `η_{n, i}^* 𝒪(m) ≅ 𝒪(m)` identifying the pullback of the `m`-th twisting
sheaf along the `i`-th coordinate hyperplane immersion with `𝒪(m)`. -/
noncomputable def coordHyperplanePullbackTwistingSheafIso (m : ℤ) :
    (Scheme.Modules.pullback (coordHyperplaneι R n i)).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) R) m) ≅
    Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) m :=
  Proj.pullbackTwistingSheafIso (coordHyperplaneGradedHom R n i)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (surjective_coordHyperplaneGradedHom R n i))
    MvPolynomial.X (X_mem_homogeneousSubmodule_one R (Fin (n + 2)))
    (iSup_coordBasicOpen R (Fin (n + 2))) m

@[simp, grind =]
theorem coordHyperplanePullbackTwistingSheafIso_hom (m : ℤ) :
    (coordHyperplanePullbackTwistingSheafIso R n i m).hom =
      Proj.pullbackTwistingSheafMap (coordHyperplaneGradedHom R n i)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (surjective_coordHyperplaneGradedHom R n i)) m :=
  Proj.pullbackTwistingSheafIso_hom _ _ _ _ _ m

end CoordinateHyperplanes

section EmptyWitness

/-- Empty-index negative witness: `coordProjectiveSpace R PEmpty` is always empty. -/
theorem isEmpty_coordProjectiveSpace_pempty (R : Type u) [CommRing R] :
    IsEmpty (coordProjectiveSpace R PEmpty.{u + 1}) := by
  rw [← not_nonempty_iff, nonempty_coordProjectiveSpace_iff]
  rintro ⟨⟨i⟩, _⟩; exact PEmpty.elim i

end EmptyWitness

end AlgebraicGeometry
