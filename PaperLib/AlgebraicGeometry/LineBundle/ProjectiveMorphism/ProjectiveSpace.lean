module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjSym

import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# Coordinate Specialization to $\mathbb{P}^n_R$

Specializing the universal property of $\mathrm{Proj}(\mathrm{Sym}_R M)$ from
`PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjSym` along the canonical
`Spec R`-isomorphism `projSymmetricAlgebraIsoProjectiveSpace` for $M = R^{n+1}$, this module
establishes part (c) of:

1. **Tautological sheaf and coordinate sections**: `projectiveSpaceTwistingOne`
   ($\mathcal{O}_{\mathbb{P}^n_R}(1)$), coordinate global sections `projectiveSpaceCoordSection`
   ($Z_0, \dots, Z_n$) with nonvanishing loci `projectiveSpaceBasicOpen R n i`, and the universal
   generating section family `projectiveSpaceUniversalFamily`.
2. **Coordinate morphism and explicit polynomial charts**: `InvertibleSheaf.toProjectiveSpace`,
   preimage formula `InvertibleSheaf.toProjectiveSpace_preimage_basicOpen`, explicit polynomial
   chart homomorphisms `InvertibleSheaf.projectiveSpaceChartHom` and
   `InvertibleSheaf.resLE_toProjectiveSpace_comp_chartIsoSpec`, and twisting pullback isomorphism
   `InvertibleSheaf.pullbackTwistingIsoOfToProjectiveSpace`.
3. **Bijection and nontriviality witness for $\mathbb{P}^n_R$**:
   `projectiveSpaceOverEquivGeneratingSectionClass` establishes the canonical equivalence between
   `Spec R`-morphisms $X \to \mathbb{P}^n_R$ and `GeneratingSectionClass R n X`, and
   `nontrivial_hom_specInt_projectiveSpace_one` witnesses nontriviality of the `Spec ℤ`-morphism
   set into $\mathbb{P}^1_{\mathbb{Z}}$.

## Main declarations

* `TauCeti.AlgebraicGeometry.projectiveSpaceTwistingOne`,
  `TauCeti.AlgebraicGeometry.projectiveSpaceCoordSection`,
  `TauCeti.AlgebraicGeometry.nonvanishingLocus_projectiveSpaceCoordSection`,
  `TauCeti.AlgebraicGeometry.isGeneratingSectionFamily_projectiveSpaceCoordSection`, and
  `TauCeti.AlgebraicGeometry.projectiveSpaceUniversalFamily`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.toProjectiveSpace`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.toProjectiveSpace_preimage_basicOpen`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.projectiveSpaceChartHom`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.resLE_toProjectiveSpace_comp_chartIsoSpec`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackTwistingIsoOfToProjectiveSpace`,
  `TauCeti.AlgebraicGeometry.projectiveSpaceOverEquivGeneratingSectionClass`, and
  `TauCeti.AlgebraicGeometry.nontrivial_hom_specInt_projectiveSpace_one`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

local notation3 "botHomIdeal" K:arg n:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))

universe u

namespace TauCeti.AlgebraicGeometry

/-! ### Specialization to `projectiveSpace R n` ( (c)) -/

section PullbackFunctorialityHelpers

private theorem eqToHom_comp_app_top_eq {X : Scheme.{u}} {A₁ B₁ B₂ A₂ : X.Modules}
    (e₁ : A₁ = B₁) (φ : B₁ ⟶ B₂) (e₂ : B₂ = A₂)
    {s : Γ(A₁, ⊤)} {s' : Γ(B₁, ⊤)} (hs : HEq s s') {t : Γ(A₂, ⊤)} {t' : Γ(B₂, ⊤)} (ht : HEq t t')
    (hφ : φ.app ⊤ s' = t') : (eqToHom e₁ ≫ φ ≫ eqToHom e₂).app ⊤ s = t := by
  subst e₁; subst e₂; cases eq_of_heq hs; cases eq_of_heq ht
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hφ

private theorem heq_pullbackSectionsLE {X Y : Scheme.{u}} (f : X ⟶ Y) {M₁ M₂ : Y.Modules}
    (hM : M₁ = M₂) {s₁ : Γ(M₁, ⊤)} {s₂ : Γ(M₂, ⊤)} (hs : HEq s₁ s₂) :
    HEq (f.pullbackSectionsLE M₁ ⊤ ⊤ f.preimage_top.ge s₁)
      (f.pullbackSectionsLE M₂ ⊤ ⊤ f.preimage_top.ge s₂) := by
  subst hM; cases eq_of_heq hs; exact HEq.rfl

private theorem generatingLinearPair_pullback_comp {R M : Type u} [CommRing R]
    [AddCommMonoid M] [Module R M] {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] [Scheme.Over Z (Spec (.of R))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of R))]
    (g : Y ⟶ Z) [Scheme.Hom.IsOver g (Spec (.of R))] (P : GeneratingLinearPair R M Z) :
    let _ : Scheme.Hom.IsOver (f ≫ g) (Spec (.of R)) := inferInstance
    GeneratingLinearPair.Rel ((P.pullback g).pullback f) (P.pullback (f ≫ g)) := by
  let _ : Scheme.Hom.IsOver (f ≫ g) (Spec (.of R)) := inferInstance
  let L := P.lineBundle
  refine ⟨(InvertibleSheaf.pullbackComp f g).app L, fun m ↦ ?_⟩
  change (((InvertibleSheaf.pullbackComp f g).hom.app L).hom).app ⊤ _ = _
  rw [InvertibleSheaf.pullbackComp_hom_app_hom]
  refine eqToHom_comp_app_top_eq _ _ _ ?_ ?_
    (g.pullbackSectionsLE_comp_hom L.obj ⊤ f ⊤ g.preimage_top.ge f.preimage_top.ge (P.linearMap m))
  · exact (heq_of_eq (GeneratingLinearPair.pullback_linearMap_apply f (P.pullback g) m)).trans
      (heq_pullbackSectionsLE f (InvertibleSheaf.pullback_obj_obj g L)
        (heq_of_eq (GeneratingLinearPair.pullback_linearMap_apply g P m)))
  · exact heq_of_eq (GeneratingLinearPair.pullback_linearMap_apply (f ≫ g) P m)

private theorem generatingLinearPair_pullback_congr {R M : Type u} [CommRing R]
    [AddCommMonoid M] [Module R M] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    {f g : X ⟶ Y} [Scheme.Hom.IsOver f (Spec (.of R))] [Scheme.Hom.IsOver g (Spec (.of R))]
    (h : f = g) (P : GeneratingLinearPair R M Y) :
    GeneratingLinearPair.Rel (P.pullback f) (P.pullback g) := by
  subst h
  have : ‹Scheme.Hom.IsOver f (Spec (.of R))› = ‹Scheme.Hom.IsOver f (Spec (.of R))› := rfl
  exact GeneratingLinearPair.rel_refl _

end PullbackFunctorialityHelpers

section ProjectiveSpaceTwisting

variable (R : Type u) [CommRing R] (n : ℕ)

private theorem quotientBotToSymmetricGradedHom_mk_X (i : Fin (n + 1)) :
    quotientBotToSymmetricGradedHom (Pi.basisFun R (Fin (n + 1)))
        (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i)) =
      SymmetricAlgebra.ι R (Fin (n + 1) → R) (Pi.single i 1) := by
  let b := Pi.basisFun R (Fin (n + 1))
  apply (SymmetricAlgebra.equivMvPolynomial b).injective
  have hlhs : SymmetricAlgebra.equivMvPolynomial b ((quotientBotToSymmetricGradedHom b).toRingHom
      (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i))) = MvPolynomial.X i := by
    change SymmetricAlgebra.equivMvPolynomial b ((SymmetricAlgebra.equivMvPolynomial b).symm
      (AlgEquiv.quotientBot R (MvPolynomial (Fin (n + 1)) R)
        (Ideal.Quotient.mk ⊥ (MvPolynomial.X i)))) = _
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.quotientBot_mk]
  change SymmetricAlgebra.equivMvPolynomial b ((quotientBotToSymmetricGradedHom b).toRingHom _) = _
  rw [hlhs, ← Pi.basisFun_apply R (Fin (n + 1)) i, SymmetricAlgebra.equivMvPolynomial_ι_apply b i]

private theorem projSymmetricAlgebraIso_hom_preimage_basicOpen (i : Fin (n + 1)) :
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).hom ⁻¹ᵁ
      projectiveSpaceBasicOpen R n i =
    Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))
      (SymmetricAlgebra.ι R (Fin (n + 1) → R) (Pi.single i 1)) := by
  let b := Pi.basisFun R (Fin (n + 1)); let F := quotientBotToSymmetricGradedHom b
  let hF := HomogeneousIdeal.irrelevant_le_map_of_surjective F
    (quotientBotGradedHom_rightInverse b).surjective
  let g : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) ⟶
      Proj (botHomIdeal R n).quotientGrading := (projSymmetricAlgebraIsoProjectiveSpace b).hom
  change g ⁻¹ᵁ Proj.basicOpen (botHomIdeal R n).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i)) = _
  have hg : g = Proj.map F hF := Proj.mapIso_hom F (symmetricToQuotientBotGradedHom b)
    (quotientBotGradedHom_rightInverse b) (quotientBotGradedHom_leftInverse b)
  rw [hg, Proj.map_preimage_basicOpen, quotientBotToSymmetricGradedHom_mk_X]

/-- The invertible tautological twisting sheaf $\mathcal{O}_{\mathbb{P}^n_R}(1)$ on
`projectiveSpace R n`, defined by pulling back `symTwistingOne R (Fin (n + 1) → R)` along the
canonical `Spec R`-isomorphism `(projSymmetricAlgebraIsoProjectiveSpace _).inv`. -/
def projectiveSpaceTwistingOne : InvertibleSheaf (projectiveSpace R n) :=
  (InvertibleSheaf.pullback
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).inv).obj
    (symTwistingOne R (Fin (n + 1) → R))

/-- Definitional unfolding of `projectiveSpaceTwistingOne R n` as the pullback of
`symTwistingOne R (Fin (n + 1) → R)` along `(projSymmetricAlgebraIsoProjectiveSpace _).inv`. -/
theorem projectiveSpaceTwistingOne_def :
    projectiveSpaceTwistingOne R n =
      (InvertibleSheaf.pullback
        (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).inv).obj
        (symTwistingOne R (Fin (n + 1) → R)) := rfl

/-- The $i$-th homogeneous coordinate global section $Z_i \in
\Gamma(\mathbb{P}^n_R, \mathcal{O}_{\mathbb{P}^n_R}(1))$ on `projectiveSpace R n`. -/
def projectiveSpaceCoordSection (i : Fin (n + 1)) :
    Γ((projectiveSpaceTwistingOne R n).obj, ⊤) :=
  ((symUniversalPair R (Fin (n + 1) → R)).pullback
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).inv).linearMap
    (Pi.single i 1)

/-- Definitional unfolding of `projectiveSpaceCoordSection R n i` as the $i$-th standard basis
image under the pulled-back universal linear map on `projectiveSpace R n`. -/
theorem projectiveSpaceCoordSection_def (i : Fin (n + 1)) :
    projectiveSpaceCoordSection R n i =
      ((symUniversalPair R (Fin (n + 1) → R)).pullback
        (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).inv).linearMap
        (Pi.single i 1) := rfl

/-- The nonvanishing locus of `projectiveSpaceCoordSection R n i` on `projectiveSpace R n` is the
$i$-th standard affine chart `projectiveSpaceBasicOpen R n i`. -/
@[simp, grind =]
theorem nonvanishingLocus_projectiveSpaceCoordSection (i : Fin (n + 1)) :
    (projectiveSpaceTwistingOne R n).obj.nonvanishingLocus (projectiveSpaceCoordSection R n i) =
      projectiveSpaceBasicOpen R n i := by
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))
  change (((symUniversalPair R (Fin (n + 1) → R)).pullback e.inv).lineBundle).obj.nonvanishingLocus
    (((symUniversalPair R (Fin (n + 1) → R)).pullback e.inv).linearMap (Pi.single i 1)) = _
  rw [GeneratingLinearPair.pullback_linearMap_apply]
  change ((Scheme.Modules.pullback e.inv).obj
    (symUniversalPair R (Fin (n + 1) → R)).lineBundle.obj).nonvanishingLocus _ = _
  rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, top_inf_eq,
    show (symUniversalPair R (Fin (n + 1) → R)).lineBundle.obj.nonvanishingLocus
        ((symUniversalPair R (Fin (n + 1) → R)).linearMap (Pi.single i 1)) =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))
        (SymmetricAlgebra.ι R (Fin (n + 1) → R) (Pi.single i 1)) from
      nonvanishingLocus_symUniversalLinearMap R (Fin (n + 1) → R) (Pi.single i 1),
    ← projSymmetricAlgebraIso_hom_preimage_basicOpen, ← Scheme.Hom.comp_preimage,
    e.inv_hom_id, Scheme.Hom.id_preimage]

/-- The coordinate sections `projectiveSpaceCoordSection R n` form a generating section family for
`projectiveSpaceTwistingOne R n` on `projectiveSpace R n`. -/
theorem isGeneratingSectionFamily_projectiveSpaceCoordSection :
    (projectiveSpaceTwistingOne R n).IsGeneratingSectionFamily
      (projectiveSpaceCoordSection R n) := by
  rw [InvertibleSheaf.isGeneratingSectionFamily_iff]
  simp only [nonvanishingLocus_projectiveSpaceCoordSection]
  exact iSup_projectiveSpaceBasicOpen R n

/-- The universal `GeneratingSectionFamily` $(\mathcal{O}_{\mathbb{P}^n_R}(1); Z_0, \dots, Z_n)$ on
`projectiveSpace R n`. -/
def projectiveSpaceUniversalFamily : GeneratingSectionFamily R n (projectiveSpace R n) :=
  GeneratingSectionFamily.ofIsGenerating R (projectiveSpaceCoordSection R n)
    (isGeneratingSectionFamily_projectiveSpaceCoordSection R n)

/-- The underlying invertible sheaf of `projectiveSpaceUniversalFamily R n` is
`projectiveSpaceTwistingOne R n`. -/
@[simp]
theorem projectiveSpaceUniversalFamily_lineBundle :
    (projectiveSpaceUniversalFamily R n).lineBundle = projectiveSpaceTwistingOne R n := rfl

/-- The $i$-th global section of `projectiveSpaceUniversalFamily R n` is
`projectiveSpaceCoordSection R n i`. -/
@[simp]
theorem projectiveSpaceUniversalFamily_sections (i : Fin (n + 1)) :
    (projectiveSpaceUniversalFamily R n).sections i = projectiveSpaceCoordSection R n i := rfl

end ProjectiveSpaceTwisting

section ToProjectiveSpace

variable (R : Type u) [CommRing R] {n : ℕ} {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

private theorem awayι_congr {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} (hfg : f = g) {d : ℕ} (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d)
    (hd : 0 < d) {B : CommRingCat.{u}} (α : CommRingCat.of (Away 𝒜 f) ⟶ B)
    (β : CommRingCat.of (Away 𝒜 g) ⟶ B)
    (hαβ : eqToHom (congrArg (fun x ↦ CommRingCat.of (Away 𝒜 x)) hfg) ≫ β = α) :
    Spec.map α ≫ Proj.awayι 𝒜 f hf hd = Spec.map β ≫ Proj.awayι 𝒜 g hg hd := by
  subst hfg; rw [eqToHom_refl, Category.id_comp] at hαβ; rw [← hαβ]

private theorem eqToHom_away_apply_mk {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} (hfg : f = g) {d : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 d) (k : ℕ) (x : A) (hx : x ∈ 𝒜 (k • d)) :
    eqToHom (congrArg (fun y ↦ CommRingCat.of (Away 𝒜 y)) hfg) (Away.mk 𝒜 hf k x hx) =
      Away.mk 𝒜 hg k x hx := by
  subst hfg; rfl

namespace InvertibleSheaf

/-- The `Spec R`-morphism $\Phi_{\mathcal{L}; s_0, \dots, s_n}: X \to \mathbb{P}^n_R =
\mathrm{projectiveSpace}\,R\,n$ induced by an invertible $\mathcal{O}_X$-module $\mathcal{L}$ and
a generating family of global sections $s_0, \dots, s_n \in \Gamma(X, \mathcal{L})$
( (c)). -/
def toProjectiveSpace (L : InvertibleSheaf X) (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (hs : L.IsGeneratingSectionFamily s) : X ⟶ projectiveSpace R n :=
  L.toProjSym R ((Pi.basisFun R (Fin (n + 1))).constr R s)
    ((L.isGeneratingLinearMap_constr_iff R s).mpr hs) ≫
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).hom

variable {R}

/-- Definitional unfolding of `L.toProjectiveSpace R s hs` as `toProjSym` of the induced linear
map composed with `(projSymmetricAlgebraIsoProjectiveSpace _).hom`. -/
theorem toProjectiveSpace_def (L : InvertibleSheaf X) (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (hs : L.IsGeneratingSectionFamily s) :
    L.toProjectiveSpace R s hs =
      L.toProjSym R ((Pi.basisFun R (Fin (n + 1))).constr R s)
        ((L.isGeneratingLinearMap_constr_iff R s).mpr hs) ≫
        (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).hom := rfl

/-- `toProjectiveSpace R L s hs` commutes with the structural morphisms to `Spec R`. -/
@[reassoc]
theorem toProjectiveSpace_over (L : InvertibleSheaf X) (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (hs : L.IsGeneratingSectionFamily s) :
    L.toProjectiveSpace R s hs ≫ (projectiveSpace R n ↘ Spec (.of R)) = X ↘ Spec (.of R) := by
  rw [toProjectiveSpace_def, Category.assoc,
    comp_over (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).hom
      (Spec (.of R)),
    TauCeti.SymmetricAlgebra.over_eq_projToSpec, toProjSym_projToSpec]

/-- `toProjectiveSpace R L s hs` is a `Spec R`-morphism. -/
instance instIsOverToProjectiveSpace (L : InvertibleSheaf X) (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (hs : L.IsGeneratingSectionFamily s) :
    Scheme.Hom.IsOver (L.toProjectiveSpace R s hs) (Spec (.of R)) where
  comp_over := L.toProjectiveSpace_over s hs

/-- Preimage of the $i$-th standard affine chart `projectiveSpaceBasicOpen R n i` under
`toProjectiveSpace` is the nonvanishing locus $X_{s_i}$. -/
@[simp, grind =]
theorem toProjectiveSpace_preimage_basicOpen (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (i : Fin (n + 1)) :
    L.toProjectiveSpace R s hs ⁻¹ᵁ projectiveSpaceBasicOpen R n i =
      L.obj.nonvanishingLocus (s i) := by
  have hsi : (Pi.basisFun R (Fin (n + 1))).constr R s (Pi.single i 1) = s i := by
    rw [← Pi.basisFun_apply R (Fin (n + 1)) i, Module.Basis.constr_basis]
  rw [toProjectiveSpace_def, Scheme.Hom.comp_preimage,
    projSymmetricAlgebraIso_hom_preimage_basicOpen, toProjSym_preimage_basicOpen_ι, hsi]

variable (R) in
/-- Explicit polynomial chart homomorphism `MvPolynomial (Fin n) R →+* Γ(X, X_{s_i})` sending the
$j$-th inhomogeneous coordinate `MvPolynomial.X j` to the section ratio
$s_{\mathrm{succAbove}(i, j)} / s_i$ on $X_{s_i}$. -/
def projectiveSpaceChartHom (L : InvertibleSheaf X) (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (i : Fin (n + 1)) : MvPolynomial (Fin n) R →+* Γ(X, L.obj.nonvanishingLocus (s i)) :=
  let U := L.obj.nonvanishingLocus (s i)
  let _ : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  (MvPolynomial.aeval (fun j : Fin n ↦
    L.sectionRatio (fun x ↦ x) (s i) (s (i.succAbove j)))).toRingHom

/-- Definitional unfolding of `projectiveSpaceChartHom R L s i` as polynomial evaluation at the
section ratios $s_{\mathrm{succAbove}(i, j)} / s_i$ on $X_{s_i}$. -/
theorem projectiveSpaceChartHom_def (L : InvertibleSheaf X) (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (i : Fin (n + 1)) :
    projectiveSpaceChartHom R L s i =
      (let U := L.obj.nonvanishingLocus (s i)
       let _ : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
       (MvPolynomial.aeval (fun j : Fin n ↦
         L.sectionRatio (fun x ↦ x) (s i) (s (i.succAbove j)))).toRingHom) := rfl

/-- Evaluating `projectiveSpaceChartHom R L s i` at the $j$-th indeterminate yields the section
ratio $s_{\mathrm{succAbove}(i, j)} / s_i$ on $X_{s_i}$. -/
@[simp, grind =]
theorem projectiveSpaceChartHom_X (L : InvertibleSheaf X) (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (i : Fin (n + 1)) (j : Fin n) :
    projectiveSpaceChartHom R L s i (MvPolynomial.X j) =
      L.sectionRatio (fun x ↦ x) (s i) (s (i.succAbove j)) := by
  let U := L.obj.nonvanishingLocus (s i)
  let _ : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  exact MvPolynomial.aeval_X _ j

/-- Evaluating `projectiveSpaceChartHom R L s i` at a constant polynomial `MvPolynomial.C r`
recovers the structural scalar $r$ on $X_{s_i}$. -/
@[simp, grind =]
theorem projectiveSpaceChartHom_C (L : InvertibleSheaf X) (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (i : Fin (n + 1)) (r : R) :
    projectiveSpaceChartHom R L s i (MvPolynomial.C r) =
      (X.baseRingToStructurePresheaf R).app (op (L.obj.nonvanishingLocus (s i))) r := by
  let U := L.obj.nonvanishingLocus (s i)
  let _ : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  exact MvPolynomial.aeval_C _ r

private theorem chartHom_ring_eq (L : InvertibleSheaf X) (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (i : Fin (n + 1)) (v : (Fin (n + 1) → R) →ₗ[R] Γ(L.obj, ⊤))
    (hv : ∀ k : Fin (n + 1), v (Pi.single k 1) = s k)
    (hopen : L.obj.nonvanishingLocus (s i) ≤ L.obj.nonvanishingLocus (v (Pi.single i 1))) :
    let I := botHomIdeal R n
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)
    let F := quotientBotToSymmetricGradedHom (Pi.basisFun R (Fin (n + 1)))
    let α : CommRingCat.of (Away 𝒜 (F (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)))) ⟶
        Γ(X, L.obj.nonvanishingLocus (v (Pi.single i 1))) :=
      eqToHom (congrArg (fun y ↦ CommRingCat.of (Away 𝒜 y))
        (quotientBotToSymmetricGradedHom_mk_X R n i)) ≫
        CommRingCat.ofHom (L.chartAwayHom R v (Pi.single i 1))
    ((CommRingCat.ofHom (Away.map F (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))) ≫ α) ≫
      X.presheaf.map (homOfLE hopen).op) =
      CommRingCat.ofHom (chartAwayEquivMvPolynomial R n i).toRingHom ≫
        CommRingCat.ofHom (projectiveSpaceChartHom R L s i) := by
  intro I 𝒜 F α
  have hFX := quotientBotToSymmetricGradedHom_mk_X R n i
  have hring : (((X.presheaf.map (homOfLE hopen).op).hom.comp
      (α.hom.comp (Away.map F (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))))).comp
      (chartAwayEquivMvPolynomial R n i).symm.toRingHom) = projectiveSpaceChartHom R L s i := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun j ↦ ?_
    · change X.presheaf.map (homOfLE hopen).op
        (α (Away.map F _ ((chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.C r)))) =
        projectiveSpaceChartHom R L s i (MvPolynomial.C r)
      rw [projectiveSpaceChartHom_C]
      have hC_mem : Ideal.Quotient.mk I.toIdeal (MvPolynomial.C r) ∈ I.quotientGrading (0 • 1) := by
        rw [zero_smul]
        exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (MvPolynomial.isHomogeneous_C _ r)
      have hsymm_r : (chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.C r) =
          Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading i) 0
            (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C r)) hC_mem :=
        (chartAwayEquivMvPolynomial R n i).injective <| by
          rw [AlgEquiv.apply_symm_apply, chartAwayEquivMvPolynomial_mk]
          exact ((TauCeti.dehomogenize i).commutes r).symm
      rw [hsymm_r, Away.map_mk]
      have hFr : F (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C r)) =
          algebraMap R (SymmetricAlgebra R (Fin (n + 1) → R)) r :=
        (quotientBotSymmetricAlgEquiv (Pi.basisFun R (Fin (n + 1)))).commutes r
      have hFC_mem : F (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C r)) ∈ 𝒜 (0 • 1) := by
        rw [zero_smul] at hC_mem ⊢; exact F.map_mem hC_mem
      have hα_r : α (Away.mk 𝒜 (F.map_mem (I.mk_X_mem_quotientGrading i)) 0
          (F (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C r))) hFC_mem) =
          (X.baseRingToStructurePresheaf R).app
            (op (L.obj.nonvanishingLocus (v (Pi.single i 1)))) r := by
        change L.chartAwayHom R v (Pi.single i 1)
          (eqToHom (congrArg (fun y ↦ CommRingCat.of (Away 𝒜 y)) hFX) _) = _
        rw [eqToHom_away_apply_mk 𝒜 hFX _
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ (Pi.single i 1))]
        have hmk_eq : Away.mk 𝒜
            (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ (Pi.single i 1)) 0
            (F (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C r))) hFC_mem =
            algebraMap (𝒜 0) _ (algebraMap R (𝒜 0) r) := by
          apply HomogeneousLocalization.val_injective; rw [Away.val_mk, hFr]
          have hr_val : ((algebraMap (𝒜 0)
              (Away 𝒜 (SymmetricAlgebra.ι R (Fin (n + 1) → R) (Pi.single i 1))))
              (algebraMap R (𝒜 0) r)).val =
              Localization.mk (algebraMap R (SymmetricAlgebra R (Fin (n + 1) → R)) r) 1 :=
            HomogeneousLocalization.val_mk _
          rw [hr_val]; exact congrArg _ (Subtype.ext (pow_zero _))
        rw [hmk_eq, chartAwayHom_algebraMap]
      rw [hα_r]
      exact (ConcreteCategory.congr_hom
        ((X.baseRingToStructurePresheaf R).naturality (homOfLE hopen).op) r).symm
    · change X.presheaf.map (homOfLE hopen).op
        (α (Away.map F _ ((chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.X j)))) =
        projectiveSpaceChartHom R L s i (MvPolynomial.X j)
      rw [projectiveSpaceChartHom_X]
      have hsymm_X : (chartAwayEquivMvPolynomial R n i).symm (MvPolynomial.X j) =
          Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading i) 1
            (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (i.succAbove j)))
            (by simpa using I.mk_X_mem_quotientGrading (i.succAbove j)) :=
        (chartAwayEquivMvPolynomial R n i).injective <| by
          rw [AlgEquiv.apply_symm_apply, chartAwayEquivMvPolynomial_mk, TauCeti.dehomogenize_X,
            Fin.insertNth_apply_succAbove]
      rw [hsymm_X, Away.map_mk]
      change X.presheaf.map (homOfLE hopen).op (L.chartAwayHom R v (Pi.single i 1)
        (eqToHom (congrArg (fun y ↦ CommRingCat.of (Away 𝒜 y)) hFX) _)) = _
      rw [eqToHom_away_apply_mk 𝒜 hFX _
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ (Pi.single i 1))]
      have hFXj := quotientBotToSymmetricGradedHom_mk_X R n (i.succAbove j)
      have hmem1 : F (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (i.succAbove j))) ∈ 𝒜 (1 • 1) :=
        by rw [one_smul]; exact F.map_mem (I.mk_X_mem_quotientGrading (i.succAbove j))
      have hmem2 : SymmetricAlgebra.ι R (Fin (n + 1) → R) (Pi.single (i.succAbove j) 1) ∈
          𝒜 (1 • 1) := by
        rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _
      have hmk_eq : Away.mk 𝒜
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ (Pi.single i 1)) 1
          (F (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (i.succAbove j)))) hmem1 =
          Away.mk 𝒜 (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ (Pi.single i 1)) 1
            (SymmetricAlgebra.ι R (Fin (n + 1) → R) (Pi.single (i.succAbove j) 1)) hmem2 := by
        apply HomogeneousLocalization.val_injective; rw [Away.val_mk, Away.val_mk, hFXj]
      rw [hmk_eq, chartAwayHom_mk_ι,
        L.eq_sectionRatio_iff (fun x ↦ x) (s i) (s (i.succAbove j))]
      have hsm := L.map_sectionRatio_smul (fun x ↦ x)
        (v (Pi.single i 1)) (v (Pi.single (i.succAbove j) 1)) hopen
      simpa only [sectionOnNonvanishing_def, hv i, hv (i.succAbove j)] using hsm
  apply CommRingCat.hom_ext; ext z
  have hz := RingHom.congr_fun hring (chartAwayEquivMvPolynomial R n i z)
  change X.presheaf.map (homOfLE hopen).op (α (Away.map F _ ((chartAwayEquivMvPolynomial R n i).symm
      (chartAwayEquivMvPolynomial R n i z)))) =
    projectiveSpaceChartHom R L s i (chartAwayEquivMvPolynomial R n i z) at hz
  rwa [AlgEquiv.symm_apply_apply] at hz

private theorem chartMorphism_comp_projSymmetricAlgebraIso_hom (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (v : (Fin (n + 1) → R) →ₗ[R] Γ(L.obj, ⊤))
    (hv : ∀ k : Fin (n + 1), v (Pi.single k 1) = s k) (i : Fin (n + 1)) :
    X.homOfLE (congrArg L.obj.nonvanishingLocus (hv i)).ge ≫ L.chartMorphism R v (Pi.single i 1) ≫
      (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).hom =
      (L.obj.nonvanishingLocus (s i)).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (projectiveSpaceChartHom R L s i)) ≫
        (projectiveSpaceChartIsoSpec R n i).inv ≫ projectiveSpaceChartι R n i := by
  let b := Pi.basisFun R (Fin (n + 1)); let I := botHomIdeal R n
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)
  let F := quotientBotToSymmetricGradedHom b
  let hF := HomogeneousIdeal.irrelevant_le_map_of_surjective F
    (quotientBotGradedHom_rightInverse b).surjective
  have hFX := quotientBotToSymmetricGradedHom_mk_X R n i
  let gHom : Proj 𝒜 ⟶ Proj I.quotientGrading := (projSymmetricAlgebraIsoProjectiveSpace b).hom
  have hhom : gHom = Proj.map F hF := Proj.mapIso_hom F (symmetricToQuotientBotGradedHom b)
    (quotientBotGradedHom_rightInverse b) (quotientBotGradedHom_leftInverse b)
  have hci : ((projectiveSpaceChartIsoSpec R n i).inv ≫ projectiveSpaceChartι R n i :
      Spec (.of (MvPolynomial (Fin n) R)) ⟶ Proj I.quotientGrading) =
      Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial R n i).toRingHom) ≫
        Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))
          (I.mk_X_mem_quotientGrading i) Nat.one_pos := by
    change (Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial R n i).toRingHom) ≫
      (Proj.basicOpenIsoSpec I.quotientGrading _ (I.mk_X_mem_quotientGrading i) Nat.one_pos).inv) ≫
      (Proj.basicOpen I.quotientGrading _).ι = _
    rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
  let j_rhs : (L.obj.nonvanishingLocus (s i)).toScheme ⟶ Proj I.quotientGrading :=
    (L.obj.nonvanishingLocus (s i)).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (projectiveSpaceChartHom R L s i)) ≫
      ((projectiveSpaceChartIsoSpec R n i).inv ≫ projectiveSpaceChartι R n i :
        Spec (.of (MvPolynomial (Fin n) R)) ⟶ Proj I.quotientGrading)
  change X.homOfLE (congrArg L.obj.nonvanishingLocus (hv i)).ge ≫
    L.chartMorphism R v (Pi.single i 1) ≫ gHom = j_rhs
  let α : CommRingCat.of (Away 𝒜 (F (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)))) ⟶
      Γ(X, L.obj.nonvanishingLocus (v (Pi.single i 1))) :=
    eqToHom (congrArg (fun y ↦ CommRingCat.of (Away 𝒜 y)) hFX) ≫
      CommRingCat.ofHom (L.chartAwayHom R v (Pi.single i 1))
  have haway : (Spec.map (CommRingCat.ofHom (L.chartAwayHom R v (Pi.single i 1))) ≫
      Proj.awayι 𝒜 _ (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _) Nat.one_pos) ≫
      gHom = Spec.map α ≫ (Proj.awayι 𝒜 _ (F.map_mem (I.mk_X_mem_quotientGrading i)) Nat.one_pos ≫
        Proj.map F hF) := by
    rw [← awayι_congr 𝒜 hFX (F.map_mem (I.mk_X_mem_quotientGrading i))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _) Nat.one_pos α _ rfl,
      Category.assoc, hhom]
  rw [chartMorphism_def, Category.assoc (L.obj.nonvanishingLocus _).toSpecΓ, haway,
    Proj.awayι_comp_map F hF Nat.one_pos _ (I.mk_X_mem_quotientGrading i), ← Spec.map_comp_assoc]
  let hopen := (congrArg L.obj.nonvanishingLocus (hv i)).ge
  rw [← Category.assoc (X.homOfLE hopen), ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map _ _ hopen,
    Category.assoc, ← Spec.map_comp_assoc]
  dsimp only [j_rhs]; rw [hci, ← Spec.map_comp_assoc, chartHom_ring_eq L s i v hv hopen]

/-- Explicit affine chart restriction of `toProjectiveSpace` on $X_{s_i}$, factoring through
`projectiveSpaceChartIsoSpec R n i` via `Spec.map (projectiveSpaceChartHom R L s i)`. -/
theorem resLE_toProjectiveSpace_comp_chartIsoSpec (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (i : Fin (n + 1)) :
    (L.toProjectiveSpace R s hs).resLE (projectiveSpaceBasicOpen R n i)
        (L.obj.nonvanishingLocus (s i)) (L.toProjectiveSpace_preimage_basicOpen s hs i).ge ≫
      (projectiveSpaceChartIsoSpec R n i).hom =
      (L.obj.nonvanishingLocus (s i)).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (projectiveSpaceChartHom R L s i)) := by
  let v := (Pi.basisFun R (Fin (n + 1))).constr R s
  have hv (k : Fin (n + 1)) : v (Pi.single k 1) = s k := by
    rw [← Pi.basisFun_apply R (Fin (n + 1)) k, Module.Basis.constr_basis]
  rw [← cancel_mono ((projectiveSpaceChartIsoSpec R n i).inv ≫ projectiveSpaceChartι R n i),
    Category.assoc, Iso.hom_inv_id_assoc, projectiveSpaceChartι_def, Scheme.Hom.resLE_comp_ι,
    ← X.homOfLE_ι (congrArg L.obj.nonvanishingLocus (hv i)).ge, toProjectiveSpace_def,
    Category.assoc, ← Category.assoc (L.obj.nonvanishingLocus _).ι, ι_toProjSym]
  exact (chartMorphism_comp_projSymmetricAlgebraIso_hom L s v hv i).trans
    (by simp only [projectiveSpaceChartι_def, Category.assoc])

private theorem exists_pullback_iso_of_toProjectiveSpace (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) :
    ∃ η : (InvertibleSheaf.pullback (L.toProjectiveSpace R s hs)).obj
        (projectiveSpaceTwistingOne R n) ≅ L,
      ∀ i : Fin (n + 1), η.hom.hom.app ⊤
        ((L.toProjectiveSpace R s hs).pullbackSectionsLE (projectiveSpaceTwistingOne R n).obj
          ⊤ ⊤ (L.toProjectiveSpace R s hs).preimage_top.ge
          (projectiveSpaceCoordSection R n i)) = s i := by
  let S : GeneratingSectionFamily R n X := GeneratingSectionFamily.ofIsGenerating R s hs
  let P := S.toLinearPair
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))
  let UP := symUniversalPair R (Fin (n + 1) → R)
  let f := L.toProjectiveSpace R s hs
  let fSym := P.lineBundle.toProjSym R P.linearMap P.isGeneratingLinearMap
  have heq : f ≫ e.inv = fSym := by
    change (fSym ≫ e.hom) ≫ e.inv = fSym; rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  have h1 := generatingLinearPair_pullback_comp f e.inv UP
  have h2 := generatingLinearPair_pullback_congr heq UP
  have h3 : GeneratingLinearPair.Rel (UP.pullback fSym) P :=
    ⟨P.lineBundle.pullbackTwistingIsoOfToProjSym R P.linearMap P.isGeneratingLinearMap,
      P.lineBundle.pullbackTwistingIsoOfToProjSym_hom_app_top P.linearMap P.isGeneratingLinearMap⟩
  obtain ⟨φ, hφ⟩ := GeneratingLinearPair.rel_trans h1 (GeneratingLinearPair.rel_trans h2 h3)
  refine ⟨φ, fun i ↦ ?_⟩
  have hi := hφ (Pi.single i 1)
  rwa [GeneratingLinearPair.pullback_linearMap_apply,
    GeneratingSectionFamily.toLinearPair_linearMap_single,
    GeneratingSectionFamily.ofIsGenerating_sections] at hi

variable (R) in
/-- Canonical isomorphism $\eta_{\mathcal{L}; s_0, \dots, s_n}:
(\Phi_{\mathcal{L}; s_0, \dots, s_n})^* \mathcal{O}_{\mathbb{P}^n_R}(1) \cong \mathcal{L}$
carrying the pulled-back $i$-th universal coordinate section $Z_i$ to $s_i$
( (c)). -/
@[no_expose]
def pullbackTwistingIsoOfToProjectiveSpace (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) :
    (InvertibleSheaf.pullback (L.toProjectiveSpace R s hs)).obj
      (projectiveSpaceTwistingOne R n) ≅ L :=
  (exists_pullback_iso_of_toProjectiveSpace L s hs).choose

/-- On global sections, `L.pullbackTwistingIsoOfToProjectiveSpace R s hs` carries the pullback
of `projectiveSpaceCoordSection R n i` to `s i`. -/
@[simp]
theorem pullbackTwistingIsoOfToProjectiveSpace_hom_app_top (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (i : Fin (n + 1)) :
    (L.pullbackTwistingIsoOfToProjectiveSpace R s hs).hom.hom.app ⊤
        ((L.toProjectiveSpace R s hs).pullbackSectionsLE (projectiveSpaceTwistingOne R n).obj
          ⊤ ⊤ (L.toProjectiveSpace R s hs).preimage_top.ge
          (projectiveSpaceCoordSection R n i)) = s i :=
  (exists_pullback_iso_of_toProjectiveSpace L s hs).choose_spec i

/-- Equivalent generating section families induce the exact same morphism to
`projectiveSpace R n`. -/
theorem toProjectiveSpace_eq_of_iso {L₁ L₂ : InvertibleSheaf X}
    {s₁ : Fin (n + 1) → Γ(L₁.obj, ⊤)} {s₂ : Fin (n + 1) → Γ(L₂.obj, ⊤)}
    (hs₁ : L₁.IsGeneratingSectionFamily s₁) (hs₂ : L₂.IsGeneratingSectionFamily s₂)
    (φ : L₁ ≅ L₂) (hφ : ∀ i : Fin (n + 1), φ.hom.hom.app ⊤ (s₁ i) = s₂ i) :
    L₁.toProjectiveSpace R s₁ hs₁ = L₂.toProjectiveSpace R s₂ hs₂ := by
  let S₁ := GeneratingSectionFamily.ofIsGenerating R s₁ hs₁
  let S₂ := GeneratingSectionFamily.ofIsGenerating R s₂ hs₂
  obtain ⟨ψ, hψ⟩ := (GeneratingSectionFamily.rel_iff_toLinearPair_rel (S₁ := S₁) (S₂ := S₂)).mp
    ⟨φ, hφ⟩
  rw [toProjectiveSpace_def, toProjectiveSpace_def]
  exact congrArg (· ≫ _) (toProjSym_eq_of_iso S₁.toLinearPair.isGeneratingLinearMap
    S₂.toLinearPair.isGeneratingLinearMap ψ hψ)

/-- Applying `toProjectiveSpace` to the pullback of `(𝒪_{ℙⁿ_R}(1); Z_0, …, Z_n)` along any
`Spec R`-morphism `f : X ⟶ projectiveSpace R n` recovers `f`. -/
theorem toProjectiveSpace_pullback_universalFamily (f : X ⟶ projectiveSpace R n)
    [Scheme.Hom.IsOver f (Spec (.of R))] :
    (((projectiveSpaceUniversalFamily R n).pullback f).lineBundle).toProjectiveSpace R
      ((projectiveSpaceUniversalFamily R n).pullback f).sections
      ((projectiveSpaceUniversalFamily R n).pullback f).isGeneratingSectionFamily = f := by
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))
  let UP := symUniversalPair R (Fin (n + 1) → R)
  let Sf := (projectiveSpaceUniversalFamily R n).pullback f
  have hrel : GeneratingLinearPair.Rel Sf.toLinearPair (UP.pullback (f ≫ e.inv)) := by
    obtain ⟨φ, hφ⟩ := generatingLinearPair_pullback_comp f e.inv UP
    let φ' : Sf.toLinearPair.lineBundle ≅ (UP.pullback (f ≫ e.inv)).lineBundle := φ
    refine ⟨φ', fun m ↦ ?_⟩
    have hsame : ∀ x : Fin (n + 1) → R,
        (Sf.toLinearPair.linearMap x : Γ(((UP.pullback e.inv).pullback f).lineBundle.obj, ⊤)) =
        ((UP.pullback e.inv).pullback f).linearMap x := by
      have heq_map : (Sf.toLinearPair.linearMap :
          (Fin (n + 1) → R) →ₗ[R] Γ(((UP.pullback e.inv).pullback f).lineBundle.obj, ⊤)) =
          ((UP.pullback e.inv).pullback f).linearMap :=
        (Pi.basisFun R (Fin (n + 1))).ext fun i ↦ by
          rw [Pi.basisFun_apply]
          exact (GeneratingSectionFamily.toLinearPair_linearMap_single Sf i).trans <| by
            rw [GeneratingSectionFamily.pullback_sections_apply,
              projectiveSpaceUniversalFamily_sections, projectiveSpaceCoordSection_def]
            exact (GeneratingLinearPair.pullback_linearMap_apply f (UP.pullback e.inv)
              (Pi.single i 1)).symm
      exact fun x ↦ congrFun (congrArg DFunLike.coe heq_map) x
    change φ.hom.hom.app ⊤ (Sf.toLinearPair.linearMap m :
      Γ(((UP.pullback e.inv).pullback f).lineBundle.obj, ⊤)) = _
    rw [hsame m]
    exact hφ m
  obtain ⟨φ, hφ⟩ := hrel
  rw [toProjectiveSpace_def]
  have heq := toProjSym_eq_of_iso Sf.toLinearPair.isGeneratingLinearMap
    (UP.pullback (f ≫ e.inv)).isGeneratingLinearMap φ hφ
  change Sf.toLinearPair.lineBundle.toProjSym R Sf.toLinearPair.linearMap _ ≫ e.hom = f
  rw [heq, toProjSym_pullback_symUniversalPair, Category.assoc, e.inv_hom_id, Category.comp_id]

end InvertibleSheaf

variable (n X) in
/-- Universal property of $\mathbb{P}^n_R = \mathrm{projectiveSpace}\,R\,n$
( (c)): `Spec R`-morphisms
$X \to \mathrm{projectiveSpace}\,R\,n$ correspond bijectively to
`GeneratingSectionClass R n X`. -/
def projectiveSpaceOverEquivGeneratingSectionClass :
    {f : X ⟶ projectiveSpace R n // f ≫ (projectiveSpace R n ↘ Spec (.of R)) = X ↘ Spec (.of R)} ≃
      GeneratingSectionClass R n X where
  toFun f := GeneratingSectionClass.mk ((projectiveSpaceUniversalFamily R n).pullback f.val)
  invFun := Quotient.lift
    (fun S : GeneratingSectionFamily R n X ↦
      ⟨S.lineBundle.toProjectiveSpace R S.sections S.isGeneratingSectionFamily,
        S.lineBundle.toProjectiveSpace_over S.sections S.isGeneratingSectionFamily⟩)
    fun S₁ S₂ ⟨φ, hφ⟩ ↦ Subtype.ext
      (InvertibleSheaf.toProjectiveSpace_eq_of_iso S₁.isGeneratingSectionFamily
        S₂.isGeneratingSectionFamily φ hφ)
  left_inv f := by
    let _ : Scheme.Hom.IsOver f.val (Spec (.of R)) := ⟨f.property⟩
    exact Subtype.ext (InvertibleSheaf.toProjectiveSpace_pullback_universalFamily f.val)
  right_inv := Quotient.ind fun S ↦ GeneratingSectionClass.mk_eq_mk_iff.mpr
    ⟨S.lineBundle.pullbackTwistingIsoOfToProjectiveSpace R S.sections
        S.isGeneratingSectionFamily,
      S.lineBundle.pullbackTwistingIsoOfToProjectiveSpace_hom_app_top S.sections
        S.isGeneratingSectionFamily⟩

variable {R} in
/-- The forward map of `projectiveSpaceOverEquivGeneratingSectionClass` pulls back
`projectiveSpaceUniversalFamily R n` along the given `Spec R`-morphism
$f : X \to \mathbb{P}^n_R$. -/
@[simp]
theorem projectiveSpaceOverEquivGeneratingSectionClass_apply
    (f : {f : X ⟶ projectiveSpace R n //
      f ≫ (projectiveSpace R n ↘ Spec (.of R)) = X ↘ Spec (.of R)}) :
    projectiveSpaceOverEquivGeneratingSectionClass R n X f =
      GeneratingSectionClass.mk ((projectiveSpaceUniversalFamily R n).pullback f.val) := rfl

variable {R} in
/-- The underlying scheme morphism of `(projectiveSpaceOverEquivGeneratingSectionClass R n X).symm`
applied to the class of a generating section family `S` is `toProjectiveSpace` of `S`. -/
@[simp]
theorem projectiveSpaceOverEquivGeneratingSectionClass_symm_mk
    (S : GeneratingSectionFamily R n X) :
    ((projectiveSpaceOverEquivGeneratingSectionClass R n X).symm
      (GeneratingSectionClass.mk S)).val =
      S.lineBundle.toProjectiveSpace R S.sections S.isGeneratingSectionFamily := rfl

end ToProjectiveSpace

/-- standard Lean axioms `[Nontrivial]` witness: there are at least two distinct `Spec
ℤ`-morphisms
`Spec ℤ ⟶ projectiveSpace ℤ 1`, induced by the generating section families `(1, 0)` and `(0, 1)`
of the structure sheaf on `Spec ℤ`. -/
theorem nontrivial_hom_specInt_projectiveSpace_one :
    let A := Spec (.of ℤ)
    let _ : Scheme.Over A A := ⟨𝟙 _⟩
    Nontrivial {f : A ⟶ projectiveSpace ℤ 1 //
      f ≫ (projectiveSpace ℤ 1 ↘ A) = A ↘ A} := by
  intro A _
  let O : InvertibleSheaf A := ⟨(SheafOfModules.unit A.ringCatSheaf : A.Modules), inferInstance⟩
  let one : Γ(O.obj, ⊤) := (1 : Γ(A, ⊤))
  let zero : Γ(O.obj, ⊤) := (0 : Γ(A, ⊤))
  let s₁ : Fin 2 → Γ(O.obj, ⊤) := ![one, zero]
  let s₂ : Fin 2 → Γ(O.obj, ⊤) := ![zero, one]
  have hs₁ : O.IsGeneratingSectionFamily s₁ := by
    rw [InvertibleSheaf.isGeneratingSectionFamily_iff, eq_top_iff]
    refine le_iSup_of_le (0 : Fin 2) ?_
    rw [show s₁ 0 = one from rfl, Scheme.Modules.nonvanishingLocus_unit, A.basicOpen_one]
  have hs₂ : O.IsGeneratingSectionFamily s₂ := by
    rw [InvertibleSheaf.isGeneratingSectionFamily_iff, eq_top_iff]
    refine le_iSup_of_le (1 : Fin 2) ?_
    rw [show s₂ 1 = one from rfl, Scheme.Modules.nonvanishingLocus_unit, A.basicOpen_one]
  refine ⟨⟨⟨O.toProjectiveSpace ℤ s₁ hs₁, O.toProjectiveSpace_over s₁ hs₁⟩,
    ⟨O.toProjectiveSpace ℤ s₂ hs₂, O.toProjectiveSpace_over s₂ hs₂⟩, ?_⟩⟩
  intro heq
  have hpre := congrArg (fun g : {f : A ⟶ projectiveSpace ℤ 1 // _} ↦
    g.val ⁻¹ᵁ projectiveSpaceBasicOpen ℤ 1 0) heq
  simp only [InvertibleSheaf.toProjectiveSpace_preimage_basicOpen] at hpre
  have htop : O.obj.nonvanishingLocus (s₁ 0) = ⊤ := by
    rw [show s₁ 0 = one from rfl, Scheme.Modules.nonvanishingLocus_unit, A.basicOpen_one]
  have hbot : O.obj.nonvanishingLocus (s₂ 0) = ⊥ := by
    rw [show s₂ 0 = (0 : Γ(O.obj, ⊤)) from rfl]
    exact Scheme.Modules.nonvanishingLocus_zero ⊤
  rw [htop, hbot] at hpre
  obtain ⟨x⟩ := (inferInstance : Nonempty A)
  have hx : x ∈ (⊤ : A.Opens) := Opens.mem_top x
  rw [hpre] at hx
  exact hx

end TauCeti.AlgebraicGeometry

end
