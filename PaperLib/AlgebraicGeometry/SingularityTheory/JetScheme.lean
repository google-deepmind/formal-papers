/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.ArcAlgebra
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.RelativeSpec.Basic
public import TauCeti.RingTheory.KrullDimension.Presentation

/-!
# Global Jet Schemes, Formal Arc Schemes, Kolchin Irreducibility, and Mustață's Criterion

For any scheme $X$ over $\mathrm{Spec}(k)$, the presheaves of universal Hasse–Schmidt algebras
$U \mapsto \mathrm{HS}^m_{\Gamma(X, U)/k}$ and universal formal arc algebras
$U \mapsto \mathrm{HS}^\infty_{\Gamma(X, U)/k}$ on affine opens are coequifibered over
$\mathcal{O}_X$ and glue to the global $m$-jet scheme $\mathcal{L}_m(X)$ and formal arc scheme
$\mathcal{L}_\infty(X)$, affine over $X$ with affine truncation morphisms
$\pi_{m', m} : \mathcal{L}_{m'}(X) \to \mathcal{L}_m(X)$. Over an integral domain $k$, polynomial
jet and arc schemes are irreducible, and we prove the general projective-limit Kolchin
irreducibility criterion together with complete-intersection jet ideal height bounds and Mustață's
open-complement dimensional criteria for pure-dimensionality and irreducibility.

## Main declarations

* `AlgebraicGeometry.Scheme.JetPts`, `AlgebraicGeometry.Scheme.jetFunctor`,
  `AlgebraicGeometry.Scheme.jetFunctorTrunc`: the $m$-jet functor $\mathcal{L}_m(X)$ and its
  truncation transformations.
* `AlgebraicGeometry.Scheme.specOverEquivAlgHom`, `AlgebraicGeometry.Scheme.affineJetPtsEquiv`,
  `AlgebraicGeometry.Scheme.affineArcPtsEquiv`: affine representability of $m$-jets and formal arcs.
* `AlgebraicGeometry.Scheme.jetScheme`, `AlgebraicGeometry.Scheme.jetSchemeToBase`,
  `AlgebraicGeometry.Scheme.jetSchemeTrunc`: global $m$-jet scheme $\mathcal{L}_m(X)$ with affine
  structure and transition morphisms and affine chart pullbacks.
* `AlgebraicGeometry.Scheme.arcScheme`, `AlgebraicGeometry.Scheme.arcSchemeToBase`,
  `AlgebraicGeometry.Scheme.arcSchemeToJet`: global formal arc scheme $\mathcal{L}_\infty(X)$ and
  affine projections to $\mathcal{L}_m(X)$ and $X$.
* `AlgebraicGeometry.Scheme.exists_factor_affineOpen_of_isLocalRing`,
  `AlgebraicGeometry.Scheme.exists_factor_affineOpen_of_powerSeries`: affine-open factorization of
  morphisms from $\mathrm{Spec}(S)$ of a local ring $S$ and formal arcs
  $\mathrm{Spec}(R\llbracket t \rrbracket)$.
* `AlgebraicGeometry.Scheme.irreducibleSpace_spec_hasseSchmidt_mvPolynomial`,
  `AlgebraicGeometry.Scheme.irreducibleSpace_spec_arcAlgebra_mvPolynomial`,
  `TopologicalSpace.irreducibleSpace_of_projectiveLimit`: Kolchin irreducibility for polynomial jet
  and arc schemes and for general topological projective limits.
* `Algebra.HasseSchmidtAlgebra.mvPolynomialQuotientPresentation`,
  `Algebra.HasseSchmidtAlgebra.height_ge_of_isMaximal_quotient`,
  `Algebra.HasseSchmidtAlgebra.isPureDimensional_primeSpectrum_quotient`: complete-intersection
  maximal-ideal height lower bound and pure-dimensionality of $\mathrm{Spec}(\mathrm{HS}^m_{A/k})$.
* `TauCeti.isPureDimensional_iff_topologicalKrullDim_compl_le`,
  `TauCeti.irreducibleSpace_iff_topologicalKrullDim_compl_lt`: open-complement Krull-dimensional
  characterizations of pure-dimensionality and irreducibility.

## References

* Andrew R. Linshaw, Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, arXiv:2108.06864 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial TopologicalSpace Topology
open Algebra TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.AffineZariskiSite

universe u

/-! ### The `m`-jet functor and affine jet and arc representability -/

namespace AlgebraicGeometry.Scheme

namespace JetScheme
end JetScheme

section JetFunctor

variable (k : Type u) [CommRing k]

/-- Morphisms `Spec R ⟶ Spec A` over `Spec k` correspond bijectively to `k`-algebra homomorphisms
`A →ₐ[k] R`. -/
def specOverEquivAlgHom (A R : Type u) [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] :
    {φ : Spec (.of R) ⟶ Spec (.of A) //
      φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
        Spec.map (CommRingCat.ofHom (algebraMap k R))} ≃ (A →ₐ[k] R) where
  toFun φ :=
    { (Spec.fullyFaithful.preimage φ.val).unop.hom with
      commutes' c := by
        have hpre : Spec.map (Spec.fullyFaithful.preimage φ.val).unop = φ.val :=
          Spec.fullyFaithful.map_preimage φ.val
        have hmap : Spec.map (CommRingCat.ofHom (algebraMap k A) ≫
            (Spec.fullyFaithful.preimage φ.val).unop) =
            Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
          rw [Spec.map_comp, hpre, φ.property]
        exact ConcreteCategory.congr_hom (Spec.map_injective hmap) c }
  invFun f := ⟨Spec.map (CommRingCat.ofHom f.toRingHom), by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext c; exact f.commutes c⟩
  left_inv φ := Subtype.ext (Spec.fullyFaithful.map_preimage φ.val)
  right_inv f := AlgHom.ext fun a ↦
    ConcreteCategory.congr_hom
      (Spec.map_injective
        (Spec.fullyFaithful.map_preimage (Spec.map (CommRingCat.ofHom f.toRingHom)))) a

/-- Underlying scheme morphism of `(specOverEquivAlgHom k A R).symm f` is `Spec.map f`. -/
@[simp, grind =]
theorem specOverEquivAlgHom_symm_coe {A R : Type u} [CommRing A] [Algebra k A] [CommRing R]
    [Algebra k R] (f : A →ₐ[k] R) :
    ((specOverEquivAlgHom k A R).symm f).val = Spec.map (CommRingCat.ofHom f.toRingHom) := rfl

/-- Affine representability of `m`-jets on `Spec A`: `k`-morphisms `Spec R ⟶ Spec (HS^m_{A/k})`
biject canonically with `k`-morphisms `Spec (R[t]/(t^(m+1))) ⟶ Spec A`. -/
def affineJetPtsEquiv (m : ℕ) (A R : Type u) [CommRing A] [Algebra k A] [CommRing R]
    [Algebra k R] :
    {φ : Spec (.of R) ⟶ Spec (.of (HasseSchmidtAlgebra k m A)) //
      φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (HasseSchmidtAlgebra k m A))) =
        Spec.map (CommRingCat.ofHom (algebraMap k R))} ≃
      {γ : Spec (.of (AdjoinRoot ((Polynomial.X : R[X]) ^ (m + 1)))) ⟶ Spec (.of A) //
        γ ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
          Spec.map (CommRingCat.ofHom
            (algebraMap k (AdjoinRoot ((Polynomial.X : R[X]) ^ (m + 1)))))} :=
  (specOverEquivAlgHom k (HasseSchmidtAlgebra k m A) R).trans <|
    (HasseSchmidtAlgebra.algHomEquivTrunc k m A R).trans
      (specOverEquivAlgHom k A (AdjoinRoot ((Polynomial.X : R[X]) ^ (m + 1)))).symm

/-- Affine representability of formal arcs on `Spec A`: `k`-morphisms `Spec R ⟶ Spec (HS^∞_{A/k})`
biject canonically with `k`-morphisms `Spec (R⟦X⟧) ⟶ Spec A`. -/
def affineArcPtsEquiv (A R : Type u) [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] :
    {φ : Spec (.of R) ⟶ Spec (.of (ArcAlgebra k A)) //
      φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (ArcAlgebra k A))) =
        Spec.map (CommRingCat.ofHom (algebraMap k R))} ≃
      {γ : Spec (.of (PowerSeries R)) ⟶ Spec (.of A) //
        γ ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
          Spec.map (CommRingCat.ofHom (algebraMap k (PowerSeries R)))} :=
  (specOverEquivAlgHom k (ArcAlgebra k A) R).trans <|
    (ArcAlgebra.algHomEquivPowerSeries k A R).trans
      (specOverEquivAlgHom k A (PowerSeries R)).symm

variable (m : ℕ) (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- Set of `R`-valued `m`-jets `𝓛_m(X)(R) = Hom_{Sch_k}(Spec(R[t]/(t^(m+1))), X)`. -/
abbrev JetPts (R : Type u) [CommRing R] [Algebra k R] : Type u :=
  {γ : Spec (.of (AdjoinRoot ((Polynomial.X : R[X]) ^ (m + 1)))) ⟶ X //
    γ ≫ (X ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (AdjoinRoot ((Polynomial.X : R[X]) ^ (m + 1)))))}

/-- Action of a `k`-algebra homomorphism `R →ₐ[k] S` on `m`-jets `𝓛_m(X)(R) → 𝓛_m(X)(S)`. -/
def jetPtsMap {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (γ : X.JetPts k m R) : X.JetPts k m S :=
  ⟨Spec.map (CommRingCat.ofHom (AdjoinRoot.truncMapAlgHom (m + 1) f).toRingHom) ≫ γ.val, by
    rw [Category.assoc, γ.property, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext c; exact (AdjoinRoot.truncMapAlgHom (m + 1) f).commutes c⟩

/-- Underlying scheme morphism of `X.jetPtsMap k m f γ`. -/
@[simp, grind =]
theorem jetPtsMap_coe {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (γ : X.JetPts k m R) :
    (X.jetPtsMap k m f γ).val =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.truncMapAlgHom (m + 1) f).toRingHom) ≫ γ.val := rfl

/-- Action of the identity `k`-algebra homomorphism on `m`-jets is the identity. -/
@[simp] theorem jetPtsMap_id {R : Type u} [CommRing R] [Algebra k R] (γ : X.JetPts k m R) :
    X.jetPtsMap k m (AlgHom.id k R) γ = γ :=
  Subtype.ext <| by
    rw [jetPtsMap_coe, AdjoinRoot.truncMapAlgHom_id]
    change Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫ γ.val = γ.val
    rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

/-- Action of `jetPtsMap` respects composition of `k`-algebra homomorphisms. -/
@[simp]
theorem jetPtsMap_comp {R S T : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [CommRing T] [Algebra k T] (g : S →ₐ[k] T) (f : R →ₐ[k] S) (γ : X.JetPts k m R) :
    X.jetPtsMap k m (g.comp f) γ = X.jetPtsMap k m g (X.jetPtsMap k m f γ) :=
  Subtype.ext <| by
    have hcomp : (AdjoinRoot.truncMapAlgHom (m + 1) (g.comp f)).toRingHom =
        (AdjoinRoot.truncMapAlgHom (m + 1) g).toRingHom.comp
          (AdjoinRoot.truncMapAlgHom (m + 1) f).toRingHom :=
      congrArg AlgHom.toRingHom (AdjoinRoot.truncMapAlgHom_comp (m + 1) g f).symm
    rw [jetPtsMap_coe, jetPtsMap_coe, jetPtsMap_coe, hcomp,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

/-- The `m`-jet functor `𝓛_m(X) : CommAlgCat k ⥤ Type u` sending `R` to `X.JetPts k m R`. -/
def jetFunctor : CommAlgCat.{u} k ⥤ Type u where
  obj R := X.JetPts k m R
  map f := TypeCat.ofHom (X.jetPtsMap k m f.hom)
  map_id R := by
    apply TypeCat.homEquiv.injective
    funext γ
    exact CommAlgCat.hom_id (R := k) (A := R) ▸ X.jetPtsMap_id k m γ
  map_comp f g := by
    apply TypeCat.homEquiv.injective
    funext γ
    exact CommAlgCat.hom_comp f g ▸ X.jetPtsMap_comp k m g.hom f.hom γ

/-- Object evaluation of `X.jetFunctor k m` at `R` is `X.JetPts k m R`. -/
@[simp] theorem jetFunctor_obj (R : CommAlgCat.{u} k) :
    (X.jetFunctor k m).obj R = X.JetPts k m R := rfl

/-- Morphism evaluation of `X.jetFunctor k m` on `f` is `X.jetPtsMap k m f.hom`. -/
theorem jetFunctor_map_apply {R S : CommAlgCat.{u} k} (f : R ⟶ S) (γ : X.JetPts k m R) :
    (X.jetFunctor k m).map f γ = X.jetPtsMap k m f.hom γ := rfl

variable {m} in
/-- Truncation of `R`-valued `m'`-jets to `m`-jets for `m ≤ m'`. -/
def jetPtsTrunc {m' : ℕ} (h : m ≤ m') {R : Type u} [CommRing R] [Algebra k R]
    (γ : X.JetPts k m' R) : X.JetPts k m R :=
  ⟨Spec.map (CommRingCat.ofHom
      ((AdjoinRoot.truncQuot (R := R) (Nat.succ_le_succ h)).restrictScalars k).toRingHom) ≫ γ.val,
    by rw [Category.assoc, γ.property, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
       congr 2; ext c
       exact ((AdjoinRoot.truncQuot (R := R) (Nat.succ_le_succ h)).restrictScalars k).commutes c⟩

variable {m} in
/-- Underlying scheme morphism of the truncated jet `X.jetPtsTrunc k h γ`. -/
@[simp, grind =]
theorem jetPtsTrunc_coe {m' : ℕ} (h : m ≤ m') {R : Type u} [CommRing R] [Algebra k R]
    (γ : X.JetPts k m' R) :
    (X.jetPtsTrunc k h γ).val =
      Spec.map (CommRingCat.ofHom
        ((AdjoinRoot.truncQuot (R := R) (Nat.succ_le_succ h)).restrictScalars k).toRingHom) ≫
          γ.val := rfl

/-- Reflexive jet truncation `jetPtsTrunc k (le_refl m)` is the identity. -/
@[simp] theorem jetPtsTrunc_refl {R : Type u} [CommRing R] [Algebra k R] (γ : X.JetPts k m R) :
    X.jetPtsTrunc k (le_refl m) γ = γ :=
  Subtype.ext <| by
    rw [jetPtsTrunc_coe, AdjoinRoot.truncQuot_refl]
    change Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫ γ.val = γ.val
    rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

variable {m} in
/-- Naturality of `jetPtsTrunc` with respect to `jetPtsMap`. -/
theorem jetPtsTrunc_jetPtsMap {m' : ℕ} (h : m ≤ m') {R S : Type u} [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (γ : X.JetPts k m' R) :
    X.jetPtsTrunc k h (X.jetPtsMap k m' f γ) = X.jetPtsMap k m f (X.jetPtsTrunc k h γ) :=
  Subtype.ext <| by
    have hnat :
        ((AdjoinRoot.truncQuot (R := S) (Nat.succ_le_succ h)).restrictScalars k).toRingHom.comp
            (AdjoinRoot.truncMapAlgHom (m' + 1) f).toRingHom =
          (AdjoinRoot.truncMapAlgHom (m + 1) f).toRingHom.comp
            ((AdjoinRoot.truncQuot (R := R) (Nat.succ_le_succ h)).restrictScalars k).toRingHom :=
      congrArg AlgHom.toRingHom
        (AdjoinRoot.truncQuot_comp_truncMapAlgHom (Nat.succ_le_succ h) f)
    rw [jetPtsTrunc_coe, jetPtsMap_coe, jetPtsMap_coe, jetPtsTrunc_coe,
      ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hnat]

variable {m} in
/-- Truncation natural transformation `π_{m', m} : 𝓛_{m'}(X) ⟶ 𝓛_m(X)` for `m ≤ m'`. -/
def jetFunctorTrunc {m' : ℕ} (h : m ≤ m') : X.jetFunctor k m' ⟶ X.jetFunctor k m where
  app R := TypeCat.ofHom (X.jetPtsTrunc k h)
  naturality R S f := by
    apply TypeCat.homEquiv.injective
    funext γ
    exact X.jetPtsTrunc_jetPtsMap k h f.hom γ

/-- Reflexive truncation natural transformation `jetFunctorTrunc k (le_refl m)` is the identity. -/
@[simp] theorem jetFunctorTrunc_refl :
    X.jetFunctorTrunc k (le_refl m) = 𝟙 (X.jetFunctor k m) := by
  refine NatTrans.ext (funext fun R ↦ ?_)
  apply TypeCat.homEquiv.injective
  funext γ
  change X.jetPtsTrunc k (le_refl m) γ = γ
  exact X.jetPtsTrunc_refl k m γ

end JetFunctor

/-! ### Global gluing of `m`-jet schemes and formal arc schemes -/

section GlobalGluing

variable (k : Type u) [CommRing k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- Canonical `k`-algebra structure on local sections `Γ(X, U)` of a scheme over `Spec k`. -/
@[instance_reducible]
def instAlgebraPresheafObj (U : X.Opens) : Algebra k Γ(X, U) :=
  ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra

scoped[AlgebraicGeometry.Scheme.JetScheme]
  attribute [instance 900] AlgebraicGeometry.Scheme.instAlgebraPresheafObj

open scoped AlgebraicGeometry.Scheme.JetScheme

/-- Canonical `k`-algebra homomorphism `Γ(X, U) →ₐ[k] Γ(X, V)` induced by restriction on a scheme
over `Spec k`. -/
def presheafMapAlgHom {U V : X.Opensᵒᵖ} (i : U ⟶ V) : Γ(X, U.unop) →ₐ[k] Γ(X, V.unop) :=
  { (X.presheaf.map i).hom with
    commutes' c := by
      have hnat := ConcreteCategory.congr_hom ((X.baseRingToStructurePresheaf k).naturality i) c
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at hnat
      exact hnat.symm }

/-- `presheafMapAlgHom` sends identity morphisms in `X.Opensᵒᵖ` to identity homomorphisms. -/
@[simp] theorem presheafMapAlgHom_id (U : X.Opensᵒᵖ) :
    X.presheafMapAlgHom k (𝟙 U) = AlgHom.id k Γ(X, U.unop) := by
  ext a
  change X.presheaf.map (𝟙 U) a = a
  rw [X.presheaf.map_id]; rfl

/-- `presheafMapAlgHom` respects composition of restriction morphisms in `X.Opensᵒᵖ`. -/
@[simp] theorem presheafMapAlgHom_comp {U V W : X.Opensᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) :
    X.presheafMapAlgHom k (i ≫ j) = (X.presheafMapAlgHom k j).comp (X.presheafMapAlgHom k i) := by
  ext a
  change X.presheaf.map (i ≫ j) a = X.presheaf.map j (X.presheaf.map i a)
  rw [X.presheaf.map_comp]; rfl

/-- Presheaf `U ↦ HS^m_{Γ(X, U)/k}` on opens of `X`. -/
def jetPresheaf (m : ℕ) : X.Opensᵒᵖ ⥤ CommRingCat.{u} where
  obj U := .of (HasseSchmidtAlgebra k m Γ(X, U.unop))
  map i := CommRingCat.ofHom (HasseSchmidtAlgebra.map m (X.presheafMapAlgHom k i)).toRingHom
  map_id _ := by
    ext1
    rw [presheafMapAlgHom_id, HasseSchmidtAlgebra.map_id]
    rfl
  map_comp i j := by
    ext1
    rw [presheafMapAlgHom_comp, HasseSchmidtAlgebra.map_comp]
    rfl

/-- Structure morphism `𝒪_X ⟶ jetPresheaf` sending `a ↦ a^{(0)}`. -/
def toJetPresheaf (m : ℕ) : X.presheaf ⟶ X.jetPresheaf k m where
  app U := CommRingCat.ofHom (algebraMap Γ(X, U.unop) (HasseSchmidtAlgebra k m Γ(X, U.unop)))
  naturality _ _ i := by
    ext a
    exact (HasseSchmidtAlgebra.map_algebraMap_self m (X.presheafMapAlgHom k i) a).symm

/-- On the affine opens of `X`, `toJetPresheaf` is coequifibered. -/
theorem coequifibered_toJetPresheaf (m : ℕ) :
    ((toOpensFunctor X).op.whiskerLeft (X.toJetPresheaf k m)).Coequifibered :=
  coequifibered_iff_forall_isLocalizationAway.mpr fun U f ↦ by
    have : IsScalarTower k Γ(X, U.val) Γ(X, X.basicOpen f) :=
      IsScalarTower.of_algebraMap_eq fun c ↦
        (X.presheafMapAlgHom k (homOfLE (X.basicOpen_le f)).op).commutes c |>.symm
    have := U.property.isLocalization_basicOpen f
    exact HasseSchmidtAlgebra.isLocalization_away (k := k) (B := Γ(X, X.basicOpen f)) m f

/-- Relative gluing datum of the global `m`-jet scheme `𝓛_m(X)`. -/
def jetGluingData (m : ℕ) : (directedCover X).RelativeGluingData :=
  relativeGluingData (X.coequifibered_toJetPresheaf k m)

/-- The gluing diagram of `jetGluingData` is locally directed. -/
instance isLocallyDirected_jetGluingData (m : ℕ) :
    ((X.jetGluingData k m).functor ⋙ Scheme.forget).IsLocallyDirected :=
  isLocallyDirected_relativeGluingData _

/-- The global `m`-jet scheme `𝓛_m(X)` of a `k`-scheme `X`, glued from the local charts
`Spec (HS^m_{Γ(X, U)/k})` over affine opens `U` of `X`. -/
def jetScheme (m : ℕ) : Scheme.{u} :=
  (X.jetGluingData k m).glued

/-- Structure morphism `π_{m, 0} : 𝓛_m(X) ⟶ X` of the `m`-jet scheme. -/
def jetSchemeToBase (m : ℕ) : X.jetScheme k m ⟶ X :=
  (X.jetGluingData k m).toBase

/-- Canonical `Spec k`-scheme structure on `𝓛_m(X)`. -/
instance instOverJetScheme (m : ℕ) : (X.jetScheme k m).Over (Spec (.of k)) :=
  ⟨X.jetSchemeToBase k m ≫ (X ↘ Spec (.of k))⟩

/-- The structure morphism `𝓛_m(X) ⟶ X` is a morphism over `Spec k`. -/
instance instIsOverJetSchemeToBase (m : ℕ) : (X.jetSchemeToBase k m).IsOver (Spec (.of k)) := ⟨rfl⟩

/-- Affine chart open cover of `𝓛_m(X)` indexed by `X.AffineZariskiSite`. -/
def jetSchemeCover (m : ℕ) : (X.jetScheme k m).OpenCover :=
  (X.jetGluingData k m).cover

/-- Chart morphisms of `jetSchemeCover` are open immersions. -/
instance isOpenImmersion_jetSchemeCover_f (m : ℕ) (U : X.AffineZariskiSite) :
    IsOpenImmersion ((X.jetSchemeCover k m).f U) :=
  isOpenImmersion_relativeGluingData_cover_f (X.coequifibered_toJetPresheaf k m) U

/-- The `U`-th chart of `jetSchemeCover` is `Spec (HS^m_{Γ(X, U)/k})`. -/
theorem jetSchemeCover_X (m : ℕ) (U : X.AffineZariskiSite) :
    (X.jetSchemeCover k m).X U = Spec (.of (HasseSchmidtAlgebra k m Γ(X, U.val))) := rfl

/-- Compatibility of the chart inclusion `(X.jetSchemeCover k m).f U` with `jetSchemeToBase`. -/
@[reassoc (attr := simp)] theorem jetSchemeCover_f_toBase (m : ℕ) (U : X.AffineZariskiSite) :
    (X.jetSchemeCover k m).f U ≫ X.jetSchemeToBase k m =
      Spec.map ((X.toJetPresheaf k m).app (op U.val)) ≫ U.property.fromSpec :=
  relativeGluingData_cover_f_toBase (X.coequifibered_toJetPresheaf k m) U

/-- Preimage of an affine open `U` under `jetSchemeToBase` is the range of the `U`-th chart. -/
theorem jetSchemeToBase_preimage (m : ℕ) (U : X.AffineZariskiSite) :
    X.jetSchemeToBase k m ⁻¹ᵁ U.val = ((X.jetSchemeCover k m).f U).opensRange :=
  relativeGluingData_toBase_preimage (X.coequifibered_toJetPresheaf k m) U

/-- Over each affine open `U` of `X`, `𝓛_m(X)` pulls back to `Spec (HS^m_{Γ(X, U)/k})`. -/
theorem isPullback_jetSchemeCover (m : ℕ) (U : X.AffineZariskiSite) :
    IsPullback (Spec.map ((X.toJetPresheaf k m).app (op U.val)) ≫ U.property.isoSpec.inv)
      ((X.jetSchemeCover k m).f U) U.val.ι (X.jetSchemeToBase k m) :=
  isPullback_relativeGluingData_cover (X.coequifibered_toJetPresheaf k m) U

/-- The structure morphism `π_{m, 0} : 𝓛_m(X) ⟶ X` is affine. -/
instance isAffineHom_jetSchemeToBase (m : ℕ) : IsAffineHom (X.jetSchemeToBase k m) :=
  isAffineHom_relativeGluingData_toBase (X.coequifibered_toJetPresheaf k m)

/-- Morphisms out of `𝓛_m(X)` are determined on its affine chart cover. -/
theorem jetScheme_hom_ext {m : ℕ} {T : Scheme.{u}} {f g : X.jetScheme k m ⟶ T}
    (h : ∀ U : X.AffineZariskiSite,
      (X.jetSchemeCover k m).f U ≫ f = (X.jetSchemeCover k m).f U ≫ g) : f = g := colimit.hom_ext h

/-- Transition natural transformation `jetPresheaf m ⟶ jetPresheaf m'` for `m ≤ m'`. -/
def jetPresheafIota {m m' : ℕ} (h : m ≤ m') : X.jetPresheaf k m ⟶ X.jetPresheaf k m' where
  app U := CommRingCat.ofHom (HasseSchmidtAlgebra.iotaLE (k := k) (A := Γ(X, U.unop)) h).toRingHom
  naturality _ _ i :=
    congrArg (fun φ ↦ CommRingCat.ofHom φ.toRingHom)
      (HasseSchmidtAlgebra.map_comp_iotaLE h (X.presheafMapAlgHom k i)).symm

/-- Composition of `toJetPresheaf k m` with `jetPresheafIota k h` equals `toJetPresheaf k m'`. -/
@[simp] theorem toJetPresheaf_comp_iota {m m' : ℕ} (h : m ≤ m') :
    X.toJetPresheaf k m ≫ X.jetPresheafIota k h = X.toJetPresheaf k m' := by
  ext ⟨U⟩ a
  exact HasseSchmidtAlgebra.iotaLE_algebraMap_self h a

/-- Global truncation morphism `π_{m', m} : 𝓛_{m'}(X) ⟶ 𝓛_m(X)` for `m ≤ m'`. -/
def jetSchemeTrunc {m m' : ℕ} (h : m ≤ m') : X.jetScheme k m' ⟶ X.jetScheme k m :=
  colimMap (Functor.whiskerRight
    (((toOpensFunctor X).op.whiskerLeft (X.jetPresheafIota k h)).rightOp) Scheme.Spec)

/-- Compatibility of the chart inclusion `(X.jetSchemeCover k m').f U` with `jetSchemeTrunc`. -/
@[reassoc (attr := simp)]
theorem jetSchemeCover_f_jetSchemeTrunc {m m' : ℕ} (h : m ≤ m') (U : X.AffineZariskiSite) :
    (X.jetSchemeCover k m').f U ≫ X.jetSchemeTrunc k h =
      Spec.map ((X.jetPresheafIota k h).app (op U.val)) ≫ (X.jetSchemeCover k m).f U :=
  ι_colimMap _ U

/-- Global truncation `π_{m', m}` commutes with the structure projections to `X`. -/
@[reassoc (attr := simp)] theorem jetSchemeTrunc_toBase {m m' : ℕ} (h : m ≤ m') :
    X.jetSchemeTrunc k h ≫ X.jetSchemeToBase k m = X.jetSchemeToBase k m' := by
  refine X.jetScheme_hom_ext k fun U ↦ ?_
  let ι' : Spec (.of (HasseSchmidtAlgebra k m' Γ(X, U.val))) ⟶ X.jetScheme k m' :=
    (X.jetSchemeCover k m').f U
  let ι : Spec (.of (HasseSchmidtAlgebra k m Γ(X, U.val))) ⟶ X.jetScheme k m :=
    (X.jetSchemeCover k m).f U
  let iU : CommRingCat.of (HasseSchmidtAlgebra k m Γ(X, U.val)) ⟶
      CommRingCat.of (HasseSchmidtAlgebra k m' Γ(X, U.val)) :=
    (X.jetPresheafIota k h).app (op U.val)
  let eU : CommRingCat.of Γ(X, U.val) ⟶ CommRingCat.of (HasseSchmidtAlgebra k m Γ(X, U.val)) :=
    (X.toJetPresheaf k m).app (op U.val)
  let eU' : CommRingCat.of Γ(X, U.val) ⟶ CommRingCat.of (HasseSchmidtAlgebra k m' Γ(X, U.val)) :=
    (X.toJetPresheaf k m').app (op U.val)
  have hπ : ι' ≫ X.jetSchemeTrunc k h = Spec.map iU ≫ ι := X.jetSchemeCover_f_jetSchemeTrunc k h U
  have hm : ι ≫ X.jetSchemeToBase k m = Spec.map eU ≫ U.property.fromSpec :=
    X.jetSchemeCover_f_toBase k m U
  have hm' : ι' ≫ X.jetSchemeToBase k m' = Spec.map eU' ≫ U.property.fromSpec :=
    X.jetSchemeCover_f_toBase k m' U
  have hc : eU ≫ iU = eU' := NatTrans.congr_app (X.toJetPresheaf_comp_iota k h) (op U.val)
  change ι' ≫ X.jetSchemeTrunc k h ≫ X.jetSchemeToBase k m = ι' ≫ X.jetSchemeToBase k m'
  rw [reassoc_of% hπ, hm, ← Spec.map_comp_assoc, hc, hm']

/-- The transition morphism `π_{m', m}` is a morphism of `Spec k`-schemes. -/
instance instIsOverJetSchemeTrunc {m m' : ℕ} (h : m ≤ m') :
    (X.jetSchemeTrunc k h).IsOver (Spec (.of k)) :=
  ⟨by change (X.jetSchemeTrunc k h ≫ X.jetSchemeToBase k m) ≫ (X ↘ Spec (.of k)) = _
      rw [jetSchemeTrunc_toBase]; rfl⟩

/-- Chart pullback square for `π_{m', m} : 𝓛_{m'}(X) ⟶ 𝓛_m(X)` over each affine open `U`. -/
theorem isPullback_jetSchemeTrunc {m m' : ℕ} (h : m ≤ m') (U : X.AffineZariskiSite) :
    IsPullback (Spec.map ((X.jetPresheafIota k h).app (op U.val)))
      ((X.jetSchemeCover k m').f U) ((X.jetSchemeCover k m).f U) (X.jetSchemeTrunc k h) := by
  refine IsPullback.of_right ?_ (X.jetSchemeCover_f_jetSchemeTrunc k h U).symm
    (X.isPullback_jetSchemeCover k m U)
  rw [jetSchemeTrunc_toBase, ← Spec.map_comp_assoc, ← NatTrans.comp_app,
    toJetPresheaf_comp_iota]
  exact X.isPullback_jetSchemeCover k m' U

/-- Every transition morphism `π_{m', m} : 𝓛_{m'}(X) ⟶ 𝓛_m(X)` is affine. -/
instance isAffineHom_jetSchemeTrunc {m m' : ℕ} (h : m ≤ m') :
    IsAffineHom (X.jetSchemeTrunc k h) := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun y ↦ ?_
  obtain ⟨x, hx⟩ := (X.jetSchemeCover k m).covers y
  let U : X.AffineZariskiSite := (X.jetSchemeCover k m).idx y
  have hU_aff : IsAffine ((X.jetSchemeCover k m).X U) := by
    rw [X.jetSchemeCover_X k m U]; infer_instance
  have hU'_aff : IsAffine ((X.jetSchemeCover k m').X U) := by
    rw [X.jetSchemeCover_X k m' U]; infer_instance
  refine ⟨((X.jetSchemeCover k m).f U).opensRange, ⟨x, hx⟩,
    isAffineOpen_opensRange ((X.jetSchemeCover k m).f U), ?_⟩
  have hpre : X.jetSchemeTrunc k h ⁻¹ᵁ ((X.jetSchemeCover k m).f U).opensRange =
      ((X.jetSchemeCover k m').f U).opensRange := by
    rw [← X.jetSchemeToBase_preimage k m U, ← Scheme.Hom.comp_preimage,
      X.jetSchemeTrunc_toBase k h, X.jetSchemeToBase_preimage k m' U]
  rw [hpre]
  exact isAffineOpen_opensRange ((X.jetSchemeCover k m').f U)

/-- Presheaf `U ↦ HS^∞_{Γ(X, U)/k}` on opens of `X`. -/
def arcPresheaf : X.Opensᵒᵖ ⥤ CommRingCat.{u} where
  obj U := .of (ArcAlgebra k Γ(X, U.unop))
  map i := CommRingCat.ofHom (ArcAlgebra.map (X.presheafMapAlgHom k i)).toRingHom
  map_id _ := by
    ext1
    rw [presheafMapAlgHom_id, ArcAlgebra.map_id]
    rfl
  map_comp i j := by
    ext1
    rw [presheafMapAlgHom_comp, ArcAlgebra.map_comp]
    rfl

/-- Structure morphism `𝒪_X ⟶ arcPresheaf` sending `a ↦ a^{(0)}`. -/
def toArcPresheaf : X.presheaf ⟶ X.arcPresheaf k where
  app U := CommRingCat.ofHom (algebraMap Γ(X, U.unop) (ArcAlgebra k Γ(X, U.unop)))
  naturality _ _ i := by
    ext a
    exact (ArcAlgebra.map_algebraMap_self (X.presheafMapAlgHom k i) a).symm

/-- On the affine opens of `X`, `toArcPresheaf` is coequifibered. -/
theorem coequifibered_toArcPresheaf :
    ((toOpensFunctor X).op.whiskerLeft (X.toArcPresheaf k)).Coequifibered :=
  coequifibered_iff_forall_isLocalizationAway.mpr fun U f ↦ by
    have : IsScalarTower k Γ(X, U.val) Γ(X, X.basicOpen f) :=
      IsScalarTower.of_algebraMap_eq fun c ↦
        (X.presheafMapAlgHom k (homOfLE (X.basicOpen_le f)).op).commutes c |>.symm
    have := U.property.isLocalization_basicOpen f
    exact ArcAlgebra.isLocalization_away (k := k) (B := Γ(X, X.basicOpen f)) f

/-- Relative gluing datum of the global formal arc scheme `𝓛_∞(X)`. -/
def arcGluingData : (directedCover X).RelativeGluingData :=
  relativeGluingData (X.coequifibered_toArcPresheaf k)

/-- The gluing diagram of `arcGluingData` is locally directed. -/
instance isLocallyDirected_arcGluingData :
    ((X.arcGluingData k).functor ⋙ Scheme.forget).IsLocallyDirected :=
  isLocallyDirected_relativeGluingData _

/-- The global formal arc scheme `𝓛_∞(X)` of a `k`-scheme `X`, glued from the local charts
`Spec (HS^∞_{Γ(X, U)/k})` over affine opens `U` of `X`. -/
def arcScheme : Scheme.{u} :=
  (X.arcGluingData k).glued

/-- Structure morphism `π_∞ : 𝓛_∞(X) ⟶ X` of the formal arc scheme. -/
def arcSchemeToBase : X.arcScheme k ⟶ X :=
  (X.arcGluingData k).toBase

/-- Canonical `Spec k`-scheme structure on `𝓛_∞(X)`. -/
instance instOverArcScheme : (X.arcScheme k).Over (Spec (.of k)) :=
  ⟨X.arcSchemeToBase k ≫ (X ↘ Spec (.of k))⟩

/-- The structure morphism `𝓛_∞(X) ⟶ X` is a morphism over `Spec k`. -/
instance instIsOverArcSchemeToBase : (X.arcSchemeToBase k).IsOver (Spec (.of k)) := ⟨rfl⟩

/-- Affine chart open cover of `𝓛_∞(X)` indexed by `X.AffineZariskiSite`. -/
def arcSchemeCover : (X.arcScheme k).OpenCover :=
  (X.arcGluingData k).cover

/-- Chart morphisms of `arcSchemeCover` are open immersions. -/
instance isOpenImmersion_arcSchemeCover_f (U : X.AffineZariskiSite) :
    IsOpenImmersion ((X.arcSchemeCover k).f U) :=
  isOpenImmersion_relativeGluingData_cover_f (X.coequifibered_toArcPresheaf k) U

/-- Compatibility of the chart inclusion `(X.arcSchemeCover k).f U` with `arcSchemeToBase`. -/
@[reassoc (attr := simp)] theorem arcSchemeCover_f_toBase (U : X.AffineZariskiSite) :
    (X.arcSchemeCover k).f U ≫ X.arcSchemeToBase k =
      Spec.map ((X.toArcPresheaf k).app (op U.val)) ≫ U.property.fromSpec :=
  relativeGluingData_cover_f_toBase (X.coequifibered_toArcPresheaf k) U

/-- Over each affine open `U` of `X`, `𝓛_∞(X)` pulls back to `Spec (HS^∞_{Γ(X, U)/k})`. -/
theorem isPullback_arcSchemeCover (U : X.AffineZariskiSite) :
    IsPullback (Spec.map ((X.toArcPresheaf k).app (op U.val)) ≫ U.property.isoSpec.inv)
      ((X.arcSchemeCover k).f U) U.val.ι (X.arcSchemeToBase k) :=
  isPullback_relativeGluingData_cover (X.coequifibered_toArcPresheaf k) U

/-- The structure morphism `π_∞ : 𝓛_∞(X) ⟶ X` is affine. -/
instance isAffineHom_arcSchemeToBase : IsAffineHom (X.arcSchemeToBase k) :=
  isAffineHom_relativeGluingData_toBase (X.coequifibered_toArcPresheaf k)

/-- Natural transformation `jetPresheaf m ⟶ arcPresheaf`. -/
def jetPresheafToArc (m : ℕ) : X.jetPresheaf k m ⟶ X.arcPresheaf k where
  app U :=
    CommRingCat.ofHom (HasseSchmidtAlgebra.toArcAlgebra (k := k) (A := Γ(X, U.unop)) m).toRingHom
  naturality _ _ i :=
    congrArg (fun φ ↦ CommRingCat.ofHom φ.toRingHom)
      (HasseSchmidtAlgebra.arcMap_comp_toArcAlgebra m (X.presheafMapAlgHom k i)).symm

/-- Composition of `toJetPresheaf k m` with `jetPresheafToArc k m` equals `toArcPresheaf k`. -/
@[simp] theorem toJetPresheaf_comp_toArc (m : ℕ) :
    X.toJetPresheaf k m ≫ X.jetPresheafToArc k m = X.toArcPresheaf k := by
  ext ⟨U⟩ a
  exact HasseSchmidtAlgebra.toArcAlgebra_algebraMap_self m a

/-- Projection morphism `π_{∞, m} : 𝓛_∞(X) ⟶ 𝓛_m(X)` from the formal arc scheme to the `m`-jet
scheme. -/
def arcSchemeToJet (m : ℕ) : X.arcScheme k ⟶ X.jetScheme k m :=
  colimMap (Functor.whiskerRight
    (((toOpensFunctor X).op.whiskerLeft (X.jetPresheafToArc k m)).rightOp) Scheme.Spec)

/-- Compatibility of the chart inclusion `(X.arcSchemeCover k).f U` with `arcSchemeToJet`. -/
@[reassoc (attr := simp)]
theorem arcSchemeCover_f_arcSchemeToJet (m : ℕ) (U : X.AffineZariskiSite) :
    (X.arcSchemeCover k).f U ≫ X.arcSchemeToJet k m =
      Spec.map ((X.jetPresheafToArc k m).app (op U.val)) ≫ (X.jetSchemeCover k m).f U :=
  ι_colimMap _ U

/-- Projection `π_{∞, m}` commutes with the structure morphisms to `X`. -/
@[reassoc (attr := simp)] theorem arcSchemeToJet_toBase (m : ℕ) :
    X.arcSchemeToJet k m ≫ X.jetSchemeToBase k m = X.arcSchemeToBase k := by
  refine colimit.hom_ext fun U ↦ ?_
  let ιArc : Spec (.of (ArcAlgebra k Γ(X, U.val))) ⟶ X.arcScheme k := (X.arcSchemeCover k).f U
  let ιm : Spec (.of (HasseSchmidtAlgebra k m Γ(X, U.val))) ⟶ X.jetScheme k m :=
    (X.jetSchemeCover k m).f U
  let iU : CommRingCat.of (HasseSchmidtAlgebra k m Γ(X, U.val)) ⟶
      CommRingCat.of (ArcAlgebra k Γ(X, U.val)) :=
    (X.jetPresheafToArc k m).app (op U.val)
  let em : CommRingCat.of Γ(X, U.val) ⟶ CommRingCat.of (HasseSchmidtAlgebra k m Γ(X, U.val)) :=
    (X.toJetPresheaf k m).app (op U.val)
  let eArc : CommRingCat.of Γ(X, U.val) ⟶ CommRingCat.of (ArcAlgebra k Γ(X, U.val)) :=
    (X.toArcPresheaf k).app (op U.val)
  have hπ : ιArc ≫ X.arcSchemeToJet k m = Spec.map iU ≫ ιm :=
    X.arcSchemeCover_f_arcSchemeToJet k m U
  have hm : ιm ≫ X.jetSchemeToBase k m = Spec.map em ≫ U.property.fromSpec :=
    X.jetSchemeCover_f_toBase k m U
  have hArc : ιArc ≫ X.arcSchemeToBase k = Spec.map eArc ≫ U.property.fromSpec :=
    X.arcSchemeCover_f_toBase k U
  have hc : em ≫ iU = eArc := NatTrans.congr_app (X.toJetPresheaf_comp_toArc k m) (op U.val)
  change ιArc ≫ X.arcSchemeToJet k m ≫ X.jetSchemeToBase k m = ιArc ≫ X.arcSchemeToBase k
  rw [reassoc_of% hπ, hm, ← Spec.map_comp_assoc, hc, hArc]

/-- Chart pullback square for `π_{∞, m} : 𝓛_∞(X) ⟶ 𝓛_m(X)` over each affine open `U`. -/
theorem isPullback_arcSchemeToJet (m : ℕ) (U : X.AffineZariskiSite) :
    IsPullback (Spec.map ((X.jetPresheafToArc k m).app (op U.val)))
      ((X.arcSchemeCover k).f U) ((X.jetSchemeCover k m).f U) (X.arcSchemeToJet k m) := by
  refine IsPullback.of_right ?_ (X.arcSchemeCover_f_arcSchemeToJet k m U).symm
    (X.isPullback_jetSchemeCover k m U)
  rw [arcSchemeToJet_toBase, ← Spec.map_comp_assoc, ← NatTrans.comp_app,
    toJetPresheaf_comp_toArc]
  exact X.isPullback_arcSchemeCover k U

/-- The `U`-th chart of `arcSchemeCover` is `Spec (HS^∞_{Γ(X, U)/k})`. -/
theorem arcSchemeCover_X (U : X.AffineZariskiSite) :
    (X.arcSchemeCover k).X U = Spec (.of (ArcAlgebra k Γ(X, U.val))) := rfl

/-- Preimage of an affine open `U` under `arcSchemeToBase` is the range of the `U`-th chart. -/
theorem arcSchemeToBase_preimage (U : X.AffineZariskiSite) :
    X.arcSchemeToBase k ⁻¹ᵁ U.val = ((X.arcSchemeCover k).f U).opensRange :=
  relativeGluingData_toBase_preimage (X.coequifibered_toArcPresheaf k) U

/-- Every projection `π_{∞, m} : 𝓛_∞(X) ⟶ 𝓛_m(X)` is affine. -/
instance isAffineHom_arcSchemeToJet (m : ℕ) : IsAffineHom (X.arcSchemeToJet k m) := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun y ↦ ?_
  obtain ⟨x, hx⟩ := (X.jetSchemeCover k m).covers y
  let U : X.AffineZariskiSite := (X.jetSchemeCover k m).idx y
  have hU_aff : IsAffine ((X.jetSchemeCover k m).X U) := by
    rw [X.jetSchemeCover_X k m U]; infer_instance
  have hUArc_aff : IsAffine ((X.arcSchemeCover k).X U) := by
    rw [X.arcSchemeCover_X k U]; infer_instance
  refine ⟨((X.jetSchemeCover k m).f U).opensRange, ⟨x, hx⟩,
    isAffineOpen_opensRange ((X.jetSchemeCover k m).f U), ?_⟩
  have hpre : X.arcSchemeToJet k m ⁻¹ᵁ ((X.jetSchemeCover k m).f U).opensRange =
      ((X.arcSchemeCover k).f U).opensRange := by
    rw [← X.jetSchemeToBase_preimage k m U, ← Scheme.Hom.comp_preimage,
      X.arcSchemeToJet_toBase k m, X.arcSchemeToBase_preimage k U]
  rw [hpre]
  exact isAffineOpen_opensRange ((X.arcSchemeCover k).f U)

end GlobalGluing

/-! ### Formal power series locality and affine factorization of formal arcs -/

section LocalArcFactorization

/-- Every morphism from `Spec S` of a local commutative ring `S` into a scheme `X` factors through
an affine open subscheme `U ∈ X.affineOpens`. -/
theorem exists_factor_affineOpen_of_isLocalRing (X : Scheme.{u}) {S : Type u} [CommRing S]
    [IsLocalRing S] (γ : Spec (.of S) ⟶ X) :
    ∃ (U : X.affineOpens) (γ' : Spec (.of S) ⟶ U.val), γ' ≫ U.val.ι = γ := by
  let x₀ : Spec (.of S) := IsLocalRing.closedPoint S
  obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top X).ge (Set.mem_univ (γ x₀)))
  have hrange : Set.range γ ⊆ Set.range U.val.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    exact (IsLocalRing.specializes_closedPoint p).mem_open (γ ⁻¹ᵁ U.val).isOpen hxU
  exact ⟨U, IsOpenImmersion.lift U.val.ι γ hrange, IsOpenImmersion.lift_fac U.val.ι γ hrange⟩

/-- For any scheme `X` and local ring `R`, every formal arc `Spec(R⟦X⟧) ⟶ X` factors through an
affine open subscheme `U ⊆ X`. -/
theorem exists_factor_affineOpen_of_powerSeries (X : Scheme.{u}) {R : Type u} [CommRing R]
    [IsLocalRing R] (γ : Spec (.of (PowerSeries R)) ⟶ X) :
    ∃ (U : X.affineOpens) (γ' : Spec (.of (PowerSeries R)) ⟶ U.val), γ' ≫ U.val.ι = γ :=
  exists_factor_affineOpen_of_isLocalRing X γ

end LocalArcFactorization

/-! ### Kolchin irreducibility for polynomial jet and arc schemes -/

section KolchinScheme

/-- Over an integral domain `k`, `Spec (HS^m_{k[x_j]/k})` is irreducible. -/
theorem irreducibleSpace_spec_hasseSchmidt_mvPolynomial (k : Type u) [CommRing k] [IsDomain k]
    (m : ℕ) (σ : Type u) :
    IrreducibleSpace (Spec (.of (HasseSchmidtAlgebra k m (MvPolynomial σ k)))) := inferInstance

/-- Over an integral domain `k`, `Spec (HS^∞_{k[x_j]/k})` is irreducible. -/
theorem irreducibleSpace_spec_arcAlgebra_mvPolynomial (k : Type u) [CommRing k] [IsDomain k]
    (σ : Type u) :
    IrreducibleSpace (Spec (.of (ArcAlgebra k (MvPolynomial σ k)))) := inferInstance

end KolchinScheme

end AlgebraicGeometry.Scheme

/-! ### General projective-limit Kolchin irreducibility -/

namespace TopologicalSpace

/-- If `p_m⁻¹(W)` (`m ≥ 0`, `W ⊆ Z_m` open) forms a topological basis of `Z`, every projection
`p_m : Z → Z_m` is continuous. -/
theorem continuous_of_isTopologicalBasis_preimage {Z : Type*} [TopologicalSpace Z]
    {Zm : ℕ → Type*} [∀ m, TopologicalSpace (Zm m)] (p : ∀ m, Z → Zm m)
    (hbasis : IsTopologicalBasis {B : Set Z | ∃ (m : ℕ) (W : Set (Zm m)),
      IsOpen W ∧ B = p m ⁻¹' W}) (m : ℕ) :
    Continuous (p m) :=
  continuous_def.mpr fun W hW ↦ hbasis.isOpen ⟨m, W, hW, rfl⟩

/-- Projective-limit Kolchin irreducibility criterion: if `Z` maps to irreducible spaces `Z_m` with
continuous compatible transitions, dense ranges, and inverse-image open basis, then `Z` is
irreducible. -/
theorem irreducibleSpace_of_projectiveLimit {Z : Type*} [TopologicalSpace Z]
    {Zm : ℕ → Type*} [∀ m, TopologicalSpace (Zm m)] [∀ m, IrreducibleSpace (Zm m)]
    (p : ∀ m, Z → Zm m) (q : ∀ {m m' : ℕ}, m ≤ m' → Zm m' → Zm m)
    (hq_cont : ∀ {m m' : ℕ} (h : m ≤ m'), Continuous (q h))
    (hcomp : ∀ {m m' : ℕ} (h : m ≤ m'), q h ∘ p m' = p m)
    (hdense : ∀ m, DenseRange (p m))
    (hbasis : IsTopologicalBasis {B : Set Z | ∃ (m : ℕ) (W : Set (Zm m)),
      IsOpen W ∧ B = p m ⁻¹' W}) :
    IrreducibleSpace Z := by
  have hneZ : Nonempty Z := by
    obtain ⟨y₀⟩ : Nonempty (Zm 0) := inferInstance
    obtain ⟨_, -, z₀, -⟩ := dense_iff_inter_open.mp (hdense 0) Set.univ isOpen_univ ⟨y₀, trivial⟩
    exact ⟨z₀⟩
  refine { toPreirreducibleSpace := ⟨?_⟩, toNonempty := hneZ }
  rintro U₁ U₂ hU₁ hU₂ ⟨x₁, -, hx₁⟩ ⟨x₂, -, hx₂⟩
  obtain ⟨_, ⟨m₁, W₁, hW₁, rfl⟩, hxW₁, hsub₁⟩ :=
    (hbasis.mem_nhds_iff.mp (hU₁.mem_nhds hx₁))
  obtain ⟨_, ⟨m₂, W₂, hW₂, rfl⟩, hxW₂, hsub₂⟩ :=
    (hbasis.mem_nhds_iff.mp (hU₂.mem_nhds hx₂))
  let M := max m₁ m₂
  let V₁ : Set (Zm M) := q (le_max_left m₁ m₂) ⁻¹' W₁
  let V₂ : Set (Zm M) := q (le_max_right m₁ m₂) ⁻¹' W₂
  have hV₁_open : IsOpen V₁ := hW₁.preimage (hq_cont (le_max_left m₁ m₂))
  have hV₂_open : IsOpen V₂ := hW₂.preimage (hq_cont (le_max_right m₁ m₂))
  have hV₁_ne : V₁.Nonempty := ⟨p M x₁, by
    change (q (le_max_left m₁ m₂) ∘ p M) x₁ ∈ W₁
    rwa [hcomp (le_max_left m₁ m₂)]⟩
  have hV₂_ne : V₂.Nonempty := ⟨p M x₂, by
    change (q (le_max_right m₁ m₂) ∘ p M) x₂ ∈ W₂
    rwa [hcomp (le_max_right m₁ m₂)]⟩
  have hV_inter : (V₁ ∩ V₂).Nonempty := by
    obtain ⟨y, -, hy₁, hy₂⟩ := (IrreducibleSpace.isIrreducible_univ (X := Zm M)).2
      V₁ V₂ hV₁_open hV₂_open (by simpa using hV₁_ne) (by simpa using hV₂_ne)
    exact ⟨y, hy₁, hy₂⟩
  obtain ⟨y, ⟨hy₁, hy₂⟩, z, rfl⟩ :=
    dense_iff_inter_open.mp (hdense M) (V₁ ∩ V₂) (hV₁_open.inter hV₂_open) hV_inter
  have hz₁ : z ∈ p m₁ ⁻¹' W₁ := by
    rw [← hcomp (le_max_left m₁ m₂)]; exact hy₁
  have hz₂ : z ∈ p m₂ ⁻¹' W₂ := by
    rw [← hcomp (le_max_right m₁ m₂)]; exact hy₂
  exact ⟨z, trivial, hsub₁ hz₁, hsub₂ hz₂⟩

end TopologicalSpace

/-! ### Complete-intersection jet height bounds and Mustață's dimensional criteria -/

namespace Algebra.HasseSchmidtAlgebra

section Presentation

/-- Canonical `k`-algebra presentation of `k[x_i : i ∈ ι] ⧸ (r_j : j ∈ τ)` by `ι` generators and
`τ` relations. -/
def quotientMvPolynomialPresentation (k : Type*) [CommRing k] (ι τ : Type*)
    (rel : τ → MvPolynomial ι k) :
    Algebra.Presentation k (MvPolynomial ι k ⧸ Ideal.span (Set.range rel)) ι τ :=
  let I : Ideal (MvPolynomial ι k) := Ideal.span (Set.range rel)
  let G : Algebra.Generators k (MvPolynomial ι k ⧸ I) ι :=
    Algebra.Generators.ofSurjective (fun i ↦ Ideal.Quotient.mk I (MvPolynomial.X i)) <| by
      intro q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨p, ?_⟩
      have heq : MvPolynomial.aeval (fun i : ι ↦ Ideal.Quotient.mk I (MvPolynomial.X i)) =
          Ideal.Quotient.mkₐ k I := MvPolynomial.algHom_ext fun i ↦ by simp
      exact DFunLike.congr_fun heq p
  { toGenerators := G
    relation := rel
    span_range_relation_eq_ker := by
      rw [Algebra.Generators.ker_eq_ker_aeval_val]
      have heq : MvPolynomial.aeval G.val = Ideal.Quotient.mkₐ k I :=
        MvPolynomial.algHom_ext fun i ↦ by simp [G]
      rw [heq, Ideal.Quotient.mkₐ_ker] }

/-- Explicit `k`-algebra presentation of `HS^m_{(k[x_j] ⧸ (f_ℓ))/k}` by `σ × Fin (m + 1)`
generators and `Λ × Fin (m + 1)` jet polynomial relations. -/
def mvPolynomialQuotientPresentation (k : Type*) [CommRing k] {σ Λ : Type*} (m : ℕ)
    (f : Λ → MvPolynomial σ k) :
    Algebra.Presentation k
      (HasseSchmidtAlgebra k m (MvPolynomial σ k ⧸ Ideal.span (Set.range f)))
      (σ × Fin (m + 1)) (Λ × Fin (m + 1)) :=
  (quotientMvPolynomialPresentation k (σ × Fin (m + 1)) (Λ × Fin (m + 1))
    (fun li : Λ × Fin (m + 1) ↦ jetPoly m (f li.1) li.2)).ofAlgEquiv
      (mvPolynomialQuotientEquiv (k := k) m f).symm

/-- Over a field `k`, for `A = k[x_1, …, x_N] ⧸ (f_1, …, f_c)` with `c ≤ N`, every maximal ideal
of `HS^m_{A/k}` has height at least `(m + 1) * (N - c)`. -/
theorem height_ge_of_isMaximal_quotient {k : Type*} [Field k] {N c : ℕ} (hc : c ≤ N) (m : ℕ)
    (f : Fin c → MvPolynomial (Fin N) k)
    (𝔪 : Ideal (HasseSchmidtAlgebra k m (MvPolynomial (Fin N) k ⧸ Ideal.span (Set.range f))))
    [𝔪.IsMaximal] :
    (((m + 1) * (N - c) : ℕ) : ℕ∞) ≤ 𝔪.height := by
  let P := mvPolynomialQuotientPresentation k m f
  have hdim : P.dimension = (m + 1) * (N - c) := by
    have hadd : (m + 1) * (N - c) + Nat.card (Fin c × Fin (m + 1)) =
        Nat.card (Fin N × Fin (m + 1)) := by
      simp only [Nat.card_prod, Nat.card_fin]
      rw [mul_comm c (m + 1), mul_comm N (m + 1), ← Nat.mul_add, Nat.sub_add_cancel hc]
    change Nat.card _ - Nat.card _ = _; exact Nat.sub_eq_of_eq_add hadd.symm
  rw [← hdim]
  exact P.dimension_le_height_of_isMaximal 𝔪

/-- Over a field `k`, for `A = k[x_1, …, x_N] ⧸ (f_1, …, f_c)` with `c ≤ N`, if
`dim HS^m_{A/k} ≤ (m + 1) * (N - c)`, then `Spec (HS^m_{A/k})` is pure-dimensional of dimension
`(m + 1) * (N - c)`. -/
theorem isPureDimensional_primeSpectrum_quotient {k : Type*} [Field k] {N c : ℕ} (hc : c ≤ N)
    (m : ℕ) (f : Fin c → MvPolynomial (Fin N) k)
    (hdim_le : ringKrullDim
      (HasseSchmidtAlgebra k m (MvPolynomial (Fin N) k ⧸ Ideal.span (Set.range f))) ≤
      ((m + 1) * (N - c) : ℕ)) :
    TauCeti.IsPureDimensional ((m + 1) * (N - c))
      (PrimeSpectrum
        (HasseSchmidtAlgebra k m (MvPolynomial (Fin N) k ⧸ Ideal.span (Set.range f)))) := by
  let P := mvPolynomialQuotientPresentation k m f
  have hdim : P.dimension = (m + 1) * (N - c) := by
    have hadd : (m + 1) * (N - c) + Nat.card (Fin c × Fin (m + 1)) =
        Nat.card (Fin N × Fin (m + 1)) := by
      simp only [Nat.card_prod, Nat.card_fin]
      rw [mul_comm c (m + 1), mul_comm N (m + 1), ← Nat.mul_add, Nat.sub_add_cancel hc]
    change Nat.card _ - Nat.card _ = _; exact Nat.sub_eq_of_eq_add hadd.symm
  rw [← hdim] at hdim_le ⊢
  exact P.isPureDimensional_primeSpectrum hdim_le

/-- Over a field `k`, `Spec (HS^m_{k[x_1, …, x_d]/k})` has pure dimension `(m + 1) * d`. -/
theorem isPureDimensional_primeSpectrum_mvPolynomial (k : Type*) [Field k] (m d : ℕ) :
    TauCeti.IsPureDimensional ((m + 1) * d)
      (PrimeSpectrum (HasseSchmidtAlgebra k m (MvPolynomial (Fin d) k))) := by
  let P := (Algebra.Presentation.mvPolynomial.{0} k (Fin d × Fin (m + 1))).ofAlgEquiv
    (mvPolynomialEquiv k m (Fin d)).symm
  have hdim : P.dimension = (m + 1) * d := by
    simp [P, mul_comm]
  have hkrull : ringKrullDim (HasseSchmidtAlgebra k m (MvPolynomial (Fin d) k)) ≤ P.dimension := by
    rw [RingEquiv.ringKrullDim (mvPolynomialEquiv k m (Fin d)).toRingEquiv, hdim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
      ENat.card_eq_coe_natCard, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm]
    rfl
  exact hdim ▸ P.isPureDimensional_primeSpectrum hkrull

end Presentation

end Algebra.HasseSchmidtAlgebra

/-! ### Open-complement Krull-dimensional criteria for pure dimension and irreducibility -/

namespace TauCeti

section OpenComplementDimension

/-- If every irreducible component of `Y` has Krull dimension `≥ D` and every component meeting
`U` has Krull dimension `D`, then `Y` has pure dimension `D` iff `dim(Y \ U) ≤ D`. -/
theorem isPureDimensional_iff_topologicalKrullDim_compl_le {Y : Type*} [TopologicalSpace Y]
    {D : ℕ} {U : Set Y}
    (hge : ∀ W ∈ irreducibleComponents Y, (D : WithBot ℕ∞) ≤ topologicalKrullDim ↥W)
    (hmeet : ∀ W ∈ irreducibleComponents Y, (W ∩ U).Nonempty → topologicalKrullDim ↥W = D) :
    IsPureDimensional D Y ↔ topologicalKrullDim ↥(Uᶜ) ≤ D := by
  rw [isPureDimensional_iff]
  constructor
  · intro hY
    refine iSup_le fun p ↦ ?_
    let f := IrreducibleCloseds.map (Subtype.val : ↥(Uᶜ) → Y) continuous_subtypeVal
    have hf : StrictMono f := IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal
    let pY : LTSeries (IrreducibleCloseds Y) := p.map f hf
    obtain ⟨W, hW, hlastW⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
      pY.last.isIrreducible
    have hsub (j : Fin (pY.length + 1)) : (pY j : Set Y) ⊆ W :=
      fun _ hx ↦ hlastW (pY.monotone (Fin.le_last j) hx)
    have hirr (j : Fin (pY.length + 1)) :
        IsIrreducible (Subtype.val ⁻¹' (pY j : Set Y) : Set ↥W) := by
      have := Subtype.irreducibleSpace (pY j).isIrreducible
      have := (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
        (by simpa using hsub j)).irreducibleSpace_iff.mpr (inferInstance : IrreducibleSpace (pY j))
      exact IsIrreducible.of_subtype
    let pW : LTSeries (IrreducibleCloseds ↥W) :=
      ⟨pY.length, fun j ↦ ⟨Subtype.val ⁻¹' (pY j : Set Y), hirr j,
        (pY j).isClosed.preimage continuous_subtypeVal⟩, fun j ↦ by
          refine lt_of_le_of_ne (Set.preimage_mono (pY.step j).le) fun heq ↦ ?_
          have hp : pY j.castSucc < pY j.succ := pY.step j
          refine hp.ne (IrreducibleCloseds.ext (Set.ext fun x ↦ ?_))
          by_cases hx : x ∈ W
          · exact Set.ext_iff.mp heq ⟨x, hx⟩
          · exact iff_of_false (fun h₁ ↦ hx (hsub _ h₁)) (fun h₂ ↦ hx (hsub _ h₂))⟩
    exact (Order.LTSeries.length_le_krullDim pW).trans_eq (hY W hW)
  · intro hZ W hW
    by_cases hWU : (W ∩ U).Nonempty
    · exact hmeet W hW hWU
    · have hsub : W ⊆ Uᶜ := fun w hw hwU ↦ hWU ⟨w, hw, hwU⟩
      have hind : IsInducing (Set.inclusion hsub) :=
        IsInducing.of_comp (continuous_inclusion hsub) continuous_subtypeVal IsInducing.subtypeVal
      exact le_antisymm (hind.topologicalKrullDim_le.trans hZ) (hge W hW)

/-- If `U` is an irreducible open subset of `Y`, every irreducible component of `Y` has dimension
`≥ D`, and every component meeting `U` has dimension `D`, then `Y` is irreducible iff
`dim(Y \ U) < D`. -/
theorem irreducibleSpace_iff_topologicalKrullDim_compl_lt {Y : Type*} [TopologicalSpace Y]
    {D : ℕ} {U : Set Y} (hU : IsOpen U) (hUirr : IsIrreducible U)
    (hge : ∀ W ∈ irreducibleComponents Y, (D : WithBot ℕ∞) ≤ topologicalKrullDim ↥W)
    (hmeet : ∀ W ∈ irreducibleComponents Y, (W ∩ U).Nonempty → topologicalKrullDim ↥W = D) :
    IrreducibleSpace Y ↔ topologicalKrullDim ↥(Uᶜ) < D := by
  constructor
  · intro hYirr
    have huniv_mem : (Set.univ : Set Y) ∈ irreducibleComponents Y :=
      ⟨IrreducibleSpace.isIrreducible_univ Y, fun V _ _ ↦ Set.subset_univ V⟩
    have hdimY : topologicalKrullDim Y = D := by
      have htop := Homeomorph.Set.univ Y |>.isHomeomorph.topologicalKrullDim_eq
      exact htop.symm.trans (hmeet Set.univ huniv_mem (by simpa using hUirr.nonempty))
    by_cases hempty : IsEmpty (IrreducibleCloseds ↥(Uᶜ))
    · have hbot : topologicalKrullDim ↥(Uᶜ) = ⊥ := Order.krullDim_eq_bot
      rw [hbot]
      exact WithBot.bot_lt_coe (D : ℕ∞)
    · obtain ⟨c₀⟩ := not_isEmpty_iff.mp hempty
      let f := IrreducibleCloseds.map (Subtype.val : ↥(Uᶜ) → Y) continuous_subtypeVal
      have hf : StrictMono f :=
        IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal
      have hsub_compl : ∀ c : IrreducibleCloseds ↥(Uᶜ), (f c : Set Y) ⊆ Uᶜ := fun c ↦
        closure_minimal (Subtype.coe_image_subset Uᶜ c) hU.isClosed_compl
      let topY : IrreducibleCloseds Y :=
        ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Y, isClosed_univ⟩
      have hlt_top : ∀ c : IrreducibleCloseds ↥(Uᶜ), f c < topY := fun c ↦ by
        obtain ⟨u₀, hu₀⟩ := hUirr.nonempty
        exact lt_of_le_of_ne (Set.subset_univ _) fun heq ↦
          hsub_compl c (by rw [congrArg SetLike.coe heq]; trivial) hu₀
      have hlen_le : ∀ p : LTSeries (IrreducibleCloseds ↥(Uᶜ)), p.length + 1 ≤ D := fun p ↦ by
        let p' : LTSeries (IrreducibleCloseds Y) := (p.map f hf).snoc topY (hlt_top p.last)
        have hle := Order.LTSeries.length_le_krullDim p'
        change ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Y at hle
        rw [hdimY] at hle
        exact Nat.cast_le.mp (WithBot.coe_le_coe.mp hle)
      have hD_pos : 1 ≤ D := by
        simpa using hlen_le (RelSeries.singleton _ c₀)
      have hsup_le : topologicalKrullDim ↥(Uᶜ) ≤ ((D - 1 : ℕ) : WithBot ℕ∞) :=
        iSup_le fun p ↦ WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by have := hlen_le p; omega))
      exact hsup_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega)))
  · intro hlt
    have hcl_mem : closure U ∈ irreducibleComponents Y := by
      refine ⟨hUirr.closure, fun V hV hsub ↦ ?_⟩
      by_contra hnot
      have hopen₁ : (V ∩ U).Nonempty :=
        hUirr.nonempty.mono (Set.subset_inter (subset_closure.trans hsub) subset_rfl)
      have hopen₂ : (V ∩ (closure U)ᶜ).Nonempty := Set.inter_compl_nonempty_iff.mpr hnot
      obtain ⟨x, -, hxU, hxnot⟩ :=
        hV.2 U (closure U)ᶜ hU isClosed_closure.isOpen_compl hopen₁ hopen₂
      exact hxnot (subset_closure hxU)
    have huniv : closure U = Set.univ := by
      refine Set.eq_univ_of_forall fun y ↦ ?_
      let W := irreducibleComponent y
      have hW : W ∈ irreducibleComponents Y := irreducibleComponent_mem_irreducibleComponents y
      by_cases hWU : (W ∩ U).Nonempty
      · have hWsub : W ⊆ closure U :=
          (subset_closure_inter_of_isPreirreducible_of_isOpen hW.1.2 hU hWU).trans
            (closure_mono Set.inter_subset_right)
        have hWeq : W = closure U := hW.eq_of_le hcl_mem.1 hWsub
        exact hWeq ▸ mem_irreducibleComponent
      · have hsub : W ⊆ Uᶜ := fun w hw hwU ↦ hWU ⟨w, hw, hwU⟩
        have hind : IsInducing (Set.inclusion hsub) :=
          IsInducing.of_comp (continuous_inclusion hsub) continuous_subtypeVal
            IsInducing.subtypeVal
        exact absurd ((hge W hW).trans_lt (hind.topologicalKrullDim_le.trans_lt hlt))
          (lt_irrefl _)
    obtain ⟨u₀, hu₀⟩ := hUirr.nonempty
    exact { toPreirreducibleSpace := ⟨huniv ▸ hUirr.closure.2⟩, toNonempty := ⟨u₀⟩ }

end OpenComplementDimension

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive witness: `Spec(HS^1_{ℚ[x_1, x_2]/ℚ})` is irreducible and pure-dimensional of
dimension `4`, while `Bool` is a nontrivial discrete space failing irreducibility. -/
theorem jet_scheme_irreducible_and_non_irreducible_witness :
    IrreducibleSpace (Spec (.of (HasseSchmidtAlgebra ℚ 1 (MvPolynomial (Fin 2) ℚ)))) ∧
      IsPureDimensional 4
        (PrimeSpectrum (HasseSchmidtAlgebra ℚ 1 (MvPolynomial (Fin 2) ℚ))) ∧
      ¬ IrreducibleSpace Bool := by
  refine ⟨AlgebraicGeometry.Scheme.irreducibleSpace_spec_hasseSchmidt_mvPolynomial ℚ 1 (Fin 2),
    Algebra.HasseSchmidtAlgebra.isPureDimensional_primeSpectrum_mvPolynomial ℚ 1 2, ?_⟩
  intro hBool
  obtain ⟨b, -, hb₁, hb₂⟩ := hBool.isIrreducible_univ.2 {true} {false}
    (isOpen_discrete _) (isOpen_discrete _) ⟨true, trivial, rfl⟩ ⟨false, trivial, rfl⟩
  exact Bool.false_ne_true (hb₂.symm.trans hb₁)

end Witnesses

end TauCeti

end
