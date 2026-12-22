module

public import PaperLib.Algebra.Category.StarAlgCat.Basic
public import Mathlib.Algebra.Star.Unitary
public import TauCeti.Algebra.Star.StarPolynomial

/-!
# Universal Adjunctions for Unital Star-Algebras

Group `⋆`-algebra structure on `MonoidAlgebra R G` (scoped in `GroupStarAlgebra`) with its
unitary-representation universal property `MonoidAlgebra.liftUnitary`, together with three
universal adjunctions for `StarAlgCat R`:
- Free `⋆`-polynomials left adjoint to `forget (StarAlgCat R)` (`StarAlgCat.adj`).
- Group `⋆`-algebras left adjoint to the unitary group functor
  (`StarAlgCat.groupStarAlgUnitaryAdj`).
- Cofree conjugate-opposite `⋆`-algebras right adjoint to `forget₂ (StarAlgCat R) (AlgCat R)`
  (`StarAlgCat.forget₂CofreeAdj`).

## Main declarations

- `MonoidAlgebra.instStarOfGroup`, `MonoidAlgebra.star_of_group_def`,
  `MonoidAlgebra.instStarRingOfGroup`, `MonoidAlgebra.instStarModuleOfGroup` (scoped in
  `GroupStarAlgebra`), `MonoidAlgebra.mapDomainAlgHom_star`, `MonoidAlgebra.liftUnitary`.
- `StarAlgCat.free`, `StarAlgCat.adj`, `StarAlgCat.instIsRightAdjointForget`.
- `StarAlgCat.groupStarAlgFunctor`, `StarAlgCat.unitaryFunctor`,
  `StarAlgCat.groupStarAlgUnitaryAdj`.
- `StarAlgCat.ConjOp`, `StarAlgCat.CofreeStarAlg`, `StarAlgCat.cofreeFunctor`,
  `StarAlgCat.forget₂CofreeAdj`, `StarAlgCat.instIsLeftAdjointForgetToAlgCat`.

## References

* Seung-Yeal Ha, Hansol Park, *Emergent behaviors in group ring flocks*, arXiv:2011.07717 (2020)
  (source licensed under CC BY 4.0).
-/

public section
open CategoryTheory Limits
universe v u

noncomputable section
namespace MonoidAlgebra
section StarRing
variable {R G : Type*} [Semiring R] [StarRing R] [Group G]
/-- Group involution `∑ r_g g ↦ ∑ (star r_g) g⁻¹` on `MonoidAlgebra R G` over a `StarRing` `R`.
Enable with `open scoped GroupStarAlgebra`. -/
@[expose, instance_reducible]
def instStarOfGroup : Star (MonoidAlgebra R G) :=
  ⟨fun x ↦ map (starAddEquiv : R ≃+ R).toAddMonoidHom (mapDomain (·⁻¹) x)⟩
scoped[GroupStarAlgebra] attribute [instance] MonoidAlgebra.instStarOfGroup
open scoped GroupStarAlgebra
/-- Definitional formula for the group `⋆`-operation on `MonoidAlgebra R G`
(under `open scoped GroupStarAlgebra`). -/
theorem star_of_group_def (x : MonoidAlgebra R G) :
    star x = map (starAddEquiv : R ≃+ R).toAddMonoidHom (mapDomain (·⁻¹) x) := (rfl)

/-- On basis monomials in `MonoidAlgebra R G`, `star (single g r) = single g⁻¹ (star r)`
(under `open scoped GroupStarAlgebra`). -/
@[simp, grind =] theorem star_single_of_group (g : G) (r : R) :
    star (single g r : MonoidAlgebra R G) = single g⁻¹ (star r) := by simp [star_of_group_def]

/-- Group `⋆`-ring structure on `MonoidAlgebra R G` over a semiring `R` with `StarRing R`.
Enable with `open scoped GroupStarAlgebra`. -/
@[expose, instance_reducible]
def instStarRingOfGroup : StarRing (MonoidAlgebra R G) where
  star := star
  star_involutive x := by
    have hadd (a b : MonoidAlgebra R G) : star (a + b) = star a + star b := by
      simp [star_of_group_def, mapDomain_add, MonoidAlgebra.map_add]
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [star_of_group_def]
    | add _ _ hx hy => rw [hadd, hadd, hx, hy]
    | single _ _ => simp
  star_mul x y := by
    have hadd (a b : MonoidAlgebra R G) : star (a + b) = star a + star b := by
      simp [star_of_group_def, mapDomain_add, MonoidAlgebra.map_add]
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [star_of_group_def]
    | add _ _ hx₁ hx₂ => rw [add_mul, hadd, hadd, hx₁, hx₂, mul_add]
    | single _ _ =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp [star_of_group_def]
      | add _ _ hy₁ hy₂ => rw [mul_add, hadd, hadd, hy₁, hy₂, add_mul]
      | single _ _ => simp [single_mul_single, mul_inv_rev]
  star_add _ _ := by simp [star_of_group_def, mapDomain_add, MonoidAlgebra.map_add]
scoped[GroupStarAlgebra] attribute [instance] MonoidAlgebra.instStarRingOfGroup
/-- The `g`-coefficient of `star x` in `MonoidAlgebra R G` is `star (x.coeff g⁻¹)`
(under `open scoped GroupStarAlgebra`). -/
@[simp, grind =] theorem coeff_star_of_group (x : MonoidAlgebra R G) (g : G) :
    (star x).coeff g = star (x.coeff g⁻¹) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | single _ _ =>
    classical
    simp [Finsupp.single_apply, inv_eq_iff_eq_inv, apply_ite star]
end StarRing
section StarModule
open scoped GroupStarAlgebra
/-- Group `⋆`-module structure on `MonoidAlgebra R G` over a commutative `⋆`-semiring `R`.
Enable with `open scoped GroupStarAlgebra`. -/
theorem instStarModuleOfGroup {R G : Type*} [CommSemiring R] [StarRing R] [Group G] :
    StarModule R (MonoidAlgebra R G) := ⟨fun r x ↦ by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ hx hy => rw [smul_add, star_add, star_add, hx, hy, smul_add]
      | single _ _ => simp [smul_single]⟩
scoped[GroupStarAlgebra] attribute [instance] MonoidAlgebra.instStarModuleOfGroup
variable (R : Type*) [CommSemiring R] [StarRing R]
/-- Over a commutative `⋆`-semiring `R`, `mapDomainAlgHom R R φ` commutes with `star`
(under `open scoped GroupStarAlgebra`). -/
theorem mapDomainAlgHom_star {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (x : MonoidAlgebra R G) : mapDomainAlgHom R R φ (star x) = star (mapDomainAlgHom R R φ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [star_add, map_add, map_add, star_add, hx, hy]
  | single _ _ => simp

private lemma single_one_mem_unitary {G : Type*} [Group G] (g : G) :
    (single g 1 : MonoidAlgebra R G) ∈ unitary (MonoidAlgebra R G) := by
  rw [Unitary.mem_iff]
  simp [single_mul_single, one_def]

private def ofUnitary (G : Type*) [Group G] : G →* unitary (MonoidAlgebra R G) :=
  ⟨⟨fun g ↦ ⟨single g 1, single_one_mem_unitary R g⟩, Subtype.ext one_def.symm⟩,
    fun _ _ ↦ Subtype.ext <| by simp [single_mul_single]⟩

private def liftUnitaryAux {G A : Type*} [Group G] [Semiring A] [Algebra R A] [StarRing A]
    [StarModule R A] (ρ : G →* unitary A) : MonoidAlgebra R G →⋆ₐ[R] A where
  toAlgHom := lift R A G ((Submonoid.subtype (unitary A)).comp ρ)
  map_star' x := by
    change lift R A G ((Submonoid.subtype (unitary A)).comp ρ) (star x) =
      star (lift R A G ((Submonoid.subtype (unitary A)).comp ρ) x)
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => rw [star_add, map_add, map_add, star_add, hx, hy]
    | single _ _ => simp [star_smul, ← Unitary.star_eq_inv]

private def liftUnitaryInvAux {G A : Type*} [Group G] [Semiring A] [Algebra R A]
    [StarRing A] (Φ : MonoidAlgebra R G →⋆ₐ[R] A) : G →* unitary A :=
  (Unitary.map (StarMonoidHom.ofClass Φ)).toMonoidHom.comp (ofUnitary R G)

/-- Universal bijection `(G →* unitary A) ≃ (MonoidAlgebra R G →⋆ₐ[R] A)` over a commutative
`⋆`-semiring `R` and any `R`-`⋆`-semiring algebra `A` (under `open scoped GroupStarAlgebra`). -/
def liftUnitary {G A : Type*} [Group G] [Semiring A] [Algebra R A] [StarRing A]
    [StarModule R A] : (G →* unitary A) ≃ (MonoidAlgebra R G →⋆ₐ[R] A) where
  toFun := liftUnitaryAux R
  invFun := liftUnitaryInvAux R
  left_inv _ := MonoidHom.ext fun _ ↦ Subtype.ext <| by
    simp [liftUnitaryAux, liftUnitaryInvAux, ofUnitary]
  right_inv Φ := StarAlgHom.ext fun x ↦ DFunLike.congr_fun
    (by
      ext g
      simp [liftUnitaryAux, liftUnitaryInvAux, ofUnitary] :
        (liftUnitaryAux R (liftUnitaryInvAux R Φ)).toAlgHom = Φ.toAlgHom) x

/-- Underlying `AlgHom` of `MonoidAlgebra.liftUnitary R ρ`
(under `open scoped GroupStarAlgebra`). -/
theorem liftUnitary_def {G A : Type*} [Group G] [Semiring A] [Algebra R A] [StarRing A]
    [StarModule R A] (ρ : G →* unitary A) :
    (liftUnitary R ρ).toAlgHom = lift R A G ((Submonoid.subtype (unitary A)).comp ρ) := (rfl)

/-- `MonoidAlgebra.liftUnitary R ρ` sends `single g r` to `r • (ρ g : A)`
(under `open scoped GroupStarAlgebra`). -/
@[simp] theorem liftUnitary_apply_single {G A : Type*} [Group G] [Semiring A] [Algebra R A]
    [StarRing A] [StarModule R A] (ρ : G →* unitary A) (g : G) (r : R) :
    liftUnitary R ρ (single g r) = r • (ρ g : A) := by simp [liftUnitary, liftUnitaryAux]

/-- `(MonoidAlgebra.liftUnitary R).symm Φ` evaluates at `g : G` to `Φ (single g 1)`
(under `open scoped GroupStarAlgebra`). -/
@[simp] theorem coe_liftUnitary_symm_apply {G A : Type*} [Group G] [Semiring A] [Algebra R A]
    [StarRing A] [StarModule R A] (Φ : MonoidAlgebra R G →⋆ₐ[R] A) (g : G) :
    ((liftUnitary R).symm Φ g : A) = Φ (single g 1) := (rfl)
end StarModule
end MonoidAlgebra
end

namespace StarAlgCat
noncomputable section FreeAdjunction
variable (R : Type u) [CommRing R] [StarRing R]
/-- Free noncommutative unital `R`-`⋆`-algebra functor `Type u ⥤ StarAlgCat.{u} R`. -/
@[expose] def free : Type u ⥤ StarAlgCat.{u} R where
  obj X := of R (TauCeti.StarPolynomial R X)
  map {_ Y} f := ofHom (TauCeti.StarPolynomial.lift (A := TauCeti.StarPolynomial R Y)
    (fun x ↦ TauCeti.StarPolynomial.X (f x)))
  map_id _ := hom_ext TauCeti.StarPolynomial.lift_X_eq_id
  map_comp {_ Y Z} f g := hom_ext <| TauCeti.StarPolynomial.hom_ext fun x ↦ by
    change TauCeti.StarPolynomial.lift (A := TauCeti.StarPolynomial R Z)
        (fun y ↦ TauCeti.StarPolynomial.X ((f ≫ g) y)) (TauCeti.StarPolynomial.X x) =
      TauCeti.StarPolynomial.lift (A := TauCeti.StarPolynomial R Z)
        (fun z ↦ TauCeti.StarPolynomial.X (g z))
        (TauCeti.StarPolynomial.lift (A := TauCeti.StarPolynomial R Y)
          (fun y ↦ TauCeti.StarPolynomial.X (f y)) (TauCeti.StarPolynomial.X x))
    rw [TauCeti.StarPolynomial.lift_X, TauCeti.StarPolynomial.lift_X, TauCeti.StarPolynomial.lift_X]
    rfl

/-- Object action of the free `⋆`-algebra functor `StarAlgCat.free R`. -/
theorem free_def (X : Type u) : (free R).obj X = of R (TauCeti.StarPolynomial R X) := rfl

/-- Morphism action of the free `⋆`-algebra functor `StarAlgCat.free R`. -/
@[simp, grind =] theorem free_map {X Y : Type u} (f : X ⟶ Y) :
    (free R).map f = ofHom (TauCeti.StarPolynomial.lift (A := TauCeti.StarPolynomial R Y)
      (fun x ↦ TauCeti.StarPolynomial.X (f x))) := rfl

private def freeHomEquiv (X : Type u) (A : StarAlgCat.{u} R) :
    ((free R).obj X ⟶ A) ≃ (X ⟶ (forget (StarAlgCat.{u} R)).obj A) where
  toFun Φ := TypeCat.ofHom fun x ↦ Φ.hom (TauCeti.StarPolynomial.X x)
  invFun σ := ofHom (TauCeti.StarPolynomial.lift (A := A) fun x ↦ σ x)
  left_inv _ := hom_ext <| TauCeti.StarPolynomial.hom_ext fun x ↦ TauCeti.StarPolynomial.lift_X _ x
  right_inv σ := ConcreteCategory.hom_ext _ _ fun x ↦
    TauCeti.StarPolynomial.lift_X (R := R) (A := A) (fun y ↦ σ y) x

/-- Canonical free-forgetful adjunction `free R ⊣ forget (StarAlgCat.{u} R)`. -/
def adj : free R ⊣ forget (StarAlgCat.{u} R) :=
  Adjunction.mkOfHomEquiv
    { homEquiv X A := freeHomEquiv R X A
      homEquiv_naturality_left_symm {_ X A} f σ := by
        dsimp only [free, freeHomEquiv]
        exact hom_ext <| TauCeti.StarPolynomial.hom_ext fun x ↦ by
          change TauCeti.StarPolynomial.lift (A := A) (fun y ↦ (f ≫ σ) y)
              (TauCeti.StarPolynomial.X x) =
            TauCeti.StarPolynomial.lift (A := A) (fun z ↦ σ z)
              (TauCeti.StarPolynomial.lift (A := TauCeti.StarPolynomial R X)
                (fun y ↦ TauCeti.StarPolynomial.X (f y)) (TauCeti.StarPolynomial.X x))
          rw [TauCeti.StarPolynomial.lift_X, TauCeti.StarPolynomial.lift_X,
            TauCeti.StarPolynomial.lift_X]
          rfl
      homEquiv_naturality_right {_ _ _} Φ g := ConcreteCategory.hom_ext _ _ fun x ↦ by
        change (Φ ≫ g).hom (TauCeti.StarPolynomial.X x) = g.hom (Φ.hom (TauCeti.StarPolynomial.X x))
        rfl }

/-- Evaluation of `(adj R).homEquiv X A Φ` at `x : X` returns `Φ.hom (X x)`. -/
@[simp] theorem adj_homEquiv_apply (X : Type u) (A : StarAlgCat.{u} R)
    (Φ : (free R).obj X ⟶ A) (x : X) :
    (adj R).homEquiv X A Φ x = Φ.hom (TauCeti.StarPolynomial.X x) := (rfl)

/-- `((adj R).homEquiv X A).symm σ` sends each generator `X x` to `σ x`. -/
@[simp] theorem adj_homEquiv_symm_X (X : Type u) (A : StarAlgCat.{u} R)
    (σ : X ⟶ (forget (StarAlgCat.{u} R)).obj A) (x : X) :
    (((adj R).homEquiv X A).symm σ).hom (TauCeti.StarPolynomial.X (R := R) x) = σ x := by
  rw [adj, Adjunction.mkOfHomEquiv_homEquiv]
  exact TauCeti.StarPolynomial.lift_X (R := R) (A := A) (fun y ↦ σ y) x

/-- Evaluation of the unit `(adj R).unit.app X` at `x : X` returns the generator `X x`. -/
@[simp] theorem adj_unit_app_apply (X : Type u) (x : X) :
    dsimp% (adj R).unit.app X x = TauCeti.StarPolynomial.X x := (rfl)

/-- The counit `(adj R).counit.app A` sends each generator `X a` to `a`. -/
@[simp] theorem adj_counit_app_X (A : StarAlgCat.{u} R) (a : A) :
    dsimp% ((adj R).counit.app A).hom
      (TauCeti.StarPolynomial.X (R := R) (a : (forget (StarAlgCat.{u} R)).obj A)) = a := by
  change TauCeti.StarPolynomial.lift (R := R) (A := A)
    (fun y ↦ (𝟙 ((forget (StarAlgCat.{u} R)).obj A)) y)
    (TauCeti.StarPolynomial.X (R := R) (a : (forget (StarAlgCat.{u} R)).obj A)) = a
  rw [TauCeti.StarPolynomial.lift_X]
  rfl

/-- `forget (StarAlgCat.{u} R)` is a right adjoint via `StarAlgCat.adj R`. -/
instance instIsRightAdjointForget : (forget (StarAlgCat.{u} R)).IsRightAdjoint :=
  (adj R).isRightAdjoint
end FreeAdjunction

noncomputable section GroupUnitaryAdjunction
open scoped GroupStarAlgebra
variable (R : Type u) [CommRing R] [StarRing R]
/-- Group `⋆`-algebra functor `GrpCat.{u} ⥤ StarAlgCat.{u} R` sending `G ↦ MonoidAlgebra R G`. -/
@[expose] def groupStarAlgFunctor : GrpCat.{u} ⥤ StarAlgCat.{u} R where
  obj G := of R (MonoidAlgebra R G)
  map φ := ofHom ⟨MonoidAlgebra.mapDomainAlgHom R R φ.hom,
    MonoidAlgebra.mapDomainAlgHom_star R φ.hom⟩
  map_id G := hom_ext <| StarAlgHom.ext fun x ↦
    DFunLike.congr_fun (MonoidAlgebra.mapDomainAlgHom_id (R := R) (A := R) (M := G)) x
  map_comp φ ψ := hom_ext <| StarAlgHom.ext fun x ↦
    DFunLike.congr_fun (MonoidAlgebra.mapDomainAlgHom_comp (R := R) (A := R) φ.hom ψ.hom) x

/-- Object action of `StarAlgCat.groupStarAlgFunctor R`. -/
theorem groupStarAlgFunctor_def (G : GrpCat.{u}) :
    (groupStarAlgFunctor R).obj G = of R (MonoidAlgebra R G) := rfl

/-- Underlying `AlgHom` of `(groupStarAlgFunctor R).map φ` is `MonoidAlgebra.mapDomainAlgHom`. -/
@[simp, grind =] theorem groupStarAlgFunctor_map_hom {G H : GrpCat.{u}} (φ : G ⟶ H) :
    ((groupStarAlgFunctor R).map φ).hom.toAlgHom =
      MonoidAlgebra.mapDomainAlgHom R R φ.hom := rfl

/-- Unitary group functor `StarAlgCat.{v} R ⥤ GrpCat.{v}` sending `A ↦ unitary A`. -/
@[expose] def unitaryFunctor : StarAlgCat.{v} R ⥤ GrpCat.{v} where
  obj A := GrpCat.of (unitary A)
  map f := GrpCat.ofHom (Unitary.map (StarMonoidHom.ofClass f.hom)).toMonoidHom
  map_id _ := GrpCat.hom_ext <| MonoidHom.ext fun _ ↦ rfl
  map_comp _ _ := GrpCat.hom_ext <| MonoidHom.ext fun _ ↦ rfl

/-- Object action of `StarAlgCat.unitaryFunctor R`. -/
theorem unitaryFunctor_def (A : StarAlgCat.{v} R) :
    (unitaryFunctor R).obj A = GrpCat.of (unitary A) := rfl

/-- Underlying `MonoidHom` of `(unitaryFunctor R).map f`. -/
@[simp, grind =] theorem unitaryFunctor_map_hom {A B : StarAlgCat.{v} R} (f : A ⟶ B) :
    ((unitaryFunctor R).map f).hom = (Unitary.map (StarMonoidHom.ofClass f.hom)).toMonoidHom := rfl

private def groupStarAlgUnitaryHomEquiv (G : GrpCat.{u}) (A : StarAlgCat.{u} R) :
    ((groupStarAlgFunctor R).obj G ⟶ A) ≃ (G ⟶ (unitaryFunctor R).obj A) where
  toFun Φ := GrpCat.ofHom ((MonoidAlgebra.liftUnitary R).symm Φ.hom)
  invFun ρ := ofHom (MonoidAlgebra.liftUnitary R ρ.hom)
  left_inv Φ := hom_ext ((MonoidAlgebra.liftUnitary R).apply_symm_apply Φ.hom)
  right_inv ρ := GrpCat.hom_ext ((MonoidAlgebra.liftUnitary R).symm_apply_apply ρ.hom)

/-- Group `⋆`-algebra / unitary-group adjunction `groupStarAlgFunctor R ⊣ unitaryFunctor R`. -/
def groupStarAlgUnitaryAdj : groupStarAlgFunctor R ⊣ unitaryFunctor.{u} R :=
  Adjunction.mkOfHomEquiv
    { homEquiv G A := groupStarAlgUnitaryHomEquiv R G A
      homEquiv_naturality_left_symm {G' G A} φ ρ := by
        dsimp only [groupStarAlgFunctor, unitaryFunctor, groupStarAlgUnitaryHomEquiv] at ρ ⊢
        exact hom_ext <| StarAlgHom.ext fun x ↦ DFunLike.congr_fun (by
          ext g
          change MonoidAlgebra.liftUnitary R (φ ≫ ρ).hom (MonoidAlgebra.single g 1) =
            MonoidAlgebra.liftUnitary R ρ.hom (MonoidAlgebra.mapDomain φ.hom
              (MonoidAlgebra.single g (1 : R)))
          rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.liftUnitary_apply_single,
            MonoidAlgebra.liftUnitary_apply_single]
          rfl : (MonoidAlgebra.liftUnitary R (φ ≫ ρ).hom).toAlgHom =
            ((MonoidAlgebra.liftUnitary R ρ.hom).comp
              ⟨MonoidAlgebra.mapDomainAlgHom R R φ.hom,
                MonoidAlgebra.mapDomainAlgHom_star R φ.hom⟩).toAlgHom) x
      homEquiv_naturality_right {_ A A'} Φ f := by
        dsimp only [groupStarAlgFunctor, unitaryFunctor, groupStarAlgUnitaryHomEquiv] at Φ ⊢
        exact GrpCat.hom_ext <| MonoidHom.ext fun g ↦ Subtype.ext <| by
          change ((MonoidAlgebra.liftUnitary R).symm (f.hom.comp Φ.hom) g : A') =
            f.hom ((MonoidAlgebra.liftUnitary R).symm Φ.hom g : A)
          rw [MonoidAlgebra.coe_liftUnitary_symm_apply, MonoidAlgebra.coe_liftUnitary_symm_apply]
          rfl }

/-- Definitional formula for the forward hom-equivalence of `groupStarAlgUnitaryAdj R`. -/
theorem groupStarAlgUnitaryAdj_def (G : GrpCat.{u}) (A : StarAlgCat.{u} R)
    (Φ : (groupStarAlgFunctor R).obj G ⟶ A) :
    ((groupStarAlgUnitaryAdj R).homEquiv G A Φ).hom =
      (MonoidAlgebra.liftUnitary R).symm Φ.hom := (rfl)

/-- Action of `((groupStarAlgUnitaryAdj R).homEquiv G A).symm ρ` on basis monomials. -/
@[simp] theorem groupStarAlgUnitaryAdj_homEquiv_symm_single (G : GrpCat.{u})
    (A : StarAlgCat.{u} R) (ρ : G ⟶ (unitaryFunctor R).obj A) (g : G) (r : R) :
    (((groupStarAlgUnitaryAdj R).homEquiv G A).symm ρ).hom (MonoidAlgebra.single g r) =
      r • (ρ.hom g : unitary A).val := by
  rw [groupStarAlgUnitaryAdj, Adjunction.mkOfHomEquiv_homEquiv]
  exact MonoidAlgebra.liftUnitary_apply_single R ρ.hom g r

/-- Underlying element of the unit `(groupStarAlgUnitaryAdj R).unit.app G` at `g : G`. -/
@[simp] theorem coe_groupStarAlgUnitaryAdj_unit_app (G : GrpCat.{u}) (g : G) :
    dsimp% Subtype.val (p := (· ∈ unitary (MonoidAlgebra R G)))
      (((groupStarAlgUnitaryAdj R).unit.app G).hom g) = MonoidAlgebra.single g 1 := by
  change ((MonoidAlgebra.liftUnitary R).symm
    (StarAlgHom.id R (MonoidAlgebra R G)) g : MonoidAlgebra R G) = MonoidAlgebra.single g 1
  rw [MonoidAlgebra.coe_liftUnitary_symm_apply]
  rfl

/-- Action of the counit `(groupStarAlgUnitaryAdj R).counit.app A` on basis monomials. -/
@[simp] theorem groupStarAlgUnitaryAdj_counit_app_single (A : StarAlgCat.{u} R)
    (u : unitary A) (r : R) :
    dsimp% ((groupStarAlgUnitaryAdj R).counit.app A).hom (MonoidAlgebra.single u r) =
      r • (u : A) :=
  MonoidAlgebra.liftUnitary_apply_single R (MonoidHom.id (unitary A)) u r
end GroupUnitaryAdjunction

noncomputable section CofreeAdjunction
/-- Carrier wrapper on `Aᵐᵒᵖ` equipping an `R`-algebra `A` with the conjugate-opposite
`R`-algebra action `r • conjOp a = conjOp (star r • a)`. -/
structure ConjOp (R : Type u) (A : Type v) where
  /-- Wrap an element of `Aᵐᵒᵖ`. -/
  ofMulOp ::
  /-- Underlying element of `Aᵐᵒᵖ`. -/
  toMulOp : Aᵐᵒᵖ

/-- Canonical set-level constructor `a ↦ conjOp a` into `ConjOp R A`. -/
@[expose] def conjOp {R : Type u} {A : Type v} (a : A) : ConjOp R A := ⟨MulOpposite.op a⟩

/-- Definitional formula `(conjOp a).toMulOp = MulOpposite.op a`. -/
theorem conjOp_def {R : Type u} {A : Type v} (a : A) :
    (conjOp a : ConjOp R A).toMulOp = MulOpposite.op a := rfl
namespace ConjOp
/-- Extract the underlying element of `A` from `x : ConjOp R A`. -/
@[expose] def unconjOp {R : Type u} {A : Type v} (x : ConjOp R A) : A := x.toMulOp.unop

/-- Definitional formula `x.unconjOp = x.toMulOp.unop`. -/
theorem unconjOp_def {R : Type u} {A : Type v} (x : ConjOp R A) : x.unconjOp = x.toMulOp.unop := rfl

/-- Two elements of `ConjOp R A` are equal if their `unconjOp` projections agree. -/
@[ext] theorem ext {R : Type u} {A : Type v} {x y : ConjOp R A} (h : x.unconjOp = y.unconjOp) :
    x = y := match x, y with | ⟨_⟩, ⟨_⟩ => congrArg ofMulOp (MulOpposite.unop_injective h)

/-- Left inverse cancellation `(conjOp a).unconjOp = a`. -/
@[simp, grind =] theorem unconjOp_conjOp {R : Type u} {A : Type v} (a : A) :
    (conjOp a : ConjOp R A).unconjOp = a := rfl

/-- Right inverse cancellation `conjOp x.unconjOp = x`. -/
@[simp, grind =] theorem conjOp_unconjOp {R : Type u} {A : Type v} (x : ConjOp R A) :
    conjOp x.unconjOp = x := rfl
section Ring
variable {R : Type u} {A : Type v}
/-- Canonical bijection `ConjOp R A ≃ Aᵐᵒᵖ` transporting the opposite ring structure. -/
@[expose] def equivMulOp : ConjOp R A ≃ Aᵐᵒᵖ := ⟨toMulOp, ofMulOp, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional evaluation formula for `ConjOp.equivMulOp`. -/
theorem equivMulOp_def (x : ConjOp R A) : equivMulOp x = x.toMulOp := rfl

/-- Opposite `Ring` structure on `ConjOp R A` transported from `Aᵐᵒᵖ` for any ring `A`. -/
instance instRing [Ring A] : Ring (ConjOp R A) := (equivMulOp (R := R) (A := A)).ring

/-- Zero in `ConjOp R A` projects to `0 : A`. -/
@[simp, grind =] theorem unconjOp_zero [Ring A] : (0 : ConjOp R A).unconjOp = (0 : A) := rfl

/-- One in `ConjOp R A` projects to `1 : A`. -/
@[simp, grind =] theorem unconjOp_one [Ring A] : (1 : ConjOp R A).unconjOp = (1 : A) := rfl

/-- `unconjOp` preserves addition on `ConjOp R A`. -/
@[simp, grind =] theorem unconjOp_add [Ring A] (x y : ConjOp R A) :
    (x + y).unconjOp = x.unconjOp + y.unconjOp := rfl

/-- `unconjOp` preserves negation on `ConjOp R A`. -/
@[simp, grind =] theorem unconjOp_neg [Ring A] (x : ConjOp R A) :
    (-x).unconjOp = -x.unconjOp := rfl

/-- `unconjOp` reverses multiplication on `ConjOp R A`. -/
@[simp, grind =] theorem unconjOp_mul [Ring A] (x y : ConjOp R A) :
    (x * y).unconjOp = y.unconjOp * x.unconjOp := rfl

/-- `conjOp` preserves addition on any ring `A`. -/
theorem conjOp_add [Ring A] (a b : A) : (conjOp (a + b) : ConjOp R A) = conjOp a + conjOp b := rfl

/-- `conjOp` reverses multiplication on any ring `A`: `conjOp (a * b) = conjOp b * conjOp a`. -/
theorem conjOp_mul [Ring A] (a b : A) : (conjOp (a * b) : ConjOp R A) = conjOp b * conjOp a := rfl
end Ring
section Algebra
variable {R : Type u} [CommRing R] [StarRing R] {A : Type v} [Ring A] [Algebra R A]
/-- Conjugated scalar action `r • x = conjOp (star r • x.unconjOp)` on `ConjOp R A`. -/
instance instSMul : SMul R (ConjOp R A) := ⟨fun r x ↦ conjOp (star r • x.unconjOp)⟩

/-- `unconjOp` conjugates the scalar action: `(r • x).unconjOp = star r • x.unconjOp`. -/
@[simp, grind =] theorem unconjOp_smul (r : R) (x : ConjOp R A) :
    (r • x).unconjOp = star r • x.unconjOp := rfl

/-- Conjugated `R`-module structure on `ConjOp R A` over a commutative `⋆`-ring `R`. -/
instance instModule : Module R (ConjOp R A) :=
  { one_smul _ := ext (by simp), mul_smul _ _ _ := ext (by simp [mul_smul]),
    smul_zero _ := ext (by simp), smul_add _ _ _ := ext (by simp [smul_add]),
    add_smul _ _ _ := ext (by simp [add_smul]), zero_smul _ := ext (by simp) }

/-- Conjugate-opposite `R`-algebra structure on `ConjOp R A` over a commutative `⋆`-ring `R`. -/
instance instAlgebra : Algebra R (ConjOp R A) :=
  Algebra.ofModule (fun _ _ _ ↦ ext (by simp [Algebra.mul_smul_comm]))
    (fun _ _ _ ↦ ext (by simp [Algebra.smul_mul_assoc]))

/-- `unconjOp` sends `algebraMap R (ConjOp R A) r` to `algebraMap R A (star r)`. -/
@[simp, grind =] theorem unconjOp_algebraMap (r : R) :
    (algebraMap R (ConjOp R A) r).unconjOp = algebraMap R A (star r) := by
  change (r • (1 : ConjOp R A)).unconjOp = algebraMap R A (star r)
  simp [Algebra.algebraMap_eq_smul_one]
end Algebra
end ConjOp

/-- Carrier structure underlying the cofree unital `R`-`⋆`-algebra on an `R`-algebra `A`,
pairing `A` with its conjugate-opposite `ConjOp R A`. -/
@[ext]
structure CofreeStarAlg (R : Type u) (A : Type v) where
  /-- First coordinate in `A`. -/
  fst : A
  /-- Second coordinate in `ConjOp R A`. -/
  snd : ConjOp R A

namespace CofreeStarAlg
section Ring
variable {R : Type u} {A : Type v}
/-- Canonical bijection `CofreeStarAlg R A ≃ A × ConjOp R A` forgetting the structure wrapper. -/
@[expose] def equivProd : CofreeStarAlg R A ≃ A × ConjOp R A :=
  ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional evaluation formula for `CofreeStarAlg.equivProd`. -/
@[simp, grind =] theorem equivProd_apply (x : CofreeStarAlg R A) :
    equivProd x = (x.fst, x.snd) := rfl

/-- Inverse evaluation formula for `CofreeStarAlg.equivProd.symm`. -/
@[simp, grind =] theorem equivProd_symm_apply (p : A × ConjOp R A) :
    (equivProd (R := R) (A := A)).symm p = ⟨p.1, p.2⟩ := rfl

/-- Componentwise `Ring` structure on `CofreeStarAlg R A` transported from `A × ConjOp R A`. -/
instance instRing [Ring A] : Ring (CofreeStarAlg R A) := (equivProd (R := R) (A := A)).ring

/-- First coordinate of `0 : CofreeStarAlg R A` is `0`. -/
@[simp, grind =] theorem fst_zero [Ring A] : (0 : CofreeStarAlg R A).fst = 0 := rfl

/-- Second coordinate of `0 : CofreeStarAlg R A` is `0`. -/
@[simp, grind =] theorem snd_zero [Ring A] : (0 : CofreeStarAlg R A).snd = 0 := rfl

/-- First coordinate of `1 : CofreeStarAlg R A` is `1`. -/
@[simp, grind =] theorem fst_one [Ring A] : (1 : CofreeStarAlg R A).fst = 1 := rfl

/-- Second coordinate of `1 : CofreeStarAlg R A` is `1`. -/
@[simp, grind =] theorem snd_one [Ring A] : (1 : CofreeStarAlg R A).snd = 1 := rfl

/-- First coordinate of a sum in `CofreeStarAlg R A`. -/
@[simp, grind =] theorem fst_add [Ring A] (x y : CofreeStarAlg R A) :
    (x + y).fst = x.fst + y.fst := rfl

/-- Second coordinate of a sum in `CofreeStarAlg R A`. -/
@[simp, grind =] theorem snd_add [Ring A] (x y : CofreeStarAlg R A) :
    (x + y).snd = x.snd + y.snd := rfl

/-- First coordinate of a negation in `CofreeStarAlg R A`. -/
@[simp, grind =] theorem fst_neg [Ring A] (x : CofreeStarAlg R A) : (-x).fst = -x.fst := rfl

/-- Second coordinate of a negation in `CofreeStarAlg R A`. -/
@[simp, grind =] theorem snd_neg [Ring A] (x : CofreeStarAlg R A) : (-x).snd = -x.snd := rfl

/-- First coordinate of a difference in `CofreeStarAlg R A`. -/
@[simp, grind =] theorem fst_sub [Ring A] (x y : CofreeStarAlg R A) :
    (x - y).fst = x.fst - y.fst := rfl

/-- Second coordinate of a difference in `CofreeStarAlg R A`. -/
@[simp, grind =] theorem snd_sub [Ring A] (x y : CofreeStarAlg R A) :
    (x - y).snd = x.snd - y.snd := rfl

/-- First coordinate of a product in `CofreeStarAlg R A`. -/
@[simp, grind =] theorem fst_mul [Ring A] (x y : CofreeStarAlg R A) :
    (x * y).fst = x.fst * y.fst := rfl

/-- Second coordinate of a product in `CofreeStarAlg R A`. -/
@[simp, grind =] theorem snd_mul [Ring A] (x y : CofreeStarAlg R A) :
    (x * y).snd = x.snd * y.snd := rfl

/-- Swap `StarRing` structure `star ⟨a, x⟩ = ⟨x.unconjOp, conjOp a⟩` on `CofreeStarAlg R A`
for any ring `A`. -/
instance instStarRing [Ring A] : StarRing (CofreeStarAlg R A) where
  star x := ⟨x.snd.unconjOp, conjOp x.fst⟩
  star_involutive x := CofreeStarAlg.ext rfl (ConjOp.conjOp_unconjOp x.snd)
  star_mul x y := CofreeStarAlg.ext rfl (ConjOp.conjOp_mul x.fst y.fst)
  star_add x y := CofreeStarAlg.ext rfl (ConjOp.conjOp_add x.fst y.fst)

/-- Definitional formula `star x = ⟨x.snd.unconjOp, conjOp x.fst⟩` on `CofreeStarAlg R A`. -/
theorem star_def [Ring A] (x : CofreeStarAlg R A) :
    star x = ⟨x.snd.unconjOp, conjOp x.fst⟩ := (rfl)

/-- First coordinate of `star x` in `CofreeStarAlg R A` is `x.snd.unconjOp`. -/
@[simp, grind =] theorem fst_star [Ring A] (x : CofreeStarAlg R A) :
    (star x).fst = x.snd.unconjOp := (rfl)

/-- Second coordinate of `star x` in `CofreeStarAlg R A` is `conjOp x.fst`. -/
@[simp, grind =] theorem snd_star [Ring A] (x : CofreeStarAlg R A) :
    (star x).snd = conjOp x.fst := (rfl)
end Ring
section Algebra
variable {R : Type u} [CommRing R] [StarRing R] {A : Type v} [Ring A] [Algebra R A]
/-- Componentwise scalar multiplication `r • ⟨a, x⟩ = ⟨r • a, r • x⟩` on `CofreeStarAlg R A`. -/
instance instSMul : SMul R (CofreeStarAlg R A) := ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩

/-- First coordinate of scalar multiplication in `CofreeStarAlg R A`. -/
@[simp, grind =] theorem fst_smul (r : R) (x : CofreeStarAlg R A) :
    (r • x).fst = r • x.fst := rfl

/-- Second coordinate of scalar multiplication in `CofreeStarAlg R A`. -/
@[simp, grind =] theorem snd_smul (r : R) (x : CofreeStarAlg R A) :
    (r • x).snd = r • x.snd := rfl

/-- Componentwise `R`-module structure on `CofreeStarAlg R A` over a commutative `⋆`-ring `R`. -/
instance instModule : Module R (CofreeStarAlg R A) :=
  { one_smul _ := CofreeStarAlg.ext (one_smul R _) (one_smul R _)
    mul_smul _ _ _ := CofreeStarAlg.ext (mul_smul _ _ _) (mul_smul _ _ _)
    smul_zero _ := CofreeStarAlg.ext (smul_zero _) (smul_zero _)
    smul_add _ _ _ := CofreeStarAlg.ext (smul_add _ _ _) (smul_add _ _ _)
    add_smul _ _ _ := CofreeStarAlg.ext (add_smul _ _ _) (add_smul _ _ _)
    zero_smul _ := CofreeStarAlg.ext (zero_smul R _) (zero_smul R _) }

/-- Componentwise `R`-algebra structure on `CofreeStarAlg R A` over a commutative `⋆`-ring `R`. -/
instance instAlgebra : Algebra R (CofreeStarAlg R A) :=
  Algebra.ofModule
    (fun _ _ _ ↦ CofreeStarAlg.ext (Algebra.smul_mul_assoc _ _ _) (Algebra.smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ CofreeStarAlg.ext (Algebra.mul_smul_comm _ _ _) (Algebra.mul_smul_comm _ _ _))

/-- First coordinate of `algebraMap R (CofreeStarAlg R A) r` is `algebraMap R A r`. -/
@[simp, grind =] theorem fst_algebraMap (r : R) :
    (algebraMap R (CofreeStarAlg R A) r).fst = algebraMap R A r := by
  change (r • (1 : CofreeStarAlg R A)).fst = algebraMap R A r
  simp [Algebra.algebraMap_eq_smul_one]

/-- Second coordinate of `algebraMap R (CofreeStarAlg R A) r` is `algebraMap R (ConjOp R A) r`. -/
@[simp, grind =] theorem snd_algebraMap (r : R) :
    (algebraMap R (CofreeStarAlg R A) r).snd = algebraMap R (ConjOp R A) r := by
  change (r • (1 : CofreeStarAlg R A)).snd = algebraMap R (ConjOp R A) r
  simp [Algebra.algebraMap_eq_smul_one]

/-- `StarModule R` structure on `CofreeStarAlg R A` over a commutative `⋆`-ring `R`. -/
instance instStarModule : StarModule R (CofreeStarAlg R A) :=
  ⟨fun _ _ ↦ CofreeStarAlg.ext rfl (ConjOp.ext <| by simp)⟩

private def lift {B : Type v} [Ring B] [Algebra R B] [StarRing B] [StarModule R B]
    (f : B →ₐ[R] A) : B →⋆ₐ[R] CofreeStarAlg R A where
  toFun b := ⟨f b, conjOp (f (star b))⟩
  map_one' := CofreeStarAlg.ext (map_one f) (ConjOp.ext <| by simp)
  map_mul' _ _ := CofreeStarAlg.ext (map_mul f _ _) (ConjOp.ext <| by simp)
  map_zero' := CofreeStarAlg.ext (map_zero f) (ConjOp.ext <| by simp)
  map_add' _ _ := CofreeStarAlg.ext (map_add f _ _) (ConjOp.ext <| by simp)
  commutes' _ := CofreeStarAlg.ext (by simp) (ConjOp.ext <| by simp [← algebraMap_star_comm])
  map_star' _ := CofreeStarAlg.ext rfl (ConjOp.ext <| by simp)

private def liftEquiv {B : Type v} [Ring B] [Algebra R B] [StarRing B] [StarModule R B] :
    (B →ₐ[R] A) ≃ (B →⋆ₐ[R] CofreeStarAlg R A) where
  toFun := lift
  invFun Ψ :=
    { toFun b := (Ψ b).fst
      map_one' := by simp
      map_mul' _ _ := by simp
      map_zero' := by simp
      map_add' _ _ := by simp
      commutes' r := (congrArg CofreeStarAlg.fst (Ψ.commutes r)).trans (fst_algebraMap r) }
  left_inv _ := AlgHom.ext fun _ ↦ rfl
  right_inv Ψ := StarAlgHom.ext fun b ↦ CofreeStarAlg.ext rfl <| ConjOp.ext <| by
    simpa [lift] using congrArg CofreeStarAlg.fst (map_star Ψ b)
end Algebra
end CofreeStarAlg

section CofreeFunctor
variable (R : Type u) [CommRing R] [StarRing R]
/-- Cofree `⋆`-algebra functor `AlgCat.{v} R ⥤ StarAlgCat.{v} R` sending `A ↦ CofreeStarAlg R A`. -/
@[expose] def cofreeFunctor : AlgCat.{v} R ⥤ StarAlgCat.{v} R where
  obj A := of R (CofreeStarAlg R A)
  map φ := ofHom
    { toFun x := ⟨φ.hom x.fst, conjOp (φ.hom x.snd.unconjOp)⟩
      map_one' := CofreeStarAlg.ext (map_one φ.hom) (ConjOp.ext <| by simp)
      map_mul' _ _ := CofreeStarAlg.ext (map_mul φ.hom _ _) (ConjOp.ext <| by simp)
      map_zero' := CofreeStarAlg.ext (map_zero φ.hom) (ConjOp.ext <| by simp)
      map_add' _ _ := CofreeStarAlg.ext (map_add φ.hom _ _) (ConjOp.ext <| by simp)
      commutes' _ := CofreeStarAlg.ext (by simp) (ConjOp.ext <| by simp)
      map_star' _ := CofreeStarAlg.ext rfl (ConjOp.ext rfl) }
  map_id _ := hom_ext <| StarAlgHom.ext fun _ ↦ CofreeStarAlg.ext rfl (ConjOp.ext rfl)
  map_comp _ _ := hom_ext <| StarAlgHom.ext fun _ ↦ CofreeStarAlg.ext rfl (ConjOp.ext rfl)

/-- Object action of `StarAlgCat.cofreeFunctor R`. -/
theorem cofreeFunctor_def (A : AlgCat.{v} R) :
    (cofreeFunctor R).obj A = of R (CofreeStarAlg R A) := rfl

/-- First coordinate of `((cofreeFunctor R).map φ).hom x`. -/
@[simp, grind =] theorem fst_cofreeFunctor_map {A B : AlgCat.{v} R} (φ : A ⟶ B)
    (x : CofreeStarAlg R A) : (((cofreeFunctor R).map φ).hom x).fst = φ.hom x.fst := rfl

/-- Second coordinate of `((cofreeFunctor R).map φ).hom x`. -/
@[simp, grind =] theorem snd_cofreeFunctor_map {A B : AlgCat.{v} R} (φ : A ⟶ B)
    (x : CofreeStarAlg R A) :
    (((cofreeFunctor R).map φ).hom x).snd = conjOp (φ.hom x.snd.unconjOp) := rfl

private def forget₂CofreeHomEquiv (B : StarAlgCat.{v} R) (A : AlgCat.{v} R) :
    ((forget₂ (StarAlgCat.{v} R) (AlgCat.{v} R)).obj B ⟶ A) ≃
      (B ⟶ (cofreeFunctor R).obj A) where
  toFun f := ofHom (CofreeStarAlg.liftEquiv (B := B) (A := A) f.hom)
  invFun Ψ := AlgCat.ofHom ((CofreeStarAlg.liftEquiv (B := B) (A := A)).symm Ψ.hom)
  left_inv f := AlgCat.Hom.ext ((CofreeStarAlg.liftEquiv (B := B) (A := A)).symm_apply_apply f.hom)
  right_inv Ψ := hom_ext ((CofreeStarAlg.liftEquiv (B := B) (A := A)).apply_symm_apply Ψ.hom)

/-- Cofree conjugate-opposite adjunction
`forget₂ (StarAlgCat.{v} R) (AlgCat.{v} R) ⊣ cofreeFunctor R`. -/
def forget₂CofreeAdj :
    forget₂ (StarAlgCat.{v} R) (AlgCat.{v} R) ⊣ cofreeFunctor.{v} R :=
  Adjunction.mkOfHomEquiv
    { homEquiv B A := forget₂CofreeHomEquiv R B A
      homEquiv_naturality_left_symm {_ _ _} _ _ := AlgCat.Hom.ext <| AlgHom.ext fun _ ↦ rfl
      homEquiv_naturality_right {_ _ _} _ _ :=
        hom_ext <| StarAlgHom.ext fun _ ↦ CofreeStarAlg.ext rfl (ConjOp.ext rfl) }

/-- Explicit elementwise formula for `(forget₂CofreeAdj R).homEquiv B A f`. -/
theorem forget₂CofreeAdj_def (B : StarAlgCat.{v} R) (A : AlgCat.{v} R)
    (f : (forget₂ (StarAlgCat.{v} R) (AlgCat.{v} R)).obj B ⟶ A) (b : B) :
    ((forget₂CofreeAdj R).homEquiv B A f).hom b =
      ⟨f.hom b, conjOp (f.hom (Star.star (R := B) b))⟩ := (rfl)

/-- First coordinate of the unit `(forget₂CofreeAdj R).unit.app B` at `b : B`. -/
@[simp] theorem fst_forget₂CofreeAdj_unit_app (B : StarAlgCat.{v} R) (b : B) :
    dsimp% CofreeStarAlg.fst (((forget₂CofreeAdj R).unit.app B).hom b) = b := (rfl)

/-- Second coordinate of the unit `(forget₂CofreeAdj R).unit.app B` at `b : B`. -/
@[simp] theorem snd_forget₂CofreeAdj_unit_app (B : StarAlgCat.{v} R) (b : B) :
    dsimp% CofreeStarAlg.snd (((forget₂CofreeAdj R).unit.app B).hom b) =
      conjOp (star b) := (rfl)

/-- Evaluation of the counit `(forget₂CofreeAdj R).counit.app A` at `x : CofreeStarAlg R A`. -/
@[simp] theorem forget₂CofreeAdj_counit_app_apply (A : AlgCat.{v} R) (x : CofreeStarAlg R A) :
    dsimp% ((forget₂CofreeAdj R).counit.app A).hom x = x.fst := (rfl)

/-- `forget₂ (StarAlgCat.{v} R) (AlgCat.{v} R)` is a left adjoint via `forget₂CofreeAdj R`. -/
instance instIsLeftAdjointForgetToAlgCat :
    (forget₂ (StarAlgCat.{v} R) (AlgCat.{v} R)).IsLeftAdjoint := (forget₂CofreeAdj R).isLeftAdjoint
end CofreeFunctor
end CofreeAdjunction

noncomputable section Witnesses
open scoped GroupStarAlgebra
variable (R : Type u) [CommRing R] [StarRing R] [Nontrivial R]
/-- `(free R).obj PUnit` has both self-adjoint (`1`) and non-self-adjoint (`X unit`) elements. -/
theorem exists_isSelfAdjoint_and_not_isSelfAdjoint_free :
    (∃ p : (free R).obj PUnit.{u + 1}, IsSelfAdjoint p) ∧
      (∃ q : (free R).obj PUnit.{u + 1}, ¬ IsSelfAdjoint q) :=
  ⟨⟨1, IsSelfAdjoint.one _⟩, ⟨TauCeti.StarPolynomial.X PUnit.unit,
    fun h ↦ TauCeti.StarPolynomial.star_X_ne_X (R := R) PUnit.unit h.star_eq⟩⟩

/-- `(groupStarAlgFunctor R).obj (ULift (Multiplicative ℤ))` has unitary and non-unitary
elements. -/
theorem exists_mem_unitary_and_notMem_unitary_groupStarAlg :
    (∃ u : (groupStarAlgFunctor R).obj (GrpCat.of (ULift.{u} (Multiplicative ℤ))),
        u ∈ unitary ((groupStarAlgFunctor R).obj (GrpCat.of (ULift.{u} (Multiplicative ℤ))))) ∧
      (∃ z : (groupStarAlgFunctor R).obj (GrpCat.of (ULift.{u} (Multiplicative ℤ))),
        z ∉ unitary ((groupStarAlgFunctor R).obj (GrpCat.of (ULift.{u} (Multiplicative ℤ))))) := by
  let G : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative ℤ))
  have hu : unitary ((groupStarAlgFunctor R).obj G) :=
    ((groupStarAlgUnitaryAdj R).unit.app G).hom ⟨Multiplicative.ofAdd 1⟩
  refine ⟨⟨hu.val, hu.property⟩, ⟨0, fun hz ↦ zero_ne_one (α := MonoidAlgebra R G) ?_⟩⟩
  have hz0 : star (0 : MonoidAlgebra R G) * 0 = 1 := (Unitary.mem_iff.mp hz).1
  rwa [star_zero, zero_mul] at hz0

/-- `(cofreeFunctor R).obj (AlgCat.of R R)` has both self-adjoint (`⟨1, conjOp 1⟩`) and
non-self-adjoint (`⟨1, 0⟩`) elements. -/
theorem exists_isSelfAdjoint_and_not_isSelfAdjoint_cofree :
    (∃ x : (cofreeFunctor R).obj (AlgCat.of R R), IsSelfAdjoint x) ∧
      (∃ y : (cofreeFunctor R).obj (AlgCat.of R R), ¬ IsSelfAdjoint y) := by
  refine ⟨⟨⟨(1 : R), conjOp (1 : R)⟩, ?_⟩,
    ⟨⟨(1 : R), (0 : ConjOp R R)⟩, fun h ↦ zero_ne_one <|
      (CofreeStarAlg.fst_star ⟨(1 : R), (0 : ConjOp R R)⟩).symm.trans
        (congrArg CofreeStarAlg.fst h.star_eq)⟩⟩
  change star (⟨(1 : R), conjOp (1 : R)⟩ : CofreeStarAlg R R) = ⟨(1 : R), conjOp (1 : R)⟩
  exact CofreeStarAlg.star_def _

/-- Over nontrivial `R`, `𝟙 (of R R)` is mono whereas `StarAlgHom.fst R R R` is not mono. -/
theorem mono_id_and_not_mono_fst_starAlgCat :
    Mono (𝟙 (of R R)) ∧ ¬ Mono (ofHom (StarAlgHom.fst R R R)) := by
  refine ⟨inferInstance, fun hmono ↦ ?_⟩
  have hinj := (mono_iff_injective (ofHom (StarAlgHom.fst R R R))).mp hmono
  exact zero_ne_one <| congrArg Prod.snd (hinj rfl : ((0 : R), (0 : R)) = ((0 : R), (1 : R)))
end Witnesses
end StarAlgCat
