module

public import PaperLib.Topology.CategoryTheory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import TauCeti.AlgebraicTopology.SimplicialObject.GeometricRealization.Basic
public import TauCeti.AlgebraicTopology.SimplicialObject.TopCat
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Basic

import PaperLib.Topology.CategoryTheory.Nerve
import TauCeti.Topology.CategoryTheory.Latching

/-!
# Coend Realization, Orientation Reversal, Discrete Functor Comparison, and Degeneracy Classes

Supplements `TauCeti.AlgebraicTopology.SimplicialObject.GeometricRealization.Basic` and
`TauCeti.AlgebraicTopology.SimplicialSet.Realization.Basic` with additional structure on thin
geometric realization of simplicial topological spaces `X : SimplicialObject TopCat.{u}`:

- vertex inclusions (`geometricRealization.vertex`) and the coend cowedge universal property
  (`realizationBifunctor`, `geometricRealization.cowedge`, `geometricRealization.isColimitCowedge`);
- orientation reversal (`geometricRealization.toTopRevHomeomorph`, `geometricRealization.opIso`,
  `opFunctorCompGeometricRealizationIso`);
- constant simplicial space realizations (`geometricRealization.constIso`,
  `constCompGeometricRealizationIso`);
- discrete simplicial space functoriality (`SSet.toSimplicialTop`,
  `SSet.toSimplicialTopCompGeometricRealizationIso`);
- point-set degeneracy classes (`HasClosedDegeneracies`, `HasOpenDegeneracies`,
  `HasClopenDegeneracies`) and their separation witnesses on topological nerves.

## Main declarations

- `CategoryTheory.SimplicialObject.realizationBifunctor`,
  `CategoryTheory.SimplicialObject.geometricRealization.vertex`,
  `CategoryTheory.SimplicialObject.geometricRealization.cowedge`,
  `CategoryTheory.SimplicialObject.geometricRealization.isColimitCowedge`,
  `CategoryTheory.SimplicialObject.geometricRealization.opIso`,
  `CategoryTheory.SimplicialObject.opFunctorCompGeometricRealizationIso`,
  `CategoryTheory.SimplicialObject.geometricRealization.constIso`,
  `CategoryTheory.SimplicialObject.constCompGeometricRealizationIso`,
  `SSet.toSimplicialTop`, `SSet.toSimplicialTopCompGeometricRealizationIso`,
  `CategoryTheory.SimplicialObject.HasClosedDegeneracies`,
  `CategoryTheory.SimplicialObject.HasOpenDegeneracies`,
  `CategoryTheory.SimplicialObject.HasClopenDegeneracies`.
-/

public noncomputable section

open CategoryTheory Convexity Limits MonoidalCategory Opposite Set Topology
open scoped Simplicial

universe v u

namespace CategoryTheory.SimplicialObject

/-- The realization bifunctor `SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ TopCat.{u}` sending `(m, n)`
to the Cartesian product space `X_m × Δ^n_top`. -/
@[expose] def realizationBifunctor (X : SimplicialObject TopCat.{u}) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ TopCat.{u} :=
  X ⋙ MonoidalCategory.curriedTensor TopCat.{u} ⋙
    (Functor.whiskeringLeft _ _ _).obj SimplexCategory.toTop.{u}

/-- Definitional unfolding of `CategoryTheory.SimplicialObject.realizationBifunctor`. -/
theorem realizationBifunctor_def (X : SimplicialObject TopCat.{u}) :
    X.realizationBifunctor = X ⋙ MonoidalCategory.curriedTensor TopCat.{u} ⋙
      (Functor.whiskeringLeft _ _ _).obj SimplexCategory.toTop.{u} := rfl

/-- Object evaluation of `X.realizationBifunctor` at `(m, n)` is `X.obj m ⊗ Δ^n_top`. -/
@[simp, grind =]
theorem realizationBifunctor_obj_obj (X : SimplicialObject TopCat.{u}) (m : SimplexCategoryᵒᵖ)
    (n : SimplexCategory) :
    (X.realizationBifunctor.obj m).obj n = (X.obj m ⊗ SimplexCategory.toTop.{u}.obj n) := rfl

/-- Covariant morphism action of `X.realizationBifunctor.obj m` on `g : n ⟶ n'`. -/
@[simp, grind =]
theorem realizationBifunctor_obj_map (X : SimplicialObject TopCat.{u}) (m : SimplexCategoryᵒᵖ)
    {n n' : SimplexCategory} (g : n ⟶ n') :
    ((X.realizationBifunctor).obj m).map g = (X.obj m ◁ SimplexCategory.toTop.{u}.map g) := rfl

/-- Contravariant morphism component of `X.realizationBifunctor` on `f : m ⟶ m'` at `n`. -/
@[simp, grind =]
theorem realizationBifunctor_map_app (X : SimplicialObject TopCat.{u}) {m m' : SimplexCategoryᵒᵖ}
    (f : m ⟶ m') (n : SimplexCategory) :
    ((X.realizationBifunctor).map f).app n = (X.map f ▷ SimplexCategory.toTop.{u}.obj n) := rfl

namespace geometricRealization

section VertexAndCowedge

variable (X : SimplicialObject TopCat.{u})

/-- The vertex inclusion `X _⦋0⦌ ⟶ geometricRealization X` sending `x ↦ ι X 0 (x, default)`. -/
@[expose] def vertex : X _⦋0⦌ ⟶ geometricRealization X :=
  TopCat.ofHom <|
    (ι X 0).comp ((ContinuousMap.id (X _⦋0⦌)).prodMk (ContinuousMap.const _ default))

/-- Definitional formula for `geometricRealization.vertex`. -/
theorem vertex_def :
    vertex X = TopCat.ofHom
      ((ι X 0).comp ((ContinuousMap.id (X _⦋0⦌)).prodMk (ContinuousMap.const _ default))) := rfl

/-- Evaluation of `geometricRealization.vertex X` at `x` is `ι X 0 (x, default)`. -/
@[simp, grind =] theorem vertex_apply (x : X _⦋0⦌) : vertex X x = ι X 0 (x, default) := rfl

/-- Applying `vertex X` to `X.δ i e` equals `ι X 1` at the `i`-th vertex of `Δ^1_top`. -/
theorem vertex_δ_eq_ι (e : X _⦋1⦌) (i : Fin 2) :
    vertex X (X.δ i e) = ι X 1 (e, SimplexCategory.toTop.map (SimplexCategory.δ i) default) :=
  ι_map X (SimplexCategory.δ i) e default

/-- Naturality of `geometricRealization.vertex` with respect to `map φ`. -/
@[reassoc (attr := simp)] theorem vertex_comp_map {X Y : SimplicialObject TopCat.{u}} (φ : X ⟶ Y) :
    vertex X ≫ map φ = φ.app (op ⦋0⦌) ≫ vertex Y := by ext x; simp

/-- Restricting `geometricRealization.augment ε` along `vertex X` recovers `ε.app (op ⦋0⦌)`. -/
@[reassoc (attr := simp)] theorem vertex_comp_augment {X : SimplicialObject TopCat.{u}}
    {Z : TopCat.{u}} (ε : X ⟶ (Functor.const _).obj Z) :
    vertex X ≫ augment ε = ε.app (op ⦋0⦌) := by ext x; simp

/-- The canonical cowedge from `realizationBifunctor X` to `geometricRealization X`. -/
@[expose] def cowedge : Limits.Cowedge (realizationBifunctor X) :=
  Limits.Cowedge.mk (geometricRealization X) (fun k ↦ TopCat.ofHom (ι X k.len)) fun _ _ f ↦ by
    ext ⟨x, t⟩; exact ι_map X f x t

/-- The vertex object `(cowedge X).pt` of the realization cowedge is `geometricRealization X`. -/
@[simp, grind =] theorem cowedge_pt : (cowedge X).pt = geometricRealization X := rfl

/-- The `k`-th leg `(cowedge X).π k` of the realization cowedge is `TopCat.ofHom (ι X k.len)`. -/
@[simp, grind =]
theorem cowedge_π (k : SimplexCategory) : (cowedge X).π k = TopCat.ofHom (ι X k.len) := rfl

/-- `cowedge X` is a colimit cowedge exhibiting `geometricRealization X` as the coend of
`realizationBifunctor X` in `TopCat`. -/
def isColimitCowedge : Limits.IsColimit (cowedge X) :=
  Limits.Multicofork.IsColimit.mk _
    (fun s ↦ TopCat.ofHom <|
      desc (fun n ↦ (s.π ⦋n⦌).hom) fun _ _ f x t ↦
        ConcreteCategory.congr_hom (Limits.Cowedge.condition s f) (x, t))
    (fun s k ↦ by
      ext ⟨x, t⟩
      exact desc_ι _ _ k.len (x, t))
    (fun s m hm ↦ hom_ext X fun n x t ↦
      have h1 : m (ι X n (x, t)) = (s.π ⦋n⦌).hom (x, t) :=
        ConcreteCategory.congr_hom (hm ⦋n⦌) (x, t)
      h1.trans (desc_ι (fun k ↦ (s.π ⦋k⦌).hom) _ n (x, t)).symm)

end VertexAndCowedge

private theorem map_revPerm_involutive {n : ℕ} (w : StdSimplex ℝ (Fin n)) :
    StdSimplex.map Fin.revPerm (StdSimplex.map Fin.revPerm w) = w := by
  rw [StdSimplex.map_map]
  exact (congrFun (congrArg StdSimplex.map (funext Fin.rev_rev)) w).trans (StdSimplex.map_id w)

/-- Order-reversing homeomorphism on `SimplexCategory.toTop.obj k` induced by `Fin.revPerm`. -/
@[expose] def toTopRevHomeomorph (k : SimplexCategory) :
    SimplexCategory.toTop.{u}.obj k ≃ₜ SimplexCategory.toTop.{u}.obj k where
  toFun t := ULift.up (StdSimplex.map Fin.revPerm t.down)
  invFun t := ULift.up (StdSimplex.map Fin.revPerm t.down)
  left_inv t := by cases t; exact ULift.ext (map_revPerm_involutive _)
  right_inv t := by cases t; exact ULift.ext (map_revPerm_involutive _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- `toTopRevHomeomorph k` is self-inverse. -/
@[simp, grind =] theorem toTopRevHomeomorph_symm (k : SimplexCategory) :
    (toTopRevHomeomorph.{u} k).symm = toTopRevHomeomorph.{u} k := rfl

/-- Applying `toTopRevHomeomorph k` twice is the identity. -/
@[simp, grind =] theorem toTopRevHomeomorph_apply_toTopRevHomeomorph (k : SimplexCategory)
    (t : SimplexCategory.toTop.{u}.obj k) :
    toTopRevHomeomorph k (toTopRevHomeomorph k t) = t := (toTopRevHomeomorph k).left_inv t

/-- `toTopRevHomeomorph` intertwines `SimplexCategory.rev.map f` with `f` on `Δ^k_top`. -/
theorem toTopRevHomeomorph_rev_map {q r : SimplexCategory} (f : q ⟶ r)
    (t : SimplexCategory.toTop.{u}.obj q) :
    toTopRevHomeomorph r (SimplexCategory.toTop.{u}.map (SimplexCategory.rev.map f) t) =
      SimplexCategory.toTop.{u}.map f (toTopRevHomeomorph q t) := by
  cases t with | up w =>
  apply ULift.ext
  change StdSimplex.map Fin.revPerm (StdSimplex.map (SimplexCategory.rev.map f) w) =
    StdSimplex.map f (StdSimplex.map Fin.revPerm w)
  rw [StdSimplex.map_map, StdSimplex.map_map]
  exact congrFun (congrArg StdSimplex.map (funext fun _ ↦ Fin.rev_rev _)) w

private theorem toTop_rev_map_toTopRevHomeomorph {q r : SimplexCategory} (f : q ⟶ r)
    (t : SimplexCategory.toTop.{u}.obj q) :
    SimplexCategory.toTop.{u}.map (SimplexCategory.rev.map f) (toTopRevHomeomorph q t) =
      toTopRevHomeomorph r (SimplexCategory.toTop.{u}.map f t) :=
  (toTopRevHomeomorph r).injective <| (toTopRevHomeomorph_rev_map f _).trans
    ((congrArg _ (toTopRevHomeomorph_apply_toTopRevHomeomorph q t)).trans
      (toTopRevHomeomorph_apply_toTopRevHomeomorph r _).symm)

private def opHom (X : SimplicialObject TopCat.{u}) :
    geometricRealization (_root_.SimplicialObject.opFunctor.obj X) ⟶ geometricRealization X :=
  TopCat.ofHom <| desc
    (fun n ↦ (ι X n).comp ((TopCat.Hom.hom
      (_root_.SimplicialObject.opObjIso (X := X) (n := op ⦋n⦌)).hom).prodMap
        (toTopRevHomeomorph ⦋n⦌).toContinuousMap))
    fun q r f x t ↦ by
      change ι X q ((_root_.SimplicialObject.opObjIso (X := X) (n := op ⦋q⦌)).hom
          ((_root_.SimplicialObject.opFunctor.obj X).map f.op x), toTopRevHomeomorph ⦋q⦌ t) =
        ι X r ((_root_.SimplicialObject.opObjIso (X := X) (n := op ⦋r⦌)).hom x,
          toTopRevHomeomorph ⦋r⦌ (SimplexCategory.toTop.map f t))
      simp only [_root_.SimplicialObject.opFunctor_obj_map, ConcreteCategory.comp_apply,
        Iso.inv_hom_id_apply, Quiver.Hom.unop_op]
      exact (ι_map X (SimplexCategory.rev.map f) _ _).trans
        (congrArg (fun t' ↦ ι X r (_, t')) (toTop_rev_map_toTopRevHomeomorph f t))

private theorem opHom_ι (X : SimplicialObject TopCat.{u}) (n : ℕ)
    (x : (_root_.SimplicialObject.opFunctor.obj X) _⦋n⦌)
    (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    opHom X (ι (_root_.SimplicialObject.opFunctor.obj X) n (x, t)) =
      ι X n ((_root_.SimplicialObject.opObjIso (X := X) (n := op ⦋n⦌)).hom x,
        toTopRevHomeomorph ⦋n⦌ t) :=
  desc_ι _ _ n (x, t)

/-- Reversing barycentric coordinates identifies `geometricRealization (opFunctor.obj X)`
isomorphically with `geometricRealization X`. -/
def opIso (X : SimplicialObject TopCat.{u}) :
    geometricRealization (_root_.SimplicialObject.opFunctor.obj X) ≅ geometricRealization X where
  hom := opHom X
  inv := map (_root_.SimplicialObject.opFunctorCompOpFunctorIso.inv.app X) ≫
    opHom (_root_.SimplicialObject.opFunctor.obj X)
  hom_inv_id := by
    ext n x t
    simp [opHom_ι]
  inv_hom_id := by
    ext n x t
    simp [opHom_ι]

/-- Action of `(opIso X).hom` on a characteristic image `ι (opFunctor.obj X) n (x, t)`. -/
@[simp, grind =] theorem opIso_hom_ι (X : SimplicialObject TopCat.{u}) (n : ℕ)
    (x : (_root_.SimplicialObject.opFunctor.obj X) _⦋n⦌)
    (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    (opIso X).hom (ι (_root_.SimplicialObject.opFunctor.obj X) n (x, t)) =
      ι X n ((_root_.SimplicialObject.opObjIso (X := X) (n := op ⦋n⦌)).hom x,
        toTopRevHomeomorph ⦋n⦌ t) :=
  opHom_ι X n x t

/-- Action of `(opIso X).inv` on a characteristic image `ι X n (x, t)`. -/
@[simp, grind =] theorem opIso_inv_ι (X : SimplicialObject TopCat.{u}) (n : ℕ)
    (x : X _⦋n⦌) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    (opIso X).inv (ι X n (x, t)) =
      ι (_root_.SimplicialObject.opFunctor.obj X) n
        ((_root_.SimplicialObject.opObjIso (X := X) (n := op ⦋n⦌)).inv x,
          toTopRevHomeomorph ⦋n⦌ t) := by
  simp [opIso, opHom_ι]

end geometricRealization

/-- Natural isomorphism `_root_.SimplicialObject.opFunctor ⋙ geometricRealizationFunctor ≅
geometricRealizationFunctor`. -/
@[expose] def opFunctorCompGeometricRealizationIso :
    _root_.SimplicialObject.opFunctor ⋙ geometricRealizationFunctor.{u} ≅
      geometricRealizationFunctor.{u} :=
  NatIso.ofComponents geometricRealization.opIso fun {X _} φ ↦
    geometricRealization.hom_ext (_root_.SimplicialObject.opFunctor.obj X) fun n x t ↦ by
      change (geometricRealization.opIso _).hom
          (geometricRealization.map (_root_.SimplicialObject.opFunctor.map φ)
            (geometricRealization.ι _ n (x, t))) =
        geometricRealization.map φ
          ((geometricRealization.opIso _).hom (geometricRealization.ι _ n (x, t)))
      simp

/-- Component `hom.app X` of `opFunctorCompGeometricRealizationIso` is `(opIso X).hom`. -/
@[simp, grind =]
theorem opFunctorCompGeometricRealizationIso_hom_app (X : SimplicialObject TopCat.{u}) :
    opFunctorCompGeometricRealizationIso.hom.app X = (geometricRealization.opIso X).hom := rfl

/-- Component `inv.app X` of `opFunctorCompGeometricRealizationIso` is `(opIso X).inv`. -/
@[simp, grind =]
theorem opFunctorCompGeometricRealizationIso_inv_app (X : SimplicialObject TopCat.{u}) :
    opFunctorCompGeometricRealizationIso.inv.app X = (geometricRealization.opIso X).inv := rfl

/-- Action of `opFunctorCompGeometricRealizationIso.hom.app X` on `ι (opFunctor.obj X) n`. -/
@[simp]
theorem opFunctorCompGeometricRealizationIso_hom_app_ι (X : SimplicialObject TopCat.{u})
    (n : ℕ) (x : (_root_.SimplicialObject.opFunctor.obj X) _⦋n⦌)
    (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    dsimp% opFunctorCompGeometricRealizationIso.hom.app X
        (geometricRealization.ι (_root_.SimplicialObject.opFunctor.obj X) n (x, t)) =
      geometricRealization.ι X n
        ((_root_.SimplicialObject.opObjIso (X := X) (n := op ⦋n⦌)).hom x,
          geometricRealization.toTopRevHomeomorph ⦋n⦌ t) :=
  geometricRealization.opIso_hom_ι X n x t

/-- Action of `opFunctorCompGeometricRealizationIso.inv.app X` on `ι X n`. -/
@[simp]
theorem opFunctorCompGeometricRealizationIso_inv_app_ι (X : SimplicialObject TopCat.{u})
    (n : ℕ) (x : X _⦋n⦌) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    dsimp% opFunctorCompGeometricRealizationIso.inv.app X (geometricRealization.ι X n (x, t)) =
      geometricRealization.ι (_root_.SimplicialObject.opFunctor.obj X) n
        ((_root_.SimplicialObject.opObjIso (X := X) (n := op ⦋n⦌)).inv x,
          geometricRealization.toTopRevHomeomorph ⦋n⦌ t) :=
  geometricRealization.opIso_inv_ι X n x t

namespace geometricRealization

/-- The thin geometric realization of `(Functor.const _).obj A` is canonically isomorphic to `A`,
with forward map `augment (𝟙 _)` and inverse `vertex _`. -/
def constIso (A : TopCat.{u}) :
    geometricRealization ((Functor.const _).obj A) ≅ A where
  hom := augment (𝟙 _)
  inv := vertex ((Functor.const SimplexCategoryᵒᵖ).obj A)
  hom_inv_id := by
    ext n a t
    have hconst : SimplexCategory.toTop.{u}.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) t = default :=
      Subsingleton.elim _ _
    simp only [ConcreteCategory.comp_apply, augment_ι, NatTrans.id_app, ConcreteCategory.id_apply]
    exact (vertex_apply ((Functor.const SimplexCategoryᵒᵖ).obj A) a).trans <|
      (congrArg (fun t' ↦ ι ((Functor.const SimplexCategoryᵒᵖ).obj A) 0 (a, t'))
        hconst.symm).trans
        (ι_map ((Functor.const SimplexCategoryᵒᵖ).obj A)
          (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) a t).symm
  inv_hom_id := vertex_comp_augment (𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj A))

/-- Forward map `(constIso A).hom` projects `ι ((Functor.const _).obj A) n (a, t)` to `a`. -/
@[simp, grind =] theorem constIso_hom_ι (A : TopCat.{u}) (n : ℕ) (a : A)
    (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    dsimp% (constIso A).hom (ι ((Functor.const _).obj A) n (a, t)) = a :=
  augment_ι (𝟙 ((Functor.const _).obj A)) n a t

/-- Inverse map `(constIso A).inv` is `vertex ((Functor.const _).obj A)`. -/
@[simp, grind =] theorem constIso_inv_apply (A : TopCat.{u}) (a : A) :
    (constIso A).inv a = vertex ((Functor.const _).obj A) a := (rfl)

end geometricRealization

/-- Natural isomorphism `SimplicialObject.const TopCat ⋙ geometricRealizationFunctor ≅ 𝟭 TopCat`. -/
@[expose] def constCompGeometricRealizationIso :
    SimplicialObject.const TopCat.{u} ⋙ geometricRealizationFunctor.{u} ≅ 𝟭 TopCat.{u} :=
  NatIso.ofComponents geometricRealization.constIso fun {A B} f ↦
    geometricRealization.hom_ext ((Functor.const SimplexCategoryᵒᵖ).obj A) fun n a t ↦ by
      change (geometricRealization.constIso B).hom
          (geometricRealization.map ((Functor.const SimplexCategoryᵒᵖ).map f)
            (geometricRealization.ι ((Functor.const SimplexCategoryᵒᵖ).obj A) n (a, t))) =
        f ((geometricRealization.constIso A).hom
          (geometricRealization.ι ((Functor.const SimplexCategoryᵒᵖ).obj A) n (a, t)))
      rw [geometricRealization.map_ι, geometricRealization.constIso_hom_ι,
        geometricRealization.constIso_hom_ι]
      rfl

/-- Component `hom.app A` of `constCompGeometricRealizationIso` is `(constIso A).hom`. -/
@[simp] theorem constCompGeometricRealizationIso_hom_app (A : TopCat.{u}) :
    constCompGeometricRealizationIso.hom.app A = (geometricRealization.constIso A).hom := rfl

/-- Component `inv.app A` of `constCompGeometricRealizationIso` is `(constIso A).inv`. -/
@[simp] theorem constCompGeometricRealizationIso_inv_app (A : TopCat.{u}) :
    constCompGeometricRealizationIso.inv.app A = (geometricRealization.constIso A).inv := rfl

end CategoryTheory.SimplicialObject

namespace SSet

/-- The functor `SSet.{u} ⥤ SimplicialObject TopCat.{u}` equipping each simplex set with the
discrete topology. -/
@[expose] def toSimplicialTop : SSet.{u} ⥤ SimplicialObject TopCat.{u} :=
  (SimplicialObject.whiskering (Type u) TopCat.{u}).obj TopCat.discrete.{u}

/-- Definitional formula for `SSet.toSimplicialTop`. -/
theorem toSimplicialTop_def :
    toSimplicialTop.{u} =
      (SimplicialObject.whiskering (Type u) TopCat.{u}).obj TopCat.discrete.{u} := rfl

/-- Object evaluation of `SSet.toSimplicialTop.obj K` at `n` is `TopCat.discrete.obj (K.obj n)`. -/
@[simp, grind =] theorem toSimplicialTop_obj (K : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (toSimplicialTop.obj K).obj n = TopCat.discrete.obj (K.obj n) := rfl

/-- Morphism action of `SSet.toSimplicialTop.obj K` is `TopCat.discrete.map (K.map θ)`. -/
@[simp, grind =]
theorem toSimplicialTop_obj_map (K : SSet.{u}) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    (toSimplicialTop.obj K).map θ = TopCat.discrete.map (K.map θ) := rfl

/-- Component of `SSet.toSimplicialTop.map f` at `n` is `TopCat.discrete.map (f.app n)`. -/
@[simp, grind =] theorem toSimplicialTop_map {K L : SSet.{u}} (f : K ⟶ L) (n : SimplexCategoryᵒᵖ) :
    (toSimplicialTop.map f).app n = TopCat.discrete.map (f.app n) := rfl

/-- `(toTopIsoGeometricRealization K).inv` sends `vertex (K ⋙ TopCat.discrete) x` to
`toTopObjMk x default`. -/
@[simp] theorem toTopIsoGeometricRealization_inv_vertex (K : SSet.{u}) (x : K _⦋0⦌) :
    dsimp% (toTopIsoGeometricRealization K).inv
        (SimplicialObject.geometricRealization.vertex (K ⋙ TopCat.discrete) x) =
      toTopObjMk (X := K) x default :=
  (toTopIsoGeometricRealization_inv_ι (X := K) x default).trans
    (congrArg (toTopObjMk (X := K) x) (Subsingleton.elim _ _))

/-- Natural isomorphism `SSet.toSimplicialTop ⋙ geometricRealizationFunctor ≅ SSet.toTop`. -/
@[expose] def toSimplicialTopCompGeometricRealizationIso :
    toSimplicialTop.{u} ⋙ SimplicialObject.geometricRealizationFunctor.{u} ≅ SSet.toTop.{u} :=
  NatIso.ofComponents (fun K ↦ (toTopIsoGeometricRealization K).symm) fun {K L} f ↦
    SimplicialObject.geometricRealization.hom_ext (K ⋙ TopCat.discrete) fun n x t ↦ by
      change (toTopIsoGeometricRealization L).inv
          (SimplicialObject.geometricRealization.map (Functor.whiskerRight f TopCat.discrete)
            (SimplicialObject.geometricRealization.ι (K ⋙ TopCat.discrete) n (x, t))) =
        toTop.map f ((toTopIsoGeometricRealization K).inv
          (SimplicialObject.geometricRealization.ι (K ⋙ TopCat.discrete) n (x, t)))
      rw [SimplicialObject.geometricRealization.map_ι]
      exact (toTopIsoGeometricRealization_inv_ι (X := L) (f.app (op ⦋n⦌) x) t).trans
        ((toTop_map_toTopObjMk f x t.down).symm.trans
          (congrArg (toTop.map f) (toTopIsoGeometricRealization_inv_ι (X := K) x t).symm))

/-- Component `hom.app K` of `toSimplicialTopCompGeometricRealizationIso` is
`(toTopIsoGeometricRealization K).inv`. -/
@[simp] theorem toSimplicialTopCompGeometricRealizationIso_hom_app (K : SSet.{u}) :
    toSimplicialTopCompGeometricRealizationIso.hom.app K =
      (toTopIsoGeometricRealization K).inv := rfl

/-- Component `inv.app K` of `toSimplicialTopCompGeometricRealizationIso` is
`(toTopIsoGeometricRealization K).hom`. -/
@[simp] theorem toSimplicialTopCompGeometricRealizationIso_inv_app (K : SSet.{u}) :
    toSimplicialTopCompGeometricRealizationIso.inv.app K =
      (toTopIsoGeometricRealization K).hom := rfl

end SSet

namespace CategoryTheory.SimplicialObject

/-- The range of `X.σ i` equals the fixed-point set of `X.σ i ∘ X.δ i.castSucc`. -/
theorem range_σ_eq_setOf_σ_δ_castSucc (X : SimplicialObject TopCat.{u}) {n : ℕ}
    (i : Fin (n + 1)) :
    Set.range (X.σ i) = {y : X _⦋n + 1⦌ | X.σ i (X.δ i.castSucc y) = y} := by
  ext y
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨X.δ i.castSucc y, hy⟩⟩
  subst hx; change X.σ i ((X.σ i ≫ X.δ i.castSucc) x) = X.σ i x
  rw [X.δ_comp_σ_self, ConcreteCategory.id_apply]

/-- The range of `X.σ i` also equals the fixed-point set of `X.σ i ∘ X.δ i.succ`. -/
theorem range_σ_eq_setOf_σ_δ_succ (X : SimplicialObject TopCat.{u}) {n : ℕ} (i : Fin (n + 1)) :
    Set.range (X.σ i) = {y : X _⦋n + 1⦌ | X.σ i (X.δ i.succ y) = y} := by
  ext y
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨X.δ i.succ y, hy⟩⟩
  subst hx; change X.σ i ((X.σ i ≫ X.δ i.succ) x) = X.σ i x
  rw [X.δ_comp_σ_succ, ConcreteCategory.id_apply]

/-- A simplicial space `X` has closed degeneracies if every `X.σ i` is a closed embedding. -/
class HasClosedDegeneracies (X : SimplicialObject TopCat.{u}) : Prop where
  /-- Closedness of each degeneracy embedding `X.σ i`. -/
  isClosedEmbedding_σ : ∀ {n : ℕ} (i : Fin (n + 1)), Topology.IsClosedEmbedding (X.σ i)

/-- Characterization of `HasClosedDegeneracies X` as closed embedding of every `X.σ i`. -/
@[simp, grind =] theorem hasClosedDegeneracies_iff (X : SimplicialObject TopCat.{u}) :
    X.HasClosedDegeneracies ↔
      ∀ (n : ℕ) (i : Fin (n + 1)), Topology.IsClosedEmbedding (X.σ i) :=
  ⟨fun h _ i ↦ h.isClosedEmbedding_σ i, fun h ↦ ⟨fun i ↦ h _ i⟩⟩

/-- A simplicial space `X` has open degeneracies if every `X.σ i` is an open embedding. -/
class HasOpenDegeneracies (X : SimplicialObject TopCat.{u}) : Prop where
  /-- Openness of each degeneracy embedding `X.σ i`. -/
  isOpenEmbedding_σ : ∀ {n : ℕ} (i : Fin (n + 1)), Topology.IsOpenEmbedding (X.σ i)

/-- Characterization of `HasOpenDegeneracies X` as open embedding of every `X.σ i`. -/
@[simp, grind =] theorem hasOpenDegeneracies_iff (X : SimplicialObject TopCat.{u}) :
    X.HasOpenDegeneracies ↔
      ∀ (n : ℕ) (i : Fin (n + 1)), Topology.IsOpenEmbedding (X.σ i) :=
  ⟨fun h _ i ↦ h.isOpenEmbedding_σ i, fun h ↦ ⟨fun i ↦ h _ i⟩⟩

/-- A simplicial space `X` has clopen degeneracies if it has both closed and open degeneracies. -/
class HasClopenDegeneracies (X : SimplicialObject TopCat.{u}) : Prop
    extends X.HasClosedDegeneracies, X.HasOpenDegeneracies

/-- Characterization of `HasClopenDegeneracies X` as the conjunction of closed and open
degeneracies. -/
@[simp, grind =] theorem hasClopenDegeneracies_iff (X : SimplicialObject TopCat.{u}) :
    X.HasClopenDegeneracies ↔ X.HasClosedDegeneracies ∧ X.HasOpenDegeneracies :=
  ⟨fun h ↦ ⟨h.toHasClosedDegeneracies, h.toHasOpenDegeneracies⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- Under `HasClosedDegeneracies`, the degenerate `n`-simplices form a closed subset of
`X _⦋n⦌`. -/
theorem isClosed_degenerate_of_hasClosedDegeneracies (X : SimplicialObject TopCat.{u})
    [X.HasClosedDegeneracies] (n : ℕ) :
    IsClosed (X := X _⦋n⦌) (SSet.degenerate (X ⋙ forget TopCat) n) :=
  X.isClosed_degenerate n fun _ i ↦ HasClosedDegeneracies.isClosedEmbedding_σ (X := X) i

/-- Under `HasClosedDegeneracies`, the nondegenerate `n`-simplices form an open subset of
`X _⦋n⦌`. -/
theorem isOpen_nonDegenerate_of_hasClosedDegeneracies (X : SimplicialObject TopCat.{u})
    [X.HasClosedDegeneracies] (n : ℕ) :
    IsOpen (X := X _⦋n⦌) (SSet.nonDegenerate (X ⋙ forget TopCat) n) :=
  (isClosed_degenerate_of_hasClosedDegeneracies X n).isOpen_compl

/-- Under `HasOpenDegeneracies`, the degenerate `n`-simplices form an open subset of `X _⦋n⦌`. -/
theorem isOpen_degenerate_of_hasOpenDegeneracies (X : SimplicialObject TopCat.{u})
    [X.HasOpenDegeneracies] (n : ℕ) :
    IsOpen (X := X _⦋n⦌) (SSet.degenerate (X ⋙ forget TopCat) n) := by
  cases n with
  | zero => exact SSet.degenerate_zero (X ⋙ forget TopCat) ▸ isOpen_empty
  | succ n =>
    rw [SSet.degenerate_eq_iUnion_range_σ]
    exact isOpen_iUnion fun i ↦ (HasOpenDegeneracies.isOpenEmbedding_σ (X := X) i).isOpen_range

/-- Under `HasOpenDegeneracies`, the nondegenerate `n`-simplices form a closed subset of
`X _⦋n⦌`. -/
theorem isClosed_nonDegenerate_of_hasOpenDegeneracies (X : SimplicialObject TopCat.{u})
    [X.HasOpenDegeneracies] (n : ℕ) :
    IsClosed (X := X _⦋n⦌) (SSet.nonDegenerate (X ⋙ forget TopCat) n) :=
  isClosed_compl_iff.mpr (isOpen_degenerate_of_hasOpenDegeneracies X n)

/-- Under `HasClopenDegeneracies`, the degenerate `n`-simplices form a clopen subset of
`X _⦋n⦌`. -/
theorem isClopen_degenerate_of_hasClopenDegeneracies (X : SimplicialObject TopCat.{u})
    [X.HasClopenDegeneracies] (n : ℕ) :
    IsClopen (X := X _⦋n⦌) (SSet.degenerate (X ⋙ forget TopCat) n) :=
  ⟨isClosed_degenerate_of_hasClosedDegeneracies X n, isOpen_degenerate_of_hasOpenDegeneracies X n⟩

/-- Under `HasClopenDegeneracies`, the nondegenerate `n`-simplices form a clopen subset of
`X _⦋n⦌`. -/
theorem isClopen_nonDegenerate_of_hasClopenDegeneracies (X : SimplicialObject TopCat.{u})
    [X.HasClopenDegeneracies] (n : ℕ) :
    IsClopen (X := X _⦋n⦌) (SSet.nonDegenerate (X ⋙ forget TopCat) n) :=
  (isClopen_degenerate_of_hasClopenDegeneracies X n).compl

/-- Every simplicial space with Hausdorff positive-degree levels `X _⦋n + 1⦌` has closed
degeneracies. -/
instance instHasClosedDegeneraciesOfT2Space (X : SimplicialObject TopCat.{u})
    [∀ n : ℕ, T2Space (X _⦋n + 1⦌)] : X.HasClosedDegeneracies where
  isClosedEmbedding_σ i := X.isClosedEmbedding_σ i

/-- For an étale topological category `C` with Hausdorff arrow space `Quiver.Total C`, the
topological nerve `TauCeti.topologicalNerve C` has clopen degeneracies. -/
instance instHasClopenDegeneraciesTopologicalNerve (C : Type u) [Category.{v} C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
    [IsTopologicalCategory C] [IsEtaleCategory C] [T2Space (Quiver.Total C)] :
    HasClopenDegeneracies (TauCeti.topologicalNerve C) where
  isClosedEmbedding_σ i := TauCeti.isClosedEmbedding_topologicalNerve_σ
    (IsTopologicalCategory.isClosedEmbedding_unit (C := C)).isClosed_range i
  isOpenEmbedding_σ i := TauCeti.isOpenEmbedding_topologicalNerve_σ
    (IsTopologicalCategory.isOpenEmbedding_unit_of_isEtaleCategory (C := C)).isOpen_range i

private def pairSlice {A : Type u} [TopologicalSpace A] (a₀ : A) :
    C(A, (TauCeti.topologicalNerve (Codiscrete A)) _⦋1⦌) where
  toFun a := (TauCeti.PairGroupoid.nerveHomeomorph A 1).symm fun i ↦ if i = 0 then a₀ else a
  continuous_toFun :=
    (TauCeti.PairGroupoid.nerveHomeomorph A 1).symm.continuous.comp <|
      continuous_pi fun i ↦ by by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> fun_prop

private theorem pairSlice_mem_range_σ_iff {A : Type u} [TopologicalSpace A] (a₀ a : A) :
    pairSlice a₀ a ∈
      Set.range (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete A)) (0 : Fin 1)) ↔
      a = a₀ := by
  let e := TauCeti.PairGroupoid.nerveHomeomorph A 1
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ha ↦ ?_⟩
  · have hx' : e (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete A)) 0 x) =
        fun i ↦ if i = 0 then a₀ else a := (congrArg e hx).trans (e.apply_symm_apply _)
    have h01 : e (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete A)) 0 x) 0 =
        e (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete A)) 0 x) 1 := rfl
    rw [hx'] at h01; exact h01.symm
  · subst ha
    let x₀ : (TauCeti.topologicalNerve (Codiscrete A)) _⦋0⦌ :=
      ComposableArrows.mk₀ (Codiscrete.mk a)
    refine ⟨x₀, e.injective ?_⟩
    change e (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete A)) 0 x₀) =
      e (e.symm fun i ↦ if i = 0 then a else a)
    rw [e.apply_symm_apply]; ext i; fin_cases i <;> rfl

/-- `TauCeti.topologicalNerve (Codiscrete ℝ)` has closed degeneracies because each positive level
`ComposableArrows (Codiscrete ℝ) (n + 1) ≃ₜ (Fin (n + 2) → ℝ)` is Hausdorff. -/
theorem hasClosedDegeneracies_topologicalNerve_codiscrete_real :
    HasClosedDegeneracies (TauCeti.topologicalNerve (Codiscrete ℝ)) := by
  have : ∀ n : ℕ, T2Space ((TauCeti.topologicalNerve (Codiscrete ℝ)) _⦋n + 1⦌) := fun n ↦
    (TauCeti.PairGroupoid.nerveHomeomorph ℝ (n + 1)).isEmbedding.t2Space
  infer_instance

/-- `TauCeti.topologicalNerve (Codiscrete ℝ)` does not have open degeneracies, because the diagonal
`{(x, x) | x ∈ ℝ} ⊆ ℝ²` pulls back along `r ↦ (0, r)` to `{0}`, which is not open in `ℝ`. -/
theorem not_hasOpenDegeneracies_topologicalNerve_codiscrete_real :
    ¬ HasOpenDegeneracies (TauCeti.topologicalNerve (Codiscrete ℝ)) := by
  intro hOpen
  have hopen : IsOpen (pairSlice (0 : ℝ) ⁻¹'
      Set.range (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete ℝ)) (0 : Fin 1))) :=
    (hOpen.isOpenEmbedding_σ 0).isOpen_range.preimage (pairSlice (0 : ℝ)).continuous
  have hpre : pairSlice (0 : ℝ) ⁻¹'
      Set.range (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete ℝ)) (0 : Fin 1)) =
      {(0 : ℝ)} := Set.ext fun r ↦ pairSlice_mem_range_σ_iff 0 r
  rw [hpre] at hopen
  exact not_isOpen_singleton (0 : ℝ) hopen

/-- For the indiscrete two-point space `TopCat.trivial.obj Bool`, the pair-groupoid nerve
`TauCeti.topologicalNerve (Codiscrete (TopCat.trivial.obj Bool))` does not have closed
degeneracies, because `{false}` is not closed in the indiscrete topology on `Bool`. -/
theorem not_hasClosedDegeneracies_topologicalNerve_trivial_bool :
    ¬ HasClosedDegeneracies
      (TauCeti.topologicalNerve (Codiscrete (TopCat.trivial.obj Bool))) := by
  intro hClosed
  let B := TopCat.trivial.obj Bool
  let b₀ : B := false
  let b₁ : B := true
  have hcl : IsClosed (pairSlice b₀ ⁻¹'
      Set.range (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete B)) (0 : Fin 1))) :=
    (hClosed.isClosedEmbedding_σ 0).isClosed_range.preimage (pairSlice b₀).continuous
  have hpre : pairSlice b₀ ⁻¹'
      Set.range (SimplicialObject.σ (TauCeti.topologicalNerve (Codiscrete B)) (0 : Fin 1)) =
      {b₀} := Set.ext fun b ↦ pairSlice_mem_range_σ_iff b₀ b
  rw [hpre] at hcl
  have : IndiscreteTopology B := ⟨rfl⟩
  rcases (IndiscreteTopology.isOpen_iff _).mp hcl.isOpen_compl with hEmpty | hUniv
  · exact Set.eq_empty_iff_forall_notMem.mp hEmpty b₁ Bool.false_ne_true.symm
  · have hb₀ : b₀ ∈ ({b₀}ᶜ : Set B) := hUniv ▸ Set.mem_univ b₀
    exact hb₀ rfl

/-- Existential non-vacuity and separation witness: a simplicial space with `Nontrivial`
`0`-simplices that has closed degeneracies yet does not have open degeneracies. -/
theorem exists_nontrivial_hasClosedDegeneracies_not_hasOpenDegeneracies :
    ∃ X : SimplicialObject TopCat.{0},
      Nontrivial (X _⦋0⦌) ∧ X.HasClosedDegeneracies ∧ ¬ X.HasOpenDegeneracies :=
  ⟨TauCeti.topologicalNerve (Codiscrete ℝ),
    ((ComposableArrows.zeroHomeomorphOfIsTopologicalCategory (Codiscrete ℝ)).trans
      (TauCeti.PairGroupoid.objectHomeomorph ℝ)).toEquiv.nontrivial,
    hasClosedDegeneracies_topologicalNerve_codiscrete_real,
    not_hasOpenDegeneracies_topologicalNerve_codiscrete_real⟩

/-- Existential negative witness: a simplicial space with `Nontrivial` `0`-simplices that fails
to have closed degeneracies. -/
theorem exists_nontrivial_not_hasClosedDegeneracies :
    ∃ X : SimplicialObject TopCat.{0},
      Nontrivial (X _⦋0⦌) ∧ ¬ X.HasClosedDegeneracies := by
  have : Nontrivial (TopCat.trivial.obj Bool) := inferInstanceAs (Nontrivial Bool)
  exact ⟨TauCeti.topologicalNerve (Codiscrete (TopCat.trivial.obj Bool)),
    ((ComposableArrows.zeroHomeomorphOfIsTopologicalCategory
      (Codiscrete (TopCat.trivial.obj Bool))).trans
      (TauCeti.PairGroupoid.objectHomeomorph (TopCat.trivial.obj Bool))).toEquiv.nontrivial,
    not_hasClosedDegeneracies_topologicalNerve_trivial_bool⟩

end CategoryTheory.SimplicialObject

namespace SSet

/-- Every discrete simplicial space `SSet.toSimplicialTop.obj K` has clopen degeneracies. -/
instance instHasClopenDegeneraciesToSimplicialTop (K : SSet.{u}) :
    SimplicialObject.HasClopenDegeneracies (toSimplicialTop.obj K) where
  isClosedEmbedding_σ {n} i :=
    have : DiscreteTopology ((toSimplicialTop.obj K) _⦋n + 1⦌) :=
      inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (K _⦋n + 1⦌)))
    ⟨(toSimplicialTop.obj K).isEmbedding_σ i, isClosed_discrete _⟩
  isOpenEmbedding_σ {n} i :=
    have : DiscreteTopology ((toSimplicialTop.obj K) _⦋n + 1⦌) :=
      inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (K _⦋n + 1⦌)))
    ⟨(toSimplicialTop.obj K).isEmbedding_σ i, isOpen_discrete _⟩

end SSet
