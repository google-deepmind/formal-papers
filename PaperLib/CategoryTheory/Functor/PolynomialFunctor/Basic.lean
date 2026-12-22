module

public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Polynomial Functors: Category, Evaluation, Products, and Coproducts

This module develops the category `PaperLib.CategoryTheory.PolynomialFunctor.{u, v}` of
single-variable polynomial functors (containers), where an object `P` consists of a position type
`P.pos : Type u` and direction (arity) fibers `P.dir : P.pos → Type v`, representing the functor
$X \mapsto \sum_{c : P.\mathrm{pos}} (P.\mathrm{dir}(c) \to X)$.

We construct dependent morphisms `P ⟶ Q`, the category structure and isomorphism criteria,
evaluation into `Type w ⥤ Type (max u v w)` with unconditional faithfulness and Yoneda full
faithfulness, canonical constructors (`yon`, `const`, `linear`, `repr`) with evaluation
equivalences and the polynomial Yoneda bijection, terminal and binary/finite products, initial and
binary/finite coproducts, and concrete positive and negative separation witnesses on `Type 0`.

## Main declarations

* `PolynomialFunctor`, `PolynomialFunctor.Hom`, `PolynomialFunctor.instCategory`,
  `PolynomialFunctor.hom_ext`, `PolynomialFunctor.hom_ext'`, `PolynomialFunctor.isoMk`,
  `PolynomialFunctor.posEquivOfIso`, `PolynomialFunctor.dirEquivOfIso`: category and isomorphisms.
* `PolynomialFunctor.evalObj`, `PolynomialFunctor.eval`, `PolynomialFunctor.evalFunctor`,
  `PolynomialFunctor.instFaithfulEvalFunctor`, `PolynomialFunctor.evalFunctorFullyFaithfulMax`,
  `PolynomialFunctor.evalFunctorFullyFaithful`, `PolynomialFunctor.instFullEvalFunctor`:
  evaluation, unconditional faithfulness, and Yoneda full faithfulness.
* `PolynomialFunctor.yon`, `PolynomialFunctor.const`, `PolynomialFunctor.linear`,
  `PolynomialFunctor.repr`, `PolynomialFunctor.evalObjYonEquiv`,
  `PolynomialFunctor.evalObjConstEquiv`, `PolynomialFunctor.evalObjLinearEquiv`,
  `PolynomialFunctor.evalObjReprEquiv`, `PolynomialFunctor.reprHomEquiv`: canonical constructors,
  evaluation equivalences, and polynomial Yoneda bijection.
* `PolynomialFunctor.term`, `PolynomialFunctor.isTerminalTerm`, `PolynomialFunctor.instHasTerminal`,
  `PolynomialFunctor.prod`, `PolynomialFunctor.prodFst`, `PolynomialFunctor.prodSnd`,
  `PolynomialFunctor.prodLift`, `PolynomialFunctor.prodCone`, `PolynomialFunctor.prodIsLimit`,
  `PolynomialFunctor.instHasBinaryProducts`, `PolynomialFunctor.instHasFiniteProducts`,
  `PolynomialFunctor.prodIso`: terminal object and binary/finite products.
* `PolynomialFunctor.init`, `PolynomialFunctor.isInitialInit`, `PolynomialFunctor.instHasInitial`,
  `PolynomialFunctor.coprod`, `PolynomialFunctor.coprodInl`, `PolynomialFunctor.coprodInr`,
  `PolynomialFunctor.coprodDesc`, `PolynomialFunctor.coprodCocone`,
  `PolynomialFunctor.coprodIsColimit`, `PolynomialFunctor.instHasBinaryCoproducts`,
  `PolynomialFunctor.instHasFiniteCoproducts`, `PolynomialFunctor.coprodIso`: initial object and
  binary/finite coproducts.
* `PolynomialFunctor.linearBoolIsoCoprodYonYon`, `PolynomialFunctor.reprBoolIsoProdYonYon`,
  `PolynomialFunctor.instNontrivialHomReprBoolYon`,
  `PolynomialFunctor.not_nonempty_iso_linear_bool_repr_bool`,
  `PolynomialFunctor.not_nonempty_iso_yon_term`, `PolynomialFunctor.isEmpty_hom_term_yon`:
  positive and negative witnesses on `PolynomialFunctor.{0, 0}`.

## References

* Nelson Niu, David I. Spivak, *Collectives: Compositional protocols for contributions and
  returns*, arXiv:2112.11518 (2021) (source licensed under CC BY 4.0).
-/

open CategoryTheory
open Limits

public section

universe u v w

namespace PaperLib.CategoryTheory

/-- A polynomial functor (container) `P` consists of a type of positions `pos : Type u` and an
indexed family of direction (arity) types `dir : pos → Type v`, representing the functor
$X \mapsto \sum_{c : \mathrm{pos}} (\mathrm{dir}(c) \to X)$. -/
@[pp_with_univ]
structure PolynomialFunctor where
  /-- The type of positions (shapes) of the polynomial functor. -/
  pos : Type u
  /-- The family of direction (arity) types indexed by positions. -/
  dir : pos → Type v

namespace PolynomialFunctor

/-! ### Morphisms, Category Structure, and Isomorphisms -/

/-- A morphism `φ : P ⟶ Q` of polynomial functors consists of a covariant map on positions
`onPos : P.pos → Q.pos` and a contravariant fiberwise map on directions
`onDir : ∀ c : P.pos, Q.dir (onPos c) → P.dir c`. -/
@[ext]
structure Hom (P Q : PolynomialFunctor.{u, v}) : Type (max u v) where
  /-- Forward map on positions `P.pos → Q.pos`. -/
  onPos : P.pos → Q.pos
  /-- Contravariant map on directions `Q.dir (onPos c) → P.dir c` over each position `c`. -/
  onDir : ∀ c : P.pos, Q.dir (onPos c) → P.dir c

/-- Identity morphism of a polynomial functor `P`. -/
@[expose] def Hom.id (P : PolynomialFunctor.{u, v}) : Hom P P := ⟨_root_.id, fun _ ↦ _root_.id⟩

/-- Composition of morphisms of polynomial functors, covariant on positions and contravariant on
directions. -/
@[expose] def Hom.comp {P Q R : PolynomialFunctor.{u, v}} (φ : Hom P Q) (ψ : Hom Q R) :
    Hom P R :=
  ⟨fun c ↦ ψ.onPos (φ.onPos c), fun c d ↦ φ.onDir c (ψ.onDir (φ.onPos c) d)⟩

/-- Category structure on `PolynomialFunctor.{u, v}`. -/
instance instCategory : Category.{max u v} PolynomialFunctor.{u, v} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext rfl HEq.rfl
  comp_id _ := Hom.ext rfl HEq.rfl
  assoc _ _ _ := Hom.ext rfl HEq.rfl

/-- Extensionality for morphisms in `PolynomialFunctor.{u, v}`. -/
@[ext]
lemma hom_ext {P Q : PolynomialFunctor.{u, v}} {φ ψ : P ⟶ Q}
    (hPos : φ.onPos = ψ.onPos) (hDir : HEq φ.onDir ψ.onDir) : φ = ψ :=
  Hom.ext hPos hDir

/-- Pointwise extensionality for morphisms in `PolynomialFunctor.{u, v}` transporting direction
inputs along pointwise position equality. -/
lemma hom_ext' {P Q : PolynomialFunctor.{u, v}} {φ ψ : P ⟶ Q}
    (hPos : ∀ c, φ.onPos c = ψ.onPos c)
    (hDir : ∀ (c : P.pos) (d : Q.dir (ψ.onPos c)),
      φ.onDir c (cast (congrArg Q.dir (hPos c).symm) d) = ψ.onDir c d) :
    φ = ψ := by
  obtain ⟨f₁, f₂⟩ := φ; obtain ⟨g₁, g₂⟩ := ψ
  have hfg : f₁ = g₁ := funext hPos; subst hfg
  exact hom_ext rfl (heq_of_eq (funext fun c ↦ funext fun d ↦ hDir c d))

/-- Pointwise congruence on `onDir` from an equality of polynomial morphisms `φ = ψ`. -/
lemma onDir_eq_of_eq {P Q : PolynomialFunctor.{u, v}} {φ ψ : P ⟶ Q}
    (h : φ = ψ) (c : P.pos) (d : Q.dir (ψ.onPos c)) :
    φ.onDir c (cast (congrArg Q.dir (congrArg (fun η ↦ η.onPos c) h).symm) d) = ψ.onDir c d := by
  subst h; rfl

@[simp, grind =] lemma id_onPos (P : PolynomialFunctor.{u, v}) (c : P.pos) :
    (𝟙 P : P ⟶ P).onPos c = c := rfl

@[simp, grind =] lemma id_onDir (P : PolynomialFunctor.{u, v}) (c : P.pos) (d : P.dir c) :
    (𝟙 P : P ⟶ P).onDir c d = d := rfl

@[simp, grind =] lemma comp_onPos {P Q R : PolynomialFunctor.{u, v}}
    (φ : P ⟶ Q) (ψ : Q ⟶ R) (c : P.pos) : (φ ≫ ψ).onPos c = ψ.onPos (φ.onPos c) := rfl

@[simp, grind =] lemma comp_onDir {P Q R : PolynomialFunctor.{u, v}}
    (φ : P ⟶ Q) (ψ : Q ⟶ R) (c : P.pos) (d : R.dir (ψ.onPos (φ.onPos c))) :
    (φ ≫ ψ).onDir c d = φ.onDir c (ψ.onDir (φ.onPos c) d) := rfl

/-- Construct an isomorphism `P ≅ Q` in `PolynomialFunctor.{u, v}` from an equivalence on positions
`onPosEquiv : P.pos ≃ Q.pos` and fiberwise equivalences on directions
`onDirEquiv c : Q.dir (onPosEquiv c) ≃ P.dir c`. -/
@[expose] def isoMk {P Q : PolynomialFunctor.{u, v}} (onPosEquiv : P.pos ≃ Q.pos)
    (onDirEquiv : ∀ c : P.pos, Q.dir (onPosEquiv c) ≃ P.dir c) : P ≅ Q where
  hom := ⟨onPosEquiv, fun c d ↦ onDirEquiv c d⟩
  inv := ⟨onPosEquiv.symm, fun q d ↦
    cast (congrArg Q.dir (onPosEquiv.apply_symm_apply q))
      ((onDirEquiv (onPosEquiv.symm q)).symm d)⟩
  hom_inv_id := by
    have hrt : ∀ {c' c : P.pos} (hc : c' = c) (hp : onPosEquiv c' = onPosEquiv c) (d : P.dir c),
        onDirEquiv c (cast (congrArg Q.dir hp)
          ((onDirEquiv c').symm (cast (congrArg P.dir hc.symm) d))) = d := by
      intro c' _ hc _ _; subst hc; exact (onDirEquiv c').apply_symm_apply _
    exact hom_ext' (fun c ↦ onPosEquiv.symm_apply_apply c) fun c d ↦
      hrt (onPosEquiv.symm_apply_apply c) (onPosEquiv.apply_symm_apply (onPosEquiv c)) d
  inv_hom_id := by
    refine hom_ext' (fun q ↦ onPosEquiv.apply_symm_apply q) fun q d ↦ ?_
    change cast (congrArg Q.dir (onPosEquiv.apply_symm_apply q))
      ((onDirEquiv (onPosEquiv.symm q)).symm ((onDirEquiv (onPosEquiv.symm q))
        (cast (congrArg Q.dir (onPosEquiv.apply_symm_apply q).symm) d))) = d
    rw [(onDirEquiv (onPosEquiv.symm q)).symm_apply_apply]
    exact cast_cast (congrArg Q.dir (onPosEquiv.apply_symm_apply q).symm)
      (congrArg Q.dir (onPosEquiv.apply_symm_apply q)) d

@[simp, grind =] lemma isoMk_hom_onPos {P Q : PolynomialFunctor.{u, v}}
    (onPosEquiv : P.pos ≃ Q.pos) (onDirEquiv : ∀ c : P.pos, Q.dir (onPosEquiv c) ≃ P.dir c)
    (c : P.pos) : (isoMk onPosEquiv onDirEquiv).hom.onPos c = onPosEquiv c := rfl

@[simp, grind =] lemma isoMk_hom_onDir {P Q : PolynomialFunctor.{u, v}}
    (onPosEquiv : P.pos ≃ Q.pos) (onDirEquiv : ∀ c : P.pos, Q.dir (onPosEquiv c) ≃ P.dir c)
    (c : P.pos) (d : Q.dir (onPosEquiv c)) :
    (isoMk onPosEquiv onDirEquiv).hom.onDir c d = onDirEquiv c d := rfl

@[simp, grind =] lemma isoMk_inv_onPos {P Q : PolynomialFunctor.{u, v}}
    (onPosEquiv : P.pos ≃ Q.pos) (onDirEquiv : ∀ c : P.pos, Q.dir (onPosEquiv c) ≃ P.dir c)
    (q : Q.pos) : (isoMk onPosEquiv onDirEquiv).inv.onPos q = onPosEquiv.symm q := rfl

@[simp, grind =] lemma isoMk_inv_onDir {P Q : PolynomialFunctor.{u, v}}
    (onPosEquiv : P.pos ≃ Q.pos) (onDirEquiv : ∀ c : P.pos, Q.dir (onPosEquiv c) ≃ P.dir c)
    (q : Q.pos) (d : P.dir (onPosEquiv.symm q)) :
    (isoMk onPosEquiv onDirEquiv).inv.onDir q d =
      cast (congrArg Q.dir (onPosEquiv.apply_symm_apply q))
        ((onDirEquiv (onPosEquiv.symm q)).symm d) := rfl

/-- Equivalence `P.pos ≃ Q.pos` on position types induced by an isomorphism `e : P ≅ Q`. -/
@[expose] def posEquivOfIso {P Q : PolynomialFunctor.{u, v}} (e : P ≅ Q) : P.pos ≃ Q.pos where
  toFun := e.hom.onPos
  invFun := e.inv.onPos
  left_inv c := congrArg (fun φ ↦ φ.onPos c) e.hom_inv_id
  right_inv q := congrArg (fun φ ↦ φ.onPos q) e.inv_hom_id

@[simp, grind =] lemma posEquivOfIso_apply {P Q : PolynomialFunctor.{u, v}}
    (e : P ≅ Q) (c : P.pos) : posEquivOfIso e c = e.hom.onPos c := rfl

@[simp, grind =] lemma posEquivOfIso_symm_apply {P Q : PolynomialFunctor.{u, v}}
    (e : P ≅ Q) (q : Q.pos) : (posEquivOfIso e).symm q = e.inv.onPos q := rfl

/-- Fiberwise equivalence `Q.dir (e.hom.onPos c) ≃ P.dir c` on direction types induced by an
isomorphism `e : P ≅ Q` at position `c : P.pos`. -/
@[expose] def dirEquivOfIso {P Q : PolynomialFunctor.{u, v}} (e : P ≅ Q) (c : P.pos) :
    Q.dir (e.hom.onPos c) ≃ P.dir c where
  toFun := e.hom.onDir c
  invFun d :=
    e.inv.onDir (e.hom.onPos c) (cast (congrArg P.dir ((posEquivOfIso e).left_inv c).symm) d)
  left_inv qd := by
    have hdep : ∀ {a' a : P.pos} (ha : a' = a) (hb : e.hom.onPos a' = e.hom.onPos a)
        (x : Q.dir (e.hom.onPos a)),
        e.hom.onDir a' (cast (congrArg Q.dir hb.symm) x) =
          cast (congrArg P.dir ha.symm) (e.hom.onDir a x) := by
      intro _ _ ha _ _; subst ha; rfl
    exact (congrArg (e.inv.onDir (e.hom.onPos c))
      (hdep ((posEquivOfIso e).left_inv c)
        ((posEquivOfIso e).right_inv (e.hom.onPos c)) qd).symm).trans
      (onDir_eq_of_eq e.inv_hom_id (e.hom.onPos c) qd)
  right_inv d := onDir_eq_of_eq e.hom_inv_id c d

@[simp, grind =] lemma dirEquivOfIso_apply {P Q : PolynomialFunctor.{u, v}} (e : P ≅ Q)
    (c : P.pos) (d : Q.dir (e.hom.onPos c)) : dirEquivOfIso e c d = e.hom.onDir c d := rfl

/-! ### Evaluation on `Type` and Yoneda Full Faithfulness -/

/-- Object-level evaluation of a polynomial functor `P` at `X : Type w`, defined as the dependent
sum `(c : P.pos) × (P.dir c → X)`. -/
@[expose] def evalObj (P : PolynomialFunctor.{u, v}) (X : Type w) : Type (max u v w) :=
  (c : P.pos) × (P.dir c → X)

/-- Definitional unfolding of `PolynomialFunctor.evalObj`. -/
lemma evalObj_def (P : PolynomialFunctor.{u, v}) (X : Type w) :
    P.evalObj X = ((c : P.pos) × (P.dir c → X)) := rfl

/-- The functor `Type w ⥤ Type (max u v w)` induced by a polynomial functor `P`, mapping `X` to
`(c : P.pos) × (P.dir c → X)` and postcomposing direction functions. -/
@[expose, pp_with_univ, simps]
def eval (P : PolynomialFunctor.{u, v}) : Type w ⥤ Type (max u v w) where
  obj X := P.evalObj X
  map f := ↾fun x ↦ ⟨x.1, fun d ↦ f (x.2 d)⟩
  map_id _ := by ext ⟨_, _⟩; rfl
  map_comp _ _ := by ext ⟨_, _⟩; rfl

/-- Evaluation functor `PolynomialFunctor.{u, v} ⥤ (Type w ⥤ Type (max u v w))` sending a
polynomial morphism `φ : P ⟶ Q` to the natural transformation `⟨c, g⟩ ↦ ⟨φ.onPos c, g ∘ φ.onDir c⟩`.
-/
@[expose, pp_with_univ, simps]
def evalFunctor : PolynomialFunctor.{u, v} ⥤ (Type w ⥤ Type (max u v w)) where
  obj P := eval.{u, v, w} P
  map φ :=
    { app := fun _ ↦ ↾fun x ↦ ⟨φ.onPos x.1, fun d ↦ x.2 (φ.onDir x.1 d)⟩
      naturality := fun _ _ _ ↦ by ext ⟨_, _⟩; rfl }
  map_id _ := by ext _ ⟨_, _⟩; rfl
  map_comp _ _ := by ext _ ⟨_, _⟩; rfl

/-- `evalFunctor` is unconditionally faithful across all universes `u, v, w`: positions are
detected at `PUnit.{w + 1}` and directions are separated by two-valued indicator maps into
`ULift.{w} Bool`. -/
instance instFaithfulEvalFunctor : (evalFunctor.{u, v, w}).Faithful where
  map_injective {P Q} {φ ψ} h := by
    have hPos : ∀ c : P.pos, φ.onPos c = ψ.onPos c := fun c ↦
      congrArg Sigma.fst
        (types_congr_hom (NatTrans.congr_app h PUnit.{w + 1}) ⟨c, fun _ ↦ PUnit.unit⟩)
    refine hom_ext' hPos fun c d ↦ ?_
    classical
    let ind : P.dir c → ULift.{w} Bool := fun p ↦ ULift.up (decide (p = ψ.onDir c d))
    have hx : (⟨φ.onPos c, fun q ↦ ind (φ.onDir c q)⟩ : Q.evalObj (ULift.{w} Bool)) =
        ⟨ψ.onPos c, fun q ↦ ind (ψ.onDir c q)⟩ :=
      types_congr_hom (NatTrans.congr_app h (ULift.{w} Bool)) ⟨c, ind⟩
    have hsc : ∀ {a₁ a₂ : Q.pos} (ha : a₁ = a₂) (f : Q.dir a₁ → ULift.{w} Bool),
        (⟨a₁, f⟩ : Q.evalObj (ULift.{w} Bool)) =
          ⟨a₂, fun b ↦ f (cast (congrArg Q.dir ha.symm) b)⟩ := by
      intro _ _ ha _; subst ha; rfl
    rw [hsc (hPos c)] at hx
    have hfun : (fun b : Q.dir (ψ.onPos c) ↦
        ind (φ.onDir c (cast (congrArg Q.dir (hPos c).symm) b))) =
        fun b : Q.dir (ψ.onPos c) ↦ ind (ψ.onDir c b) :=
      eq_of_heq (Sigma.ext_iff.mp hx).2
    have hd : decide (φ.onDir c (cast (congrArg Q.dir (hPos c).symm) d) = ψ.onDir c d) =
        decide (ψ.onDir c d = ψ.onDir c d) := congrArg ULift.down (congrFun hfun d)
    exact of_decide_eq_true (hd.trans (decide_eq_true rfl))

/-- Naturality of a polynomial natural transformation on position components along the terminal map
from `ULift.{w} (P.dir c)`. -/
lemma evalFunctorPreimage_pos_eq {P Q : PolynomialFunctor.{u, v}}
    (α : evalFunctor.{u, v, max v w}.obj P ⟶ evalFunctor.{u, v, max v w}.obj Q) (c : P.pos) :
    (α.app (ULift.{w} (P.dir c)) ⟨c, ULift.up⟩).1 =
      (α.app PUnit.{(max v w) + 1} ⟨c, fun _ ↦ PUnit.unit⟩).1 :=
  (congrArg Sigma.fst (NatTrans.naturality_apply α
    (↾(fun _ ↦ PUnit.unit : ULift.{w} (P.dir c) → PUnit.{(max v w) + 1})) ⟨c, ULift.up⟩)).symm

/-- Preimage morphism `P ⟶ Q` extracted via Yoneda from a natural transformation between
evaluations on `Type (max v w)`. -/
@[expose] def evalFunctorPreimage {P Q : PolynomialFunctor.{u, v}}
    (α : evalFunctor.{u, v, max v w}.obj P ⟶ evalFunctor.{u, v, max v w}.obj Q) : P ⟶ Q where
  onPos c := (α.app PUnit.{(max v w) + 1} ⟨c, fun _ ↦ PUnit.unit⟩).1
  onDir c d :=
    ((α.app (ULift.{w} (P.dir c)) ⟨c, ULift.up⟩).2
      (cast (congrArg Q.dir (evalFunctorPreimage_pos_eq α c).symm) d)).down

/-- Evaluating `evalFunctor` on `evalFunctorPreimage α` recovers `α`. -/
lemma map_evalFunctorPreimage {P Q : PolynomialFunctor.{u, v}}
    (α : evalFunctor.{u, v, max v w}.obj P ⟶ evalFunctor.{u, v, max v w}.obj Q) :
    evalFunctor.{u, v, max v w}.map (evalFunctorPreimage α) = α := by
  refine NatTrans.ext (funext fun Y ↦ TypeCat.Hom.ext (DFunLike.ext _ _ fun ⟨c, g⟩ ↦ ?_))
  have hnat : (⟨(α.app (ULift.{w} (P.dir c)) ⟨c, ULift.up⟩).1,
      fun d' ↦ g ((α.app (ULift.{w} (P.dir c)) ⟨c, ULift.up⟩).2 d').down⟩ : Q.evalObj Y) =
      α.app Y ⟨c, g⟩ :=
    (NatTrans.naturality_apply α (↾fun z : ULift.{w} (P.dir c) ↦ g z.down) ⟨c, ULift.up⟩).symm
  have hsc : ∀ {a₁ a₂ : Q.pos} (ha : a₁ = a₂) (f : Q.dir a₁ → Y),
      (⟨a₁, f⟩ : Q.evalObj Y) = ⟨a₂, fun b ↦ f (cast (congrArg Q.dir ha.symm) b)⟩ := by
    intro _ _ ha _; subst ha; rfl
  exact (hsc (evalFunctorPreimage_pos_eq α c) _).symm.trans hnat

/-- Yoneda full-faithfulness witness for `evalFunctor.{u, v, max v w}`: when the evaluation
universe `max v w` accommodates `ULift.{w} (P.dir c)`, every natural transformation between
polynomial evaluations arises from a unique morphism of polynomial functors. -/
@[expose] def evalFunctorFullyFaithfulMax : (evalFunctor.{u, v, max v w}).FullyFaithful where
  preimage := evalFunctorPreimage
  map_preimage := map_evalFunctorPreimage
  preimage_map φ :=
    (evalFunctor.{u, v, max v w}).map_injective
      (map_evalFunctorPreimage (evalFunctor.{u, v, max v w}.map φ))

/-- Yoneda full-faithfulness witness for `evalFunctor` on
`PolynomialFunctor.{u, u} ⥤ (Type u ⥤ Type u)`. -/
@[expose] def evalFunctorFullyFaithful : (evalFunctor.{u, u, u}).FullyFaithful :=
  evalFunctorFullyFaithfulMax.{u, u, u}

/-- `evalFunctor : PolynomialFunctor.{u, u} ⥤ (Type u ⥤ Type u)` is full via the Yoneda lemma. -/
instance instFullEvalFunctor : (evalFunctor.{u, u, u}).Full :=
  evalFunctorFullyFaithful.full

/-! ### Canonical Polynomial Constructors, Yoneda Bijection, and Full Embeddings -/

/-- The identity (Yoneda) polynomial functor $y = y^1$, with one position and one direction. -/
@[expose, pp_with_univ]
def yon : PolynomialFunctor.{u, v} := ⟨PUnit.{u + 1}, fun _ ↦ PUnit.{v + 1}⟩

@[simp, grind =] lemma yon_pos : yon.{u, v}.pos = PUnit.{u + 1} := rfl

@[simp, grind =] lemma yon_dir (c : yon.{u, v}.pos) : yon.{u, v}.dir c = PUnit.{v + 1} := rfl

/-- Canonical equivalence `yon.evalObj X ≃ X` identifying evaluation of $y$ with `X`. -/
@[expose, pp_with_univ]
def evalObjYonEquiv (X : Type w) : yon.{u, v}.evalObj X ≃ X where
  toFun x := x.2 PUnit.unit
  invFun x := ⟨PUnit.unit, fun _ ↦ x⟩
  left_inv := fun ⟨⟨⟩, _⟩ ↦ Sigma.ext rfl (heq_of_eq (funext fun ⟨⟩ ↦ rfl))
  right_inv _ := rfl

@[simp, grind =] lemma evalObjYonEquiv_apply (X : Type w) (x : yon.{u, v}.evalObj X) :
    evalObjYonEquiv.{u, v, w} X x = x.2 PUnit.unit := rfl

@[simp, grind =] lemma evalObjYonEquiv_symm_apply (X : Type w) (x : X) :
    (evalObjYonEquiv.{u, v, w} X).symm x = ⟨PUnit.unit, fun _ ↦ x⟩ := rfl

/-- Constant polynomial functor $A y^0$ associated to `A : Type u`, with empty direction fibers. -/
@[expose, pp_with_univ]
def const (A : Type u) : PolynomialFunctor.{u, v} := ⟨A, fun _ ↦ PEmpty.{v + 1}⟩

@[simp, grind =] lemma const_pos (A : Type u) : (const.{u, v} A).pos = A := rfl

@[simp, grind =] lemma const_dir (A : Type u) (a : (const.{u, v} A).pos) :
    (const.{u, v} A).dir a = PEmpty.{v + 1} := rfl

/-- Canonical equivalence `(const A).evalObj X ≃ A` identifying evaluation of $A y^0$ with `A`. -/
@[expose, pp_with_univ]
def evalObjConstEquiv (A : Type u) (X : Type w) : (const.{u, v} A).evalObj X ≃ A where
  toFun x := x.1
  invFun a := ⟨a, PEmpty.elim⟩
  left_inv := fun ⟨_, _⟩ ↦ Sigma.ext rfl (heq_of_eq (funext fun e ↦ e.elim))
  right_inv _ := rfl

@[simp, grind =] lemma evalObjConstEquiv_apply
    (A : Type u) (X : Type w) (x : (const.{u, v} A).evalObj X) :
    evalObjConstEquiv.{u, v, w} A X x = x.1 := rfl

@[simp, grind =] lemma evalObjConstEquiv_symm_apply (A : Type u) (X : Type w) (a : A) :
    (evalObjConstEquiv.{u, v, w} A X).symm a = ⟨a, PEmpty.elim⟩ := rfl

/-- Linear polynomial functor $A y$ associated to `A : Type u`, with unit direction fibers. -/
@[expose, pp_with_univ]
def linear (A : Type u) : PolynomialFunctor.{u, v} := ⟨A, fun _ ↦ PUnit.{v + 1}⟩

@[simp, grind =] lemma linear_pos (A : Type u) : (linear.{u, v} A).pos = A := rfl

@[simp, grind =] lemma linear_dir (A : Type u) (a : (linear.{u, v} A).pos) :
    (linear.{u, v} A).dir a = PUnit.{v + 1} := rfl

/-- Canonical equivalence `(linear A).evalObj X ≃ A × X` for evaluation of $A y$. -/
@[expose, pp_with_univ]
def evalObjLinearEquiv (A : Type u) (X : Type w) : (linear.{u, v} A).evalObj X ≃ A × X where
  toFun x := (x.1, x.2 PUnit.unit)
  invFun p := ⟨p.1, fun _ ↦ p.2⟩
  left_inv := fun ⟨_, _⟩ ↦ Sigma.ext rfl (heq_of_eq (funext fun ⟨⟩ ↦ rfl))
  right_inv := fun ⟨_, _⟩ ↦ rfl

@[simp, grind =] lemma evalObjLinearEquiv_apply
    (A : Type u) (X : Type w) (x : (linear.{u, v} A).evalObj X) :
    evalObjLinearEquiv.{u, v, w} A X x = (x.1, x.2 PUnit.unit) := rfl

@[simp, grind =] lemma evalObjLinearEquiv_symm_apply (A : Type u) (X : Type w) (p : A × X) :
    (evalObjLinearEquiv.{u, v, w} A X).symm p = ⟨p.1, fun _ ↦ p.2⟩ := rfl

/-- Representable pure-power polynomial functor $y^S$ associated to `S : Type v`. -/
@[expose, pp_with_univ]
def repr (S : Type v) : PolynomialFunctor.{u, v} := ⟨PUnit.{u + 1}, fun _ ↦ S⟩

@[simp, grind =] lemma repr_pos (S : Type v) : (repr.{u, v} S).pos = PUnit.{u + 1} := rfl

@[simp, grind =] lemma repr_dir (S : Type v) (c : (repr.{u, v} S).pos) :
    (repr.{u, v} S).dir c = S := rfl

/-- Canonical equivalence `(repr S).evalObj X ≃ (S → X)` for evaluation of $y^S$. -/
@[expose, pp_with_univ]
def evalObjReprEquiv (S : Type v) (X : Type w) : (repr.{u, v} S).evalObj X ≃ (S → X) where
  toFun x := x.2
  invFun f := ⟨PUnit.unit, f⟩
  left_inv := fun ⟨⟨⟩, _⟩ ↦ rfl
  right_inv _ := rfl

@[simp, grind =] lemma evalObjReprEquiv_apply
    (S : Type v) (X : Type w) (x : (repr.{u, v} S).evalObj X) :
    evalObjReprEquiv.{u, v, w} S X x = x.2 := rfl

@[simp, grind =] lemma evalObjReprEquiv_symm_apply (S : Type v) (X : Type w) (f : S → X) :
    (evalObjReprEquiv.{u, v, w} S X).symm f = ⟨PUnit.unit, f⟩ := rfl

/-- Polynomial Yoneda equivalence `(repr S ⟶ Q) ≃ Q.evalObj S` identifying morphisms out of $y^S$
with elements of `Q.evalObj S`. -/
@[expose] def reprHomEquiv (S : Type v) (Q : PolynomialFunctor.{u, v}) :
    (repr.{u, v} S ⟶ Q) ≃ Q.evalObj S where
  toFun φ := ⟨φ.onPos PUnit.unit, φ.onDir PUnit.unit⟩
  invFun x := ⟨fun _ ↦ x.1, fun _ ↦ x.2⟩
  left_inv _ := hom_ext' (fun ⟨⟩ ↦ rfl) fun ⟨⟩ _ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

@[simp, grind =] lemma reprHomEquiv_apply
    (S : Type v) (Q : PolynomialFunctor.{u, v}) (φ : repr.{u, v} S ⟶ Q) :
    reprHomEquiv S Q φ = ⟨φ.onPos PUnit.unit, φ.onDir PUnit.unit⟩ := rfl

@[simp, grind =] lemma reprHomEquiv_symm_onPos
    (S : Type v) (Q : PolynomialFunctor.{u, v}) (x : Q.evalObj S) (u₀ : (repr.{u, v} S).pos) :
    ((reprHomEquiv S Q).symm x).onPos u₀ = x.1 := rfl

@[simp, grind =] lemma reprHomEquiv_symm_onDir
    (S : Type v) (Q : PolynomialFunctor.{u, v}) (x : Q.evalObj S)
    (u₀ : (repr.{u, v} S).pos) (d : Q.dir x.1) :
    ((reprHomEquiv S Q).symm x).onDir u₀ d = x.2 d := rfl

/-! ### Terminal Object and Categorical Binary / Finite Products -/

/-- Terminal polynomial functor $1 = y^0$, with a single position and empty direction fiber. -/
@[expose, pp_with_univ]
def term : PolynomialFunctor.{u, v} := ⟨PUnit.{u + 1}, fun _ ↦ PEmpty.{v + 1}⟩

@[simp, grind =] lemma term_pos : term.{u, v}.pos = PUnit.{u + 1} := rfl

@[simp, grind =] lemma term_dir (c : term.{u, v}.pos) : term.{u, v}.dir c = PEmpty.{v + 1} := rfl

/-- `PolynomialFunctor.{u, v}` is inhabited by the terminal polynomial `term`. -/
instance instInhabited : Inhabited PolynomialFunctor.{u, v} := ⟨term⟩

/-- Canonical morphism `P ⟶ term` from any polynomial functor `P` to `term`. -/
@[expose] def toTerm (P : PolynomialFunctor.{u, v}) : P ⟶ term.{u, v} :=
  ⟨fun _ ↦ PUnit.unit, fun _ ↦ PEmpty.elim⟩

@[simp, grind =] lemma toTerm_onPos (P : PolynomialFunctor.{u, v}) (c : P.pos) :
    (toTerm P).onPos c = PUnit.unit := rfl

/-- Every polynomial functor admits a unique morphism to `term`. -/
instance instUniqueToTerm (P : PolynomialFunctor.{u, v}) : Unique (P ⟶ term.{u, v}) where
  default := toTerm P
  uniq _ := hom_ext' (fun _ ↦ PUnit.ext _ _) fun _ d ↦ d.elim

/-- `term` is a terminal object in `PolynomialFunctor.{u, v}`. -/
@[expose] def isTerminalTerm : IsTerminal term.{u, v} := IsTerminal.ofUnique term.{u, v}

/-- `PolynomialFunctor.{u, v}` has a terminal object. -/
instance instHasTerminal : HasTerminal PolynomialFunctor.{u, v} :=
  IsTerminal.hasTerminal isTerminalTerm

/-- Explicit categorical product `prod P Q` ($P \times Q$) of two polynomial functors, multiplying
positions `(P.pos × Q.pos)` and summing fiberwise directions `P.dir c.1 ⊕ Q.dir c.2`. -/
@[expose] def prod (P Q : PolynomialFunctor.{u, v}) : PolynomialFunctor.{u, v} :=
  ⟨P.pos × Q.pos, fun c ↦ P.dir c.1 ⊕ Q.dir c.2⟩

@[simp, grind =] lemma prod_pos (P Q : PolynomialFunctor.{u, v}) :
    (prod P Q).pos = (P.pos × Q.pos) := rfl

@[simp, grind =] lemma prod_dir (P Q : PolynomialFunctor.{u, v}) (c : (prod P Q).pos) :
    (prod P Q).dir c = (P.dir c.1 ⊕ Q.dir c.2) := rfl

/-- First projection morphism `prod P Q ⟶ P`. -/
@[expose] def prodFst (P Q : PolynomialFunctor.{u, v}) : prod P Q ⟶ P :=
  ⟨_root_.Prod.fst, fun _ ↦ Sum.inl⟩

@[simp, grind =] lemma prodFst_onPos (P Q : PolynomialFunctor.{u, v}) (c : (prod P Q).pos) :
    (prodFst P Q).onPos c = c.1 := rfl

@[simp, grind =] lemma prodFst_onDir
    (P Q : PolynomialFunctor.{u, v}) (c : (prod P Q).pos) (d : P.dir c.1) :
    (prodFst P Q).onDir c d = Sum.inl d := rfl

/-- Second projection morphism `prod P Q ⟶ Q`. -/
@[expose] def prodSnd (P Q : PolynomialFunctor.{u, v}) : prod P Q ⟶ Q :=
  ⟨_root_.Prod.snd, fun _ ↦ Sum.inr⟩

@[simp, grind =] lemma prodSnd_onPos (P Q : PolynomialFunctor.{u, v}) (c : (prod P Q).pos) :
    (prodSnd P Q).onPos c = c.2 := rfl

@[simp, grind =] lemma prodSnd_onDir
    (P Q : PolynomialFunctor.{u, v}) (c : (prod P Q).pos) (d : Q.dir c.2) :
    (prodSnd P Q).onDir c d = Sum.inr d := rfl

/-- Universal pairing morphism `R ⟶ prod P Q` of `f : R ⟶ P` and `g : R ⟶ Q`. -/
@[expose] def prodLift {R P Q : PolynomialFunctor.{u, v}} (f : R ⟶ P) (g : R ⟶ Q) :
    R ⟶ prod P Q :=
  ⟨fun r ↦ (f.onPos r, g.onPos r), fun r ↦ Sum.elim (f.onDir r) (g.onDir r)⟩

@[simp, grind =] lemma prodLift_onPos
    {R P Q : PolynomialFunctor.{u, v}} (f : R ⟶ P) (g : R ⟶ Q) (r : R.pos) :
    (prodLift f g).onPos r = (f.onPos r, g.onPos r) := rfl

@[simp, grind =] lemma prodLift_onDir_inl {R P Q : PolynomialFunctor.{u, v}}
    (f : R ⟶ P) (g : R ⟶ Q) (r : R.pos) (d : P.dir (f.onPos r)) :
    (prodLift f g).onDir r (Sum.inl d) = f.onDir r d := rfl

@[simp, grind =] lemma prodLift_onDir_inr {R P Q : PolynomialFunctor.{u, v}}
    (f : R ⟶ P) (g : R ⟶ Q) (r : R.pos) (d : Q.dir (g.onPos r)) :
    (prodLift f g).onDir r (Sum.inr d) = g.onDir r d := rfl

@[simp, reassoc, grind =] lemma prodLift_fst
    {R P Q : PolynomialFunctor.{u, v}} (f : R ⟶ P) (g : R ⟶ Q) :
    prodLift f g ≫ prodFst P Q = f := hom_ext rfl HEq.rfl

@[simp, reassoc, grind =] lemma prodLift_snd
    {R P Q : PolynomialFunctor.{u, v}} (f : R ⟶ P) (g : R ⟶ Q) :
    prodLift f g ≫ prodSnd P Q = g := hom_ext rfl HEq.rfl

/-- Two morphisms into `prod P Q` are equal when their compositions with both projections agree. -/
lemma hom_ext_prod {R P Q : PolynomialFunctor.{u, v}} {h₁ h₂ : R ⟶ prod P Q}
    (hfst : h₁ ≫ prodFst P Q = h₂ ≫ prodFst P Q)
    (hsnd : h₁ ≫ prodSnd P Q = h₂ ≫ prodSnd P Q) : h₁ = h₂ := by
  obtain ⟨p₁, d₁⟩ := h₁; obtain ⟨p₂, d₂⟩ := h₂
  have hp : p₁ = p₂ := funext fun r ↦ _root_.Prod.ext
    (congrArg (fun φ ↦ φ.onPos r) hfst) (congrArg (fun φ ↦ φ.onPos r) hsnd)
  subst hp
  refine hom_ext rfl (heq_of_eq (funext fun r ↦ funext fun s ↦ ?_))
  cases s with
  | inl dp => exact onDir_eq_of_eq hfst r dp
  | inr dq => exact onDir_eq_of_eq hsnd r dq

/-- Explicit binary product cone `BinaryFan P Q` with apex `prod P Q`. -/
@[expose] def prodCone (P Q : PolynomialFunctor.{u, v}) : BinaryFan P Q :=
  BinaryFan.mk (prodFst P Q) (prodSnd P Q)

@[simp, grind =] lemma prodCone_pt (P Q : PolynomialFunctor.{u, v}) :
    (prodCone P Q).pt = prod P Q := rfl

@[simp, grind =] lemma prodCone_fst (P Q : PolynomialFunctor.{u, v}) :
    (prodCone P Q).fst = prodFst P Q := rfl

@[simp, grind =] lemma prodCone_snd (P Q : PolynomialFunctor.{u, v}) :
    (prodCone P Q).snd = prodSnd P Q := rfl

/-- `prodCone P Q` is a limit cone in `PolynomialFunctor.{u, v}`. -/
@[expose] def prodIsLimit (P Q : PolynomialFunctor.{u, v}) : IsLimit (prodCone P Q) :=
  BinaryFan.IsLimit.mk (prodCone P Q) (fun f g ↦ prodLift f g)
    (fun f g ↦ prodLift_fst f g) (fun f g ↦ prodLift_snd f g)
    fun f g _ hm₁ hm₂ ↦ hom_ext_prod
      (hm₁.trans (prodLift_fst f g).symm) (hm₂.trans (prodLift_snd f g).symm)

/-- `PolynomialFunctor.{u, v}` has all binary products. -/
instance instHasBinaryProducts : HasBinaryProducts PolynomialFunctor.{u, v} :=
  have : ∀ P Q : PolynomialFunctor.{u, v}, HasBinaryProduct P Q := fun P Q ↦
    HasLimit.mk ⟨prodCone P Q, prodIsLimit P Q⟩
  hasBinaryProducts_of_hasLimit_pair PolynomialFunctor.{u, v}

/-- `PolynomialFunctor.{u, v}` has all finite products. -/
instance instHasFiniteProducts : HasFiniteProducts PolynomialFunctor.{u, v} :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- Canonical isomorphism `Limits.prod P Q ≅ prod P Q` between the categorical binary product and
the explicit polynomial product `prod P Q`. -/
@[expose] noncomputable def prodIso (P Q : PolynomialFunctor.{u, v}) :
    Limits.prod P Q ≅ prod P Q :=
  limit.isoLimitCone ⟨prodCone P Q, prodIsLimit P Q⟩

@[simp, reassoc, grind =] lemma prodIso_hom_fst (P Q : PolynomialFunctor.{u, v}) :
    (prodIso P Q).hom ≫ prodFst P Q = Limits.prod.fst :=
  limit.isoLimitCone_hom_π ⟨prodCone P Q, prodIsLimit P Q⟩ ⟨WalkingPair.left⟩

@[simp, reassoc, grind =] lemma prodIso_hom_snd (P Q : PolynomialFunctor.{u, v}) :
    (prodIso P Q).hom ≫ prodSnd P Q = Limits.prod.snd :=
  limit.isoLimitCone_hom_π ⟨prodCone P Q, prodIsLimit P Q⟩ ⟨WalkingPair.right⟩

@[simp, reassoc, grind =] lemma prodIso_inv_fst (P Q : PolynomialFunctor.{u, v}) :
    (prodIso P Q).inv ≫ Limits.prod.fst = prodFst P Q :=
  limit.isoLimitCone_inv_π ⟨prodCone P Q, prodIsLimit P Q⟩ ⟨WalkingPair.left⟩

@[simp, reassoc, grind =] lemma prodIso_inv_snd (P Q : PolynomialFunctor.{u, v}) :
    (prodIso P Q).inv ≫ Limits.prod.snd = prodSnd P Q :=
  limit.isoLimitCone_inv_π ⟨prodCone P Q, prodIsLimit P Q⟩ ⟨WalkingPair.right⟩

/-- Evaluation of `prod P Q` at `X` is canonically equivalent to `P.evalObj X × Q.evalObj X`. -/
@[expose] def evalObjProdEquiv (P Q : PolynomialFunctor.{u, v}) (X : Type w) :
    (prod P Q).evalObj X ≃ P.evalObj X × Q.evalObj X where
  toFun x := (⟨x.1.1, fun dp ↦ x.2 (Sum.inl dp)⟩, ⟨x.1.2, fun dq ↦ x.2 (Sum.inr dq)⟩)
  invFun y := ⟨(y.1.1, y.2.1), Sum.elim y.1.2 y.2.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Sigma.ext rfl (heq_of_eq (funext fun s ↦ by cases s <;> rfl))
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

@[simp, grind =] lemma evalObjProdEquiv_apply
    (P Q : PolynomialFunctor.{u, v}) (X : Type w) (x : (prod P Q).evalObj X) :
    evalObjProdEquiv P Q X x =
      (⟨x.1.1, fun dp ↦ x.2 (Sum.inl dp)⟩, ⟨x.1.2, fun dq ↦ x.2 (Sum.inr dq)⟩) := rfl

@[simp, grind =] lemma evalObjProdEquiv_symm_apply
    (P Q : PolynomialFunctor.{u, v}) (X : Type w) (y : P.evalObj X × Q.evalObj X) :
    (evalObjProdEquiv P Q X).symm y = ⟨(y.1.1, y.2.1), Sum.elim y.1.2 y.2.2⟩ := rfl

/-! ### Initial Object and Categorical Binary / Finite Coproducts -/

/-- Initial polynomial functor $0$, with empty position type. -/
@[expose, pp_with_univ]
def init : PolynomialFunctor.{u, v} := ⟨PEmpty.{u + 1}, fun _ ↦ PEmpty.{v + 1}⟩

@[simp, grind =] lemma init_pos : init.{u, v}.pos = PEmpty.{u + 1} := rfl

@[simp, grind =] lemma init_dir (c : init.{u, v}.pos) : init.{u, v}.dir c = PEmpty.{v + 1} := rfl

/-- Canonical morphism `init ⟶ P` from `init` to any polynomial functor `P`. -/
@[expose] def fromInit (P : PolynomialFunctor.{u, v}) : init.{u, v} ⟶ P :=
  ⟨PEmpty.elim, fun c ↦ c.elim⟩

/-- `init` admits a unique morphism to every polynomial functor `P`. -/
instance instUniqueFromInit (P : PolynomialFunctor.{u, v}) :
    Unique (init.{u, v} ⟶ P) where
  default := fromInit P
  uniq _ := hom_ext' (fun c ↦ c.elim) fun c ↦ c.elim

/-- `init` is an initial object in `PolynomialFunctor.{u, v}`. -/
@[expose] def isInitialInit : IsInitial init.{u, v} := IsInitial.ofUnique init.{u, v}

/-- `PolynomialFunctor.{u, v}` has an initial object. -/
instance instHasInitial : HasInitial PolynomialFunctor.{u, v} :=
  IsInitial.hasInitial isInitialInit

/-- Explicit categorical coproduct `coprod P Q` ($P + Q$) of two polynomial functors, summing
positions `P.pos ⊕ Q.pos` and dispatching direction fibers via `Sum.elim P.dir Q.dir`. -/
@[expose] def coprod (P Q : PolynomialFunctor.{u, v}) : PolynomialFunctor.{u, v} :=
  ⟨P.pos ⊕ Q.pos, Sum.elim P.dir Q.dir⟩

@[simp, grind =] lemma coprod_pos (P Q : PolynomialFunctor.{u, v}) :
    (coprod P Q).pos = (P.pos ⊕ Q.pos) := rfl

@[simp, grind =] lemma coprod_dir_inl (P Q : PolynomialFunctor.{u, v}) (p : P.pos) :
    (coprod P Q).dir (Sum.inl p) = P.dir p := rfl

@[simp, grind =] lemma coprod_dir_inr (P Q : PolynomialFunctor.{u, v}) (q : Q.pos) :
    (coprod P Q).dir (Sum.inr q) = Q.dir q := rfl

/-- Left coproduct injection `P ⟶ coprod P Q`. -/
@[expose] def coprodInl (P Q : PolynomialFunctor.{u, v}) : P ⟶ coprod P Q := ⟨Sum.inl, fun _ d ↦ d⟩

@[simp, grind =] lemma coprodInl_onPos (P Q : PolynomialFunctor.{u, v}) (p : P.pos) :
    (coprodInl P Q).onPos p = Sum.inl p := rfl

@[simp, grind =] lemma coprodInl_onDir (P Q : PolynomialFunctor.{u, v}) (p : P.pos) (d : P.dir p) :
    (coprodInl P Q).onDir p d = d := rfl

/-- Right coproduct injection `Q ⟶ coprod P Q`. -/
@[expose] def coprodInr (P Q : PolynomialFunctor.{u, v}) : Q ⟶ coprod P Q := ⟨Sum.inr, fun _ d ↦ d⟩

@[simp, grind =] lemma coprodInr_onPos (P Q : PolynomialFunctor.{u, v}) (q : Q.pos) :
    (coprodInr P Q).onPos q = Sum.inr q := rfl

@[simp, grind =] lemma coprodInr_onDir (P Q : PolynomialFunctor.{u, v}) (q : Q.pos) (d : Q.dir q) :
    (coprodInr P Q).onDir q d = d := rfl

/-- Universal copairing morphism `coprod P Q ⟶ R` of `f : P ⟶ R` and `g : Q ⟶ R`. -/
@[expose] def coprodDesc {P Q R : PolynomialFunctor.{u, v}} (f : P ⟶ R) (g : Q ⟶ R) :
    coprod P Q ⟶ R where
  onPos := Sum.elim f.onPos g.onPos
  onDir
    | Sum.inl p, d => f.onDir p d
    | Sum.inr q, d => g.onDir q d

@[simp, grind =] lemma coprodDesc_onPos_inl
    {P Q R : PolynomialFunctor.{u, v}} (f : P ⟶ R) (g : Q ⟶ R) (p : P.pos) :
    (coprodDesc f g).onPos (Sum.inl p) = f.onPos p := rfl

@[simp, grind =] lemma coprodDesc_onPos_inr
    {P Q R : PolynomialFunctor.{u, v}} (f : P ⟶ R) (g : Q ⟶ R) (q : Q.pos) :
    (coprodDesc f g).onPos (Sum.inr q) = g.onPos q := rfl

@[simp, grind =] lemma coprodDesc_onDir_inl {P Q R : PolynomialFunctor.{u, v}}
    (f : P ⟶ R) (g : Q ⟶ R) (p : P.pos) (d : R.dir (f.onPos p)) :
    (coprodDesc f g).onDir (Sum.inl p) d = f.onDir p d := rfl

@[simp, grind =] lemma coprodDesc_onDir_inr {P Q R : PolynomialFunctor.{u, v}}
    (f : P ⟶ R) (g : Q ⟶ R) (q : Q.pos) (d : R.dir (g.onPos q)) :
    (coprodDesc f g).onDir (Sum.inr q) d = g.onDir q d := rfl

@[simp, reassoc, grind =] lemma inl_coprodDesc
    {P Q R : PolynomialFunctor.{u, v}} (f : P ⟶ R) (g : Q ⟶ R) :
    coprodInl P Q ≫ coprodDesc f g = f := hom_ext rfl HEq.rfl

@[simp, reassoc, grind =] lemma inr_coprodDesc
    {P Q R : PolynomialFunctor.{u, v}} (f : P ⟶ R) (g : Q ⟶ R) :
    coprodInr P Q ≫ coprodDesc f g = g := hom_ext rfl HEq.rfl

/-- Two morphisms out of `coprod P Q` are equal when their precompositions with both injections
agree. -/
lemma hom_ext_coprod {P Q R : PolynomialFunctor.{u, v}} {h₁ h₂ : coprod P Q ⟶ R}
    (hinl : coprodInl P Q ≫ h₁ = coprodInl P Q ≫ h₂)
    (hinr : coprodInr P Q ≫ h₁ = coprodInr P Q ≫ h₂) : h₁ = h₂ := by
  obtain ⟨p₁, d₁⟩ := h₁; obtain ⟨p₂, d₂⟩ := h₂
  have hp : p₁ = p₂ := funext fun s ↦ by
    cases s with
    | inl p => exact congrArg (fun φ ↦ φ.onPos p) hinl
    | inr q => exact congrArg (fun φ ↦ φ.onPos q) hinr
  subst hp
  refine hom_ext rfl (heq_of_eq (funext fun s ↦ funext fun d ↦ ?_))
  cases s with
  | inl p => exact onDir_eq_of_eq hinl p d
  | inr q => exact onDir_eq_of_eq hinr q d

/-- Explicit binary coproduct cocone `BinaryCofan P Q` with nadir `coprod P Q`. -/
@[expose] def coprodCocone (P Q : PolynomialFunctor.{u, v}) : BinaryCofan P Q :=
  BinaryCofan.mk (coprodInl P Q) (coprodInr P Q)

@[simp, grind =] lemma coprodCocone_pt (P Q : PolynomialFunctor.{u, v}) :
    (coprodCocone P Q).pt = coprod P Q := rfl

@[simp, grind =] lemma coprodCocone_inl (P Q : PolynomialFunctor.{u, v}) :
    (coprodCocone P Q).inl = coprodInl P Q := rfl

@[simp, grind =] lemma coprodCocone_inr (P Q : PolynomialFunctor.{u, v}) :
    (coprodCocone P Q).inr = coprodInr P Q := rfl

/-- `coprodCocone P Q` is a colimit cocone in `PolynomialFunctor.{u, v}`. -/
@[expose] def coprodIsColimit (P Q : PolynomialFunctor.{u, v}) : IsColimit (coprodCocone P Q) :=
  BinaryCofan.IsColimit.mk (coprodCocone P Q) (fun f g ↦ coprodDesc f g)
    (fun f g ↦ inl_coprodDesc f g) (fun f g ↦ inr_coprodDesc f g)
    fun f g _ hm₁ hm₂ ↦ hom_ext_coprod
      (hm₁.trans (inl_coprodDesc f g).symm) (hm₂.trans (inr_coprodDesc f g).symm)

/-- `PolynomialFunctor.{u, v}` has all binary coproducts. -/
instance instHasBinaryCoproducts : HasBinaryCoproducts PolynomialFunctor.{u, v} :=
  have : ∀ P Q : PolynomialFunctor.{u, v}, HasBinaryCoproduct P Q := fun P Q ↦
    HasColimit.mk ⟨coprodCocone P Q, coprodIsColimit P Q⟩
  hasBinaryCoproducts_of_hasColimit_pair PolynomialFunctor.{u, v}

/-- `PolynomialFunctor.{u, v}` has all finite coproducts. -/
instance instHasFiniteCoproducts : HasFiniteCoproducts PolynomialFunctor.{u, v} :=
  hasFiniteCoproducts_of_has_binary_and_initial

/-- Canonical isomorphism `Limits.coprod P Q ≅ coprod P Q` between the categorical binary coproduct
and the explicit polynomial coproduct `coprod P Q`. -/
@[expose] noncomputable def coprodIso (P Q : PolynomialFunctor.{u, v}) :
    Limits.coprod P Q ≅ coprod P Q :=
  colimit.isoColimitCocone ⟨coprodCocone P Q, coprodIsColimit P Q⟩

@[simp, reassoc, grind =] lemma inl_coprodIso_hom (P Q : PolynomialFunctor.{u, v}) :
    Limits.coprod.inl ≫ (coprodIso P Q).hom = coprodInl P Q :=
  colimit.isoColimitCocone_ι_hom ⟨coprodCocone P Q, coprodIsColimit P Q⟩ ⟨WalkingPair.left⟩

@[simp, reassoc, grind =] lemma inr_coprodIso_hom (P Q : PolynomialFunctor.{u, v}) :
    Limits.coprod.inr ≫ (coprodIso P Q).hom = coprodInr P Q :=
  colimit.isoColimitCocone_ι_hom ⟨coprodCocone P Q, coprodIsColimit P Q⟩ ⟨WalkingPair.right⟩

@[simp, reassoc, grind =] lemma inl_coprodIso_inv (P Q : PolynomialFunctor.{u, v}) :
    coprodInl P Q ≫ (coprodIso P Q).inv = Limits.coprod.inl :=
  colimit.isoColimitCocone_ι_inv ⟨coprodCocone P Q, coprodIsColimit P Q⟩ ⟨WalkingPair.left⟩

@[simp, reassoc, grind =] lemma inr_coprodIso_inv (P Q : PolynomialFunctor.{u, v}) :
    coprodInr P Q ≫ (coprodIso P Q).inv = Limits.coprod.inr :=
  colimit.isoColimitCocone_ι_inv ⟨coprodCocone P Q, coprodIsColimit P Q⟩ ⟨WalkingPair.right⟩

/-- Evaluation of `coprod P Q` at `X` is canonically equivalent to `P.evalObj X ⊕ Q.evalObj X`. -/
@[expose] def evalObjCoprodEquiv (P Q : PolynomialFunctor.{u, v}) (X : Type w) :
    (coprod P Q).evalObj X ≃ P.evalObj X ⊕ Q.evalObj X where
  toFun | ⟨Sum.inl p, f⟩ => Sum.inl ⟨p, f⟩ | ⟨Sum.inr q, g⟩ => Sum.inr ⟨q, g⟩
  invFun | Sum.inl ⟨p, f⟩ => ⟨Sum.inl p, f⟩ | Sum.inr ⟨q, g⟩ => ⟨Sum.inr q, g⟩
  left_inv | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, _⟩ => rfl
  right_inv | Sum.inl ⟨_, _⟩ => rfl | Sum.inr ⟨_, _⟩ => rfl

@[simp, grind =] lemma evalObjCoprodEquiv_apply_inl
    (P Q : PolynomialFunctor.{u, v}) (X : Type w) (p : P.pos) (f : P.dir p → X) :
    evalObjCoprodEquiv P Q X ⟨Sum.inl p, f⟩ = Sum.inl ⟨p, f⟩ := rfl

@[simp, grind =] lemma evalObjCoprodEquiv_apply_inr
    (P Q : PolynomialFunctor.{u, v}) (X : Type w) (q : Q.pos) (g : Q.dir q → X) :
    evalObjCoprodEquiv P Q X ⟨Sum.inr q, g⟩ = Sum.inr ⟨q, g⟩ := rfl

@[simp, grind =] lemma evalObjCoprodEquiv_symm_apply_inl
    (P Q : PolynomialFunctor.{u, v}) (X : Type w) (x : P.evalObj X) :
    (evalObjCoprodEquiv P Q X).symm (Sum.inl x) = ⟨Sum.inl x.1, x.2⟩ := rfl

@[simp, grind =] lemma evalObjCoprodEquiv_symm_apply_inr
    (P Q : PolynomialFunctor.{u, v}) (X : Type w) (y : Q.evalObj X) :
    (evalObjCoprodEquiv P Q X).symm (Sum.inr y) = ⟨Sum.inr y.1, y.2⟩ := rfl

/-! ### Non-Trivial Positive and Negative Witnesses on `Type 0` -/

/-- Canonical equivalence `Bool ≃ PUnit ⊕ PUnit` (`false ↦ inl ()`, `true ↦ inr ()`). -/
@[expose] def boolEquivSumUnit : Bool ≃ PUnit.{1} ⊕ PUnit.{1} where
  toFun b := cond b (Sum.inr PUnit.unit) (Sum.inl PUnit.unit)
  invFun | Sum.inl _ => false | Sum.inr _ => true
  left_inv b := by cases b <;> rfl
  right_inv | Sum.inl ⟨⟩ => rfl | Sum.inr ⟨⟩ => rfl

/-- Positive isomorphism $2 y \cong y + y$ in `PolynomialFunctor.{0, 0}` identifying `linear Bool`
with `coprod yon yon`. -/
@[expose] def linearBoolIsoCoprodYonYon : linear.{0, 0} Bool ≅ coprod yon.{0, 0} yon.{0, 0} :=
  isoMk boolEquivSumUnit fun b ↦ by cases b <;> exact Equiv.refl PUnit

/-- Positive isomorphism $y^2 \cong y \times y$ in `PolynomialFunctor.{0, 0}` identifying
`repr Bool` with `prod yon yon`. -/
@[expose] def reprBoolIsoProdYonYon : repr.{0, 0} Bool ≅ prod yon.{0, 0} yon.{0, 0} :=
  isoMk ⟨fun _ ↦ (PUnit.unit, PUnit.unit), fun _ ↦ PUnit.unit,
    fun ⟨⟩ ↦ rfl, fun ⟨⟨⟩, ⟨⟩⟩ ↦ rfl⟩ fun _ ↦ boolEquivSumUnit.symm

/-- Non-trivial hom-set witness on `PolynomialFunctor.{0, 0}`: `repr Bool ⟶ yon` contains distinct
coordinate projections (`false` and `true`). -/
instance instNontrivialHomReprBoolYon : Nontrivial (repr.{0, 0} Bool ⟶ yon.{0, 0}) where
  exists_pair_ne :=
    ⟨⟨fun _ ↦ PUnit.unit, fun _ _ ↦ false⟩, ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ true⟩,
     fun h ↦ Bool.false_ne_true (congrArg (fun φ ↦ φ.onDir PUnit.unit PUnit.unit) h)⟩

/-- Negative separation witness $2 y \not\cong y^2$: `linear Bool` and `repr Bool` are not
isomorphic in `PolynomialFunctor.{0, 0}` because `Bool` and `PUnit` have different cardinalities on
positions. -/
theorem not_nonempty_iso_linear_bool_repr_bool :
    ¬ Nonempty (linear.{0, 0} Bool ≅ repr.{0, 0} Bool) := by
  rintro ⟨e⟩
  exact Bool.false_ne_true ((posEquivOfIso e).injective (PUnit.ext _ _))

/-- Negative separation witness $y \not\cong 1$: `yon` and `term` share unit position types but are
not isomorphic in `PolynomialFunctor.{0, 0}` because their direction fibers `PUnit` and `PEmpty`
are not equivalent. -/
theorem not_nonempty_iso_yon_term :
    ¬ Nonempty (yon.{0, 0} ≅ term.{0, 0}) := by
  rintro ⟨e⟩
  exact ((dirEquivOfIso e PUnit.unit).symm PUnit.unit).elim

/-- Directional obstruction $\mathrm{Hom}(1, y) = \emptyset$: there is no morphism `term ⟶ yon` in
`PolynomialFunctor.{0, 0}` because contravariant direction maps would send `PUnit` into `PEmpty`. -/
theorem isEmpty_hom_term_yon : IsEmpty (term.{0, 0} ⟶ yon.{0, 0}) :=
  ⟨fun φ ↦ (φ.onDir PUnit.unit PUnit.unit).elim⟩

end PolynomialFunctor

end PaperLib.CategoryTheory
