module

public import PaperLib.Order.BooleanAlgebra.Prealgebra
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Category.Preord

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Strict Boolean Triposes

This module develops **strict Boolean triposes** (`CategoryTheory.StrictBooleanTripos`) over the
category `Type u` of sets, following Frey's strictified classical tripos axioms. A strict Boolean
tripos assigns a Boolean prealgebra `P.fiber I` to each type `I : Type u`, a strict Boolean
prealgebra homomorphism `P.reindex f` to each morphism `f : I ⟶ J` with strict functoriality
(`P.reindex (𝟙 I) = id` and `P.reindex (f ≫ g) = P.reindex f ∘ P.reindex g`), left and right
quantifier adjoints `P.existsQuant f ⊣ P.reindex f ⊣ P.forallQuant f` satisfying strict universal
Beck–Chevalley along pullback squares, and a generic predicate `P.genericPred : P.fiber P.propObj`
classifying every predicate uniquely on the nose.

Because the fibers are Boolean prealgebras rather than Boolean algebras, quantifier functoriality
and existential Beck–Chevalley hold up to the antisymmetrization order equivalence
`AntisymmRel (· ≤ ·)`, and we separate the theory from partial-order hyperdoctrines via an
explicit nontrivial, non-antisymmetric model on `I → Bool × Fin 2` alongside the classical power-set
model.

## Main declarations

- `CategoryTheory.StrictBooleanTripos`: strict Boolean triposes over `Type u` with fibers in
  `Type v`.
- `CategoryTheory.StrictBooleanTripos.toFunctor`,
  `CategoryTheory.StrictBooleanTripos.toFunctor_obj`,
  `CategoryTheory.StrictBooleanTripos.toFunctor_map_apply`: contravariant functor
  `(Type u)ᵒᵖ ⥤ Preord.{v}` and Boolean prealgebra preservation laws (`reindex_bot`, `reindex_top`,
  `reindex_inf`, `reindex_sup`, `reindex_compl`, `reindex_id`, `reindex_comp`).
- `CategoryTheory.StrictBooleanTripos.existsQuant_le_iff`,
  `CategoryTheory.StrictBooleanTripos.le_forallQuant_iff`,
  `CategoryTheory.StrictBooleanTripos.existsQuant_id_antisymm`,
  `CategoryTheory.StrictBooleanTripos.existsQuant_comp_antisymm`,
  `CategoryTheory.StrictBooleanTripos.forallQuant_id_antisymm`,
  `CategoryTheory.StrictBooleanTripos.forallQuant_comp_antisymm`,
  `CategoryTheory.StrictBooleanTripos.existsQuant_reindex_le_reindex_existsQuant`,
  `CategoryTheory.StrictBooleanTripos.reindex_forallQuant_le_forallQuant_reindex`,
  `CategoryTheory.StrictBooleanTripos.beckChevalley_exists_antisymm`: quantifier Galois calculus,
  functoriality up to `AntisymmRel (· ≤ ·)`, Frobenius and residuation up to order equivalence,
  and mate duality from `beckChevalley_forall`.
- `CategoryTheory.StrictBooleanTripos.classifierMap`,
  `CategoryTheory.StrictBooleanTripos.reindex_classifierMap`,
  `CategoryTheory.StrictBooleanTripos.classifierMap_unique`: unique classifying maps into
  `P.propObj`.
- `CategoryTheory.StrictBooleanTripos.powerSetTripos`,
  `CategoryTheory.StrictBooleanTripos.boolProdFin2Tripos`,
  `CategoryTheory.StrictBooleanTripos.boolProdFin2Tripos_exists_antisymm_ne_punit`: classical
  power-set tripos and non-antisymmetric `Bool × Fin 2` tripos separating strict Boolean triposes
  from partially ordered hyperdoctrines.

## References

* Jonas Frey, *Realizability Toposes from Specifications*, arXiv:1504.06565 (2015) (source
  licensed under CC BY 3.0).
-/

public section

namespace CategoryTheory

universe u v

/-- A **strict Boolean tripos** over `Type u` assigns a Boolean prealgebra `fiber I` to each
type `I : Type u`, strict Boolean prealgebra homomorphisms `reindex f` along maps `f : I ⟶ J`
with strict identity and composition laws, existential and universal quantifiers
`existsQuant f ⊣ reindex f ⊣ forallQuant f` satisfying strict universal Beck–Chevalley on all
pullback squares in `Type u`, and a generic predicate `genericPred : fiber propObj` classifying
every predicate uniquely on the nose. -/
structure StrictBooleanTripos : Type (max (u + 1) (v + 1)) where
  /-- The fiber Boolean prealgebra of predicates over `I : Type u`. -/
  fiber : Type u → Type v
  /-- Each fiber carries a Boolean prealgebra structure. -/
  [instBooleanPrealgebra : ∀ I : Type u, Order.BooleanPrealgebra (fiber I)]
  /-- Contravariant reindexing along a map `f : I ⟶ J`, preserving all Boolean operations. -/
  reindex : ∀ {I J : Type u}, (I ⟶ J) → Order.BooleanPrealgebraHom (fiber J) (fiber I)
  /-- Reindexing along an identity map acts as the identity on the nose. -/
  reindex_id : ∀ (I : Type u) (φ : fiber I), reindex (𝟙 I) φ = φ
  /-- Reindexing is strictly contravariantly functorial on composites `f ≫ g`. -/
  reindex_comp : ∀ {I J K : Type u} (f : I ⟶ J) (g : J ⟶ K) (φ : fiber K),
    reindex (f ≫ g) φ = reindex f (reindex g φ)
  /-- Existential quantification along `f : I ⟶ J`. -/
  existsQuant : ∀ {I J : Type u}, (I ⟶ J) → (fiber I → fiber J)
  /-- Existential quantification is left Galois adjoint to reindexing. -/
  gc_exists : ∀ {I J : Type u} (f : I ⟶ J), GaloisConnection (existsQuant f) (reindex f)
  /-- Universal quantification along `f : I ⟶ J`. -/
  forallQuant : ∀ {I J : Type u}, (I ⟶ J) → (fiber I → fiber J)
  /-- Universal quantification is right Galois adjoint to reindexing. -/
  gc_forall : ∀ {I J : Type u} (f : I ⟶ J), GaloisConnection (reindex f) (forallQuant f)
  /-- Strict universal Beck–Chevalley condition along every pullback square in `Type u`. -/
  beckChevalley_forall :
    ∀ {L J K I : Type u} {p : L ⟶ J} {q : L ⟶ K} {f : J ⟶ I} {g : K ⟶ I},
      IsPullback p q f g →
        ∀ φ : fiber J, reindex g (forallQuant f φ) = forallQuant q (reindex p φ)
  /-- The truth-value classifying object `Prop`. -/
  propObj : Type u
  /-- The generic predicate over `propObj`. -/
  genericPred : fiber propObj
  /-- Every predicate over `I` is obtained uniquely by reindexing `genericPred`. -/
  generic_uniq : ∀ {I : Type u} (φ : fiber I), ∃! f : I ⟶ propObj, reindex f genericPred = φ

attribute [instance] StrictBooleanTripos.instBooleanPrealgebra
attribute [simp, grind =] StrictBooleanTripos.reindex_id StrictBooleanTripos.reindex_comp

namespace StrictBooleanTripos

/-! ### 1. Functoriality and Boolean prealgebra preservation -/

section FunctorAndReindex

variable (P : StrictBooleanTripos.{u, v})

/-- The contravariant functor `(Type u)ᵒᵖ ⥤ Preord.{v}` associated with a strict Boolean
tripos `P`. -/
@[expose] def toFunctor : (Type u)ᵒᵖ ⥤ Preord.{v} where
  obj I := Preord.of (P.fiber I.unop)
  map f := Preord.ofHom (P.reindex f.unop).toOrderHom
  map_id I := by
    ext φ
    exact P.reindex_id I.unop φ
  map_comp f g := by
    ext φ
    exact P.reindex_comp g.unop f.unop φ

/-- Object evaluation of `P.toFunctor`. -/
@[simp, grind =]
theorem toFunctor_obj (I : (Type u)ᵒᵖ) : P.toFunctor.obj I = Preord.of (P.fiber I.unop) :=
  rfl

/-- Morphism evaluation of `P.toFunctor` on an element of `P.fiber I.unop`. -/
@[simp, grind =]
theorem toFunctor_map_apply {I J : (Type u)ᵒᵖ} (f : I ⟶ J) (φ : P.fiber I.unop) :
    (Preord.Hom.hom (X := Preord.of (P.fiber I.unop)) (Y := Preord.of (P.fiber J.unop))
      (P.toFunctor.map f)) φ = P.reindex f.unop φ :=
  rfl

/-- Reindexing `P.reindex f` is monotone. -/
theorem monotone_reindex {I J : Type u} (f : I ⟶ J) : Monotone (P.reindex f) :=
  (P.reindex f).monotone

/-- Reindexing along `𝟙 I` equals `Order.BooleanPrealgebraHom.id`. -/
theorem reindex_id_hom (I : Type u) :
    P.reindex (𝟙 I) = Order.BooleanPrealgebraHom.id (P.fiber I) := by
  ext φ
  exact P.reindex_id I φ

/-- Reindexing along `f ≫ g` equals the composite `(P.reindex f).comp (P.reindex g)`. -/
theorem reindex_comp_hom {I J K : Type u} (f : I ⟶ J) (g : J ⟶ K) :
    P.reindex (f ≫ g) = (P.reindex f).comp (P.reindex g) := by
  ext φ
  exact P.reindex_comp f g φ

/-- Reindexing preserves `⊥` on the nose. -/
theorem reindex_bot {I J : Type u} (f : I ⟶ J) : P.reindex f ⊥ = ⊥ :=
  (P.reindex f).map_bot

/-- Reindexing preserves `⊤` on the nose. -/
theorem reindex_top {I J : Type u} (f : I ⟶ J) : P.reindex f ⊤ = ⊤ :=
  (P.reindex f).map_top

/-- Reindexing preserves binary meets `⊓` on the nose. -/
theorem reindex_inf {I J : Type u} (f : I ⟶ J) (φ ψ : P.fiber J) :
    P.reindex f (φ ⊓ ψ) = P.reindex f φ ⊓ P.reindex f ψ :=
  (P.reindex f).map_inf φ ψ

/-- Reindexing preserves binary joins `⊔` on the nose. -/
theorem reindex_sup {I J : Type u} (f : I ⟶ J) (φ ψ : P.fiber J) :
    P.reindex f (φ ⊔ ψ) = P.reindex f φ ⊔ P.reindex f ψ :=
  (P.reindex f).map_sup φ ψ

/-- Reindexing preserves complements `ᶜ` on the nose. -/
theorem reindex_compl {I J : Type u} (f : I ⟶ J) (φ : P.fiber J) :
    P.reindex f φᶜ = (P.reindex f φ)ᶜ :=
  (P.reindex f).map_compl φ

end FunctorAndReindex

/-! ### 2. Quantifier adjunction calculus and Beck–Chevalley mate duality -/

section Quantifiers

variable (P : StrictBooleanTripos.{u, v})

/-- Galois adjunction characterization `P.existsQuant f φ ≤ ψ ↔ φ ≤ P.reindex f ψ`. -/
@[simp, grind =]
theorem existsQuant_le_iff {I J : Type u} (f : I ⟶ J) (φ : P.fiber I) (ψ : P.fiber J) :
    P.existsQuant f φ ≤ ψ ↔ φ ≤ P.reindex f ψ :=
  P.gc_exists f φ ψ

/-- Galois adjunction characterization `ψ ≤ P.forallQuant f φ ↔ P.reindex f ψ ≤ φ`. -/
@[simp, grind =]
theorem le_forallQuant_iff {I J : Type u} (f : I ⟶ J) (ψ : P.fiber J) (φ : P.fiber I) :
    ψ ≤ P.forallQuant f φ ↔ P.reindex f ψ ≤ φ :=
  (P.gc_forall f ψ φ).symm

/-- Existential quantification `P.existsQuant f` is monotone. -/
theorem monotone_existsQuant {I J : Type u} (f : I ⟶ J) : Monotone (P.existsQuant f) :=
  (P.gc_exists f).monotone_l

/-- Universal quantification `P.forallQuant f` is monotone. -/
theorem monotone_forallQuant {I J : Type u} (f : I ⟶ J) : Monotone (P.forallQuant f) :=
  (P.gc_forall f).monotone_u

/-- Unit inequality `φ ≤ P.reindex f (P.existsQuant f φ)` of `P.existsQuant f ⊣ P.reindex f`. -/
theorem le_reindex_existsQuant {I J : Type u} (f : I ⟶ J) (φ : P.fiber I) :
    φ ≤ P.reindex f (P.existsQuant f φ) :=
  (P.gc_exists f).le_u_l φ

/-- Counit inequality `P.existsQuant f (P.reindex f ψ) ≤ ψ` of
`P.existsQuant f ⊣ P.reindex f`. -/
theorem existsQuant_reindex_le {I J : Type u} (f : I ⟶ J) (ψ : P.fiber J) :
    P.existsQuant f (P.reindex f ψ) ≤ ψ :=
  (P.gc_exists f).l_u_le ψ

/-- Counit inequality `P.reindex f (P.forallQuant f φ) ≤ φ` of
`P.reindex f ⊣ P.forallQuant f`. -/
theorem reindex_forallQuant_le {I J : Type u} (f : I ⟶ J) (φ : P.fiber I) :
    P.reindex f (P.forallQuant f φ) ≤ φ :=
  (P.gc_forall f).l_u_le φ

/-- Unit inequality `ψ ≤ P.forallQuant f (P.reindex f ψ)` of `P.reindex f ⊣ P.forallQuant f`. -/
theorem le_forallQuant_reindex {I J : Type u} (f : I ⟶ J) (ψ : P.fiber J) :
    ψ ≤ P.forallQuant f (P.reindex f ψ) :=
  (P.gc_forall f).le_u_l ψ

/-- Existential quantification along `𝟙 I` is order-equivalent to the identity. -/
theorem existsQuant_id_antisymm (I : Type u) (φ : P.fiber I) :
    AntisymmRel (· ≤ ·) (P.existsQuant (𝟙 I) φ) φ := by
  constructor <;> dsimp only
  · rw [P.existsQuant_le_iff, P.reindex_id]
  · have h := P.le_reindex_existsQuant (𝟙 I) φ
    rwa [P.reindex_id] at h

/-- Existential quantification is covariantly functorial on `f ≫ g` up to
`AntisymmRel (· ≤ ·)`. -/
theorem existsQuant_comp_antisymm {I J K : Type u} (f : I ⟶ J) (g : J ⟶ K) (φ : P.fiber I) :
    AntisymmRel (· ≤ ·) (P.existsQuant (f ≫ g) φ) (P.existsQuant g (P.existsQuant f φ)) := by
  constructor <;> dsimp only
  · rw [P.existsQuant_le_iff, P.reindex_comp, ← P.existsQuant_le_iff, ← P.existsQuant_le_iff]
  · rw [P.existsQuant_le_iff, P.existsQuant_le_iff, ← P.reindex_comp, ← P.existsQuant_le_iff]

/-- Universal quantification along `𝟙 I` is order-equivalent to the identity. -/
theorem forallQuant_id_antisymm (I : Type u) (φ : P.fiber I) :
    AntisymmRel (· ≤ ·) (P.forallQuant (𝟙 I) φ) φ := by
  constructor <;> dsimp only
  · have h := P.reindex_forallQuant_le (𝟙 I) φ
    rwa [P.reindex_id] at h
  · rw [P.le_forallQuant_iff, P.reindex_id]

/-- Universal quantification is covariantly functorial on `f ≫ g` up to
`AntisymmRel (· ≤ ·)`. -/
theorem forallQuant_comp_antisymm {I J K : Type u} (f : I ⟶ J) (g : J ⟶ K) (φ : P.fiber I) :
    AntisymmRel (· ≤ ·) (P.forallQuant (f ≫ g) φ) (P.forallQuant g (P.forallQuant f φ)) := by
  constructor <;> dsimp only
  · rw [P.le_forallQuant_iff, P.le_forallQuant_iff, ← P.reindex_comp, ← P.le_forallQuant_iff]
  · rw [P.le_forallQuant_iff, P.reindex_comp, ← P.le_forallQuant_iff, ← P.le_forallQuant_iff]

/-- Existential quantification preserves `⊥` up to `AntisymmRel (· ≤ ·)`. -/
theorem existsQuant_bot_antisymm {I J : Type u} (f : I ⟶ J) :
    AntisymmRel (· ≤ ·) (P.existsQuant f ⊥) ⊥ :=
  ⟨(P.existsQuant_le_iff f ⊥ ⊥).mpr (Order.BooleanPrealgebra.bot_le _),
   Order.BooleanPrealgebra.bot_le _⟩

/-- Existential quantification preserves binary joins `⊔` up to `AntisymmRel (· ≤ ·)`. -/
theorem existsQuant_sup_antisymm {I J : Type u} (f : I ⟶ J) (φ ψ : P.fiber I) :
    AntisymmRel (· ≤ ·) (P.existsQuant f (φ ⊔ ψ))
      (P.existsQuant f φ ⊔ P.existsQuant f ψ) := by
  refine ⟨?_, Order.BooleanPrealgebra.sup_le _ _ _
    (P.monotone_existsQuant f (Order.BooleanPrealgebra.le_sup_left φ ψ))
    (P.monotone_existsQuant f (Order.BooleanPrealgebra.le_sup_right φ ψ))⟩
  dsimp only
  rw [P.existsQuant_le_iff, P.reindex_sup]
  exact Order.BooleanPrealgebra.sup_le _ _ _
    ((P.le_reindex_existsQuant f φ).trans (Order.BooleanPrealgebra.le_sup_left _ _))
    ((P.le_reindex_existsQuant f ψ).trans (Order.BooleanPrealgebra.le_sup_right _ _))

/-- Universal quantification preserves `⊤` up to `AntisymmRel (· ≤ ·)`. -/
theorem forallQuant_top_antisymm {I J : Type u} (f : I ⟶ J) :
    AntisymmRel (· ≤ ·) (P.forallQuant f ⊤) ⊤ :=
  ⟨Order.BooleanPrealgebra.le_top _,
   (P.le_forallQuant_iff f ⊤ ⊤).mpr (Order.BooleanPrealgebra.le_top _)⟩

/-- Universal quantification preserves binary meets `⊓` up to `AntisymmRel (· ≤ ·)`. -/
theorem forallQuant_inf_antisymm {I J : Type u} (f : I ⟶ J) (φ ψ : P.fiber I) :
    AntisymmRel (· ≤ ·) (P.forallQuant f (φ ⊓ ψ))
      (P.forallQuant f φ ⊓ P.forallQuant f ψ) := by
  refine ⟨Order.BooleanPrealgebra.le_inf _ _ _
    (P.monotone_forallQuant f (Order.BooleanPrealgebra.inf_le_left φ ψ))
    (P.monotone_forallQuant f (Order.BooleanPrealgebra.inf_le_right φ ψ)), ?_⟩
  dsimp only
  rw [P.le_forallQuant_iff, P.reindex_inf]
  exact Order.BooleanPrealgebra.le_inf _ _ _
    ((Order.BooleanPrealgebra.inf_le_left _ _).trans (P.reindex_forallQuant_le f φ))
    ((Order.BooleanPrealgebra.inf_le_right _ _).trans (P.reindex_forallQuant_le f ψ))

/-- Automatic Frobenius reciprocity up to `AntisymmRel (· ≤ ·)` in any strict Boolean tripos:
`P.existsQuant f (φ ⊓ P.reindex f ψ) ≅ P.existsQuant f φ ⊓ ψ`. -/
theorem existsQuant_inf_reindex_antisymm {I J : Type u} (f : I ⟶ J)
    (φ : P.fiber I) (ψ : P.fiber J) :
    AntisymmRel (· ≤ ·) (P.existsQuant f (φ ⊓ P.reindex f ψ)) (P.existsQuant f φ ⊓ ψ) := by
  refine ⟨Order.BooleanPrealgebra.le_inf _ _ _
    (P.monotone_existsQuant f (Order.BooleanPrealgebra.inf_le_left φ (P.reindex f ψ)))
    ((P.existsQuant_le_iff f _ ψ).mpr (Order.BooleanPrealgebra.inf_le_right _ _)), ?_⟩
  dsimp only
  refine Order.BooleanPrealgebra.inf_le_iff_le_compl_sup.mpr ?_
  rw [P.existsQuant_le_iff, P.reindex_sup, P.reindex_compl,
    ← Order.BooleanPrealgebra.inf_le_iff_le_compl_sup]
  exact P.le_reindex_existsQuant f (φ ⊓ P.reindex f ψ)

/-- Universal–existential residuation up to `AntisymmRel (· ≤ ·)` in any strict Boolean tripos:
`P.forallQuant f (φᶜ ⊔ P.reindex f χ) ≅ (P.existsQuant f φ)ᶜ ⊔ χ`. -/
theorem forallQuant_compl_sup_reindex_antisymm {I J : Type u} (f : I ⟶ J)
    (φ : P.fiber I) (χ : P.fiber J) :
    AntisymmRel (· ≤ ·) (P.forallQuant f (φᶜ ⊔ P.reindex f χ))
      ((P.existsQuant f φ)ᶜ ⊔ χ) := by
  constructor <;> dsimp only
  · refine Order.BooleanPrealgebra.inf_le_iff_le_compl_sup.mp ?_
    refine (Order.BooleanPrealgebra.inf_comm_le _ _).trans ?_
    refine Order.BooleanPrealgebra.inf_le_iff_le_compl_sup.mpr ?_
    rw [P.existsQuant_le_iff, P.reindex_sup, P.reindex_compl,
      ← Order.BooleanPrealgebra.inf_le_iff_le_compl_sup]
    refine (Order.BooleanPrealgebra.inf_comm_le _ _).trans ?_
    refine Order.BooleanPrealgebra.inf_le_iff_le_compl_sup.mpr ?_
    exact P.reindex_forallQuant_le f (φᶜ ⊔ P.reindex f χ)
  · rw [P.le_forallQuant_iff, P.reindex_sup, P.reindex_compl]
    exact Order.BooleanPrealgebra.sup_le_sup_right
      (Order.BooleanPrealgebra.compl_anti (P.le_reindex_existsQuant f φ)) (P.reindex f χ)

/-- Canonical existential Beck–Chevalley lax inequality for any commutative square
`sq : CommSq p q f g` (`p ≫ f = q ≫ g`). -/
theorem existsQuant_reindex_le_reindex_existsQuant
    {L J K I : Type u} {p : L ⟶ J} {q : L ⟶ K} {f : J ⟶ I} {g : K ⟶ I}
    (sq : CommSq p q f g) (φ : P.fiber J) :
    P.existsQuant q (P.reindex p φ) ≤ P.reindex g (P.existsQuant f φ) := by
  rw [P.existsQuant_le_iff, ← P.reindex_comp, ← sq.w, P.reindex_comp]
  exact P.monotone_reindex p (P.le_reindex_existsQuant f φ)

/-- Canonical universal Beck–Chevalley lax inequality for any commutative square
`sq : CommSq p q f g` (`p ≫ f = q ≫ g`). -/
theorem reindex_forallQuant_le_forallQuant_reindex
    {L J K I : Type u} {p : L ⟶ J} {q : L ⟶ K} {f : J ⟶ I} {g : K ⟶ I}
    (sq : CommSq p q f g) (φ : P.fiber J) :
    P.reindex g (P.forallQuant f φ) ≤ P.forallQuant q (P.reindex p φ) := by
  rw [P.le_forallQuant_iff, ← P.reindex_comp, ← sq.w, P.reindex_comp]
  exact P.monotone_reindex p (P.reindex_forallQuant_le f φ)

/-- **Adjoint mate duality of Beck–Chevalley**: on any pullback square `h : IsPullback p q f g`,
existential Beck–Chevalley holds up to `AntisymmRel (· ≤ ·)` from `P.beckChevalley_forall`. -/
theorem beckChevalley_exists_antisymm
    {L J K I : Type u} {p : L ⟶ J} {q : L ⟶ K} {f : J ⟶ I} {g : K ⟶ I}
    (h : IsPullback p q f g) (φ : P.fiber J) :
    AntisymmRel (· ≤ ·)
      (P.reindex g (P.existsQuant f φ)) (P.existsQuant q (P.reindex p φ)) := by
  refine ⟨?_, P.existsQuant_reindex_le_reindex_existsQuant h.toCommSq φ⟩
  dsimp only
  rw [← P.le_forallQuant_iff, P.existsQuant_le_iff, P.beckChevalley_forall h.flip,
    P.le_forallQuant_iff, ← P.existsQuant_le_iff]

end Quantifiers

/-! ### 3. Classifying maps for the generic predicate -/

section Classifier

variable (P : StrictBooleanTripos.{u, v})

/-- The unique classifying morphism `I ⟶ P.propObj` of a predicate `φ : P.fiber I` relative to
`P.genericPred`. -/
@[expose] noncomputable def classifierMap {I : Type u} (φ : P.fiber I) : I ⟶ P.propObj :=
  Classical.choose (P.generic_uniq φ).exists

/-- Definitional unfolding of `P.classifierMap φ`. -/
theorem classifierMap_def {I : Type u} (φ : P.fiber I) :
    P.classifierMap φ = Classical.choose (P.generic_uniq φ).exists :=
  rfl

/-- Reindexing `P.genericPred` along `P.classifierMap φ` recovers `φ`. -/
@[simp, grind =]
theorem reindex_classifierMap {I : Type u} (φ : P.fiber I) :
    P.reindex (P.classifierMap φ) P.genericPred = φ :=
  Classical.choose_spec (P.generic_uniq φ).exists

/-- Uniqueness of the classifying morphism for a predicate `φ : P.fiber I`. -/
theorem classifierMap_unique {I : Type u} {φ : P.fiber I} {f : I ⟶ P.propObj}
    (hf : P.reindex f P.genericPred = φ) : f = P.classifierMap φ :=
  (P.generic_uniq φ).unique hf (P.reindex_classifierMap φ)

/-- Equivalence characterizing `P.classifierMap φ = f`. -/
theorem classifierMap_eq_iff {I : Type u} {φ : P.fiber I} {f : I ⟶ P.propObj} :
    P.classifierMap φ = f ↔ P.reindex f P.genericPred = φ :=
  ⟨fun h ↦ h ▸ P.reindex_classifierMap φ, fun h ↦ (P.classifierMap_unique h).symm⟩

/-- Naturality of `classifierMap`: classifying `P.reindex f φ` equals `f ≫ P.classifierMap φ`. -/
theorem classifierMap_comp {I J : Type u} (f : I ⟶ J) (φ : P.fiber J) :
    P.classifierMap (P.reindex f φ) = f ≫ P.classifierMap φ := by
  symm
  apply P.classifierMap_unique
  rw [P.reindex_comp, P.reindex_classifierMap]

/-- The classifying map of `P.genericPred` itself is `𝟙 P.propObj`. -/
@[simp, grind =]
theorem classifierMap_genericPred : P.classifierMap P.genericPred = 𝟙 P.propObj := by
  symm
  exact P.classifierMap_unique (P.reindex_id P.propObj P.genericPred)

end Classifier

/-! ### 4. Concrete models and non-antisymmetric separation witness -/

section ConcreteModels

/-- Pullback Beck–Chevalley identity for universal quantification in the power-set tripos. -/
theorem powerSetTripos_beckChevalley_forall
    {L J K I : Type u} {p : L ⟶ J} {q : L ⟶ K} {f : J ⟶ I} {g : K ⟶ I}
    (h : IsPullback p q f g) (φ : Set J) :
    g ⁻¹' {i | ∀ j, f j = i → j ∈ φ} = {k | ∀ l, q l = k → p l ∈ φ} := by
  ext k
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine ⟨fun hk l hql ↦ hk (p l) ?_, fun hk j hfj ↦ ?_⟩
  · have hw : f (p l) = g (q l) := congr_arg (fun u : L ⟶ I ↦ u l) h.w
    exact hw.trans (congr_arg g hql)
  · obtain ⟨l, rfl, hql⟩ := ((Limits.Types.isPullback_iff _ _ _ _).mp h).2.2 j k hfj
    exact hk l hql

/-- The classical Boolean power-set strict Boolean tripos over `Type u`, with fibers `Set I`,
truth-value object `ULift.{u} Prop`, and generic predicate `{p | p.down}`. -/
@[expose] def powerSetTripos : StrictBooleanTripos.{u, u} where
  fiber I := Set I
  instBooleanPrealgebra I := BooleanAlgebra.toBooleanPrealgebra (Set I)
  reindex {I J} f :=
    @Order.BooleanPrealgebraHom.mk (Set J) (Set I)
      (BooleanAlgebra.toBooleanPrealgebra (Set J))
      (BooleanAlgebra.toBooleanPrealgebra (Set I))
      ⟨fun S ↦ f ⁻¹' S, fun _ _ h ↦ Set.preimage_mono h⟩
      rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  reindex_id _ _ := rfl
  reindex_comp _ _ _ := rfl
  existsQuant f S := f '' S
  gc_exists _ _ _ := Set.image_subset_iff
  forallQuant f S := {j | ∀ i, f i = j → i ∈ S}
  gc_forall f T _ :=
    ⟨fun h _ hi i hfi ↦ h (by change f i ∈ T; rw [hfi]; exact hi), fun h _ hj ↦ h hj _ rfl⟩
  beckChevalley_forall h φ := powerSetTripos_beckChevalley_forall h φ
  propObj := ULift.{u} Prop
  genericPred := {p | p.down}
  generic_uniq φ := by
    refine ⟨↾fun i ↦ ULift.up (i ∈ φ), rfl, fun g hg ↦ ?_⟩
    apply ConcreteCategory.ext
    apply TypeCat.Fun.ext
    funext i
    have hi : (g i).down ↔ i ∈ φ := by
      change g i ∈ {p : ULift.{u} Prop | p.down} ↔ i ∈ φ
      rw [← hg]
      rfl
    exact ULift.ext (propext hi)

/-- The fiber of `powerSetTripos` over `I` is `Set I`. -/
theorem powerSetTripos_fiber (I : Type u) : powerSetTripos.{u}.fiber I = Set I :=
  rfl

/-- Reindexing in `powerSetTripos` acts as set preimage `f ⁻¹' S`. -/
@[simp, grind =]
theorem powerSetTripos_reindex_apply {I J : Type u} (f : I ⟶ J) (S : Set J) :
    powerSetTripos.{u}.reindex f S = f ⁻¹' S :=
  rfl

/-- Existential quantification in `powerSetTripos` acts as direct image `f '' S`. -/
@[simp, grind =]
theorem powerSetTripos_existsQuant_apply {I J : Type u} (f : I ⟶ J) (S : Set I) :
    powerSetTripos.{u}.existsQuant f S = f '' S :=
  rfl

/-- Universal quantification in `powerSetTripos` acts as `{j | ∀ i, f i = j → i ∈ S}`. -/
@[simp, grind =]
theorem powerSetTripos_forallQuant_apply {I J : Type u} (f : I ⟶ J) (S : Set I) :
    powerSetTripos.{u}.forallQuant f S = {j | ∀ i, f i = j → i ∈ S} :=
  rfl

/-- The classifying object of `powerSetTripos` is `ULift.{u} Prop`. -/
theorem powerSetTripos_propObj : powerSetTripos.{u}.propObj = ULift.{u} Prop :=
  rfl

/-- The generic predicate of `powerSetTripos` is `{p | p.down}`. -/
theorem powerSetTripos_genericPred :
    powerSetTripos.{u}.genericPred = {p : ULift.{u} Prop | p.down} :=
  rfl

/-- Evaluation of the classifying map in `powerSetTripos`. -/
@[simp, grind =]
theorem powerSetTripos_classifierMap_apply {I : Type u} (S : Set I) (i : I) :
    powerSetTripos.{u}.classifierMap S i = ULift.up (i ∈ S) := by
  have h := (powerSetTripos.{u}.classifierMap_unique
    (φ := S) (f := ↾fun x ↦ ULift.up (x ∈ S)) rfl).symm
  exact congr_arg (fun u : I ⟶ ULift.{u} Prop ↦ u i) h

/-- `powerSetTripos` is nontrivial over `PUnit.{u + 1}` (`⊤ ≰ ⊥`). -/
theorem powerSetTripos_exists_not_le_punit :
    ∃ φ ψ : powerSetTripos.{u}.fiber PUnit.{u + 1}, ¬ φ ≤ ψ :=
  ⟨(Set.univ : Set PUnit.{u + 1}), (∅ : Set PUnit.{u + 1}), fun h ↦ h (Set.mem_univ PUnit.unit)⟩

section BoolProdFin2

/-- Pullback Beck–Chevalley identity for universal quantification in the `Bool × Fin 2` tripos. -/
theorem boolProdFin2Tripos_beckChevalley_forall
    {L J K I : Type u} {p : L ⟶ J} {q : L ⟶ K} {f : J ⟶ I} {g : K ⟶ I}
    (h : IsPullback p q f g) (θ : J → Bool × Fin 2) :
    (fun k ↦ (@decide (∀ j, f j = g k → (θ j).1 = true) (Classical.propDecidable _),
      (0 : Fin 2))) =
      (fun k ↦ (@decide (∀ l, q l = k → (θ (p l)).1 = true) (Classical.propDecidable _),
        (0 : Fin 2))) := by
  classical
  funext k
  congr 1
  simp only [decide_eq_decide]
  refine ⟨fun hk l hql ↦ hk (p l) ?_, fun hk j hfj ↦ ?_⟩
  · have hw : f (p l) = g (q l) := congr_arg (fun u : L ⟶ I ↦ u l) h.w
    exact hw.trans (congr_arg g hql)
  · obtain ⟨l, rfl, hql⟩ := ((Limits.Types.isPullback_iff _ _ _ _).mp h).2.2 j k hfj
    exact hk l hql

/-- Nontrivial, non-antisymmetric strict Boolean tripos over `Type u` with fibers
`I → Bool × Fin 2` ordered pointwise by `Order.BooleanPrealgebra.boolProdFin2`. -/
@[expose] noncomputable def boolProdFin2Tripos : StrictBooleanTripos.{u, u} :=
  let instBP : ∀ K : Type u, Order.BooleanPrealgebra (K → Bool × Fin 2) := fun _ ↦
    { le := fun φ ψ ↦ ∀ k, (φ k).1 ≤ (ψ k).1
      lt := fun φ ψ ↦ (∀ k, (φ k).1 ≤ (ψ k).1) ∧ ¬ (∀ k, (ψ k).1 ≤ (φ k).1)
      le_refl := fun _ _ ↦ le_rfl
      le_trans := fun _ _ _ h₁ h₂ k ↦ (h₁ k).trans (h₂ k)
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      bot := fun _ ↦ (false, 0)
      top := fun _ ↦ (true, 0)
      min := fun φ ψ k ↦ ((φ k).1 ⊓ (ψ k).1, 0)
      max := fun φ ψ k ↦ ((φ k).1 ⊔ (ψ k).1, 0)
      compl := fun φ k ↦ (!(φ k).1, (φ k).2)
      bot_le := fun φ k ↦ Bool.false_le (φ k).1
      le_top := fun φ k ↦ Bool.le_true (φ k).1
      inf_le_left := fun _ _ _ ↦ inf_le_left
      inf_le_right := fun _ _ _ ↦ inf_le_right
      le_inf := fun _ _ _ h₁ h₂ k ↦ le_inf (h₁ k) (h₂ k)
      le_sup_left := fun _ _ _ ↦ le_sup_left
      le_sup_right := fun _ _ _ ↦ le_sup_right
      sup_le := fun _ _ _ h₁ h₂ k ↦ sup_le (h₁ k) (h₂ k)
      inf_sup_le := fun _ _ _ _ ↦ inf_sup_le
      inf_compl_le_bot := fun φ k ↦ BooleanAlgebra.inf_compl_le_bot (φ k).1
      top_le_sup_compl := fun φ k ↦ BooleanAlgebra.top_le_sup_compl (φ k).1 }
  { fiber := fun I ↦ I → Bool × Fin 2
    instBooleanPrealgebra := instBP
    reindex := fun {I J} f ↦
      @Order.BooleanPrealgebraHom.mk (J → Bool × Fin 2) (I → Bool × Fin 2) (instBP J) (instBP I)
        (@OrderHom.mk (J → Bool × Fin 2) (I → Bool × Fin 2)
          (instBP J).toPreorder (instBP I).toPreorder
          (fun θ i ↦ θ (f i))
          (fun _ _ h i ↦ h (f i)))
        rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    reindex_id := fun _ _ ↦ rfl
    reindex_comp := fun _ _ _ ↦ rfl
    existsQuant := fun f θ j ↦
      (@decide (∃ i, f i = j ∧ (θ i).1 = true) (Classical.propDecidable _), (0 : Fin 2))
    gc_exists := fun f θ ψ ↦ by
      classical
      constructor
      · intro h i
        change (θ i).1 ≤ (ψ (f i)).1
        cases hθ : (θ i).1
        · exact Bool.false_le _
        · have hle : decide (∃ x, f x = f i ∧ (θ x).1 = true) ≤ (ψ (f i)).1 := h (f i)
          rw [decide_eq_true ⟨i, rfl, hθ⟩] at hle
          cases hψ : (ψ (f i)).1
          · rw [hψ] at hle
            exact absurd hle (by decide)
          · exact le_rfl
      · intro h j
        change decide (∃ i, f i = j ∧ (θ i).1 = true) ≤ (ψ j).1
        by_cases hj : ∃ i, f i = j ∧ (θ i).1 = true
        · obtain ⟨i, rfl, hi⟩ := hj
          rw [decide_eq_true ⟨i, rfl, hi⟩]
          have hle : (θ i).1 ≤ (ψ (f i)).1 := h i
          rwa [hi] at hle
        · rw [decide_eq_false hj]
          exact Bool.false_le _
    forallQuant := fun f θ j ↦
      (@decide (∀ i, f i = j → (θ i).1 = true) (Classical.propDecidable _), (0 : Fin 2))
    gc_forall := fun f ψ θ ↦ by
      classical
      constructor
      · intro h j
        change (ψ j).1 ≤ decide (∀ i, f i = j → (θ i).1 = true)
        cases hψ : (ψ j).1
        · exact Bool.false_le _
        · have hall : ∀ i, f i = j → (θ i).1 = true := by
            intro i hfi
            have hle : (ψ (f i)).1 ≤ (θ i).1 := h i
            rw [hfi, hψ] at hle
            cases hθ : (θ i).1
            · rw [hθ] at hle
              exact absurd hle (by decide)
            · rfl
          rw [decide_eq_true hall]
      · intro h i
        change (ψ (f i)).1 ≤ (θ i).1
        cases hψ : (ψ (f i)).1
        · exact Bool.false_le _
        · have hle : (ψ (f i)).1 ≤ decide (∀ x, f x = f i → (θ x).1 = true) := h (f i)
          rw [hψ] at hle
          by_cases hall : ∀ x, f x = f i → (θ x).1 = true
          · rw [hall i rfl]
          · rw [decide_eq_false hall] at hle
            exact absurd hle (by decide)
    beckChevalley_forall := fun h θ ↦ boolProdFin2Tripos_beckChevalley_forall h θ
    propObj := ULift.{u} (Bool × Fin 2)
    genericPred := ULift.down
    generic_uniq := fun φ ↦ by
      refine ⟨↾fun i ↦ ULift.up (φ i), rfl, fun g hg ↦ ?_⟩
      apply ConcreteCategory.ext
      apply TypeCat.Fun.ext
      funext i
      have hi : (g i).down = φ i := congr_fun hg i
      exact ULift.ext hi }

/-- The fiber of `boolProdFin2Tripos` over `I` is `I → Bool × Fin 2`. -/
theorem boolProdFin2Tripos_fiber (I : Type u) :
    boolProdFin2Tripos.{u}.fiber I = (I → Bool × Fin 2) :=
  rfl

/-- Pointwise order characterization in `boolProdFin2Tripos`. -/
theorem boolProdFin2Tripos_le_iff {I : Type u} (φ ψ : boolProdFin2Tripos.{u}.fiber I) :
    φ ≤ ψ ↔ ∀ i : I, (φ i).1 ≤ (ψ i).1 :=
  Iff.rfl

/-- Bottom element in `boolProdFin2Tripos`. -/
@[simp]
theorem boolProdFin2Tripos_bot (I : Type u) :
    (⊥ : boolProdFin2Tripos.{u}.fiber I) = fun _ ↦ (false, 0) :=
  rfl

/-- Top element in `boolProdFin2Tripos`. -/
@[simp]
theorem boolProdFin2Tripos_top (I : Type u) :
    (⊤ : boolProdFin2Tripos.{u}.fiber I) = fun _ ↦ (true, 0) :=
  rfl

/-- Binary meet in `boolProdFin2Tripos`. -/
@[simp, grind =]
theorem boolProdFin2Tripos_inf {I : Type u} (φ ψ : boolProdFin2Tripos.{u}.fiber I) :
    φ ⊓ ψ = fun i ↦ ((φ i).1 ⊓ (ψ i).1, (0 : Fin 2)) :=
  rfl

/-- Binary join in `boolProdFin2Tripos`. -/
@[simp, grind =]
theorem boolProdFin2Tripos_sup {I : Type u} (φ ψ : boolProdFin2Tripos.{u}.fiber I) :
    φ ⊔ ψ = fun i ↦ ((φ i).1 ⊔ (ψ i).1, (0 : Fin 2)) :=
  rfl

/-- Complement in `boolProdFin2Tripos`. -/
@[simp, grind =]
theorem boolProdFin2Tripos_compl {I : Type u} (φ : boolProdFin2Tripos.{u}.fiber I) :
    φᶜ = fun i ↦ (!(φ i).1, (φ i).2) :=
  rfl

/-- Reindexing in `boolProdFin2Tripos` acts by precomposition. -/
@[simp, grind =]
theorem boolProdFin2Tripos_reindex_apply {I J : Type u} (f : I ⟶ J)
    (θ : boolProdFin2Tripos.{u}.fiber J) (i : I) :
    boolProdFin2Tripos.{u}.reindex f θ i = θ (f i) :=
  rfl

/-- Truth characterization of the first coordinate of existential quantification in
`boolProdFin2Tripos`. -/
@[simp, grind =]
theorem boolProdFin2Tripos_existsQuant_fst_iff {I J : Type u} (f : I ⟶ J)
    (θ : boolProdFin2Tripos.{u}.fiber I) (j : J) :
    (boolProdFin2Tripos.{u}.existsQuant f θ j).1 = true ↔ ∃ i, f i = j ∧ (θ i).1 = true := by
  classical
  exact decide_eq_true_iff

/-- The second coordinate of existential quantification in `boolProdFin2Tripos` is `0`. -/
@[simp, grind =]
theorem boolProdFin2Tripos_existsQuant_snd {I J : Type u} (f : I ⟶ J)
    (θ : boolProdFin2Tripos.{u}.fiber I) (j : J) :
    (boolProdFin2Tripos.{u}.existsQuant f θ j).2 = 0 :=
  rfl

/-- Truth characterization of the first coordinate of universal quantification in
`boolProdFin2Tripos`. -/
@[simp, grind =]
theorem boolProdFin2Tripos_forallQuant_fst_iff {I J : Type u} (f : I ⟶ J)
    (θ : boolProdFin2Tripos.{u}.fiber I) (j : J) :
    (boolProdFin2Tripos.{u}.forallQuant f θ j).1 = true ↔ ∀ i, f i = j → (θ i).1 = true := by
  classical
  exact decide_eq_true_iff

/-- The second coordinate of universal quantification in `boolProdFin2Tripos` is `0`. -/
@[simp, grind =]
theorem boolProdFin2Tripos_forallQuant_snd {I J : Type u} (f : I ⟶ J)
    (θ : boolProdFin2Tripos.{u}.fiber I) (j : J) :
    (boolProdFin2Tripos.{u}.forallQuant f θ j).2 = 0 :=
  rfl

/-- The classifying object of `boolProdFin2Tripos` is `ULift.{u} (Bool × Fin 2)`. -/
theorem boolProdFin2Tripos_propObj :
    boolProdFin2Tripos.{u}.propObj = ULift.{u} (Bool × Fin 2) :=
  rfl

/-- The generic predicate of `boolProdFin2Tripos` is `ULift.down`. -/
theorem boolProdFin2Tripos_genericPred :
    boolProdFin2Tripos.{u}.genericPred =
      (ULift.down : ULift.{u} (Bool × Fin 2) → Bool × Fin 2) :=
  rfl

/-- Evaluation of the classifying map in `boolProdFin2Tripos`. -/
@[simp, grind =]
theorem boolProdFin2Tripos_classifierMap_apply {I : Type u}
    (φ : boolProdFin2Tripos.{u}.fiber I) (i : I) :
    boolProdFin2Tripos.{u}.classifierMap φ i = ULift.up (φ i) := by
  have h := (boolProdFin2Tripos.{u}.classifierMap_unique
    (φ := φ) (f := ↾fun x ↦ ULift.up (φ x)) rfl).symm
  exact congr_arg (fun u : I ⟶ ULift.{u} (Bool × Fin 2) ↦ u i) h

/-- Separation witness: the fiber of `boolProdFin2Tripos` over `PUnit.{u + 1}` fails
antisymmetry (`∃ φ ψ, φ ≤ ψ ∧ ψ ≤ φ ∧ φ ≠ ψ`). -/
theorem boolProdFin2Tripos_exists_antisymm_ne_punit :
    ∃ φ ψ : boolProdFin2Tripos.{u}.fiber PUnit.{u + 1}, φ ≤ ψ ∧ ψ ≤ φ ∧ φ ≠ ψ := by
  refine ⟨fun _ ↦ (false, 0), fun _ ↦ (false, 1), ?_, ?_, ?_⟩
  · intro _
    rfl
  · intro _
    rfl
  · intro h
    have h0 := congr_arg _root_.Prod.snd (congr_fun h PUnit.unit)
    exact absurd h0 (by decide)

/-- Nontriviality witness: the fiber of `boolProdFin2Tripos` over `PUnit.{u + 1}` is not
indiscrete (`∃ φ ψ, ¬ φ ≤ ψ`). -/
theorem boolProdFin2Tripos_exists_not_le_punit :
    ∃ φ ψ : boolProdFin2Tripos.{u}.fiber PUnit.{u + 1}, ¬ φ ≤ ψ := by
  refine ⟨fun _ ↦ (true, 0), fun _ ↦ (false, 0), fun h ↦ ?_⟩
  have h0 := h PUnit.unit
  change (true : Bool) ≤ false at h0
  exact absurd h0 (by decide)

end BoolProdFin2

end ConcreteModels

end StrictBooleanTripos

end CategoryTheory
