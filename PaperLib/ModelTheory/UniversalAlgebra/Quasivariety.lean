module

public import PaperLib.CategoryTheory.RegularCategory.SemiAbelian
public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Quasivarieties, Varieties, Reflective Subcategories, Regularity, and Barr-Exactness

Finitary quasi-identities, quasivarieties, and equational varieties over a first-order language
`L : FirstOrder.Language.{u, v}`; their categories of models (`AlgStructCat`,
`Quasivariety.ModelCat`, `Variety.ModelCat`); minimal `Q`-congruences `Quasivariety.qCong` built
on `L.Congruence M`; reflectivity inside `AlgStructCat L` and inside ambient varieties
`Variety.ModelCat V`; completeness, cocompleteness (coequalizers in any universe `w`, free
algebras, initial objects, coproducts, and colimits in `max u w`); regularity of every
quasivariety category; Barr-exactness of every variety category; and positive/negative nontrivial
separation witnesses over `Language.ring`.

## Main declarations

- `FirstOrder.Language.Term.realize_congr_varFinset`: valuation locality for finitary terms.
- `FirstOrder.Language.QuasiIdentity`, `QuasiIdentity.Holds`, `QuasiIdentity.ofEquation`: syntax
  and semantics of finitary quasi-identities with full closure lemmas (`punit`, `pi`, `prod`,
  `of_injective`, `of_embedding`, `of_equiv`, `substructure`, `of_surjective`).
- `FirstOrder.Language.Quasivariety`, `Quasivariety.Models`, `FirstOrder.Language.Variety`,
  `Variety.Models`, `Variety.toQuasivariety`, `Hom.equalizerSub`, `Hom.pullbackSub`.
- `FirstOrder.Language.AlgStructCat`, `Quasivariety.ModelCat`, `Variety.ModelCat`,
  `Variety.modelCatEquiv`, `Quasivariety.forgetToAlgStruct`, `Quasivariety.toVarietyInclusion`:
  model categories, complete limits via diagram-section substructures, and explicit pullbacks.
- `Quasivariety.qCong`, `Quasivariety.reflectObj`, `Quasivariety.instReflectiveForgetToAlgStruct`,
  `Quasivariety.instReflectiveToVarietyInclusion`: minimal `Q`-congruences and reflectors.
- `Quasivariety.ModelCat.hasCoequalizers`, `Quasivariety.freeObj`, `Quasivariety.freeMap`,
  `Quasivariety.holds_of_forall_fin_freeObj`, `ModelCat.hasInitial`, `ModelCat.hasCoproducts`,
  `ModelCat.hasCoproductsOfShape`, `ModelCat.hasColimitsOfSize`.
- `ModelCat.isIso_iff_bijective`, `ModelCat.isRegularEpi_iff_surjective`, `ModelCat.regular`,
  `Variety.ModelCat.internalEqRelCongruence`, `Variety.ModelCat.isBarrExact`.
- `ringVariety`, `twoTorsionFreeRingQuasivariety`, `not_isBarrExact_twoTorsionFreeRingQuasivariety`,
  `exists_nontrivial_variety_isBarrExact`, `exists_nontrivial_quasivariety_regular_not_isBarrExact`.

## References

* Sándor Jenei, *Densification in classes of involutive commutative residuated lattices*,
  arXiv:2312.05845 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

universe u v w w' w''

open CategoryTheory CategoryTheory.Limits FirstOrder

namespace FirstOrder.Language

/-! ### Syntax and Semantics of Quasi-identities, Quasivarieties, and Varieties -/

section Syntax
variable {L : Language.{u, v}}

/-- A finitary quasi-identity over `L`: a finite list of equational premises `p.1 ≈ p.2` implying
the equational conclusion `lhs ≈ rhs` in `arity` variables. -/
structure QuasiIdentity (L : Language.{u, v}) : Type u where
  /-- Number of free variables. -/
  arity : ℕ
  /-- Finite list of equational premises `(s, t)`. -/
  premises : List (L.Term (Fin arity) × L.Term (Fin arity))
  /-- Left-hand term of the equational conclusion. -/
  lhs : L.Term (Fin arity)
  /-- Right-hand term of the equational conclusion. -/
  rhs : L.Term (Fin arity)

namespace QuasiIdentity

/-- `M` satisfies `q` iff every valuation satisfying all premises of `q` satisfies
`q.lhs ≈ q.rhs`. -/
def Holds (q : L.QuasiIdentity) (M : Type w) [L.Structure M] : Prop :=
  ∀ v : Fin q.arity → M,
    (∀ p ∈ q.premises, p.1.realize v = p.2.realize v) → q.lhs.realize v = q.rhs.realize v
/-- Definitional equality for `QuasiIdentity.Holds`. -/
theorem holds_def (q : L.QuasiIdentity) (M : Type w) [L.Structure M] :
    q.Holds M = (∀ v : Fin q.arity → M,
      (∀ p ∈ q.premises, p.1.realize v = p.2.realize v) → q.lhs.realize v = q.rhs.realize v) := rfl
/-- Unfolding lemma for `QuasiIdentity.Holds`. -/
@[grind =] theorem holds_iff (q : L.QuasiIdentity) (M : Type w) [L.Structure M] :
    q.Holds M ↔ ∀ v : Fin q.arity → M,
      (∀ p ∈ q.premises, p.1.realize v = p.2.realize v) → q.lhs.realize v = q.rhs.realize v :=
  Iff.rfl

/-- View an `n`-ary equation `lhs ≈ rhs` as a premise-free quasi-identity. -/
def ofEquation (n : ℕ) (lhs rhs : L.Term (Fin n)) : L.QuasiIdentity := ⟨n, [], lhs, rhs⟩
/-- Definitional equality for `QuasiIdentity.ofEquation`. -/
theorem ofEquation_def (n : ℕ) (lhs rhs : L.Term (Fin n)) :
    ofEquation n lhs rhs = ⟨n, [], lhs, rhs⟩ := rfl

/-- Every subsingleton `L`-structure satisfies every quasi-identity. -/
theorem Holds.of_subsingleton (q : L.QuasiIdentity) (M : Type w) [L.Structure M]
    [Subsingleton M] : q.Holds M := fun _ _ ↦ Subsingleton.elim _ _
/-- The terminal structure `PUnit` satisfies every quasi-identity. -/
theorem Holds.punit (q : L.QuasiIdentity) : q.Holds PUnit.{w + 1} :=
  Holds.of_subsingleton q PUnit.{w + 1}
/-- Indexed direct products preserve satisfaction of quasi-identities. -/
theorem Holds.pi {q : L.QuasiIdentity} {ι : Type*} {F : ι → Type*} [∀ i, L.Structure (F i)]
    (h : ∀ i, q.Holds (F i)) : q.Holds (∀ i, F i) := fun v hv ↦ funext fun i ↦ by
  rw [Term.realize_pi_apply, Term.realize_pi_apply]
  refine h i (fun a ↦ v a i) fun p hp ↦ ?_
  have hpv := congr_fun (hv p hp) i; rwa [Term.realize_pi_apply, Term.realize_pi_apply] at hpv

section Closure
variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {q : L.QuasiIdentity}

/-- `ofEquation n lhs rhs` holds in `M` iff `M` satisfies `lhs ≈ rhs`. -/
@[simp, grind =] theorem ofEquation_holds_iff {n : ℕ} (lhs rhs : L.Term (Fin n)) :
    (ofEquation n lhs rhs).Holds M ↔ SatisfiesEquation M lhs rhs :=
  ⟨fun h v ↦ h v fun _ hp ↦ (List.not_mem_nil hp).elim, fun h v _ ↦ h v⟩
/-- Binary direct products preserve satisfaction of quasi-identities. -/
theorem Holds.prod (hM : q.Holds M) (hN : q.Holds N) : q.Holds (M × N) := fun v hv ↦ by
  rw [Term.realize_prod, Term.realize_prod]
  refine Prod.ext (hM (Prod.fst ∘ v) fun p hp ↦ ?_) (hN (Prod.snd ∘ v) fun p hp ↦ ?_)
  · simpa [Term.realize_prod] using congr_arg Prod.fst (hv p hp)
  · simpa [Term.realize_prod] using congr_arg Prod.snd (hv p hp)
/-- Quasi-identity satisfaction pulls back along injective `L`-homomorphisms. -/
theorem Holds.of_injective (φ : N →[L] M) (hφ : Function.Injective φ) (hM : q.Holds M) :
    q.Holds N := fun v hv ↦ hφ <| by
  rw [← HomClass.realize_term φ, ← HomClass.realize_term φ]
  exact hM (φ ∘ v) fun p hp ↦ by rw [HomClass.realize_term φ, HomClass.realize_term φ, hv p hp]
/-- Quasi-identity satisfaction pulls back along `L`-embeddings. -/
theorem Holds.of_embedding (e : N ↪[L] M) (hM : q.Holds M) : q.Holds N :=
  hM.of_injective e.toHom e.injective
/-- Quasi-identity satisfaction transfers across `L`-isomorphisms. -/
theorem Holds.of_equiv (e : M ≃[L] N) (hM : q.Holds M) : q.Holds N :=
  hM.of_injective e.symm.toHom e.symm.injective
/-- Isomorphic `L`-structures satisfy the same quasi-identities. -/
theorem holds_equiv_iff (e : M ≃[L] N) : q.Holds M ↔ q.Holds N :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩
/-- Quasi-identity satisfaction passes to every `L`-substructure. -/
theorem Holds.substructure (S : L.Substructure M) (hM : q.Holds M) : q.Holds S :=
  hM.of_embedding S.subtype
/-- Premise-free quasi-identities push forward along surjective `L`-homomorphisms. -/
theorem Holds.of_surjective (hpre : q.premises = []) (φ : M →[L] N)
    (hφ : Function.Surjective φ) (hM : q.Holds M) : q.Holds N := fun v _ ↦ by
  choose u hu using fun i ↦ hφ (v i)
  have huv : φ ∘ u = v := funext hu
  rw [← huv, HomClass.realize_term φ, HomClass.realize_term φ,
    hM u fun _ hp ↦ (List.not_mem_nil (hpre ▸ hp)).elim]

end Closure
end QuasiIdentity

section HomSub
variable {M : Type w} {N : Type w'} {P : Type w''} [L.Structure M] [L.Structure N] [L.Structure P]

/-- Equalizer substructure `{x : M | f x = g x}` of two parallel `L`-homomorphisms. -/
def Hom.equalizerSub (f g : M →[L] N) : L.Substructure M where
  carrier := {x : M | f x = g x}
  fun_mem {_} op x hx := by
    change f (Structure.funMap op x) = g (Structure.funMap op x)
    rw [f.map_fun, g.map_fun]; exact congrArg (Structure.funMap op) (funext hx)
/-- Membership characterization for `Hom.equalizerSub`. -/
@[simp, grind =] theorem Hom.mem_equalizerSub (f g : M →[L] N) {x : M} :
    x ∈ Hom.equalizerSub f g ↔ f x = g x := Iff.rfl

/-- Pullback substructure `{(x, y) : M × N | f x = g y}` of a cospan of `L`-homomorphisms. -/
def Hom.pullbackSub (f : M →[L] P) (g : N →[L] P) : L.Substructure (M × N) where
  carrier := {p : M × N | f p.1 = g p.2}
  fun_mem {_} op x hx := by
    change f (Structure.funMap op (Prod.fst ∘ x)) = g (Structure.funMap op (Prod.snd ∘ x))
    rw [f.map_fun, g.map_fun]; exact congrArg (Structure.funMap op) (funext hx)
/-- Membership characterization for `Hom.pullbackSub`. -/
@[simp, grind =] theorem Hom.mem_pullbackSub (f : M →[L] P) (g : N →[L] P) {p : M × N} :
    p ∈ Hom.pullbackSub f g ↔ f p.1 = g p.2 := Iff.rfl

end HomSub

/-- A quasivariety over `L`, specified by a set of finitary quasi-identities. -/
@[ext] structure Quasivariety (L : Language.{u, v}) : Type u where
  /-- Set of defining finitary quasi-identities. -/
  axioms : Set L.QuasiIdentity

namespace Quasivariety

/-- An `L`-structure `M` models `Q` iff it satisfies every quasi-identity in `Q.axioms`. -/
def Models (Q : L.Quasivariety) (M : Type w) [L.Structure M] : Prop := ∀ q ∈ Q.axioms, q.Holds M
/-- Definitional equality for `Quasivariety.Models`. -/
theorem models_def (Q : L.Quasivariety) (M : Type w) [L.Structure M] :
    Q.Models M = ∀ q ∈ Q.axioms, q.Holds M := rfl
/-- Unfolding lemma for `Quasivariety.Models`. -/
@[grind =] theorem models_iff (Q : L.Quasivariety) (M : Type w) [L.Structure M] :
    Q.Models M ↔ ∀ q ∈ Q.axioms, q.Holds M := Iff.rfl
/-- Every subsingleton `L`-structure models every quasivariety `Q`. -/
theorem Models.of_subsingleton (Q : L.Quasivariety) (M : Type w) [L.Structure M]
    [Subsingleton M] : Q.Models M := fun q _ ↦ QuasiIdentity.Holds.of_subsingleton q M
/-- The terminal structure `PUnit` models every quasivariety `Q`. -/
theorem Models.punit (Q : L.Quasivariety) : Q.Models PUnit.{w + 1} :=
  Models.of_subsingleton Q PUnit.{w + 1}
/-- Indexed direct products of `Q`-models are `Q`-models. -/
theorem Models.pi {Q : L.Quasivariety} {ι : Type*} {F : ι → Type*} [∀ i, L.Structure (F i)]
    (h : ∀ i, Q.Models (F i)) : Q.Models (∀ i, F i) :=
  fun q hq ↦ QuasiIdentity.Holds.pi fun i ↦ h i q hq

section Closure
variable {Q : L.Quasivariety} {M : Type w} {N : Type w'} {P : Type w''}
  [L.Structure M] [L.Structure N] [L.Structure P]

/-- Binary direct products of `Q`-models are `Q`-models. -/
theorem Models.prod (hM : Q.Models M) (hN : Q.Models N) : Q.Models (M × N) :=
  fun q hq ↦ (hM q hq).prod (hN q hq)
/-- `Q`-models pull back along injective `L`-homomorphisms. -/
theorem Models.of_injective (φ : N →[L] M) (hφ : Function.Injective φ) (hM : Q.Models M) :
    Q.Models N := fun q hq ↦ (hM q hq).of_injective φ hφ
/-- `Q`-models pull back along `L`-embeddings. -/
theorem Models.of_embedding (e : N ↪[L] M) (hM : Q.Models M) : Q.Models N :=
  hM.of_injective e.toHom e.injective
/-- `Q`-models transfer across `L`-isomorphisms. -/
theorem Models.of_equiv (e : M ≃[L] N) (hM : Q.Models M) : Q.Models N :=
  hM.of_injective e.symm.toHom e.symm.injective
/-- Modeling `Q` is invariant under `L`-isomorphisms. -/
theorem models_equiv_iff (e : M ≃[L] N) : Q.Models M ↔ Q.Models N :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩
/-- Every `L`-substructure of a `Q`-model is a `Q`-model. -/
theorem Models.substructure (S : L.Substructure M) (hM : Q.Models M) : Q.Models S :=
  hM.of_embedding S.subtype
/-- Equalizer substructures of homomorphisms out of a `Q`-model are `Q`-models. -/
theorem Models.equalizer (f g : M →[L] N) (hM : Q.Models M) : Q.Models (Hom.equalizerSub f g) :=
  hM.substructure _
/-- Pullback substructures of homomorphisms out of `Q`-models are `Q`-models. -/
theorem Models.pullback (f : M →[L] P) (g : N →[L] P) (hM : Q.Models M) (hN : Q.Models N) :
    Q.Models (Hom.pullbackSub f g) := (hM.prod hN).substructure _

end Closure
end Quasivariety

/-- An equational variety over `L`, specified by a set of finitary equations `L.FinEquation`. -/
@[ext] structure Variety (L : Language.{u, v}) : Type u where
  /-- Set of defining finitary equations. -/
  equations : Set L.FinEquation

namespace Variety

/-- An `L`-structure `M` models `V` iff it satisfies every equation in `V.equations`. -/
def Models (V : L.Variety) (M : Type w) [L.Structure M] : Prop :=
  ∀ e ∈ V.equations, SatisfiesEquation M e.2.1 e.2.2
/-- Definitional equality for `Variety.Models`. -/
theorem models_def (V : L.Variety) (M : Type w) [L.Structure M] :
    V.Models M = ∀ e ∈ V.equations, SatisfiesEquation M e.2.1 e.2.2 := rfl
/-- Unfolding lemma for `Variety.Models`. -/
@[simp, grind =] theorem models_iff (V : L.Variety) (M : Type w) [L.Structure M] :
    V.Models M ↔ ∀ e ∈ V.equations, SatisfiesEquation M e.2.1 e.2.2 := Iff.rfl
/-- Bridge to `modelsFinEquations` from `UniversalAlgebra.Variety`. -/
theorem models_iff_mem_modelsFinEquations (V : L.Variety) (M : Type w) [str : L.Structure M] :
    V.Models M ↔ CategoryTheory.Bundled.mk M str ∈ modelsFinEquations V.equations := Iff.rfl

/-- View an equational variety `V` as a quasivariety with premise-free axioms. -/
def toQuasivariety (V : L.Variety) : L.Quasivariety :=
  ⟨(fun e : L.FinEquation ↦ QuasiIdentity.ofEquation e.1 e.2.1 e.2.2) '' V.equations⟩
/-- Definitional equality for `Variety.toQuasivariety`. -/
theorem toQuasivariety_def (V : L.Variety) :
    V.toQuasivariety =
      ⟨(fun e : L.FinEquation ↦ QuasiIdentity.ofEquation e.1 e.2.1 e.2.2) '' V.equations⟩ := rfl
/-- Modeling `V.toQuasivariety` is equivalent to modeling `V`. -/
@[simp, grind =] theorem toQuasivariety_models_iff (V : L.Variety) (M : Type w) [L.Structure M] :
    V.toQuasivariety.Models M ↔ V.Models M := by
  simp only [Quasivariety.models_iff, toQuasivariety_def, Set.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, QuasiIdentity.ofEquation_holds_iff, models_iff]

/-- The terminal structure `PUnit` models every variety `V`. -/
theorem Models.punit (V : L.Variety) : V.Models PUnit.{w + 1} :=
  (V.toQuasivariety_models_iff _).mp (Quasivariety.Models.punit V.toQuasivariety)
/-- Indexed direct products of `V`-models are `V`-models. -/
theorem Models.pi {V : L.Variety} {ι : Type*} {F : ι → Type*} [∀ i, L.Structure (F i)]
    (h : ∀ i, V.Models (F i)) : V.Models (∀ i, F i) :=
  (V.toQuasivariety_models_iff _).mp
    (Quasivariety.Models.pi fun i ↦ (V.toQuasivariety_models_iff _).mpr (h i))

section Closure
variable {V : L.Variety} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Homomorphic images along surjective `L`-homomorphisms preserve `Variety.Models`. -/
theorem Models.of_surjective (φ : M →[L] N) (hφ : Function.Surjective φ) (hM : V.Models M) :
    V.Models N := fun e he ↦ SatisfiesEquation.of_surjective φ hφ (hM e he)
/-- Congruence quotients preserve `Variety.Models`. -/
theorem Models.quotient (c : L.Congruence M) (hM : V.Models M) : V.Models c.Quotient :=
  hM.of_surjective c.quotMk c.quotMk_surjective
/-- Binary direct products of `V`-models are `V`-models. -/
theorem Models.prod (hM : V.Models M) (hN : V.Models N) : V.Models (M × N) :=
  (V.toQuasivariety_models_iff _).mp
    (((V.toQuasivariety_models_iff _).mpr hM).prod ((V.toQuasivariety_models_iff _).mpr hN))
/-- `V`-models pull back along injective `L`-homomorphisms. -/
theorem Models.of_injective (φ : N →[L] M) (hφ : Function.Injective φ) (hM : V.Models M) :
    V.Models N := (V.toQuasivariety_models_iff _).mp
  (((V.toQuasivariety_models_iff _).mpr hM).of_injective φ hφ)
/-- `V`-models transfer across `L`-isomorphisms. -/
theorem Models.of_equiv (e : M ≃[L] N) (hM : V.Models M) : V.Models N :=
  (V.toQuasivariety_models_iff _).mp (((V.toQuasivariety_models_iff _).mpr hM).of_equiv e)
/-- Substructures of `V`-models are `V`-models. -/
theorem Models.substructure (S : L.Substructure M) (hM : V.Models M) : V.Models S :=
  (V.toQuasivariety_models_iff _).mp (((V.toQuasivariety_models_iff _).mpr hM).substructure S)

end Closure
end Variety
end Syntax

/-- Valuation locality for finitary terms over a decidable variable type: if two valuations
`v₁, v₂ : X → M` agree on `t.varFinset`, then `t.realize v₁ = t.realize v₂`. -/
theorem Term.realize_congr_varFinset {L : Language.{u, v}} {X : Type w} [DecidableEq X]
    {M : Type w'} [L.Structure M] (t : L.Term X) {v₁ v₂ : X → M}
    (h : ∀ x ∈ t.varFinset, v₁ x = v₂ x) :
    t.realize v₁ = t.realize v₂ := by
  induction t with
  | var x => exact h x (Finset.mem_singleton_self x)
  | func f ts ih =>
    simp only [Term.realize_func]
    congr 1
    funext i
    exact ih i fun x hx ↦ h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)

/-! ### Category of `L`-Structures (`AlgStructCat`) -/

/-- Category of `L`-structures in universe `w` with `L`-homomorphisms as morphisms. -/
structure AlgStructCat (L : Language.{u, v}) : Type (max u v (w + 1)) where
  /-- Underlying carrier type. -/
  carrier : Type w
  /-- First-order `L`-structure on `carrier`. -/
  [str : L.Structure carrier]

attribute [instance] AlgStructCat.str

namespace AlgStructCat
variable {L : Language.{u, v}}

/-- Coerce an object of `AlgStructCat L` to its underlying carrier type. -/
instance : CoeSort (AlgStructCat.{u, v, w} L) (Type w) := ⟨AlgStructCat.carrier⟩

/-- Wrap a type `M` carrying `[L.Structure M]` as an object of `AlgStructCat L`. -/
def of (M : Type w) [L.Structure M] : AlgStructCat.{u, v, w} L := ⟨M⟩
/-- Definitional equality for `AlgStructCat.of`. -/
theorem of_def (M : Type w) [L.Structure M] : of (L := L) M = ⟨M⟩ := rfl
/-- Carrier coercion of `AlgStructCat.of`. -/
@[simp, grind =] theorem coe_of (M : Type w) [L.Structure M] : (of (L := L) M : Type w) = M := rfl

/-- Bundled morphisms in `AlgStructCat L`, wrapping `A →[L] B`. -/
structure Hom (A B : AlgStructCat.{u, v, w} L) : Type w where
  /-- Underlying first-order `L`-homomorphism. -/
  hom : A.carrier →[L] B.carrier

/-- Category instance on `AlgStructCat L` with bundled `L`-homomorphisms as morphisms. -/
instance instCategory : Category.{w} (AlgStructCat.{u, v, w} L) where
  Hom A B := Hom A B
  id A := ⟨Language.Hom.id L A⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

variable {A B C : AlgStructCat.{u, v, w} L}

/-- Wrap an `L`-homomorphism `f : A →[L] B` as a morphism in `AlgStructCat L`. -/
def ofHom (f : A →[L] B) : A ⟶ B := ⟨f⟩
/-- Definitional equality for `AlgStructCat.ofHom`. -/
theorem ofHom_def (f : A →[L] B) : ofHom f = ⟨f⟩ := rfl
/-- Underlying homomorphism of `AlgStructCat.ofHom`. -/
@[simp, grind =] theorem ofHom_hom (f : A →[L] B) : (ofHom f).hom = f := rfl
/-- Identity morphism in `AlgStructCat L` has underlying homomorphism `Language.Hom.id`. -/
@[simp, grind =] theorem id_hom (A : AlgStructCat.{u, v, w} L) :
    (𝟙 A : A ⟶ A).hom = Language.Hom.id L A := rfl
/-- Composition in `AlgStructCat L` composes underlying `L`-homomorphisms. -/
@[simp, grind =] theorem comp_hom (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).hom = g.hom.comp f.hom := rfl
/-- Extensionality for morphisms in `AlgStructCat L`. -/
@[ext] theorem hom_ext {f g : A ⟶ B} (h : ∀ x : A, f.hom x = g.hom x) : f = g := by
  cases f; cases g; exact congrArg Hom.mk (Language.Hom.ext h)
/-- Congruence of underlying functions for equal morphisms in `AlgStructCat L`. -/
theorem congr_hom {f g : A ⟶ B} (h : f = g) (x : A) : f.hom x = g.hom x := by subst h; rfl

/-- Convert an `L`-isomorphism `A ≃[L] B` to a categorical isomorphism in `AlgStructCat L`. -/
def isoOfEquiv (e : A ≃[L] B) : A ≅ B where
  hom := ofHom e.toHom; inv := ofHom e.symm.toHom
  hom_inv_id := hom_ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := hom_ext fun x ↦ e.apply_symm_apply x
/-- Forward map of `AlgStructCat.isoOfEquiv`. -/
@[simp, grind =] theorem isoOfEquiv_hom_apply (e : A ≃[L] B) (x : A) :
    (isoOfEquiv e).hom.hom x = e x := rfl

/-- Convert a categorical isomorphism in `AlgStructCat L` to an `L`-isomorphism `A ≃[L] B`. -/
def equivOfIso (e : A ≅ B) : A ≃[L] B where
  toFun := e.hom.hom; invFun := e.inv.hom
  left_inv x := congr_hom e.hom_inv_id x; right_inv y := congr_hom e.inv_hom_id y
  map_fun' f x := e.hom.hom.map_fun f x
  map_rel' r x := ⟨fun hr ↦ by
    have hinv := e.inv.hom.map_rel r (e.hom.hom ∘ x) hr
    have heq : (e.inv.hom ∘ (e.hom.hom ∘ x)) = x := funext fun i ↦ congr_hom e.hom_inv_id (x i)
    rwa [heq] at hinv, fun hr ↦ e.hom.hom.map_rel r x hr⟩
/-- Definitional evaluation of `equivOfIso e`. -/
@[simp, grind =] theorem equivOfIso_apply (e : A ≅ B) (x : A) : equivOfIso e x = e.hom.hom x := rfl

/-- Terminal one-element object `PUnit` in `AlgStructCat L`. -/
def punitObj (L : Language.{u, v}) : AlgStructCat.{u, v, w} L := of PUnit.{w + 1}
/-- Definitional equality for `AlgStructCat.punitObj`. -/
theorem punitObj_def (L : Language.{u, v}) : punitObj.{u, v, w} L = of PUnit.{w + 1} := rfl
/-- The carrier of `AlgStructCat.punitObj L` is `PUnit`. -/
@[simp, grind =] theorem coe_punitObj : (punitObj.{u, v, w} L : Type w) = PUnit.{w + 1} := rfl
/-- `AlgStructCat.punitObj L` is a terminal object in `AlgStructCat L`. -/
def isTerminalPUnitObj (L : Language.{u, v}) : IsTerminal (punitObj.{u, v, w} L) :=
  IsTerminal.ofUniqueHom (fun A ↦ ofHom (Language.Hom.terminal L A))
    (fun _ _ ↦ hom_ext fun _ ↦ rfl)

/-- Substructure of compatible sections of a diagram `F : J ⥤ AlgStructCat L`. -/
def sectionsSub {J : Type w'} [Category.{w''} J] (F : J ⥤ AlgStructCat.{u, v, w} L) :
    L.Substructure (∀ j : J, F.obj j) where
  carrier := {x : ∀ j, F.obj j | ∀ ⦃j k : J⦄ (f : j ⟶ k), (F.map f).hom (x j) = x k}
  fun_mem {_} op x hx j k f := by
    change (F.map f).hom (Structure.funMap op fun i ↦ x i j) = Structure.funMap op fun i ↦ x i k
    rw [(F.map f).hom.map_fun]; exact congrArg (Structure.funMap op) (funext fun i ↦ hx i f)
/-- Membership characterization for `AlgStructCat.sectionsSub`. -/
@[simp, grind =] theorem mem_sectionsSub {J : Type w'} [Category.{w''} J]
    (F : J ⥤ AlgStructCat.{u, v, w} L) {x : ∀ j, F.obj j} :
    x ∈ sectionsSub F ↔ ∀ ⦃j k : J⦄ (f : j ⟶ k), (F.map f).hom (x j) = x k := Iff.rfl

private def limitCone {J : Type w} [Category.{w'} J] (F : J ⥤ AlgStructCat.{u, v, w} L) :
    LimitCone F where
  cone :=
    { pt := of (sectionsSub F)
      π :=
        { app j := ofHom ((Language.Hom.proj L (fun j ↦ (F.obj j : Type w)) j).comp
            (sectionsSub F).subtype.toHom)
          naturality _ _ f := hom_ext fun x ↦ (x.property f).symm } }
  isLimit :=
    { lift c := ofHom
        ⟨fun a ↦ ⟨fun j ↦ (c.π.app j).hom a, fun _ _ f ↦ congr_hom (c.w f) a⟩,
          fun op x ↦ Subtype.ext (funext fun j ↦ (c.π.app j).hom.map_fun op x),
          fun r x hr j ↦ (c.π.app j).hom.map_rel r x hr⟩
      fac _ _ := hom_ext fun _ ↦ rfl
      uniq _ _ hm := hom_ext fun a ↦ Subtype.ext (funext fun j ↦ congr_hom (hm j) a) }

/-- `AlgStructCat.{u, v, w} L` has all limits of shape `J : Type w` with `Category.{w'} J`. -/
instance hasLimitsOfSize : HasLimitsOfSize.{w', w} (AlgStructCat.{u, v, w} L) where
  has_limits_of_shape _ _ := { has_limit := fun F ↦ ⟨⟨limitCone F⟩⟩ }
/-- `AlgStructCat.{u, v, w} L` has all finite limits. -/
instance hasFiniteLimits : HasFiniteLimits (AlgStructCat.{u, v, w} L) :=
  hasFiniteLimits_of_hasLimitsOfSize.{0, w} (AlgStructCat.{u, v, w} L)

end AlgStructCat

/-! ### Categories of Models (`Quasivariety.ModelCat` and `Variety.ModelCat`) -/

namespace Quasivariety

/-- Category of models of a quasivariety `Q` in universe `w`. -/
structure ModelCat {L : Language.{u, v}} (Q : L.Quasivariety) : Type (max u v (w + 1)) where
  /-- Underlying carrier type. -/
  carrier : Type w
  /-- First-order `L`-structure on `carrier`. -/
  [str : L.Structure carrier]
  /-- Proof that `carrier` satisfies all quasi-identities of `Q`. -/
  models : Q.Models carrier

attribute [instance] ModelCat.str

namespace ModelCat
variable {L : Language.{u, v}} {Q : L.Quasivariety}

/-- Coerce an object of `ModelCat Q` to its underlying carrier type. -/
instance : CoeSort (ModelCat.{u, v, w} Q) (Type w) := ⟨ModelCat.carrier⟩

/-- Wrap a carrier `M` satisfying `Q.Models M` as an object of `ModelCat Q`. -/
def of (Q : L.Quasivariety) (M : Type w) [L.Structure M] (hM : Q.Models M) :
    ModelCat.{u, v, w} Q := ⟨M, hM⟩
/-- Definitional equality for `ModelCat.of`. -/
theorem of_def (M : Type w) [L.Structure M] (hM : Q.Models M) : of Q M hM = ⟨M, hM⟩ := rfl
/-- Carrier coercion of `ModelCat.of`. -/
@[simp, grind =] theorem coe_of (M : Type w) [L.Structure M] (hM : Q.Models M) :
    (of Q M hM : Type w) = M := rfl

/-- Bundled morphisms in `ModelCat Q`, wrapping `A →[L] B`. -/
structure Hom (A B : ModelCat.{u, v, w} Q) : Type w where
  /-- Underlying first-order `L`-homomorphism. -/
  hom : A.carrier →[L] B.carrier

/-- Category instance on `ModelCat Q` with bundled `L`-homomorphisms as morphisms. -/
instance instCategory : Category.{w} (ModelCat.{u, v, w} Q) where
  Hom A B := Hom A B
  id A := ⟨Language.Hom.id L A⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

variable {A B C : ModelCat.{u, v, w} Q}

/-- Wrap an `L`-homomorphism `f : A →[L] B` as a morphism in `ModelCat Q`. -/
def ofHom (f : A →[L] B) : A ⟶ B := ⟨f⟩
/-- Definitional equality for `ModelCat.ofHom`. -/
theorem ofHom_def (f : A →[L] B) : ofHom f = ⟨f⟩ := rfl
/-- Underlying homomorphism of `ModelCat.ofHom`. -/
@[simp, grind =] theorem ofHom_hom (f : A →[L] B) : (ofHom f).hom = f := rfl
/-- Identity morphism in `ModelCat Q` has underlying homomorphism `Language.Hom.id`. -/
@[simp, grind =] theorem id_hom (A : ModelCat.{u, v, w} Q) :
    (𝟙 A : A ⟶ A).hom = Language.Hom.id L A := rfl
/-- Composition in `ModelCat Q` composes underlying `L`-homomorphisms. -/
@[simp, grind =] theorem comp_hom (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).hom = g.hom.comp f.hom := rfl
/-- Extensionality for morphisms in `ModelCat Q`. -/
@[ext] theorem hom_ext {f g : A ⟶ B} (h : ∀ x : A, f.hom x = g.hom x) : f = g := by
  cases f; cases g; exact congrArg Hom.mk (Language.Hom.ext h)
/-- Congruence of underlying functions for equal morphisms in `ModelCat Q`. -/
theorem congr_hom {f g : A ⟶ B} (h : f = g) (x : A) : f.hom x = g.hom x := by subst h; rfl

/-- Convert an `L`-isomorphism `A ≃[L] B` to a categorical isomorphism in `ModelCat Q`. -/
def isoOfEquiv (e : A ≃[L] B) : A ≅ B where
  hom := ofHom e.toHom; inv := ofHom e.symm.toHom
  hom_inv_id := hom_ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := hom_ext fun x ↦ e.apply_symm_apply x
/-- Forward map of `ModelCat.isoOfEquiv`. -/
@[simp, grind =] theorem isoOfEquiv_hom_apply (e : A ≃[L] B) (x : A) :
    (isoOfEquiv e).hom.hom x = e x := rfl

/-- Terminal one-element object `PUnit` in `ModelCat Q`. -/
def punitObj (Q : L.Quasivariety) : ModelCat.{u, v, w} Q := of Q PUnit.{w + 1} (Models.punit Q)
/-- Definitional equality for `ModelCat.punitObj`. -/
theorem punitObj_def (Q : L.Quasivariety) :
    punitObj.{u, v, w} Q = of Q PUnit.{w + 1} (Models.punit Q) := rfl
/-- The carrier of `ModelCat.punitObj Q` is `PUnit`. -/
@[simp, grind =] theorem coe_punitObj (Q : L.Quasivariety) :
    (punitObj.{u, v, w} Q : Type w) = PUnit.{w + 1} := rfl
/-- `ModelCat.punitObj Q` is a terminal object in `ModelCat Q`. -/
def isTerminalPUnitObj (Q : L.Quasivariety) : IsTerminal (punitObj.{u, v, w} Q) :=
  IsTerminal.ofUniqueHom (fun A ↦ ofHom (Language.Hom.terminal L A))
    (fun _ _ ↦ hom_ext fun _ ↦ rfl)

end ModelCat

/-- Forgetful inclusion functor `ModelCat Q ⥤ AlgStructCat L`. -/
def forgetToAlgStruct {L : Language.{u, v}} (Q : L.Quasivariety) :
    ModelCat.{u, v, w} Q ⥤ AlgStructCat.{u, v, w} L where
  obj A := AlgStructCat.of A
  map f := AlgStructCat.ofHom f.hom
/-- Object action of `forgetToAlgStruct Q`. -/
@[simp, grind =] theorem forgetToAlgStruct_obj {L : Language.{u, v}} (Q : L.Quasivariety)
    (A : ModelCat.{u, v, w} Q) : (forgetToAlgStruct Q).obj A = AlgStructCat.of A := rfl
/-- Morphism action of `forgetToAlgStruct Q`. -/
@[simp, grind =] theorem forgetToAlgStruct_map {L : Language.{u, v}} (Q : L.Quasivariety)
    {A B : ModelCat.{u, v, w} Q} (f : A ⟶ B) :
    (forgetToAlgStruct Q).map f = AlgStructCat.ofHom f.hom := rfl
/-- `forgetToAlgStruct Q` is full. -/
instance instFullForgetToAlgStruct {L : Language.{u, v}} (Q : L.Quasivariety) :
    (forgetToAlgStruct.{u, v, w} Q).Full where map_surjective f := ⟨ModelCat.ofHom f.hom, rfl⟩
/-- `forgetToAlgStruct Q` is faithful. -/
instance instFaithfulForgetToAlgStruct {L : Language.{u, v}} (Q : L.Quasivariety) :
    (forgetToAlgStruct.{u, v, w} Q).Faithful where
  map_injective h := ModelCat.hom_ext fun x ↦ AlgStructCat.congr_hom h x

namespace ModelCat
variable {L : Language.{u, v}} {Q : L.Quasivariety} {A B C : ModelCat.{u, v, w} Q}

/-- Convert a categorical isomorphism in `ModelCat Q` to an `L`-isomorphism `A ≃[L] B`. -/
def equivOfIso (e : A ≅ B) : A ≃[L] B :=
  AlgStructCat.equivOfIso ((forgetToAlgStruct Q).mapIso e)
/-- Definitional evaluation of `ModelCat.equivOfIso e`. -/
@[simp, grind =] theorem equivOfIso_apply (e : A ≅ B) (x : A) : equivOfIso e x = e.hom.hom x := rfl

/-- Substructure of compatible sections of `F : J ⥤ ModelCat Q` via `AlgStructCat.sectionsSub`. -/
abbrev sectionsSub {J : Type w'} [Category.{w''} J] (F : J ⥤ ModelCat.{u, v, w} Q) :
    L.Substructure (∀ j : J, F.obj j) :=
  AlgStructCat.sectionsSub (F ⋙ forgetToAlgStruct Q)
/-- Membership characterization for `ModelCat.sectionsSub`. -/
@[simp, grind =] theorem mem_sectionsSub {J : Type w'} [Category.{w''} J]
    (F : J ⥤ ModelCat.{u, v, w} Q) {x : ∀ j, F.obj j} :
    x ∈ sectionsSub F ↔ ∀ ⦃j k : J⦄ (f : j ⟶ k), (F.map f).hom (x j) = x k := Iff.rfl

private def limitCone {J : Type w} [Category.{w'} J] (F : J ⥤ ModelCat.{u, v, w} Q) :
    LimitCone F where
  cone :=
    { pt := of Q (sectionsSub F)
        ((Models.pi fun j ↦ (F.obj j).models).substructure (sectionsSub F))
      π :=
        { app j := ofHom ((Language.Hom.proj L (fun j ↦ (F.obj j : Type w)) j).comp
            (sectionsSub F).subtype.toHom)
          naturality _ _ f := hom_ext fun x ↦ (x.property f).symm } }
  isLimit :=
    { lift c := ofHom
        ⟨fun a ↦ ⟨fun j ↦ (c.π.app j).hom a, fun _ _ f ↦ congr_hom (c.w f) a⟩,
          fun op x ↦ Subtype.ext (funext fun j ↦ (c.π.app j).hom.map_fun op x),
          fun r x hr j ↦ (c.π.app j).hom.map_rel r x hr⟩
      fac _ _ := hom_ext fun _ ↦ rfl
      uniq _ _ hm := hom_ext fun a ↦ Subtype.ext (funext fun j ↦ congr_hom (hm j) a) }

/-- `ModelCat.{u, v, w} Q` has all limits of shape `J : Type w` with `Category.{w'} J`. -/
instance hasLimitsOfSize : HasLimitsOfSize.{w', w} (ModelCat.{u, v, w} Q) where
  has_limits_of_shape _ _ := { has_limit := fun F ↦ ⟨⟨limitCone F⟩⟩ }
/-- `ModelCat.{u, v, w} Q` has all finite limits. -/
instance hasFiniteLimits : HasFiniteLimits (ModelCat.{u, v, w} Q) :=
  hasFiniteLimits_of_hasLimitsOfSize.{0, w} (ModelCat.{u, v, w} Q)

section ExplicitPullback
variable (f : A ⟶ C) (g : B ⟶ C)

/-- Explicit pullback substructure `{(a, b) : A × B | f a = g b}` for a cospan in `ModelCat Q`. -/
abbrev explicitPullbackSub : L.Substructure (A × B) := Hom.pullbackSub f.hom g.hom
/-- Explicit pullback object in `ModelCat Q` with carrier `explicitPullbackSub f g`. -/
def explicitPullbackObj : ModelCat.{u, v, w} Q :=
  of Q (explicitPullbackSub f g) (A.models.pullback f.hom g.hom B.models)
/-- Definitional equality for `explicitPullbackObj`. -/
theorem explicitPullbackObj_def :
    explicitPullbackObj f g =
      of Q (explicitPullbackSub f g) (A.models.pullback f.hom g.hom B.models) := rfl
/-- Explicit first projection from `explicitPullbackObj f g` to `A`. -/
def explicitPullbackFst : explicitPullbackObj f g ⟶ A :=
  ofHom ((Language.Hom.fst L A B).comp (explicitPullbackSub f g).subtype.toHom)
/-- Explicit second projection from `explicitPullbackObj f g` to `B`. -/
def explicitPullbackSnd : explicitPullbackObj f g ⟶ B :=
  ofHom ((Language.Hom.snd L A B).comp (explicitPullbackSub f g).subtype.toHom)
/-- Evaluating `explicitPullbackFst f g` yields the first coordinate. -/
@[simp, grind =] theorem explicitPullbackFst_apply (p : explicitPullbackObj f g) :
    (explicitPullbackFst f g).hom p = p.val.1 := rfl
/-- Evaluating `explicitPullbackSnd f g` yields the second coordinate. -/
@[simp, grind =] theorem explicitPullbackSnd_apply (p : explicitPullbackObj f g) :
    (explicitPullbackSnd f g).hom p = p.val.2 := rfl
/-- Explicit pullback cone on `explicitPullbackObj f g`. -/
def explicitPullbackCone : PullbackCone f g :=
  PullbackCone.mk (explicitPullbackFst f g) (explicitPullbackSnd f g) (hom_ext fun p ↦ p.property)
/-- Limit proof for `explicitPullbackCone f g`. -/
def explicitPullbackIsLimit : IsLimit (explicitPullbackCone f g) :=
  PullbackCone.IsLimit.mk (W := explicitPullbackObj f g)
    (fst := explicitPullbackFst f g) (snd := explicitPullbackSnd f g)
    (hom_ext fun (p : explicitPullbackObj f g) ↦ p.property)
    (fun s ↦ ofHom
      ⟨fun a ↦ ⟨(s.fst.hom a, s.snd.hom a), congr_hom s.condition a⟩,
        fun op x ↦ Subtype.ext (Prod.ext (s.fst.hom.map_fun op x) (s.snd.hom.map_fun op x)),
        fun r x hr ↦ ⟨s.fst.hom.map_rel r x hr, s.snd.hom.map_rel r x hr⟩⟩)
    (fun _ ↦ hom_ext fun _ ↦ rfl) (fun _ ↦ hom_ext fun _ ↦ rfl)
    (fun _ _ hm₁ hm₂ ↦ hom_ext fun a ↦ Subtype.ext (Prod.ext (congr_hom hm₁ a) (congr_hom hm₂ a)))

end ExplicitPullback
end ModelCat
end Quasivariety

namespace Variety
variable {L : Language.{u, v}}

/-- Category of models of `V`, defined as `Quasivariety.ModelCat V.toQuasivariety`. -/
abbrev ModelCat (V : L.Variety) := Quasivariety.ModelCat.{u, v, w} V.toQuasivariety
/-- Construct an object of `Variety.ModelCat V` from a proof of `V.Models M`. -/
def ModelCat.of (V : L.Variety) (M : Type w) [L.Structure M] (hM : V.Models M) :
    ModelCat.{u, v, w} V :=
  Quasivariety.ModelCat.of V.toQuasivariety M ((V.toQuasivariety_models_iff M).mpr hM)
/-- Definitional equality for `Variety.ModelCat.of`. -/
theorem ModelCat.of_def (V : L.Variety) (M : Type w) [L.Structure M] (hM : V.Models M) :
    ModelCat.of V M hM =
      Quasivariety.ModelCat.of V.toQuasivariety M ((V.toQuasivariety_models_iff M).mpr hM) := rfl
/-- Carrier coercion of `Variety.ModelCat.of`. -/
@[simp, grind =] theorem ModelCat.coe_of (V : L.Variety) (M : Type w) [L.Structure M]
    (hM : V.Models M) : (ModelCat.of V M hM : Type w) = M := rfl
/-- Extract `V.Models A` from an object `A : Variety.ModelCat V`. -/
theorem ModelCat.models_variety {V : L.Variety} (A : ModelCat.{u, v, w} V) : V.Models A :=
  (V.toQuasivariety_models_iff A).mp A.models
/-- Reflexive equivalence between `Variety.ModelCat V` and `Quasivariety.ModelCat`. -/
def modelCatEquiv (V : L.Variety) :
    ModelCat.{u, v, w} V ≌ Quasivariety.ModelCat.{u, v, w} V.toQuasivariety :=
  CategoryTheory.Equivalence.refl
/-- Definitional equality for `Variety.modelCatEquiv`. -/
theorem modelCatEquiv_def (V : L.Variety) :
    modelCatEquiv.{u, v, w} V = CategoryTheory.Equivalence.refl := rfl

end Variety

namespace Quasivariety

section VarietyInclusion
variable {L : Language.{u, v}} {Q : L.Quasivariety} {V : L.Variety}
  (hQV : ∀ ⦃M : Type w⦄ [L.Structure M], Q.Models M → V.Models M)

/-- Fully faithful inclusion `Q.ModelCat ⥤ V.ModelCat` when every `Q`-model is a `V`-model. -/
def toVarietyInclusion : ModelCat.{u, v, w} Q ⥤ Variety.ModelCat.{u, v, w} V where
  obj A := Variety.ModelCat.of V A (hQV A.models)
  map f := ModelCat.ofHom f.hom
/-- Object carrier of `toVarietyInclusion hQV`. -/
@[simp, grind =] theorem toVarietyInclusion_obj_carrier (A : ModelCat.{u, v, w} Q) :
    ((toVarietyInclusion hQV).obj A : Type w) = A := rfl
/-- Morphism action of `toVarietyInclusion hQV`. -/
@[simp, grind =] theorem toVarietyInclusion_map_hom {A B : ModelCat.{u, v, w} Q} (f : A ⟶ B) :
    ((toVarietyInclusion hQV).map f).hom = f.hom := rfl
/-- `toVarietyInclusion hQV` is full. -/
instance instFullToVarietyInclusion : (toVarietyInclusion hQV).Full where
  map_surjective f := ⟨ModelCat.ofHom f.hom, rfl⟩
/-- `toVarietyInclusion hQV` is faithful. -/
instance instFaithfulToVarietyInclusion : (toVarietyInclusion hQV).Faithful where
  map_injective h := ModelCat.hom_ext fun x ↦ ModelCat.congr_hom h x
/-- An object `X` lies in the essential image of `toVarietyInclusion hQV` iff `Q.Models X`. -/
theorem mem_essImage_toVarietyInclusion_iff (X : Variety.ModelCat.{u, v, w} V) :
    (toVarietyInclusion hQV).essImage X ↔ Q.Models X :=
  ⟨fun ⟨A, ⟨e⟩⟩ ↦ A.models.of_equiv (ModelCat.equivOfIso e),
    fun hX ↦ ⟨ModelCat.of Q X hX, ⟨Iso.refl _⟩⟩⟩

end VarietyInclusion

/-! ### Minimal `Q`-Congruences and Reflectivity -/

section QCongAndReflective
variable {L : Language.{u, v}}

section QCong
variable {M : Type w} [L.Structure M]

/-- Minimal `Q`-congruence on `M` above `c`: infimum of congruences `d ≥ c` with `Q`-quotient. -/
def qCong (Q : L.Quasivariety) (c : L.Congruence M) : L.Congruence M :=
  sInf {d : L.Congruence M | c ≤ d ∧ Q.Models d.Quotient}
/-- Definitional equality for `Quasivariety.qCong`. -/
theorem qCong_def (Q : L.Quasivariety) (c : L.Congruence M) :
    qCong Q c = sInf {d : L.Congruence M | c ≤ d ∧ Q.Models d.Quotient} := rfl
/-- Every congruence `c` lies below `qCong Q c`. -/
theorem le_qCong (Q : L.Quasivariety) (c : L.Congruence M) : c ≤ qCong Q c :=
  le_sInf fun _ hd ↦ hd.1
/-- The quotient `(qCong Q c).Quotient` always models `Q` (embeds in product of `Q`-quotients). -/
theorem qCong_models (Q : L.Quasivariety) (c : L.Congruence M) :
    Q.Models (qCong Q c).Quotient := by
  let S := {d : L.Congruence M | c ≤ d ∧ Q.Models d.Quotient}
  let φ : M →[L] ∀ d : S, d.val.Quotient := Language.Hom.pi fun d ↦ d.val.quotMk
  have hker : qCong Q c = Congruence.ker φ := by
    ext x y
    simp only [qCong_def, Congruence.sInf_rel, Congruence.ker_rel, funext_iff, φ,
      Language.Hom.pi_apply, Congruence.quotMk_eq_iff, Subtype.forall]; rfl
  exact (Models.pi fun d : S ↦ d.property.2).of_injective ((qCong Q c).lift φ hker.le)
    ((Congruence.injective_lift_iff hker.le).mpr hker)
/-- Minimality of `qCong Q c`: for `d` with `Q`-quotient, `qCong Q c ≤ d ↔ c ≤ d`. -/
@[simp, grind =] theorem qCong_le_iff {Q : L.Quasivariety} {c d : L.Congruence M}
    (hd : Q.Models d.Quotient) : qCong Q c ≤ d ↔ c ≤ d :=
  ⟨(le_qCong Q c).trans, fun hcd ↦ sInf_le ⟨hcd, hd⟩⟩
/-- Any `φ : M →[L] N` into a `Q`-model `N` factoring through `c` factors through `qCong Q c`. -/
theorem qCong_le_ker_of_models {Q : L.Quasivariety} {N : Type w'} [L.Structure N]
    {c : L.Congruence M} {φ : M →[L] N} (hN : Q.Models N) (hc : c ≤ Congruence.ker φ) :
    qCong Q c ≤ Congruence.ker φ :=
  (qCong_le_iff (hN.of_injective (Congruence.kerLift φ) (Congruence.kerLift_injective φ))).mpr hc

end QCong

section Reflect
variable (Q : L.Quasivariety)

/-- Reflection object of `A : AlgStructCat L` in `ModelCat Q`. -/
def reflectObj (A : AlgStructCat.{u, v, w} L) : ModelCat.{u, v, w} Q :=
  ModelCat.of Q (qCong Q (⊥ : L.Congruence A)).Quotient (qCong_models Q ⊥)
/-- Definitional equality for `reflectObj`. -/
theorem reflectObj_def (A : AlgStructCat.{u, v, w} L) :
    reflectObj Q A = ModelCat.of Q (qCong Q (⊥ : L.Congruence A)).Quotient (qCong_models Q ⊥) := rfl
/-- Unit homomorphism `A ⟶ forgetToAlgStruct.obj (reflectObj Q A)` of reflection into `Q`. -/
def reflectUnit (A : AlgStructCat.{u, v, w} L) :
    A ⟶ (forgetToAlgStruct Q).obj (reflectObj Q A) :=
  AlgStructCat.ofHom (qCong Q (⊥ : L.Congruence A)).quotMk
/-- Definitional equality for `reflectUnit`. -/
theorem reflectUnit_def (A : AlgStructCat.{u, v, w} L) :
    reflectUnit Q A = AlgStructCat.ofHom (qCong Q (⊥ : L.Congruence A)).quotMk := rfl
/-- Reflector functor `AlgStructCat L ⥤ ModelCat Q` left adjoint to `forgetToAlgStruct Q`. -/
def reflectorToAlgStruct : AlgStructCat.{u, v, w} L ⥤ ModelCat.{u, v, w} Q where
  obj A := reflectObj Q A
  map f := ModelCat.ofHom ((qCong Q ⊥).lift ((reflectUnit Q _).hom.comp f.hom)
    (qCong_le_ker_of_models (reflectObj Q _).models bot_le))
  map_id _ := ModelCat.hom_ext fun q ↦ Congruence.induction_on q fun _ ↦ rfl
  map_comp _ _ := ModelCat.hom_ext fun q ↦ Congruence.induction_on q fun _ ↦ rfl
/-- Object action of `reflectorToAlgStruct Q`. -/
@[simp, grind =] theorem reflectorToAlgStruct_obj (A : AlgStructCat.{u, v, w} L) :
    (reflectorToAlgStruct Q).obj A = reflectObj Q A := rfl

end Reflect

/-- Universal lift of `f : A →[L] B` into a `Q`-model `B` along `reflectUnit`. -/
def reflectLift {Q : L.Quasivariety} {A : AlgStructCat.{u, v, w} L}
    {B : ModelCat.{u, v, w'} Q} (f : A →[L] B) : reflectObj Q A →[L] B :=
  (qCong Q (⊥ : L.Congruence A)).lift f (qCong_le_ker_of_models B.models bot_le)
/-- Definitional unfolding of `reflectLift`. -/
theorem reflectLift_def {Q : L.Quasivariety} {A : AlgStructCat.{u, v, w} L}
    {B : ModelCat.{u, v, w'} Q} (f : A →[L] B) :
    reflectLift f =
      (qCong Q (⊥ : L.Congruence A)).lift f (qCong_le_ker_of_models B.models bot_le) := rfl
/-- Evaluating `reflectLift f` on the quotient class of `a : A` returns `f a`. -/
@[simp, grind =] theorem reflectLift_toQuotient {Q : L.Quasivariety}
    {A : AlgStructCat.{u, v, w} L} {B : ModelCat.{u, v, w'} Q} (f : A →[L] B) (a : A) :
    reflectLift f ((qCong Q (⊥ : L.Congruence A)).toQuotient a) = f a := rfl
/-- Evaluating `reflectLift f` on `quotMk a` returns `f a`. -/
@[grind =] theorem reflectLift_quotMk {Q : L.Quasivariety} {A : AlgStructCat.{u, v, w} L}
    {B : ModelCat.{u, v, w'} Q} (f : A →[L] B) (a : A) :
    reflectLift f ((qCong Q (⊥ : L.Congruence A)).quotMk a) = f a := rfl

/-- Adjunction `reflectorToAlgStruct Q ⊣ forgetToAlgStruct Q`. -/
def reflectorAdjunctionToAlgStruct (Q : L.Quasivariety) :
    reflectorToAlgStruct.{u, v, w} Q ⊣ forgetToAlgStruct.{u, v, w} Q :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun g := AlgStructCat.ofHom (g.hom.comp (qCong Q ⊥).quotMk)
          invFun f := ModelCat.ofHom (reflectLift f.hom)
          left_inv _ := ModelCat.hom_ext fun q ↦ Congruence.induction_on q fun _ ↦ rfl
          right_inv _ := AlgStructCat.hom_ext fun _ ↦ rfl }
      homEquiv_naturality_left_symm _ _ :=
        ModelCat.hom_ext fun q ↦ Congruence.induction_on q fun _ ↦ rfl
      homEquiv_naturality_right _ _ := AlgStructCat.hom_ext fun _ ↦ rfl }

/-- `forgetToAlgStruct Q : ModelCat Q ⥤ AlgStructCat L` is reflective. -/
instance instReflectiveForgetToAlgStruct (Q : L.Quasivariety) :
    Reflective (forgetToAlgStruct.{u, v, w} Q) where
  L := reflectorToAlgStruct Q; adj := reflectorAdjunctionToAlgStruct Q
/-- `forgetToAlgStruct Q` preserves limits of every size. -/
instance instPreservesLimitsForgetToAlgStruct (Q : L.Quasivariety) :
    PreservesLimitsOfSize.{w', w''} (forgetToAlgStruct.{u, v, w} Q) :=
  Adjunction.rightAdjoint_preservesLimits (reflectorAdjunctionToAlgStruct Q)

section VarietyReflect
variable {Q : L.Quasivariety} {V : L.Variety}

/-- Reflector functor `Variety.ModelCat V ⥤ ModelCat Q` left adjoint to `toVarietyInclusion`. -/
def reflectorToVariety : Variety.ModelCat.{u, v, w} V ⥤ ModelCat.{u, v, w} Q :=
  forgetToAlgStruct V.toQuasivariety ⋙ reflectorToAlgStruct Q
/-- Definitional equality for `reflectorToVariety`. -/
theorem reflectorToVariety_def :
    reflectorToVariety.{u, v, w} (Q := Q) (V := V) =
      forgetToAlgStruct V.toQuasivariety ⋙ reflectorToAlgStruct Q := rfl

variable (hQV : ∀ ⦃M : Type w⦄ [L.Structure M], Q.Models M → V.Models M)

/-- Adjunction `reflectorToVariety ⊣ toVarietyInclusion hQV`. -/
def reflectorAdjunctionToVariety :
    reflectorToVariety.{u, v, w} (Q := Q) (V := V) ⊣ toVarietyInclusion hQV :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun g := ModelCat.ofHom (g.hom.comp (qCong Q ⊥).quotMk)
          invFun f := ModelCat.ofHom (reflectLift f.hom)
          left_inv _ := ModelCat.hom_ext fun q ↦ Congruence.induction_on q fun _ ↦ rfl
          right_inv _ := ModelCat.hom_ext fun _ ↦ rfl }
      homEquiv_naturality_left_symm _ _ :=
        ModelCat.hom_ext fun q ↦ Congruence.induction_on q fun _ ↦ rfl
      homEquiv_naturality_right _ _ := ModelCat.hom_ext fun _ ↦ rfl }
/-- `toVarietyInclusion hQV : ModelCat Q ⥤ Variety.ModelCat V` is reflective. -/
instance instReflectiveToVarietyInclusion : Reflective (toVarietyInclusion hQV) where
  L := reflectorToVariety; adj := reflectorAdjunctionToVariety hQV
/-- `toVarietyInclusion hQV` preserves limits of every size. -/
instance instPreservesLimitsToVarietyInclusion :
    PreservesLimitsOfSize.{w', w''} (toVarietyInclusion hQV) :=
  Adjunction.rightAdjoint_preservesLimits (reflectorAdjunctionToVariety hQV)

end VarietyReflect
end QCongAndReflective

/-! ### Coequalizers, Free Algebras, Initial Objects, Coproducts, and Colimits -/

section Colimits
variable {L : Language.{u, v}}

/-- `ModelCat.{u, v, w} Q` has coequalizers in every carrier universe `w`, via `qCong`. -/
instance ModelCat.hasCoequalizers (Q : L.Quasivariety) :
    HasCoequalizers (ModelCat.{u, v, w} Q) := by
  have : ∀ {A B : ModelCat.{u, v, w} Q} (f g : A ⟶ B), HasColimit (parallelPair f g) := by
    intro A B f g
    let c₀ : L.Congruence B :=
      Congruence.conGen fun y₁ y₂ : B ↦ ∃ x : A, f.hom x = y₁ ∧ g.hom x = y₂
    let c := qCong Q c₀
    have hw : f ≫ ModelCat.ofHom c.quotMk =
        (g ≫ ModelCat.ofHom c.quotMk : A ⟶ ModelCat.of Q c.Quotient (qCong_models Q c₀)) :=
      ModelCat.hom_ext fun x ↦ Congruence.quotMk_eq_iff.mpr
        (le_qCong Q c₀ (Congruence.le_conGen_of_rel ⟨x, rfl, rfl⟩))
    have hle (s : Cofork f g) : c ≤ Congruence.ker s.π.hom :=
      qCong_le_ker_of_models s.pt.models <| Congruence.conGen_le_iff.mpr fun _ _ ⟨x, hx₁, hx₂⟩ ↦ by
        rw [Congruence.ker_rel, ← hx₁, ← hx₂]; exact ModelCat.congr_hom s.condition x
    refine ⟨⟨⟨Cofork.ofπ (P := ModelCat.of Q c.Quotient (qCong_models Q c₀))
        (ModelCat.ofHom c.quotMk) hw,
      Cofork.IsColimit.mk _ (fun s ↦ ModelCat.ofHom (c.lift s.π.hom (hle s)))
        (fun _ ↦ ModelCat.hom_ext fun _ ↦ rfl)
        (fun _ _ hm ↦ ModelCat.hom_ext fun q ↦ Congruence.induction_on q fun y ↦
          ModelCat.congr_hom hm y)⟩⟩⟩
  exact hasCoequalizers_of_hasColimit_parallelPair (ModelCat.{u, v, w} Q)

section Free
variable (Q : L.Quasivariety) (α : Type w)

/-- The free `Q`-model on a type of generators `α` (reflection of `L.Term α`). -/
def freeObj : ModelCat.{u, v, max u w} Q := reflectObj Q (AlgStructCat.of (L.Term α))
/-- Definitional equality for `freeObj`. -/
theorem freeObj_def : freeObj Q α = reflectObj Q (AlgStructCat.of (L.Term α)) := rfl
/-- Canonical generator insertion `α → freeObj Q α`. -/
def freeVar (a : α) : freeObj Q α := (qCong Q (⊥ : L.Congruence (L.Term α))).quotMk (Term.var a)
/-- Definitional equality for `freeVar`. -/
theorem freeVar_def (a : α) :
    freeVar Q α a = (qCong Q (⊥ : L.Congruence (L.Term α))).quotMk (Term.var a) := rfl

end Free

/-- Universal lift `freeObj Q α →[L] B` of a valuation `v : α → B` into any `Q`-model `B`. -/
def freeLift {Q : L.Quasivariety} {α : Type w} {B : ModelCat.{u, v, w'} Q} (v : α → B) :
    freeObj Q α →[L] B := reflectLift (Term.evalHom v)
/-- Definitional equality for `freeLift`. -/
theorem freeLift_def {Q : L.Quasivariety} {α : Type w} {B : ModelCat.{u, v, w'} Q} (v : α → B) :
    freeLift v = reflectLift (Term.evalHom v) := rfl
/-- Evaluating `freeLift v` on a generator `freeVar Q α a` returns `v a`. -/
@[simp, grind =] theorem freeLift_freeVar {Q : L.Quasivariety} {α : Type w}
    {B : ModelCat.{u, v, w'} Q} (v : α → B) (a : α) : freeLift v (freeVar Q α a) = v a := rfl
/-- Two `L`-homomorphisms out of `freeObj Q α` are equal iff they agree on all generators. -/
theorem freeObj_hom_ext {Q : L.Quasivariety} {α : Type w} {B : Type w'} [L.Structure B]
    {φ ψ : freeObj Q α →[L] B} (h : ∀ a : α, φ (freeVar Q α a) = ψ (freeVar Q α a)) : φ = ψ :=
  Congruence.hom_ext (Term.hom_ext h)

/-- Functorial action of `Quasivariety.freeObj Q` on generator maps `σ : X → Y`. -/
def freeMap {L : Language.{u, v}} (Q : L.Quasivariety) {X : Type w} {Y : Type w'}
    (σ : X → Y) : freeObj Q X →[L] freeObj Q Y :=
  freeLift (B := freeObj Q Y) (fun x ↦ freeVar Q Y (σ x))

/-- Definitional equality for `Quasivariety.freeMap`. -/
theorem freeMap_def {L : Language.{u, v}} (Q : L.Quasivariety) {X : Type w} {Y : Type w'}
    (σ : X → Y) :
    freeMap Q σ = freeLift (B := freeObj Q Y) (fun x ↦ freeVar Q Y (σ x)) := rfl

/-- `Quasivariety.freeMap Q σ` maps `freeVar Q X x` to `freeVar Q Y (σ x)`. -/
@[simp, grind =] theorem freeMap_freeVar {L : Language.{u, v}} (Q : L.Quasivariety)
    {X : Type w} {Y : Type w'} (σ : X → Y) (x : X) :
    freeMap Q σ (freeVar Q X x) = freeVar Q Y (σ x) :=
  freeLift_freeVar _ x

/-- `Quasivariety.freeMap Q` preserves identity maps. -/
theorem freeMap_id {L : Language.{u, v}} (Q : L.Quasivariety) (X : Type w) :
    freeMap Q (id : X → X) = Hom.id L (freeObj Q X) :=
  freeObj_hom_ext fun x ↦ freeMap_freeVar Q id x

/-- `Quasivariety.freeMap Q` preserves composition of generator maps across universes. -/
theorem freeMap_comp {L : Language.{u, v}} (Q : L.Quasivariety) {X : Type w} {Y : Type w'}
    {Z : Type w''} (τ : Y → Z) (σ : X → Y) :
    freeMap Q (τ ∘ σ) = (freeMap Q τ).comp (freeMap Q σ) :=
  freeObj_hom_ext fun x ↦ by
    rw [freeMap_freeVar, Hom.comp_apply, freeMap_freeVar, freeMap_freeVar, Function.comp_apply]

/-- A left-invertible generator map induces an injective homomorphism on
`Quasivariety.freeObj`. -/
theorem freeMap_injective_of_leftInverse {L : Language.{u, v}} (Q : L.Quasivariety)
    {X : Type w} {Y : Type w'} {j : X → Y} {r : Y → X} (hrj : Function.LeftInverse r j) :
    Function.Injective (freeMap Q j) := by
  have hcomp : (freeMap Q r).comp (freeMap Q j) = Hom.id L (freeObj Q X) := by
    rw [← freeMap_comp, show r ∘ j = id from funext hrj, freeMap_id]
  exact Function.LeftInverse.injective fun a ↦ DFunLike.congr_fun hcomp a

/-- Evaluating `Term.evalHom (freeVar Q X)` on a term `t` yields its congruence class in
`freeObj Q X`. -/
theorem evalHom_freeVar_apply {L : Language.{u, v}} (Q : L.Quasivariety) (X : Type w)
    (t : L.Term X) :
    Term.evalHom (L := L) (freeVar Q X) t =
      (qCong Q (⊥ : L.Congruence (L.Term X))).quotMk t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    change Structure.funMap f (fun i ↦ Term.evalHom (L := L) (freeVar Q X) (ts i)) =
      (qCong Q (⊥ : L.Congruence (L.Term X))).quotMk (Term.func f ts)
    have hts : (fun i ↦ Term.evalHom (L := L) (freeVar Q X) (ts i)) =
        fun i ↦ (qCong Q (⊥ : L.Congruence (L.Term X))).quotMk (ts i) := funext ih
    rw [hts]
    exact ((qCong Q (⊥ : L.Congruence (L.Term X))).quotMk.map_fun f ts).symm

/-- `Term.evalHom (freeVar Q X)` is surjective onto `freeObj Q X`. -/
theorem evalHom_freeVar_surjective {L : Language.{u, v}} (Q : L.Quasivariety) (X : Type w) :
    Function.Surjective (Term.evalHom (L := L) (freeVar Q X)) := fun y ↦ by
  obtain ⟨t, ht⟩ := (qCong Q (⊥ : L.Congruence (L.Term X))).quotMk_surjective y
  exact ⟨t, (evalHom_freeVar_apply Q X t).trans ht⟩

/-- `Quasivariety.freeMap Q σ` commutes with term realization on generators `freeVar Q X`. -/
theorem freeMap_realize_freeVar {L : Language.{u, v}} (Q : L.Quasivariety)
    {X : Type w} {Y : Type w'} (σ : X → Y) (t : L.Term X) :
    freeMap Q σ (t.realize (freeVar Q X)) = t.realize (freeVar Q Y ∘ σ) := by
  have hhom : (freeMap Q σ).comp (Term.evalHom (freeVar Q X)) =
      Term.evalHom (freeVar Q Y ∘ σ) :=
    Term.hom_ext fun x ↦ freeMap_freeVar Q σ x
  exact DFunLike.congr_fun hhom t

/-- Finite-generator reduction for free objects in a quasivariety: if a finitary
quasi-identity `q` holds in `freeObj Q (Fin k)` for every `k : ℕ`, then `q` holds in
`freeObj Q X` for every generator type `X`. -/
theorem holds_of_forall_fin_freeObj {L : Language.{u, v}} (Q : L.Quasivariety)
    (q : L.QuasiIdentity) (hq : ∀ k : ℕ, q.Holds (freeObj Q (Fin k))) (X : Type w) :
    q.Holds (freeObj Q X) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl hX =>
    let j : Fin 0 → X := Fin.elim0
    let r : X → Fin 0 := isEmptyElim
    have hjr : Function.LeftInverse j r := fun x ↦ isEmptyElim x
    exact (hq 0).of_injective (freeMap Q r) (freeMap_injective_of_leftInverse Q hjr)
  | inr hX =>
    obtain ⟨x₀⟩ := hX
    intro v hv
    choose t ht using fun i : Fin q.arity ↦ evalHom_freeVar_surjective Q X (v i)
    let S : Finset X := insert x₀ (Finset.univ.biUnion fun i : Fin q.arity ↦ (t i).varFinset)
    let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
    let j : Fin (Fintype.card S) → X := fun a ↦ (e.symm a).val
    let r : X → Fin (Fintype.card S) := fun x ↦
      if hx : x ∈ S then e ⟨x, hx⟩ else e ⟨x₀, Finset.mem_insert_self x₀ _⟩
    have hrj : Function.LeftInverse r j := fun a ↦ by
      dsimp only [r, j]
      rw [dite_eq_left (e.symm a).property]
      exact e.apply_symm_apply a
    have hjr : ∀ x ∈ S, j (r x) = x := fun x hx ↦ by
      dsimp only [r, j]
      rw [dite_eq_left hx]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    let u : Fin q.arity → freeObj Q (Fin (Fintype.card S)) := fun i ↦ freeMap Q r (v i)
    have hju : freeMap Q j ∘ u = v := funext fun i ↦ by
      dsimp only [u, Function.comp_apply]
      rw [← ht i]
      change freeMap Q j (freeMap Q r ((t i).realize (freeVar Q X))) =
        (t i).realize (freeVar Q X)
      rw [← Hom.comp_apply, ← freeMap_comp, freeMap_realize_freeVar]
      refine Term.realize_congr_varFinset (t i) fun x hx ↦ ?_
      have hxS : x ∈ S := Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
      exact congrArg (freeVar Q X) (hjr x hxS)
    have hinj : Function.Injective (freeMap Q j) := freeMap_injective_of_leftInverse Q hrj
    have hu_prem : ∀ p ∈ q.premises, p.1.realize u = p.2.realize u := fun p hp ↦ hinj <| by
      rw [← HomClass.realize_term (freeMap Q j), ← HomClass.realize_term (freeMap Q j), hju]
      exact hv p hp
    have hu_concl : q.lhs.realize u = q.rhs.realize u := hq (Fintype.card S) u hu_prem
    have hconcl := congrArg (freeMap Q j) hu_concl
    rw [← HomClass.realize_term (freeMap Q j), ← HomClass.realize_term (freeMap Q j),
      hju] at hconcl
    exact hconcl

/-- `freeObj Q PEmpty.{w + 1}` is initial in `ModelCat.{u, v, max u w} Q`. -/
def isInitialFreeEmpty (Q : L.Quasivariety) : IsInitial (freeObj Q PEmpty.{w + 1}) :=
  IsInitial.ofUniqueHom (fun _ ↦ ModelCat.ofHom (freeLift PEmpty.elim))
    (fun _ _ ↦ ModelCat.hom_ext fun q ↦ DFunLike.congr_fun
      (freeObj_hom_ext fun a ↦ PEmpty.elim a) q)
/-- `ModelCat.{u, v, max u w} Q` has an initial object. -/
instance ModelCat.hasInitial (Q : L.Quasivariety) :
    HasInitial (ModelCat.{u, v, max u w} Q) := (isInitialFreeEmpty Q).hasInitial

section Coprod
variable {J : Type w'}

/-- Generating relation on `L.Term (Σ j, A j)` equating formal and summand operations. -/
def coprodRel {Q : L.Quasivariety} (A : J → ModelCat.{u, v, w} Q)
    (t₁ t₂ : L.Term (Σ j : J, A j)) : Prop :=
  ∃ (j : J) (n : ℕ) (f : L.Functions n) (x : Fin n → A j),
    t₁ = Term.func f (fun i ↦ Term.var ⟨j, x i⟩) ∧ t₂ = Term.var ⟨j, Structure.funMap f x⟩
/-- Definitional equality for `coprodRel`. -/
theorem coprodRel_def {Q : L.Quasivariety} (A : J → ModelCat.{u, v, w} Q)
    (t₁ t₂ : L.Term (Σ j : J, A j)) :
    coprodRel A t₁ t₂ = ∃ (j : J) (n : ℕ) (f : L.Functions n) (x : Fin n → A j),
      t₁ = Term.func f (fun i ↦ Term.var ⟨j, x i⟩) ∧ t₂ = Term.var ⟨j, Structure.funMap f x⟩ := rfl
/-- Minimal `Q`-congruence on `L.Term (Σ j, A j)` generated by `coprodRel A`. -/
def coprodCong (Q : L.Quasivariety) (A : J → ModelCat.{u, v, w} Q) :
    L.Congruence (L.Term (Σ j : J, A j)) := qCong Q (Congruence.conGen (coprodRel A))
/-- Definitional equality for `coprodCong`. -/
theorem coprodCong_def (Q : L.Quasivariety) (A : J → ModelCat.{u, v, w} Q) :
    coprodCong Q A = qCong Q (Congruence.conGen (coprodRel A)) := rfl

end Coprod

/-- Explicit coproduct object of a family `A : J → ModelCat.{u, v, max u w} Q`. -/
def coprodObj {J : Type (max u w)} (Q : L.Quasivariety)
    (A : J → ModelCat.{u, v, max u w} Q) : ModelCat.{u, v, max u w} Q :=
  ModelCat.of Q (coprodCong Q A).Quotient (qCong_models Q _)
/-- Definitional equality for `coprodObj`. -/
theorem coprodObj_def {J : Type (max u w)} (Q : L.Quasivariety)
    (A : J → ModelCat.{u, v, max u w} Q) :
    coprodObj Q A = ModelCat.of Q (coprodCong Q A).Quotient (qCong_models Q _) := rfl

section AlgebraicColimits
variable [L.IsAlgebraic] (Q : L.Quasivariety)

/-- Canonical coproduct injection `A j ⟶ coprodObj Q A`. -/
def coprodInl {J : Type (max u w)} (A : J → ModelCat.{u, v, max u w} Q) (j : J) :
    A j ⟶ coprodObj Q A :=
  ModelCat.ofHom
    ⟨fun x ↦ (coprodCong Q A).quotMk (Term.var ⟨j, x⟩),
      fun {_} f x ↦ by
        change (coprodCong Q A).quotMk (Term.var ⟨j, Structure.funMap f x⟩) =
          Structure.funMap f (fun i ↦ (coprodCong Q A).quotMk (Term.var ⟨j, x i⟩))
        rw [Congruence.funMap_quotMk]
        exact Congruence.quotMk_eq_iff.mpr ((coprodCong Q A).symm
          (le_qCong Q _ (Congruence.le_conGen_of_rel ⟨j, _, f, x, rfl, rfl⟩))),
      fun {_} r _ _ ↦ isEmptyElim r⟩
/-- Evaluating `coprodInl Q A j` inserts a generator variable in `(coprodCong Q A).Quotient`. -/
@[simp, grind =] theorem coprodInl_apply {J : Type (max u w)}
    (A : J → ModelCat.{u, v, max u w} Q) (j : J) (x : A j) :
    (coprodInl Q A j).hom x = (coprodCong Q A).quotMk (Term.var ⟨j, x⟩) := rfl
/-- Universal coproduct cocone over `A : J → ModelCat.{u, v, max u w} Q`. -/
def coprodColimitCocone {J : Type (max u w)} (A : J → ModelCat.{u, v, max u w} Q) :
    ColimitCocone (Discrete.functor A) where
  cocone := Cofan.mk (coprodObj Q A) (coprodInl Q A)
  isColimit :=
    Cofan.IsColimit.mk _
      (fun s ↦
        let φ : L.Term (Σ j : J, A j) →[L] s.pt := Term.evalHom fun ⟨j, x⟩ ↦ (s.ι.app ⟨j⟩).hom x
        have hle : coprodCong Q A ≤ Congruence.ker φ :=
          qCong_le_ker_of_models s.pt.models <| Congruence.conGen_le_iff.mpr <| by
            rintro _ _ ⟨j, n, f, x, rfl, rfl⟩
            change Structure.funMap f (fun i ↦ (s.ι.app ⟨j⟩).hom (x i)) =
              (s.ι.app ⟨j⟩).hom (Structure.funMap f x)
            exact ((s.ι.app ⟨j⟩).hom.map_fun f x).symm
        ModelCat.ofHom ((coprodCong Q A).lift φ hle))
      (fun _ _ ↦ ModelCat.hom_ext fun _ ↦ rfl)
      (fun _ _ hm ↦ ModelCat.hom_ext fun q ↦ DFunLike.congr_fun
        (Congruence.hom_ext (Term.hom_ext fun ⟨j, x⟩ ↦ ModelCat.congr_hom (hm j) x)) q)

/-- `ModelCat.{u, v, max u w} Q` has all `(max u w)`-indexed coproducts. -/
instance ModelCat.hasCoproducts : HasCoproducts.{max u w} (ModelCat.{u, v, max u w} Q) :=
  { hasColimitsOfShape_discrete := fun _ ↦ ⟨fun F ↦ by
      have : HasColimit (Discrete.functor fun j ↦ F.obj ⟨j⟩) := ⟨⟨coprodColimitCocone Q _⟩⟩
      exact hasColimit_of_iso (F := Discrete.functor fun j ↦ F.obj ⟨j⟩) (G := F)
        (Discrete.natIso fun ⟨j⟩ ↦ Iso.refl (F.obj ⟨j⟩))⟩ }
/-- `ModelCat.{u, v, max u w} Q` has coproducts of shape `J` for any `J : Type w`. -/
instance ModelCat.hasCoproductsOfShape (J : Type w) :
    HasCoproductsOfShape J (ModelCat.{u, v, max u w} Q) :=
  hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
/-- `ModelCat.{u, v, max u w} Q` has all `(max u w)`-small colimits. -/
instance ModelCat.hasColimitsOfSize :
    HasColimitsOfSize.{max u w, max u w} (ModelCat.{u, v, max u w} Q) :=
  has_colimits_of_hasCoequalizers_and_coproducts
/-- `ModelCat.{u, v, max u w} Q` has all finite colimits. -/
instance ModelCat.hasFiniteColimits : HasFiniteColimits (ModelCat.{u, v, max u w} Q) :=
  hasFiniteColimits_of_hasColimitsOfSize (ModelCat.{u, v, max u w} Q)
/-- `ModelCat.{u, v, max u w} Q` has finite coproducts. -/
instance ModelCat.hasFiniteCoproducts : HasFiniteCoproducts (ModelCat.{u, v, max u w} Q) :=
  hasFiniteCoproducts_of_hasCoproducts.{max u w} (ModelCat.{u, v, max u w} Q)
/-- `ModelCat.{u, v, max u w} Q` has binary coproducts. -/
instance ModelCat.hasBinaryCoproducts : HasBinaryCoproducts (ModelCat.{u, v, max u w} Q) :=
  hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{max u w})

end AlgebraicColimits
end Colimits

/-! ### Regularity of Quasivarieties and Barr-Exactness of Varieties -/

section RegularAndExact
variable {L : Language.{u, v}} [L.IsAlgebraic]

namespace ModelCat

/-- Over an algebraic language `L`, a morphism in `ModelCat Q` is an isomorphism iff its
underlying function is bijective. -/
theorem isIso_iff_bijective {Q : L.Quasivariety} {A B : ModelCat.{u, v, w} Q} (f : A ⟶ B) :
    IsIso f ↔ Function.Bijective f.hom := by
  refine ⟨fun _ ↦ ⟨fun x y h ↦ ?_, fun y ↦ ⟨(inv f).hom y, ?_⟩⟩, fun hf ↦ ?_⟩
  · exact (congr_hom (IsIso.hom_inv_id (f := f)) x).symm.trans
      ((congr_arg (inv f).hom h).trans (congr_hom (IsIso.hom_inv_id (f := f)) y))
  · exact congr_hom (IsIso.inv_hom_id (f := f)) y
  · let e : A ≃[L] B :=
      { toEquiv := _root_.Equiv.ofBijective f.hom hf
        map_fun' := f.hom.map_fun, map_rel' := fun {_} r _ ↦ isEmptyElim r }
    exact ⟨⟨ofHom e.symm.toHom, hom_ext fun x ↦ e.symm_apply_apply x,
      hom_ext fun y ↦ e.apply_symm_apply y⟩⟩

/-- Over an algebraic language `L`, a morphism in `ModelCat Q` is a regular epimorphism iff its
underlying function is surjective (in every carrier universe `w`). -/
theorem isRegularEpi_iff_surjective {Q : L.Quasivariety} {A B : ModelCat.{u, v, w} Q}
    (f : A ⟶ B) : IsRegularEpi f ↔ Function.Surjective f.hom := by
  refine ⟨fun h ↦ ?_, fun hf ↦ ?_⟩
  · let re := h.regularEpi.some; have : Epi f := re.epi
    let R : ModelCat.{u, v, w} Q := of Q f.hom.range (B.models.substructure f.hom.range)
    let e : A ⟶ R := ofHom (f.hom.codRestrict f.hom.range fun a ↦ ⟨a, rfl⟩)
    let ι : R ⟶ B := ofHom f.hom.range.subtype.toHom
    have hfac : e ≫ ι = f := hom_ext fun _ ↦ rfl
    have hw : re.left ≫ e ≫ ι = re.right ≫ e ≫ ι := by rw [hfac]; exact re.w
    have heq : re.left ≫ e = re.right ≫ e := hom_ext fun a ↦ Subtype.ext (congr_hom hw a)
    let s : B ⟶ R := re.isColimit.desc (Cofork.ofπ e heq)
    have hfs : f ≫ s = e := Cofork.IsColimit.π_desc re.isColimit
    have hsec : s ≫ ι = 𝟙 B :=
      (cancel_epi f).mp (by rw [← Category.assoc, hfs, hfac, Category.comp_id])
    intro b; obtain ⟨a, ha⟩ := (s.hom b).property; exact ⟨a, ha.trans (congr_hom hsec b)⟩
  · let r₁ := explicitPullbackFst f f; let r₂ := explicitPullbackSnd f f
    let e : (Congruence.ker f.hom).Quotient ≃[L] B :=
      Congruence.quotientKerEquivOfSurjective f.hom hf
    have hker (s : Cofork r₁ r₂) : Congruence.ker f.hom ≤ Congruence.ker s.π.hom :=
      fun x₁ x₂ hx ↦ congr_hom s.condition ⟨(x₁, x₂), hx⟩
    let desc (s : Cofork r₁ r₂) : B ⟶ s.pt :=
      ofHom (((Congruence.ker f.hom).lift s.π.hom (hker s)).comp e.symm.toHom)
    have hfac (s : Cofork r₁ r₂) : f ≫ desc s = s.π := hom_ext fun x ↦ by
      change (Congruence.ker f.hom).lift s.π.hom (hker s) (e.symm (f.hom x)) = s.π.hom x
      rw [Congruence.quotientKerEquivOfSurjective_symm_apply]; rfl
    exact ⟨⟨{
      W := explicitPullbackObj f f, left := r₁, right := r₂, w := hom_ext fun p ↦ p.property
      isColimit := Cofork.IsColimit.mk _ desc hfac fun s m hm ↦ hom_ext fun b ↦ by
        obtain ⟨a, rfl⟩ := hf b; exact (congr_hom hm a).trans (congr_hom (hfac s) a).symm }⟩⟩

/-- For every quasivariety `Q` over an algebraic language `L` and every carrier universe `w`,
`ModelCat.{u, v, w} Q` is a regular category. -/
instance regular (Q : L.Quasivariety) : Regular (ModelCat.{u, v, w} Q) where
  hasCoequalizer_of_isKernelPair _ := inferInstance
  regularEpiIsStableUnderBaseChange :=
    { of_isPullback {X Y Y' S f g f' g'} sq hg := by
        rw [MorphismProperty.regularEpi_iff, isRegularEpi_iff_surjective] at hg ⊢
        let e := (explicitPullbackIsLimit g f).conePointUniqueUpToIso sq.isLimit
        have hsnd : e.hom ≫ g' = explicitPullbackSnd g f :=
          (explicitPullbackIsLimit g f).conePointUniqueUpToIso_hom_comp sq.isLimit .right
        intro x; obtain ⟨y, hy⟩ := hg (f.hom x)
        exact ⟨e.hom.hom ⟨(y, x), hy⟩, congr_hom hsnd ⟨(y, x), hy⟩⟩ }

end ModelCat
end RegularAndExact
end Quasivariety

namespace Variety.ModelCat
open Quasivariety.ModelCat (congr_hom hom_ext ofHom explicitPullbackFst explicitPullbackSnd)
variable {L : Language.{u, v}}

/-- Congruence on `X` induced by an internal equivalence relation `(r₁, r₂ : R ⟶ X)` in
`Variety.ModelCat V` (holds in every universe `w` without free algebras). -/
def internalEqRelCongruence {V : L.Variety} {R X : ModelCat.{u, v, w} V}
    {r₁ r₂ : R ⟶ X} (hr : IsInternalEqRel r₁ r₂) : L.Congruence X where
  toSetoid :=
    { r x₁ x₂ := ∃ z : R, r₁.hom z = x₁ ∧ r₂.hom z = x₂
      iseqv :=
        { refl x := let ⟨δ, hδ₁, hδ₂⟩ := hr.refl; ⟨δ.hom x, congr_hom hδ₁ x, congr_hom hδ₂ x⟩
          symm := fun ⟨z, hz₁, hz₂⟩ ↦ let ⟨σ, hσ₁, hσ₂⟩ := hr.symm
            ⟨σ.hom z, (congr_hom hσ₁ z).trans hz₂, (congr_hom hσ₂ z).trans hz₁⟩
          trans := fun ⟨z, hz₁, hz₂⟩ ⟨u, hu₁, hu₂⟩ ↦ by
            obtain ⟨τ, hτ₁, hτ₂⟩ := hr.trans (explicitPullbackFst r₂ r₁) (explicitPullbackSnd r₂ r₁)
              (hom_ext fun p ↦ p.property)
            let p : Quasivariety.ModelCat.explicitPullbackObj r₂ r₁ := ⟨(z, u), hz₂.trans hu₁.symm⟩
            exact ⟨τ.hom p, (congr_hom hτ₁ p).trans hz₁, (congr_hom hτ₂ p).trans hu₂⟩ } }
  fun_equiv' {_} f {_ _} h := by
    choose z hz₁ hz₂ using h
    refine ⟨Structure.funMap f z, ?_, ?_⟩
    · rw [r₁.hom.map_fun]; exact congrArg (Structure.funMap f) (funext hz₁)
    · rw [r₂.hom.map_fun]; exact congrArg (Structure.funMap f) (funext hz₂)
/-- Definitional unfolding of the underlying relation of `internalEqRelCongruence`. -/
theorem internalEqRelCongruence_def {V : L.Variety} {R X : ModelCat.{u, v, w} V}
    {r₁ r₂ : R ⟶ X} (hr : IsInternalEqRel r₁ r₂) :
    (internalEqRelCongruence hr).r = fun x₁ x₂ ↦ ∃ z : R, r₁.hom z = x₁ ∧ r₂.hom z = x₂ := rfl
/-- Two elements are related by `internalEqRelCongruence hr` iff a witness in `R` maps to them. -/
@[simp, grind =] theorem internalEqRelCongruence_iff {V : L.Variety}
    {R X : ModelCat.{u, v, w} V} {r₁ r₂ : R ⟶ X} (hr : IsInternalEqRel r₁ r₂) (x₁ x₂ : X) :
    internalEqRelCongruence hr x₁ x₂ ↔ ∃ z : R, r₁.hom z = x₁ ∧ r₂.hom z = x₂ := Iff.rfl

/-- For every equational variety `V` over an algebraic language `L` and every carrier universe `w`,
`Variety.ModelCat.{u, v, w} V` is Barr-exact. -/
theorem isBarrExact [L.IsAlgebraic] (V : L.Variety) : IsBarrExact (ModelCat.{u, v, w} V) := by
  refine ⟨⟨inferInstance⟩, fun {R X} r₁ r₂ hr ↦ ?_⟩
  have hinj {z₁ z₂ : R} (h₁ : r₁.hom z₁ = r₁.hom z₂) (h₂ : r₂.hom z₁ = r₂.hom z₂) : z₁ = z₂ := by
    let pHom : R →[L] X × X := r₁.hom.prod r₂.hom
    let S := Hom.pullbackSub pHom pHom
    let W : ModelCat.{u, v, w} V := Quasivariety.ModelCat.of V.toQuasivariety S
      ((R.models.prod R.models).substructure S)
    let u : W ⟶ R := ofHom ((Language.Hom.fst L R R).comp S.subtype.toHom)
    let v : W ⟶ R := ofHom ((Language.Hom.snd L R R).comp S.subtype.toHom)
    have huv : u = v := hr.hom_ext
      (hom_ext fun p ↦ congrArg Prod.fst p.property) (hom_ext fun p ↦ congrArg Prod.snd p.property)
    exact congr_hom huv ⟨(z₁, z₂), Prod.ext h₁ h₂⟩
  let c := internalEqRelCongruence hr
  let Y : ModelCat.{u, v, w} V := of V c.Quotient ((models_variety X).quotient c)
  let q : X ⟶ Y := ofHom c.quotMk
  have hw : r₁ ≫ q = r₂ ≫ q := hom_ext fun z ↦ Congruence.quotMk_eq_iff.mpr ⟨z, rfl, rfl⟩
  have hex (s : PullbackCone q q) (a : s.pt) :
      ∃ z : R, r₁.hom z = s.fst.hom a ∧ r₂.hom z = s.snd.hom a :=
    Congruence.quotMk_eq_iff.mp (congr_hom s.condition a)
  let z (s : PullbackCone q q) (a : s.pt) : R := (hex s a).choose
  have hz₁ (s : PullbackCone q q) (a : s.pt) : r₁.hom (z s a) = s.fst.hom a :=
    (hex s a).choose_spec.1
  have hz₂ (s : PullbackCone q q) (a : s.pt) : r₂.hom (z s a) = s.snd.hom a :=
    (hex s a).choose_spec.2
  refine ⟨Y, q, ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
    (fun s ↦ ofHom ⟨z s, fun {_} f x ↦ hinj
      (by rw [hz₁, s.fst.hom.map_fun, r₁.hom.map_fun]
          exact congrArg _ (funext fun i ↦ (hz₁ s _).symm))
      (by rw [hz₂, s.snd.hom.map_fun, r₂.hom.map_fun]
          exact congrArg _ (funext fun i ↦ (hz₂ s _).symm)),
      fun {_} r _ _ ↦ isEmptyElim r⟩)
    (fun s ↦ hom_ext (hz₁ s)) (fun s ↦ hom_ext (hz₂ s))
    (fun s m hm₁ hm₂ ↦ hom_ext fun a ↦ hinj
      ((congr_hom hm₁ a).trans (hz₁ s a).symm) ((congr_hom hm₂ a).trans (hz₂ s a).symm))⟩⟩⟩

end Variety.ModelCat

/-! ### Positive and Negative Nontrivial Separation Witnesses over `Language.ring` -/

section Witnesses
open Quasivariety.ModelCat (congr_hom hom_ext ofHom)

/-- The equational variety of associative unital rings over `Language.ring` (`ringFinEquations`). -/
def ringVariety : Language.ring.Variety := ⟨ringFinEquations⟩
/-- Definitional equality for `ringVariety`. -/
theorem ringVariety_def : ringVariety = ⟨ringFinEquations⟩ := rfl

/-- Standard `Language.ring`-structure on a ring `R`, via `FirstOrder.Ring.compatibleRingOfRing`. -/
@[instance_reducible]
def ringStructureOfRing (R : Type w) [Ring R] : Language.ring.Structure R :=
  (FirstOrder.Ring.compatibleRingOfRing R).toStructure
/-- Definitional equality for `ringStructureOfRing`. -/
theorem ringStructureOfRing_def (R : Type w) [Ring R] :
    ringStructureOfRing R = (FirstOrder.Ring.compatibleRingOfRing R).toStructure := rfl

/-- Local `Language.ring`-structure instance on `ULift ℤ`. -/
local instance instRingStructULiftInt : Language.ring.Structure (ULift.{w} ℤ) :=
  ringStructureOfRing (ULift.{w} ℤ)
/-- Local `Language.ring`-structure instance on `ℤ`. -/
local instance instRingStructInt : Language.ring.Structure ℤ := ringStructureOfRing ℤ
/-- Local `Language.ring`-structure instance on `ZMod 2`. -/
local instance instRingStructZMod2 : Language.ring.Structure (ZMod 2) :=
  ringStructureOfRing (ZMod 2)

private theorem punit_ne_uliftInt_carrier {Q : Language.ring.Quasivariety}
    {hM : Q.Models (ULift.{w} ℤ)}
    (h : Quasivariety.ModelCat.punitObj.{0, 0, w} Q =
      Quasivariety.ModelCat.of Q (ULift.{w} ℤ) hM) : False := by
  have hcar : PUnit.{w + 1} = ULift.{w} ℤ := congrArg Quasivariety.ModelCat.carrier h
  have hsub : Subsingleton (ULift.{w} ℤ) := hcar ▸ (inferInstance : Subsingleton PUnit.{w + 1})
  exact (by decide : (0 : ℤ) ≠ 1) (congrArg ULift.down (hsub.elim (ULift.up 0) (ULift.up 1)))

/-- `ULift.{w} ℤ` models `ringVariety`. -/
theorem uliftInt_models_ringVariety : ringVariety.Models (ULift.{w} ℤ) :=
  (ringVariety.models_iff_mem_modelsFinEquations (ULift.{w} ℤ)).mpr
    (commRingClass_subset_ringClass uliftIntBundled_mem_commRingClass)
/-- `ℤ` models `ringVariety`. -/
theorem int_models_ringVariety : ringVariety.Models ℤ :=
  (ringVariety.models_iff_mem_modelsFinEquations ℤ).mpr
    (mem_ringClass_iff.mpr ⟨(inferInstance : Ring ℤ), rfl⟩)

/-- `Variety.ModelCat.{0, 0, w} ringVariety` is nontrivial (contains `PUnit` and `ULift ℤ`). -/
instance instNontrivialRingVarietyModelCat :
    Nontrivial (Variety.ModelCat.{0, 0, w} ringVariety) :=
  ⟨⟨Quasivariety.ModelCat.punitObj _,
    Variety.ModelCat.of ringVariety (ULift.{w} ℤ) uliftInt_models_ringVariety,
    punit_ne_uliftInt_carrier⟩⟩

/-- `Variety.ModelCat.{0, 0, w} ringVariety` is regular. -/
theorem ringVariety_regular : Regular (Variety.ModelCat.{0, 0, w} ringVariety) := inferInstance
/-- `Variety.ModelCat.{0, 0, w} ringVariety` is Barr-exact. -/
theorem ringVariety_isBarrExact : IsBarrExact (Variety.ModelCat.{0, 0, w} ringVariety) :=
  Variety.ModelCat.isBarrExact ringVariety

/-- Quasi-identity asserting `2`-torsion-freeness: `x + x = 0 → x = 0` in `Language.ring`. -/
def twoTorsionFreeAxiom : Language.ring.QuasiIdentity :=
  ⟨1, [(Term.var 0 + Term.var 0, 0)], Term.var 0, 0⟩
/-- Definitional equality for `twoTorsionFreeAxiom`. -/
theorem twoTorsionFreeAxiom_def :
    twoTorsionFreeAxiom = ⟨1, [(Term.var 0 + Term.var 0, 0)], Term.var 0, 0⟩ := rfl
/-- The quasivariety of `2`-torsion-free associative unital rings over `Language.ring`. -/
def twoTorsionFreeRingQuasivariety : Language.ring.Quasivariety :=
  ⟨insert twoTorsionFreeAxiom ringVariety.toQuasivariety.axioms⟩
/-- Definitional equality for `twoTorsionFreeRingQuasivariety`. -/
theorem twoTorsionFreeRingQuasivariety_def :
    twoTorsionFreeRingQuasivariety =
      ⟨insert twoTorsionFreeAxiom ringVariety.toQuasivariety.axioms⟩ := rfl

/-- `ULift.{w} ℤ` models `twoTorsionFreeRingQuasivariety`. -/
theorem uliftInt_models_twoTorsionFreeRingQuasivariety :
    twoTorsionFreeRingQuasivariety.Models (ULift.{w} ℤ) := by
  rintro q (rfl | hq)
  · intro v hv
    dsimp only [twoTorsionFreeAxiom] at v hv ⊢
    have h0 := hv (Term.var 0 + Term.var 0, 0) (List.mem_singleton_self _)
    have h : (v 0).down + (v 0).down = 0 := congrArg ULift.down h0
    exact ULift.ext (by change (v 0).down = 0; omega)
  · exact ((ringVariety.toQuasivariety_models_iff _).mpr uliftInt_models_ringVariety) q hq

/-- `Quasivariety.ModelCat.{0, 0, w} twoTorsionFreeRingQuasivariety` is nontrivial. -/
instance instNontrivialTwoTorsionFreeRingModelCat :
    Nontrivial (Quasivariety.ModelCat.{0, 0, w} twoTorsionFreeRingQuasivariety) :=
  ⟨⟨Quasivariety.ModelCat.punitObj _,
    Quasivariety.ModelCat.of twoTorsionFreeRingQuasivariety (ULift.{w} ℤ)
      uliftInt_models_twoTorsionFreeRingQuasivariety, punit_ne_uliftInt_carrier⟩⟩

private def parityHom : ULift.{w} ℤ →[Language.ring] ZMod 2 where
  toFun x := (x.down : ZMod 2)
  map_fun' {_} f x := by
    cases f with
    | add => exact Int.cast_add _ _
    | mul => exact Int.cast_mul _ _
    | neg => exact Int.cast_neg _
    | zero => exact Int.cast_zero
    | one => exact Int.cast_one
  map_rel' {_} r _ _ := isEmptyElim r

/-- Separation witness (negative): `twoTorsionFreeRingQuasivariety` is regular and nontrivial, yet
NOT Barr-exact in any carrier universe `w` because the parity congruence `2ℤ` on `ULift.{w} ℤ`
is an internal equivalence relation whose quotient `ℤ/2ℤ` fails `x + x = 0 → x = 0`. -/
theorem not_isBarrExact_twoTorsionFreeRingQuasivariety :
    ¬ IsBarrExact (Quasivariety.ModelCat.{0, 0, w} twoTorsionFreeRingQuasivariety) := by
  intro hExact
  let Q := twoTorsionFreeRingQuasivariety
  let X : Quasivariety.ModelCat.{0, 0, w} Q :=
    Quasivariety.ModelCat.of Q (ULift.{w} ℤ) uliftInt_models_twoTorsionFreeRingQuasivariety
  let relSub := Hom.pullbackSub parityHom.{w} parityHom.{w}
  let R : Quasivariety.ModelCat.{0, 0, w} Q :=
    Quasivariety.ModelCat.of Q relSub ((X.models.prod X.models).substructure relSub)
  let r₁ : R ⟶ X := ofHom ((Language.Hom.fst Language.ring X X).comp relSub.subtype.toHom)
  let r₂ : R ⟶ X := ofHom ((Language.Hom.snd Language.ring X X).comp relSub.subtype.toHom)
  have hRel : IsInternalEqRel r₁ r₂ :=
    ⟨fun _ _ _ h₁ h₂ ↦ hom_ext fun a ↦ Subtype.ext (Prod.ext (congr_hom h₁ a) (congr_hom h₂ a)),
      ⟨ofHom ⟨fun x ↦ ⟨(x, x), rfl⟩, fun _ _ ↦ rfl, fun {_} r _ _ ↦ isEmptyElim r⟩,
        hom_ext fun _ ↦ rfl, hom_ext fun _ ↦ rfl⟩,
      ⟨ofHom ⟨fun p ↦ ⟨(p.val.2, p.val.1), p.property.symm⟩, fun _ _ ↦ rfl, fun {_} r _ _ ↦
          isEmptyElim r⟩,
        hom_ext fun _ ↦ rfl, hom_ext fun _ ↦ rfl⟩,
      fun _ a b hab ↦ ⟨ofHom
        ⟨fun t ↦ ⟨((a.hom t).val.1, (b.hom t).val.2),
            (a.hom t).property.trans ((congrArg parityHom (congr_hom hab t)).trans
                (b.hom t).property)⟩,
          fun op x ↦ Subtype.ext (Prod.ext ((a ≫ r₁).hom.map_fun op x) ((b ≫ r₂).hom.map_fun op x)),
          fun {_} r _ _ ↦ isEmptyElim r⟩, hom_ext fun _ ↦ rfl, hom_ext fun _ ↦ rfl⟩⟩
  obtain ⟨Y, f, hkp⟩ := hExact.exists_isKernelPair hRel
  cases Y with | mk Ycar hYmod =>
  rename_i Ystr
  have hYring : CategoryTheory.Bundled.mk Ycar Ystr ∈ ringClass.{w} := by
    rw [ringClass_def, mem_modelsFinEquations_iff]
    exact (ringVariety.toQuasivariety_models_iff Ycar).mp
      fun q hq ↦ hYmod q (Set.mem_insert_of_mem _ hq)
  obtain ⟨instRing, hstr⟩ := mem_ringClass_iff.mp hYring
  clear hYring; change Ring Ycar at instRing
  change (@FirstOrder.Ring.compatibleRingOfRing Ycar instRing.toAdd instRing.toMul instRing.toNeg
    instRing.toOne instRing.toZero).toStructure = Ystr at hstr
  subst hstr
  let _ : Ring Ycar := instRing
  let _ : FirstOrder.Ring.CompatibleRing (ULift.{w} ℤ) :=
    FirstOrder.Ring.compatibleRingOfRing (ULift.{w} ℤ)
  let _ : FirstOrder.Ring.CompatibleRing Ycar := FirstOrder.Ring.compatibleRingOfRing Ycar
  have h2eq0 : f.hom (ULift.up (2 : ℤ)) = f.hom (ULift.up (0 : ℤ)) :=
    congr_hom hkp.w ⟨(ULift.up 2, ULift.up 0), (by decide : ((2 : ℤ) : ZMod 2) = 0)⟩
  have hf_zero : f.hom (ULift.up (0 : ℤ)) = (0 : Ycar) :=
    (HomClass.realize_term f.hom (t := (0 : Language.ring.Term (Fin 0))) (v := Fin.elim0)).symm
  have hf_one : f.hom (ULift.up (1 : ℤ)) = (1 : Ycar) :=
    (HomClass.realize_term f.hom (t := (1 : Language.ring.Term (Fin 0))) (v := Fin.elim0)).symm
  have hf_two : (1 : Ycar) + (1 : Ycar) = (0 : Ycar) := by
    have h := HomClass.realize_term f.hom
      (t := (Term.var 0 + Term.var 0 : Language.ring.Term (Fin 1))) (v := fun _ ↦ ULift.up (1 : ℤ))
    change f.hom (ULift.up 1) + f.hom (ULift.up 1) = f.hom (ULift.up 1 + ULift.up 1) at h
    rw [hf_one] at h; exact h.trans (h2eq0.trans hf_zero)
  have h1eq0 : (1 : Ycar) = (0 : Ycar) :=
    hYmod twoTorsionFreeAxiom (Set.mem_insert _ _) (fun _ ↦ (1 : Ycar)) (by
      rintro p hp; cases List.mem_singleton.mp hp
      change (1 : Ycar) + (1 : Ycar) = (0 : Ycar); exact hf_two)
  have hSubY : Subsingleton Ycar := subsingleton_of_zero_eq_one h1eq0.symm
  let XX : Quasivariety.ModelCat.{0, 0, w} Q :=
    Quasivariety.ModelCat.of Q (X × X) (X.models.prod X.models)
  let p₁ : XX ⟶ X := ofHom (Language.Hom.fst Language.ring X X)
  let p₂ : XX ⟶ X := ofHom (Language.Hom.snd Language.ring X X)
  have hp : p₁ ≫ f = p₂ ≫ f := hom_ext fun _ ↦ hSubY.elim _ _
  let m : XX ⟶ R := hkp.lift p₁ p₂ hp
  have hm₁ := congr_hom (hkp.lift_fst p₁ p₂ hp) (ULift.up 1, ULift.up 0)
  have hm₂ := congr_hom (hkp.lift_snd p₁ p₂ hp) (ULift.up 1, ULift.up 0)
  have hmem : parityHom (m.hom (ULift.up 1, ULift.up 0)).val.1 =
      parityHom (m.hom (ULift.up 1, ULift.up 0)).val.2 := (m.hom (ULift.up 1, ULift.up 0)).property
  change (m.hom (ULift.up 1, ULift.up 0)).val.1 = ULift.up 1 at hm₁
  change (m.hom (ULift.up 1, ULift.up 0)).val.2 = ULift.up 0 at hm₂
  rw [hm₁, hm₂] at hmem
  exact (by decide : ((1 : ℤ) : ZMod 2) ≠ ((0 : ℤ) : ZMod 2)) hmem

/-- Positive non-vacuity witness: there exists a variety over `Language.ring` whose model
category is nontrivial, regular, and Barr-exact. -/
theorem exists_nontrivial_variety_isBarrExact :
    ∃ V : Language.ring.Variety,
      Nontrivial (Variety.ModelCat.{0, 0, w} V) ∧
        Nonempty (Regular (Variety.ModelCat.{0, 0, w} V)) ∧
        IsBarrExact (Variety.ModelCat.{0, 0, w} V) :=
  ⟨ringVariety, inferInstance, ⟨inferInstance⟩, ringVariety_isBarrExact⟩

/-- Negative separation witness: there exists a quasivariety over `Language.ring` whose model
category is nontrivial and regular, yet NOT Barr-exact. -/
theorem exists_nontrivial_quasivariety_regular_not_isBarrExact :
    ∃ Q : Language.ring.Quasivariety,
      Nontrivial (Quasivariety.ModelCat.{0, 0, w} Q) ∧
        Nonempty (Regular (Quasivariety.ModelCat.{0, 0, w} Q)) ∧
        ¬ IsBarrExact (Quasivariety.ModelCat.{0, 0, w} Q) :=
  ⟨twoTorsionFreeRingQuasivariety, inferInstance, ⟨inferInstance⟩,
    not_isBarrExact_twoTorsionFreeRingQuasivariety⟩

end Witnesses

end FirstOrder.Language
