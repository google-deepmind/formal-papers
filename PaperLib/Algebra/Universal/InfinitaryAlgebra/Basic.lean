module

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.SetTheory.Cardinal.Defs

import Mathlib.Order.Closure

/-!
# Infinitary Operational Signatures, Algebras, Concrete Categories, and Amnestic Strictification

Operational signatures `OpSignature` of arbitrary (possibly infinitary) arity with cardinal-indexed
equivalence `OpSignature.Equiv`; `Δ`-algebras `InfinitaryAlgebra Δ A`, homomorphisms `AlgHom`,
equivalences `AlgEquiv`, structure transport `InfinitaryAlgebra.comapEquiv`, product/power algebras,
and the complete lattice of subalgebras `Subalgebra Δ A`; and the bundled concrete category
`AlgCat.{w} Δ` with amnesticity and strictification of pseudoconcrete categorical isomorphisms.

## Main declarations

- `PaperLib.UniversalAlgebra.OpSignature`, `PaperLib.UniversalAlgebra.OpSignature.Equiv`,
  `PaperLib.UniversalAlgebra.OpSignature.instSetoid`,
  `PaperLib.UniversalAlgebra.OpSignature.empty`,
  `PaperLib.UniversalAlgebra.OpSignature.pointed`,
  `PaperLib.UniversalAlgebra.OpSignature.unary`,
  `PaperLib.UniversalAlgebra.OpSignature.magma`,
  `PaperLib.UniversalAlgebra.OpSignature.countableInfinitary`.
- `PaperLib.UniversalAlgebra.InfinitaryAlgebra`, `PaperLib.UniversalAlgebra.AlgHom`,
  `PaperLib.UniversalAlgebra.AlgEquiv`, `PaperLib.UniversalAlgebra.AlgEquiv.ofBijective`,
  `PaperLib.UniversalAlgebra.InfinitaryAlgebra.comapEquiv`,
  `PaperLib.UniversalAlgebra.AlgEquiv.ofComapEquiv`,
  `PaperLib.UniversalAlgebra.InfinitaryAlgebra.ext_of_op_eq`.
- `PaperLib.UniversalAlgebra.instInfinitaryAlgebraPUnit`,
  `PaperLib.UniversalAlgebra.instInfinitaryAlgebraProd`,
  `PaperLib.UniversalAlgebra.instInfinitaryAlgebraPi`,
  `PaperLib.UniversalAlgebra.AlgHom.prodEquiv`, `PaperLib.UniversalAlgebra.AlgHom.piEquiv`,
  `PaperLib.UniversalAlgebra.AlgHom.evalAt`.
- `PaperLib.UniversalAlgebra.Subalgebra`, `PaperLib.UniversalAlgebra.Subalgebra.closure`,
  `PaperLib.UniversalAlgebra.AlgHom.range`, `PaperLib.UniversalAlgebra.AlgHom.rangeRestrict`,
  `PaperLib.UniversalAlgebra.AlgEquiv.ofInjective`.
- `PaperLib.UniversalAlgebra.AlgCat`, `PaperLib.UniversalAlgebra.AlgCat.isoOfEquiv`,
  `PaperLib.UniversalAlgebra.AlgCat.equivOfIso`,
  `PaperLib.UniversalAlgebra.AlgCat.isTerminalPUnitObj`,
  `PaperLib.UniversalAlgebra.AlgCat.ext_of_id_hom`,
  `PaperLib.UniversalAlgebra.AlgCat.exists_strictConcreteIso_of_natIso`,
  `PaperLib.UniversalAlgebra.AlgCat.nonempty_overForgetIso_of_natIso`.
- `PaperLib.UniversalAlgebra.instInfinitaryAlgebraCountableInfinitarySetNat`,
  `PaperLib.UniversalAlgebra.instInfinitaryAlgebraMagmaNat`.

## References

* Walter D. Neumann, *Non-isomorphism of categories of algebras*, arXiv:1808.06242 (2018)
  (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.UniversalAlgebra

open CategoryTheory CategoryTheory.Limits Cardinal

/-! ### Operational Signatures and Signature Equivalence -/

/-- An operational signature (similarity type) specifying an index type `Idx` of operation symbols
and an arity type `Arity i` for each symbol `i : Idx`. -/
structure OpSignature.{u, v} : Type (max u v + 1) where
  /-- Index type of operation symbols. -/
  Idx : Type u
  /-- Arity type assigned to each operation symbol. -/
  Arity : Idx → Type v

namespace OpSignature

section Equivalence
universe u₁ u₂ u₃ v

/-- Two signatures `Δ` and `Δ'` with arities in universe `v` are equivalent if there is a bijection
`φ : Δ.Idx ≃ Δ'.Idx` preserving arity cardinalities `#(Δ.Arity i) = #(Δ'.Arity (φ i))`. -/
@[expose] def Equiv (Δ : OpSignature.{u₁, v}) (Δ' : OpSignature.{u₂, v}) : Prop :=
  ∃ φ : Δ.Idx ≃ Δ'.Idx, ∀ i : Δ.Idx, #(Δ.Arity i) = #(Δ'.Arity (φ i))

/-- Definitional unfolding of `OpSignature.Equiv`. -/
theorem equiv_def (Δ : OpSignature.{u₁, v}) (Δ' : OpSignature.{u₂, v}) :
    Δ.Equiv Δ' = (∃ φ : Δ.Idx ≃ Δ'.Idx, ∀ i : Δ.Idx, #(Δ.Arity i) = #(Δ'.Arity (φ i))) := rfl

/-- Biconditional characterization of `OpSignature.Equiv`. -/
@[grind =] theorem equiv_iff {Δ : OpSignature.{u₁, v}} {Δ' : OpSignature.{u₂, v}} :
    Δ.Equiv Δ' ↔ ∃ φ : Δ.Idx ≃ Δ'.Idx, ∀ i : Δ.Idx, #(Δ.Arity i) = #(Δ'.Arity (φ i)) := Iff.rfl

/-- Reflexivity of signature equivalence `OpSignature.Equiv`. -/
@[refl] theorem Equiv.refl (Δ : OpSignature.{u₁, v}) : Δ.Equiv Δ :=
  ⟨_root_.Equiv.refl Δ.Idx, fun _ ↦ rfl⟩

/-- Symmetry of signature equivalence `OpSignature.Equiv`. -/
@[symm] theorem Equiv.symm {Δ : OpSignature.{u₁, v}} {Δ' : OpSignature.{u₂, v}} (h : Δ.Equiv Δ') :
    Δ'.Equiv Δ :=
  let ⟨φ, hφ⟩ := h
  ⟨φ.symm, fun j ↦ by simpa only [φ.apply_symm_apply] using (hφ (φ.symm j)).symm⟩

/-- Transitivity of signature equivalence `OpSignature.Equiv`. -/
@[trans] theorem Equiv.trans {Δ₁ : OpSignature.{u₁, v}} {Δ₂ : OpSignature.{u₂, v}}
    {Δ₃ : OpSignature.{u₃, v}} (h₁₂ : Δ₁.Equiv Δ₂) (h₂₃ : Δ₂.Equiv Δ₃) : Δ₁.Equiv Δ₃ :=
  let ⟨φ₁, h₁⟩ := h₁₂; let ⟨φ₂, h₂⟩ := h₂₃
  ⟨φ₁.trans φ₂, fun i ↦ (h₁ i).trans (h₂ (φ₁ i))⟩

/-- `Setoid` structure on `OpSignature.{u₁, v}` given by `OpSignature.Equiv`. -/
instance instSetoid : Setoid OpSignature.{u₁, v} :=
  ⟨Equiv, ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩⟩

@[simp, grind =] theorem setoid_rel {Δ Δ' : OpSignature.{u₁, v}} : (Δ ≈ Δ') ↔ Δ.Equiv Δ' := Iff.rfl

end Equivalence

section Benchmarks
universe u u₁ u₂ v

/-- Empty operational signature with no operation symbols (`Idx = PEmpty`). -/
@[expose] def empty : OpSignature.{u, v} := ⟨PEmpty.{u + 1}, PEmpty.elim⟩

/-- Definitional unfolding of `OpSignature.empty`. -/
theorem empty_def : empty.{u, v} = ⟨PEmpty.{u + 1}, PEmpty.elim⟩ := rfl

/-- Pointed operational signature with one nullary constant (`Idx = PUnit`, `Arity _ = PEmpty`). -/
@[expose] def pointed : OpSignature.{u, v} := ⟨PUnit.{u + 1}, fun _ ↦ PEmpty.{v + 1}⟩

/-- Definitional unfolding of `OpSignature.pointed`. -/
theorem pointed_def : pointed.{u, v} = ⟨PUnit.{u + 1}, fun _ ↦ PEmpty.{v + 1}⟩ := rfl

/-- Unary operational signature with a single unary operation (`Idx = PUnit`, `Arity _ = PUnit`). -/
@[expose] def unary : OpSignature.{u, v} := ⟨PUnit.{u + 1}, fun _ ↦ PUnit.{v + 1}⟩

/-- Definitional unfolding of `OpSignature.unary`. -/
theorem unary_def : unary.{u, v} = ⟨PUnit.{u + 1}, fun _ ↦ PUnit.{v + 1}⟩ := rfl

/-- Binary magma operational signature (`Idx = PUnit`, `Arity _ = Bool`). -/
@[expose] def magma : OpSignature.{u, 0} := ⟨PUnit.{u + 1}, fun _ ↦ Bool⟩

/-- Definitional unfolding of `OpSignature.magma`. -/
theorem magma_def : magma.{u} = ⟨PUnit.{u + 1}, fun _ ↦ Bool⟩ := rfl

/-- Countably infinitary operational signature (`Idx = PUnit`, `Arity _ = ULift ℕ`). -/
@[expose] def countableInfinitary : OpSignature.{u, v} := ⟨PUnit.{u + 1}, fun _ ↦ ULift.{v} ℕ⟩

/-- Definitional unfolding of `OpSignature.countableInfinitary`. -/
theorem countableInfinitary_def :
    countableInfinitary.{u, v} = ⟨PUnit.{u + 1}, fun _ ↦ ULift.{v} ℕ⟩ := rfl

/-- The unary signature `OpSignature.unary` is not equivalent to `OpSignature.magma`. -/
theorem not_unary_equiv_magma : ¬ (unary.{u₁, 0}).Equiv magma.{u₂} := by
  rintro ⟨_, hφ⟩
  obtain ⟨e⟩ : Nonempty (PUnit ≃ Bool) := Cardinal.eq.mp (hφ PUnit.unit)
  exact Bool.noConfusion (e.symm.injective (Subsingleton.elim (e.symm true) (e.symm false)))

/-- The pointed signature `OpSignature.pointed` is not equivalent to `OpSignature.empty`. -/
theorem not_pointed_equiv_empty : ¬ (pointed.{u₁, v}).Equiv empty.{u₂, v} :=
  fun ⟨φ, _⟩ ↦ PEmpty.elim (φ PUnit.unit)

/-- The countably infinitary signature `OpSignature.countableInfinitary` is not equivalent to
`OpSignature.magma`. -/
theorem not_countableInfinitary_equiv_magma :
    ¬ (countableInfinitary.{u₁, 0}).Equiv magma.{u₂} := by
  rintro ⟨_, hφ⟩
  obtain ⟨e⟩ : Nonempty (ULift.{0} ℕ ≃ Bool) := Cardinal.eq.mp (hφ PUnit.unit)
  have hbool : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide
  rcases hbool (e (.up 0)) (e (.up 1)) (e (.up 2)) with h | h | h <;>
    exact absurd (ULift.up.inj (e.injective h)) (by decide)

end Benchmarks

end OpSignature

/-! ### Infinitary Algebras, Homomorphisms, Equivalences, and Transport of Structure -/

/-- A `Δ`-algebra structure on `A`, interpreting each symbol `i : Δ.Idx` as `(Δ.Arity i → A) → A`.
-/
class InfinitaryAlgebra.{u, v, w} (Δ : OpSignature.{u, v}) (A : Type w) : Type (max u v w) where
  /-- Interpretation of the `i`-th operation symbol on `Δ.Arity i`-tuples in `A`. -/
  op (i : Δ.Idx) : (Δ.Arity i → A) → A

section AlgebraAPI
universe u v w w₁ w₂ w₃ w₄

/-- Amnesticity / extensionality for `InfinitaryAlgebra`: two `Δ`-algebra structures on `A` with
identical operations are equal. -/
theorem InfinitaryAlgebra.ext_of_op_eq {Δ : OpSignature.{u, v}} {A : Type w}
    {inst₁ inst₂ : InfinitaryAlgebra Δ A}
    (h : ∀ (i : Δ.Idx) (α : Δ.Arity i → A),
      @InfinitaryAlgebra.op Δ A inst₁ i α = @InfinitaryAlgebra.op Δ A inst₂ i α) :
    inst₁ = inst₂ := by
  cases inst₁; cases inst₂; congr; ext i α; exact h i α

/-- Pull back a `Δ`-algebra structure along `e : A ≃ B` via `op i α := e.symm (op i (e ∘ α))`. -/
@[expose, instance_reducible]
def InfinitaryAlgebra.comapEquiv (Δ : OpSignature.{u, v}) {A : Type w₁} {B : Type w₂}
    [InfinitaryAlgebra Δ B] (e : A ≃ B) : InfinitaryAlgebra Δ A where
  op i α := e.symm (InfinitaryAlgebra.op i (e ∘ α))

/-- Definitional unfolding of `InfinitaryAlgebra.comapEquiv`. -/
theorem InfinitaryAlgebra.comapEquiv_def (Δ : OpSignature.{u, v}) {A : Type w₁} {B : Type w₂}
    [InfinitaryAlgebra Δ B] (e : A ≃ B) :
    InfinitaryAlgebra.comapEquiv Δ e =
      { op := fun i α ↦ e.symm (InfinitaryAlgebra.op i (e ∘ α)) } := rfl

/-- Operation evaluation in `InfinitaryAlgebra.comapEquiv Δ e`. -/
theorem InfinitaryAlgebra.comapEquiv_op (Δ : OpSignature.{u, v}) {A : Type w₁} {B : Type w₂}
    [InfinitaryAlgebra Δ B] (e : A ≃ B) (i : Δ.Idx) (α : Δ.Arity i → A) :
    @InfinitaryAlgebra.op Δ A (InfinitaryAlgebra.comapEquiv Δ e) i α =
      e.symm (InfinitaryAlgebra.op i (e ∘ α)) := rfl

/-- Bundled homomorphism of `Δ`-algebras `A → B`, commuting with every operation symbol of `Δ`. -/
structure AlgHom (Δ : OpSignature.{u, v}) (A : Type w₁) (B : Type w₂)
    [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B] : Type (max w₁ w₂) where
  /-- Underlying function between carriers. -/
  toFun : A → B
  /-- Preservation of every `Δ`-operation. -/
  map_op' (i : Δ.Idx) (α : Δ.Arity i → A) :
    toFun (InfinitaryAlgebra.op i α) = InfinitaryAlgebra.op i (toFun ∘ α)

namespace AlgHom

section Basic
variable {Δ : OpSignature.{u, v}} {A : Type w₁} {B : Type w₂} {C : Type w₃} {D : Type w₄}
variable [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B]
variable [InfinitaryAlgebra Δ C] [InfinitaryAlgebra Δ D]

/-- `FunLike` coercion from `AlgHom Δ A B` to functions `A → B`. -/
instance instFunLike : FunLike (AlgHom Δ A B) A B where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem coe_mk (f : A → B) (hf) : ⇑(AlgHom.mk (Δ := Δ) f hf) = f := rfl

/-- Pointwise extensionality for `Δ`-algebra homomorphisms. -/
@[ext] theorem ext {f g : AlgHom Δ A B} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Every `AlgHom` commutes with `InfinitaryAlgebra.op`. -/
@[simp, grind =] theorem map_op (f : AlgHom Δ A B) (i : Δ.Idx) (α : Δ.Arity i → A) :
    f (InfinitaryAlgebra.op i α) = InfinitaryAlgebra.op i (f ∘ α) := f.map_op' i α

variable (Δ A) in
/-- Identity `Δ`-algebra homomorphism on `A`. -/
@[expose] def id : AlgHom Δ A A := ⟨fun a ↦ a, fun _ _ ↦ rfl⟩

/-- Definitional unfolding of `AlgHom.id`. -/
theorem id_def : AlgHom.id Δ A = ⟨fun a ↦ a, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem id_apply (x : A) : AlgHom.id Δ A x = x := rfl

/-- `AlgHom Δ A A` is inhabited by `AlgHom.id Δ A`. -/
instance instInhabited : Inhabited (AlgHom Δ A A) := ⟨AlgHom.id Δ A⟩

/-- Composition `g.comp f` of `Δ`-algebra homomorphisms `f : A → B` and `g : B → C`. -/
@[expose] def comp (g : AlgHom Δ B C) (f : AlgHom Δ A B) : AlgHom Δ A C :=
  ⟨g ∘ f, fun i α ↦ by rw [Function.comp_apply, f.map_op, g.map_op]; rfl⟩

/-- Definitional unfolding of `AlgHom.comp`. -/
theorem comp_def (g : AlgHom Δ B C) (f : AlgHom Δ A B) :
    g.comp f = ⟨g ∘ f, fun i α ↦ by rw [Function.comp_apply, f.map_op, g.map_op]; rfl⟩ := rfl

@[simp, grind =] theorem comp_apply (g : AlgHom Δ B C) (f : AlgHom Δ A B) (x : A) :
    g.comp f x = g (f x) := rfl

@[simp, grind =] theorem comp_id (f : AlgHom Δ A B) : f.comp (AlgHom.id Δ A) = f := rfl

@[simp, grind =] theorem id_comp (f : AlgHom Δ A B) : (AlgHom.id Δ B).comp f = f := rfl

@[simp] theorem comp_assoc (h : AlgHom Δ C D) (g : AlgHom Δ B C) (f : AlgHom Δ A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Basic

end AlgHom

/-- Bundled isomorphism (equivalence) of `Δ`-algebras `A ≃ B`, consisting of a bijection commuting
with every `Δ`-operation. -/
structure AlgEquiv (Δ : OpSignature.{u, v}) (A : Type w₁) (B : Type w₂)
    [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B] : Type (max w₁ w₂) extends A ≃ B where
  /-- Preservation of every `Δ`-operation. -/
  map_op' (i : Δ.Idx) (α : Δ.Arity i → A) :
    toFun (InfinitaryAlgebra.op i α) = InfinitaryAlgebra.op i (toFun ∘ α)

/-- Underlying bijection `A ≃ B` of a `Δ`-algebra equivalence. -/
add_decl_doc AlgEquiv.toEquiv

namespace AlgEquiv

section Basic
variable {Δ : OpSignature.{u, v}} {A : Type w₁} {B : Type w₂} {C : Type w₃} {D : Type w₄}
variable [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B]
variable [InfinitaryAlgebra Δ C] [InfinitaryAlgebra Δ D]

/-- `EquivLike` instance on `AlgEquiv Δ A B`. -/
instance instEquivLike : EquivLike (AlgEquiv Δ A B) A B where
  coe e := e.toFun; inv e := e.invFun
  left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.ext (congrFun h₁)

@[simp] theorem coe_toEquiv (e : AlgEquiv Δ A B) : ⇑e.toEquiv = ⇑e := rfl

/-- Pointwise extensionality for `Δ`-algebra equivalences. -/
@[ext] theorem ext {e₁ e₂ : AlgEquiv Δ A B} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Every `AlgEquiv` commutes with `InfinitaryAlgebra.op`. -/
@[simp, grind =] theorem map_op (e : AlgEquiv Δ A B) (i : Δ.Idx) (α : Δ.Arity i → A) :
    e (InfinitaryAlgebra.op i α) = InfinitaryAlgebra.op i (e ∘ α) := e.map_op' i α

/-- Underlying `AlgHom` of a `Δ`-algebra equivalence. -/
@[expose] def toAlgHom (e : AlgEquiv Δ A B) : AlgHom Δ A B := ⟨e, e.map_op⟩

/-- Definitional unfolding of `AlgEquiv.toAlgHom`. -/
theorem toAlgHom_def (e : AlgEquiv Δ A B) : e.toAlgHom = ⟨e, e.map_op⟩ := rfl

@[simp, grind =] theorem coe_toAlgHom (e : AlgEquiv Δ A B) : ⇑e.toAlgHom = ⇑e := rfl

variable (Δ A) in
/-- Identity `Δ`-algebra equivalence on `A`. -/
@[expose, refl] def refl : AlgEquiv Δ A A := ⟨Equiv.refl A, fun _ _ ↦ rfl⟩

/-- Definitional unfolding of `AlgEquiv.refl`. -/
theorem refl_def : AlgEquiv.refl Δ A = ⟨Equiv.refl A, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem refl_apply (x : A) : AlgEquiv.refl Δ A x = x := rfl

@[simp] theorem toAlgHom_refl : (AlgEquiv.refl Δ A).toAlgHom = AlgHom.id Δ A := rfl

/-- `AlgEquiv Δ A A` is inhabited by `AlgEquiv.refl Δ A`. -/
instance instInhabited : Inhabited (AlgEquiv Δ A A) := ⟨AlgEquiv.refl Δ A⟩

/-- Inverse `Δ`-algebra equivalence `B ≃ A` of `e : AlgEquiv Δ A B`. -/
@[expose, symm] def symm (e : AlgEquiv Δ A B) : AlgEquiv Δ B A where
  toEquiv := e.toEquiv.symm
  map_op' i β := e.toEquiv.injective <| by
    have hlhs : e (e.toEquiv.symm (InfinitaryAlgebra.op i β)) = InfinitaryAlgebra.op i β :=
      e.toEquiv.apply_symm_apply _
    change e (e.toEquiv.symm (InfinitaryAlgebra.op i β)) =
      e (InfinitaryAlgebra.op i (e.toEquiv.symm ∘ β))
    rw [hlhs, e.map_op]
    exact congrArg (InfinitaryAlgebra.op i)
      (funext fun k ↦ (e.toEquiv.apply_symm_apply (β k)).symm)

@[simp, grind =] theorem symm_symm (e : AlgEquiv Δ A B) : e.symm.symm = e := rfl

@[simp, grind =] theorem apply_symm_apply (e : AlgEquiv Δ A B) (y : B) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

@[simp, grind =] theorem symm_apply_apply (e : AlgEquiv Δ A B) (x : A) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

@[simp] theorem toAlgHom_comp_symm (e : AlgEquiv Δ A B) :
    e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id Δ B := by ext y; exact e.apply_symm_apply y

@[simp] theorem symm_comp_toAlgHom (e : AlgEquiv Δ A B) :
    e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id Δ A := by ext x; exact e.symm_apply_apply x

/-- Composite `Δ`-algebra equivalence `e₁.trans e₂ : A ≃ C`. -/
@[expose, trans] def trans (e₁ : AlgEquiv Δ A B) (e₂ : AlgEquiv Δ B C) : AlgEquiv Δ A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_op' i α := by
    change e₂ (e₁ (InfinitaryAlgebra.op i α)) = InfinitaryAlgebra.op i ((e₂ ∘ e₁) ∘ α)
    rw [e₁.map_op, e₂.map_op]; rfl

@[simp, grind =] theorem trans_apply (e₁ : AlgEquiv Δ A B) (e₂ : AlgEquiv Δ B C) (x : A) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp] theorem toAlgHom_trans (e₁ : AlgEquiv Δ A B) (e₂ : AlgEquiv Δ B C) :
    (e₁.trans e₂).toAlgHom = e₂.toAlgHom.comp e₁.toAlgHom := rfl

@[simp] theorem refl_trans (e : AlgEquiv Δ A B) : (AlgEquiv.refl Δ A).trans e = e := rfl

@[simp] theorem trans_refl (e : AlgEquiv Δ A B) : e.trans (AlgEquiv.refl Δ B) = e := rfl

@[simp] theorem trans_assoc (e₁ : AlgEquiv Δ A B) (e₂ : AlgEquiv Δ B C) (e₃ : AlgEquiv Δ C D) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := rfl

/-- Every bijective `Δ`-algebra homomorphism upgrades to a `Δ`-algebra equivalence. -/
@[expose] noncomputable def ofBijective (f : AlgHom Δ A B) (hf : Function.Bijective f) :
    AlgEquiv Δ A B :=
  ⟨Equiv.ofBijective f hf, f.map_op⟩

/-- Definitional unfolding of `AlgEquiv.ofBijective`. -/
theorem ofBijective_def (f : AlgHom Δ A B) (hf : Function.Bijective f) :
    ofBijective f hf = ⟨Equiv.ofBijective f hf, f.map_op⟩ := rfl

@[simp, grind =] theorem ofBijective_apply (f : AlgHom Δ A B) (hf : Function.Bijective f) (x : A) :
    ofBijective f hf x = f x := rfl

@[simp] theorem toAlgHom_ofBijective (f : AlgHom Δ A B) (hf : Function.Bijective f) :
    (ofBijective f hf).toAlgHom = f := by ext x; rfl

end Basic

/-- Canonical `Δ`-algebra equivalence from `(A, InfinitaryAlgebra.comapEquiv Δ e)` to `B` with
underlying bijection `e`. -/
@[expose] def ofComapEquiv (Δ : OpSignature.{u, v}) {A : Type w₁} {B : Type w₂}
    [instB : InfinitaryAlgebra Δ B] (e : A ≃ B) :
    @AlgEquiv Δ A B (InfinitaryAlgebra.comapEquiv Δ e) instB :=
  let _ : InfinitaryAlgebra Δ A := InfinitaryAlgebra.comapEquiv Δ e
  ⟨e, fun i α ↦ e.apply_symm_apply (InfinitaryAlgebra.op i (e ∘ α))⟩

@[simp, grind =] theorem ofComapEquiv_apply (Δ : OpSignature.{u, v}) {A : Type w₁} {B : Type w₂}
    [InfinitaryAlgebra Δ B] (e : A ≃ B) (x : A) :
    (let _ : InfinitaryAlgebra Δ A := InfinitaryAlgebra.comapEquiv Δ e;
      ofComapEquiv Δ e x) = e x := rfl

@[simp, grind =] theorem ofComapEquiv_symm_apply (Δ : OpSignature.{u, v}) {A : Type w₁}
    {B : Type w₂} [InfinitaryAlgebra Δ B] (e : A ≃ B) (y : B) :
    (let _ : InfinitaryAlgebra Δ A := InfinitaryAlgebra.comapEquiv Δ e;
      (ofComapEquiv Δ e).symm y) = e.symm y := rfl

end AlgEquiv

/-! ### Standard Constructions: `PUnit`, `Prod`, `Pi`, and Power Evaluation -/

/-- Unique `Δ`-algebra structure on the one-element type `PUnit`. -/
instance instInfinitaryAlgebraPUnit {Δ : OpSignature.{u, v}} :
    InfinitaryAlgebra Δ PUnit.{w + 1} := ⟨fun _ _ ↦ PUnit.unit⟩

@[simp, grind =] theorem punit_op {Δ : OpSignature.{u, v}} (i : Δ.Idx)
    (α : Δ.Arity i → PUnit.{w + 1}) : InfinitaryAlgebra.op i α = PUnit.unit := rfl

/-- Unique terminal `Δ`-algebra homomorphism into `PUnit`. -/
@[expose] def AlgHom.terminal (Δ : OpSignature.{u, v}) (A : Type w₁) [InfinitaryAlgebra Δ A] :
    AlgHom Δ A PUnit.{w₂ + 1} := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem AlgHom.terminal_apply {Δ : OpSignature.{u, v}} {A : Type w₁}
    [InfinitaryAlgebra Δ A] (x : A) :
    (AlgHom.terminal Δ A : AlgHom Δ A PUnit.{w₂ + 1}) x = PUnit.unit := rfl

/-- `AlgHom Δ A PUnit` has a unique inhabitant. -/
instance AlgHom.instUniquePUnit {Δ : OpSignature.{u, v}} {A : Type w₁} [InfinitaryAlgebra Δ A] :
    Unique (AlgHom Δ A PUnit.{w₂ + 1}) := ⟨⟨AlgHom.terminal Δ A⟩, fun _ ↦ AlgHom.ext fun _ ↦ rfl⟩

/-- Coordinatewise `Δ`-algebra structure on a binary product `A × B`. -/
instance instInfinitaryAlgebraProd {Δ : OpSignature.{u, v}} {A : Type w₁} {B : Type w₂}
    [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B] : InfinitaryAlgebra Δ (A × B) where
  op i α := (InfinitaryAlgebra.op i (Prod.fst ∘ α), InfinitaryAlgebra.op i (Prod.snd ∘ α))

@[simp, grind =] theorem prod_op {Δ : OpSignature.{u, v}} {A : Type w₁} {B : Type w₂}
    [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B] (i : Δ.Idx) (α : Δ.Arity i → A × B) :
    InfinitaryAlgebra.op i α =
      (InfinitaryAlgebra.op i (Prod.fst ∘ α), InfinitaryAlgebra.op i (Prod.snd ∘ α)) := rfl

/-- Coordinatewise `Δ`-algebra structure on `∀ j, B j` (including power algebras `S → A`). -/
instance instInfinitaryAlgebraPi {Δ : OpSignature.{u, v}} {J : Type w₁} {B : J → Type w₂}
    [∀ j, InfinitaryAlgebra Δ (B j)] : InfinitaryAlgebra Δ (∀ j, B j) where
  op i α j := InfinitaryAlgebra.op i fun k ↦ α k j

@[simp, grind =] theorem pi_op_apply {Δ : OpSignature.{u, v}} {J : Type w₁} {B : J → Type w₂}
    [∀ j, InfinitaryAlgebra Δ (B j)] (i : Δ.Idx) (α : Δ.Arity i → ∀ j, B j) (j : J) :
    InfinitaryAlgebra.op i α j = InfinitaryAlgebra.op i (fun k ↦ α k j) := rfl

namespace AlgHom

section BinaryProd
variable {Δ : OpSignature.{u, v}} {A : Type w₁} {B : Type w₂} {C : Type w₃}
variable [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B] [InfinitaryAlgebra Δ C]

/-- First projection `A × B → A` as a `Δ`-algebra homomorphism. -/
@[expose] def fst : AlgHom Δ (A × B) A := ⟨Prod.fst, fun _ _ ↦ rfl⟩

/-- Definitional unfolding of `AlgHom.fst`. -/
theorem fst_def : (fst : AlgHom Δ (A × B) A) = ⟨Prod.fst, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem fst_apply (p : A × B) : fst (Δ := Δ) p = p.1 := rfl

/-- Second projection `A × B → B` as a `Δ`-algebra homomorphism. -/
@[expose] def snd : AlgHom Δ (A × B) B := ⟨Prod.snd, fun _ _ ↦ rfl⟩

/-- Definitional unfolding of `AlgHom.snd`. -/
theorem snd_def : (snd : AlgHom Δ (A × B) B) = ⟨Prod.snd, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem snd_apply (p : A × B) : snd (Δ := Δ) p = p.2 := rfl

/-- Universal pairing homomorphism `C → A × B` built from `f : C → A` and `g : C → B`. -/
@[expose] def prod (f : AlgHom Δ C A) (g : AlgHom Δ C B) : AlgHom Δ C (A × B) :=
  ⟨fun c ↦ (f c, g c), fun i α ↦ Prod.ext (f.map_op i α) (g.map_op i α)⟩

/-- Definitional unfolding of `AlgHom.prod`. -/
theorem prod_def (f : AlgHom Δ C A) (g : AlgHom Δ C B) :
    f.prod g = ⟨fun c ↦ (f c, g c), fun i α ↦ Prod.ext (f.map_op i α) (g.map_op i α)⟩ := rfl

@[simp, grind =] theorem prod_apply (f : AlgHom Δ C A) (g : AlgHom Δ C B) (c : C) :
    f.prod g c = (f c, g c) := rfl

@[simp] theorem fst_comp_prod (f : AlgHom Δ C A) (g : AlgHom Δ C B) :
    (fst (Δ := Δ)).comp (f.prod g) = f := rfl

@[simp] theorem snd_comp_prod (f : AlgHom Δ C A) (g : AlgHom Δ C B) :
    (snd (Δ := Δ)).comp (f.prod g) = g := rfl

@[simp] theorem prod_fst_snd :
    (fst (Δ := Δ) (A := A) (B := B)).prod snd = AlgHom.id Δ (A × B) := rfl

/-- Universal pairing equivalence `AlgHom Δ C (A × B) ≃ AlgHom Δ C A × AlgHom Δ C B`. -/
@[expose] def prodEquiv : AlgHom Δ C (A × B) ≃ AlgHom Δ C A × AlgHom Δ C B :=
  ⟨fun h ↦ (fst.comp h, snd.comp h), fun fg ↦ fg.1.prod fg.2,
    fun _ ↦ ext fun _ ↦ Prod.ext rfl rfl, fun _ ↦ Prod.ext rfl rfl⟩

/-- Definitional unfolding of `AlgHom.prodEquiv`. -/
theorem prodEquiv_def :
    (prodEquiv : AlgHom Δ C (A × B) ≃ AlgHom Δ C A × AlgHom Δ C B) =
      ⟨fun h ↦ (fst.comp h, snd.comp h), fun fg ↦ fg.1.prod fg.2,
        fun _ ↦ ext fun _ ↦ Prod.ext rfl rfl, fun _ ↦ Prod.ext rfl rfl⟩ := rfl

@[simp, grind =] theorem prodEquiv_apply (h : AlgHom Δ C (A × B)) :
    prodEquiv h = (fst.comp h, snd.comp h) := rfl

@[simp, grind =] theorem prodEquiv_symm_apply (fg : AlgHom Δ C A × AlgHom Δ C B) :
    prodEquiv.symm fg = fg.1.prod fg.2 := rfl

end BinaryProd

section IndexedPi
variable {Δ : OpSignature.{u, v}} {J : Type w₁} {B : J → Type w₂} {C : Type w₃}
variable [∀ j, InfinitaryAlgebra Δ (B j)] [InfinitaryAlgebra Δ C]

/-- Coordinate projection `(∀ k, B k) → B j` at index `j` as a `Δ`-algebra homomorphism. -/
@[expose] def piProj (j : J) : AlgHom Δ (∀ k, B k) (B j) := ⟨fun x ↦ x j, fun _ _ ↦ rfl⟩

/-- Definitional unfolding of `AlgHom.piProj`. -/
theorem piProj_def (j : J) :
    (piProj j : AlgHom Δ (∀ k, B k) (B j)) = ⟨fun x ↦ x j, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem piProj_apply (j : J) (x : ∀ k, B k) : piProj (Δ := Δ) j x = x j := rfl

/-- Universal tupling homomorphism `C → ∀ j, B j` induced by `f : ∀ j, AlgHom Δ C (B j)`. -/
@[expose] def pi (f : ∀ j, AlgHom Δ C (B j)) : AlgHom Δ C (∀ j, B j) :=
  ⟨fun c j ↦ f j c, fun i α ↦ funext fun j ↦ (f j).map_op i α⟩

/-- Definitional unfolding of `AlgHom.pi`. -/
theorem pi_def (f : ∀ j, AlgHom Δ C (B j)) :
    pi f = ⟨fun c j ↦ f j c, fun i α ↦ funext fun j ↦ (f j).map_op i α⟩ := rfl

@[simp, grind =] theorem pi_apply (f : ∀ j, AlgHom Δ C (B j)) (c : C) (j : J) :
    pi f c j = f j c := rfl

@[simp] theorem piProj_comp_pi (f : ∀ j, AlgHom Δ C (B j)) (j : J) :
    (piProj (Δ := Δ) j).comp (pi f) = f j := rfl

@[simp] theorem pi_piProj :
    pi (fun j ↦ piProj (Δ := Δ) (B := B) j) = AlgHom.id Δ (∀ j, B j) := rfl

/-- Universal tupling equivalence `AlgHom Δ C (∀ j, B j) ≃ ∀ j, AlgHom Δ C (B j)`. -/
@[expose] def piEquiv : AlgHom Δ C (∀ j, B j) ≃ ∀ j, AlgHom Δ C (B j) :=
  ⟨fun h j ↦ (piProj j).comp h, pi, fun _ ↦ ext fun _ ↦ rfl, fun _ ↦ funext fun _ ↦ rfl⟩

/-- Definitional unfolding of `AlgHom.piEquiv`. -/
theorem piEquiv_def :
    (piEquiv : AlgHom Δ C (∀ j, B j) ≃ ∀ j, AlgHom Δ C (B j)) =
      ⟨fun h j ↦ (piProj j).comp h, pi, fun _ ↦ ext fun _ ↦ rfl, fun _ ↦ funext fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem piEquiv_apply (h : AlgHom Δ C (∀ j, B j)) (j : J) :
    piEquiv h j = (piProj j).comp h := rfl

@[simp, grind =] theorem piEquiv_symm_apply (f : ∀ j, AlgHom Δ C (B j)) :
    piEquiv.symm f = pi f := rfl

end IndexedPi

/-- Pointwise evaluation homomorphism `(S → A) → A` at `s : S` on the power algebra `S → A`. -/
@[expose] def evalAt {Δ : OpSignature.{u, v}} {S : Type w₁} {A : Type w₂} [InfinitaryAlgebra Δ A]
    (s : S) : AlgHom Δ (S → A) A := piProj (B := fun _ ↦ A) s

/-- Definitional unfolding of `AlgHom.evalAt`. -/
theorem evalAt_def {Δ : OpSignature.{u, v}} {S : Type w₁} {A : Type w₂} [InfinitaryAlgebra Δ A]
    (s : S) : (evalAt s : AlgHom Δ (S → A) A) = piProj (B := fun _ ↦ A) s := rfl

@[simp, grind =] theorem evalAt_apply {Δ : OpSignature.{u, v}} {S : Type w₁} {A : Type w₂}
    [InfinitaryAlgebra Δ A] (s : S) (f : S → A) : evalAt (Δ := Δ) s f = f s := rfl

end AlgHom

/-! ### Subalgebras, Complete Lattice, Closure, and Homomorphic Ranges -/

/-- A `Δ`-subalgebra of `A` is a subset `carrier : Set A` closed under every `Δ`-operation. -/
structure Subalgebra (Δ : OpSignature.{u, v}) (A : Type w) [InfinitaryAlgebra Δ A] : Type w where
  /-- Underlying subset of `A`. -/
  carrier : Set A
  /-- Closure of `carrier` under every operation symbol `i : Δ.Idx`. -/
  op_mem' (i : Δ.Idx) (α : Δ.Arity i → A) :
    (∀ k, α k ∈ carrier) → InfinitaryAlgebra.op i α ∈ carrier

namespace Subalgebra
variable {Δ : OpSignature.{u, v}} {A : Type w} [InfinitaryAlgebra Δ A]

/-- `SetLike` membership coercion from `Subalgebra Δ A` to `Set A`. -/
instance instSetLike : SetLike (Subalgebra Δ A) A :=
  ⟨carrier, fun S T h ↦ by cases S; cases T; congr⟩

/-- Inclusion `PartialOrder` on `Subalgebra Δ A`. -/
instance instPartialOrder : PartialOrder (Subalgebra Δ A) := .ofSetLike (Subalgebra Δ A)

/-- Extensionality for `Δ`-subalgebras by element membership. -/
@[ext] theorem ext {S T : Subalgebra Δ A} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := SetLike.ext h

/-- A subalgebra `S` is closed under every operation symbol of `Δ`. -/
theorem op_mem (S : Subalgebra Δ A) {i : Δ.Idx} {α : Δ.Arity i → A} (hα : ∀ k, α k ∈ S) :
    InfinitaryAlgebra.op i α ∈ S := S.op_mem' i α hα

/-- Induced `Δ`-algebra structure on the carrier subtype of `S : Subalgebra Δ A`. -/
instance instInfinitaryAlgebra (S : Subalgebra Δ A) : InfinitaryAlgebra Δ S where
  op i α := ⟨InfinitaryAlgebra.op i fun k ↦ (α k : A), S.op_mem fun k ↦ (α k).property⟩

@[simp, grind =] theorem coe_op (S : Subalgebra Δ A) (i : Δ.Idx) (α : Δ.Arity i → S) :
    ((InfinitaryAlgebra.op i α : S) : A) = InfinitaryAlgebra.op i (fun k ↦ (α k : A)) := rfl

/-- Canonical subtype inclusion `S → A` as a `Δ`-algebra homomorphism. -/
@[expose] def subtypeHom (S : Subalgebra Δ A) : AlgHom Δ S A := ⟨Subtype.val, fun _ _ ↦ rfl⟩

/-- Definitional unfolding of `Subalgebra.subtypeHom`. -/
theorem subtypeHom_def (S : Subalgebra Δ A) : S.subtypeHom = ⟨Subtype.val, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem subtypeHom_apply (S : Subalgebra Δ A) (x : S) :
    S.subtypeHom x = (x : A) := rfl

/-- `Subalgebra.subtypeHom` is injective. -/
theorem subtypeHom_injective (S : Subalgebra Δ A) : Function.Injective S.subtypeHom :=
  Subtype.val_injective

/-- Greatest subalgebra `⊤` equal to all of `A`. -/
instance instTop : Top (Subalgebra Δ A) := ⟨⟨Set.univ, fun _ _ _ ↦ Set.mem_univ _⟩⟩

/-- `Subalgebra Δ A` is inhabited by `⊤`. -/
instance instInhabited : Inhabited (Subalgebra Δ A) := ⟨⊤⟩

@[simp] theorem mem_top (x : A) : x ∈ (⊤ : Subalgebra Δ A) := Set.mem_univ x

@[simp, norm_cast] theorem coe_top : ((⊤ : Subalgebra Δ A) : Set A) = Set.univ := rfl

/-- Binary intersection `S ⊓ T` of `Δ`-subalgebras. -/
instance instMin : Min (Subalgebra Δ A) :=
  ⟨fun S T ↦ ⟨S ∩ T, fun _ _ hα ↦ ⟨S.op_mem fun k ↦ (hα k).1, T.op_mem fun k ↦ (hα k).2⟩⟩⟩

@[simp, norm_cast] theorem coe_inf (S T : Subalgebra Δ A) :
    ((S ⊓ T : Subalgebra Δ A) : Set A) = (S : Set A) ∩ (T : Set A) := rfl

@[simp, grind =] theorem mem_inf {S T : Subalgebra Δ A} {x : A} :
    x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl

/-- Arbitrary intersection `sInf 𝒮` of a set `𝒮` of `Δ`-subalgebras. -/
instance instInfSet : InfSet (Subalgebra Δ A) where
  sInf 𝒮 := ⟨⋂ S ∈ 𝒮, (S : Set A), fun _ _ hα ↦
    Set.mem_iInter₂.2 fun S hS ↦ S.op_mem fun k ↦ Set.mem_iInter₂.1 (hα k) S hS⟩

@[simp, norm_cast] theorem coe_sInf (𝒮 : Set (Subalgebra Δ A)) :
    ((sInf 𝒮 : Subalgebra Δ A) : Set A) = ⋂ S ∈ 𝒮, (S : Set A) := rfl

@[simp, grind =] theorem mem_sInf {𝒮 : Set (Subalgebra Δ A)} {x : A} :
    x ∈ sInf 𝒮 ↔ ∀ S ∈ 𝒮, x ∈ S := Set.mem_iInter₂

/-- Complete lattice structure on `Subalgebra Δ A`. -/
instance instCompleteLattice : CompleteLattice (Subalgebra Δ A) where
  __ := completeLatticeOfInf (Subalgebra Δ A) fun _ ↦
    IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf
  le := (· ≤ ·); lt := (· < ·); top := ⊤; le_top _ x _ := mem_top x
  inf := (· ⊓ ·); sInf := InfSet.sInf; le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  inf_le_left _ _ _ := And.left; inf_le_right _ _ _ := And.right

@[simp, grind =] theorem mem_iInf {ι : Sort*} {S : ι → Subalgebra Δ A} {x : A} :
    x ∈ ⨅ j, S j ↔ ∀ j, x ∈ S j := by simp only [iInf, mem_sInf, Set.forall_mem_range]

@[simp, norm_cast] theorem coe_iInf {ι : Sort*} (S : ι → Subalgebra Δ A) :
    ((⨅ j, S j : Subalgebra Δ A) : Set A) = ⋂ j, (S j : Set A) := by
  ext x; simp only [SetLike.mem_coe, mem_iInf, Set.mem_iInter]

/-- Least `Δ`-subalgebra `Subalgebra.closure s` of `A` containing a subset `s : Set A`. -/
@[expose] def closure (s : Set A) : Subalgebra Δ A := sInf {S : Subalgebra Δ A | s ⊆ S}

/-- Definitional unfolding of `Subalgebra.closure`. -/
theorem closure_def (s : Set A) : closure (Δ := Δ) s = sInf {S : Subalgebra Δ A | s ⊆ S} := rfl

/-- Every generating set `s` is contained in `Subalgebra.closure s`. -/
@[simp] theorem subset_closure (s : Set A) : s ⊆ (closure (Δ := Δ) s : Set A) :=
  fun _ hx ↦ mem_sInf.2 fun _ hS ↦ hS hx

/-- Universal property of `Subalgebra.closure`: `closure s ≤ S ↔ s ⊆ S`. -/
@[simp, grind =] theorem closure_le {s : Set A} {S : Subalgebra Δ A} : closure s ≤ S ↔ s ⊆ S :=
  ⟨(subset_closure s).trans, fun h ↦ sInf_le h⟩

/-- Structural induction principle for `Subalgebra.closure s`: if `p` holds on `s` and is closed
under every `Δ`-operation, then `p` holds on all of `closure s`. -/
@[elab_as_elim]
theorem closure_induction {s : Set A} {p : A → Prop} {x : A} (hx : x ∈ closure (Δ := Δ) s)
    (hs : ∀ a ∈ s, p a)
    (hop : ∀ (i : Δ.Idx) (α : Δ.Arity i → A), (∀ k, p (α k)) → p (InfinitaryAlgebra.op i α)) :
    p x :=
  (closure_le (S := ⟨{a | p a}, hop⟩)).2 hs hx

end Subalgebra

namespace AlgHom

section SubalgebraAPI
variable {Δ : OpSignature.{u, v}} {A : Type w₁} {B : Type w₂}
variable [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B]

/-- Homomorphic image subalgebra `f.range : Subalgebra Δ B` of `f : AlgHom Δ A B`. -/
@[expose] def range (f : AlgHom Δ A B) : Subalgebra Δ B where
  carrier := Set.range f
  op_mem' i β hβ := by
    classical
    choose α hα using hβ
    exact ⟨InfinitaryAlgebra.op i α,
      (f.map_op i α).trans (congrArg (InfinitaryAlgebra.op i) (funext hα))⟩

@[simp, norm_cast] theorem coe_range (f : AlgHom Δ A B) : (f.range : Set B) = Set.range f := rfl

@[simp, grind =] theorem mem_range {f : AlgHom Δ A B} {y : B} :
    y ∈ f.range ↔ ∃ x, f x = y := Iff.rfl

/-- Every value `f x` lies in `f.range`. -/
theorem apply_mem_range (f : AlgHom Δ A B) (x : A) : f x ∈ f.range := ⟨x, rfl⟩

/-- Corestriction `A → f.range` of `f : AlgHom Δ A B` onto its range subalgebra. -/
@[expose] def rangeRestrict (f : AlgHom Δ A B) : AlgHom Δ A f.range :=
  ⟨fun x ↦ ⟨f x, ⟨x, rfl⟩⟩, fun i α ↦ Subtype.ext (f.map_op i α)⟩

/-- Definitional unfolding of `AlgHom.rangeRestrict`. -/
theorem rangeRestrict_def (f : AlgHom Δ A B) :
    f.rangeRestrict = ⟨fun x ↦ ⟨f x, ⟨x, rfl⟩⟩, fun i α ↦ Subtype.ext (f.map_op i α)⟩ := rfl

@[simp, grind =] theorem coe_rangeRestrict_apply (f : AlgHom Δ A B) (x : A) :
    (f.rangeRestrict x : B) = f x := rfl

@[simp] theorem subtypeHom_comp_rangeRestrict (f : AlgHom Δ A B) :
    f.range.subtypeHom.comp f.rangeRestrict = f := by ext x; rfl

/-- `AlgHom.rangeRestrict` is surjective onto `f.range`. -/
theorem rangeRestrict_surjective (f : AlgHom Δ A B) : Function.Surjective f.rangeRestrict :=
  fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

/-- `AlgHom.rangeRestrict` is bijective whenever `f` is injective. -/
theorem rangeRestrict_bijective_of_injective {f : AlgHom Δ A B} (hf : Function.Injective f) :
    Function.Bijective f.rangeRestrict :=
  ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

end SubalgebraAPI

end AlgHom

/-- Every injective `Δ`-algebra homomorphism `f : AlgHom Δ A B` induces a `Δ`-algebra equivalence
`AlgEquiv Δ A f.range` onto its range subalgebra. -/
@[expose] noncomputable def AlgEquiv.ofInjective {Δ : OpSignature.{u, v}} {A : Type w₁}
    {B : Type w₂} [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B]
    (f : AlgHom Δ A B) (hf : Function.Injective f) : AlgEquiv Δ A f.range :=
  AlgEquiv.ofBijective f.rangeRestrict (f.rangeRestrict_bijective_of_injective hf)

/-- Definitional unfolding of `AlgEquiv.ofInjective`. -/
theorem AlgEquiv.ofInjective_def {Δ : OpSignature.{u, v}} {A : Type w₁} {B : Type w₂}
    [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B]
    (f : AlgHom Δ A B) (hf : Function.Injective f) :
    AlgEquiv.ofInjective f hf =
      AlgEquiv.ofBijective f.rangeRestrict (f.rangeRestrict_bijective_of_injective hf) := rfl

@[simp, grind =] theorem AlgEquiv.coe_ofInjective_apply {Δ : OpSignature.{u, v}}
    {A : Type w₁} {B : Type w₂} [InfinitaryAlgebra Δ A] [InfinitaryAlgebra Δ B]
    (f : AlgHom Δ A B) (hf : Function.Injective f) (x : A) :
    (AlgEquiv.ofInjective f hf x : B) = f x := rfl

end AlgebraAPI

/-! ### Bundled Concrete Category `AlgCat.{w} Δ` and Amnestic Strictification -/

/-- Bundled concrete category of `Δ`-algebras in carrier universe `w`. -/
structure AlgCat.{w, u, v} (Δ : OpSignature.{u, v}) : Type (max u v (w + 1)) where
  /-- Underlying carrier type in `Type w`. -/
  carrier : Type w
  /-- `Δ`-algebra instance on `carrier`. -/
  [str : InfinitaryAlgebra Δ carrier]

attribute [instance] AlgCat.str

namespace AlgCat

section Category
universe w u v
variable {Δ : OpSignature.{u, v}}

/-- Coerce a bundled `Δ`-algebra `A : AlgCat.{w} Δ` to its carrier type. -/
instance instCoeSort : CoeSort (AlgCat.{w} Δ) (Type w) := ⟨AlgCat.carrier⟩
attribute [coe] AlgCat.carrier

/-- Bundle `A : Type w` carrying `[InfinitaryAlgebra Δ A]` as an object of `AlgCat.{w} Δ`. -/
@[expose] def of (A : Type w) [InfinitaryAlgebra Δ A] : AlgCat.{w} Δ := ⟨A⟩

/-- Definitional unfolding of `AlgCat.of`. -/
theorem of_def (A : Type w) [InfinitaryAlgebra Δ A] : of (Δ := Δ) A = ⟨A⟩ := rfl

@[simp, grind =] theorem coe_of (A : Type w) [InfinitaryAlgebra Δ A] :
    (of (Δ := Δ) A : Type w) = A := rfl

/-- Bundled morphism type in `AlgCat.{w} Δ`, wrapping `AlgHom Δ A.carrier B.carrier`. -/
@[ext]
structure Hom (A B : AlgCat.{w} Δ) : Type w where
  /-- Construct a morphism in `AlgCat.{w} Δ` from a `Δ`-algebra homomorphism. -/
  _mkInternal ::
  /-- Underlying `Δ`-algebra homomorphism. -/
  hom' : AlgHom Δ A.carrier B.carrier

/-- `Category` instance on `AlgCat.{w} Δ`. -/
instance instCategory : Category.{w} (AlgCat.{w} Δ) where
  Hom A B := Hom A B
  id A := ⟨AlgHom.id Δ A.carrier⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- `ConcreteCategory` instance on `AlgCat.{w} Δ` with `(forget (AlgCat.{w} Δ)).obj A = A.carrier`
definitionally. -/
instance instConcreteCategory :
    ConcreteCategory.{w} (AlgCat.{w} Δ) (fun A B ↦ AlgHom Δ A.carrier B.carrier) where
  hom := Hom.hom'
  ofHom := Hom._mkInternal

/-- Extract the underlying `AlgHom` from a morphism in `AlgCat.{w} Δ`. -/
abbrev Hom.hom {A B : AlgCat.{w} Δ} (f : Hom A B) : AlgHom Δ A.carrier B.carrier :=
  ConcreteCategory.hom (C := AlgCat.{w} Δ) f

/-- View `f : AlgHom Δ X Y` as a morphism `of X ⟶ of Y` in `AlgCat.{w} Δ`. -/
abbrev ofHom {X Y : Type w} [InfinitaryAlgebra Δ X] [InfinitaryAlgebra Δ Y]
    (f : AlgHom Δ X Y) : of (Δ := Δ) X ⟶ of (Δ := Δ) Y :=
  ConcreteCategory.ofHom (C := AlgCat.{w} Δ) f

/-- Morphism extensionality in `AlgCat.{w} Δ` via equality of underlying `AlgHom`s. -/
@[ext] theorem hom_ext {A B : AlgCat.{w} Δ} {f g : A ⟶ B} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

/-- Pointwise extensionality for morphisms in `AlgCat.{w} Δ`. -/
@[ext] theorem ext {A B : AlgCat.{w} Δ} {f g : A ⟶ B} (h : ∀ x : A, f x = g x) : f = g :=
  ConcreteCategory.hom_ext f g h

@[simp] theorem hom_id (A : AlgCat.{w} Δ) : (𝟙 A : A ⟶ A).hom = AlgHom.id Δ A.carrier := rfl

@[simp] theorem hom_comp {A B C : AlgCat.{w} Δ} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Pointwise evaluation of `AlgCat.ofHom`. -/
theorem ofHom_apply {X Y : Type w} [InfinitaryAlgebra Δ X] [InfinitaryAlgebra Δ Y]
    (f : AlgHom Δ X Y) (x : X) : ofHom f x = f x := rfl

@[simp] theorem forget_obj (A : AlgCat.{w} Δ) : (forget (AlgCat.{w} Δ)).obj A = A.carrier := rfl

@[simp] theorem forget_map_apply {A B : AlgCat.{w} Δ} (f : A ⟶ B) (x : A.carrier) :
    (forget (AlgCat.{w} Δ)).map f x = f x := rfl

/-- Promote an `AlgEquiv Δ A B` to a categorical isomorphism `A ≅ B` in `AlgCat.{w} Δ`. -/
@[expose] def isoOfEquiv {A B : AlgCat.{w} Δ} (e : AlgEquiv Δ A B) : A ≅ B where
  hom := ConcreteCategory.ofHom e.toAlgHom; inv := ConcreteCategory.ofHom e.symm.toAlgHom
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x; inv_hom_id := ext fun y ↦ e.apply_symm_apply y

@[simp, grind =] theorem isoOfEquiv_hom_apply {A B : AlgCat.{w} Δ} (e : AlgEquiv Δ A B) (x : A) :
    (isoOfEquiv e).hom x = e x := rfl

@[simp, grind =] theorem isoOfEquiv_inv_apply {A B : AlgCat.{w} Δ} (e : AlgEquiv Δ A B) (y : B) :
    (isoOfEquiv e).inv y = e.symm y := rfl

/-- Extract an `AlgEquiv Δ A B` from a categorical isomorphism `A ≅ B` in `AlgCat.{w} Δ`. -/
@[expose] def equivOfIso {A B : AlgCat.{w} Δ} (e : A ≅ B) : AlgEquiv Δ A B where
  toFun := e.hom.hom; invFun := e.inv.hom
  left_inv x := ConcreteCategory.congr_hom e.hom_inv_id x
  right_inv y := ConcreteCategory.congr_hom e.inv_hom_id y
  map_op' := e.hom.hom.map_op

@[simp, grind =] theorem equivOfIso_apply {A B : AlgCat.{w} Δ} (e : A ≅ B) (x : A) :
    equivOfIso e x = e.hom x := rfl

@[simp, grind =] theorem equivOfIso_symm_apply {A B : AlgCat.{w} Δ} (e : A ≅ B) (y : B) :
    (equivOfIso e).symm y = e.inv y := rfl

/-- The forgetful functor `forget (AlgCat.{w} Δ)` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget (AlgCat.{w} Δ)).ReflectsIsomorphisms where
  reflects {A B} f hf := by
    have hbij : Function.Bijective f := (CategoryTheory.isIso_iff_bijective _).mp hf
    let e : A ≅ B := isoOfEquiv (AlgEquiv.ofBijective f.hom hbij)
    exact (ext fun _ ↦ rfl : e.hom = f) ▸ e.isIso_hom

/-- A morphism in `AlgCat.{w} Δ` is an isomorphism iff its underlying function is bijective. -/
theorem isIso_iff_bijective {A B : AlgCat.{w} Δ} (f : A ⟶ B) :
    IsIso f ↔ Function.Bijective f :=
  ⟨fun _ ↦ (CategoryTheory.isIso_iff_bijective ((forget (AlgCat.{w} Δ)).map f)).mp inferInstance,
   fun hf ↦
     have : IsIso ((forget (AlgCat.{w} Δ)).map f) :=
       (CategoryTheory.isIso_iff_bijective ((forget (AlgCat.{w} Δ)).map f)).mpr hf
     isIso_of_reflects_iso f (forget (AlgCat.{w} Δ))⟩

variable (Δ) in
/-- Terminal one-element object `PUnit` in `AlgCat.{w} Δ`. -/
@[expose] def punitObj : AlgCat.{w, u, v} Δ := of PUnit.{w + 1}

/-- Definitional unfolding of `AlgCat.punitObj`. -/
theorem punitObj_def (Δ : OpSignature.{u, v}) : punitObj.{w} Δ = of PUnit.{w + 1} := rfl

@[simp, grind =] theorem coe_punitObj : (punitObj.{w} Δ : Type w) = PUnit.{w + 1} := rfl

/-- `AlgCat.punitObj Δ` is a terminal object in `AlgCat.{w} Δ`. -/
def isTerminalPUnitObj (Δ : OpSignature.{u, v}) : IsTerminal (punitObj.{w} Δ) :=
  IsTerminal.ofUniqueHom (fun A ↦ ConcreteCategory.ofHom (AlgHom.terminal Δ A))
    (fun _ _ ↦ ext fun _ ↦ rfl)

/-- `AlgCat.{w} Δ` is inhabited by `AlgCat.punitObj Δ`. -/
instance instInhabited : Inhabited (AlgCat.{w} Δ) := ⟨punitObj Δ⟩

/-- Amnesticity of `forget (AlgCat.{w} Δ)`: if `A` and `B` have equal carriers `h : A.carrier =
B.carrier` and a morphism `f : A ⟶ B` acting as `cast h`, then `A = B`. -/
theorem ext_of_id_hom {A B : AlgCat.{w} Δ} (h : A.carrier = B.carrier) (f : A ⟶ B)
    (hf : ∀ x : A.carrier, f x = cast h x) : A = B := by
  cases A with | @mk X strA =>
  cases B with | @mk Y strB =>
  dsimp only at h hf; subst h
  cases f with | _mkInternal g => cases g with | mk fn hfn =>
  congr; refine InfinitaryAlgebra.ext_of_op_eq fun i α ↦ ?_
  have hmap := hfn i α
  have hlhs : fn (@InfinitaryAlgebra.op Δ X strA i α) = @InfinitaryAlgebra.op Δ X strA i α :=
    hf (@InfinitaryAlgebra.op Δ X strA i α)
  rw [hlhs, show fn ∘ α = α from funext fun k ↦ hf (α k)] at hmap
  exact hmap

end Category

section Strictification
universe u

private abbrev transportObj {Δ₁ Δ₂ : OpSignature.{u, u}} (F : AlgCat.{u} Δ₁ ⥤ AlgCat.{u} Δ₂)
    (η : forget (AlgCat.{u} Δ₁) ≅ F ⋙ forget (AlgCat.{u} Δ₂)) (A : AlgCat.{u} Δ₁) :
    AlgCat.{u} Δ₂ :=
  { carrier := A.carrier
    str := InfinitaryAlgebra.comapEquiv Δ₂ (B := (F.obj A).carrier) (η.app A).toEquiv }

private def transportObjIso {Δ₁ Δ₂ : OpSignature.{u, u}} (F : AlgCat.{u} Δ₁ ⥤ AlgCat.{u} Δ₂)
    (η : forget (AlgCat.{u} Δ₁) ≅ F ⋙ forget (AlgCat.{u} Δ₂)) (A : AlgCat.{u} Δ₁) :
    transportObj F η A ≅ F.obj A :=
  isoOfEquiv (AlgEquiv.ofComapEquiv Δ₂ (B := (F.obj A).carrier) (η.app A).toEquiv)

private def transportFunctor {Δ₁ Δ₂ : OpSignature.{u, u}} (F : AlgCat.{u} Δ₁ ⥤ AlgCat.{u} Δ₂)
    (η : forget (AlgCat.{u} Δ₁) ≅ F ⋙ forget (AlgCat.{u} Δ₂)) :
    AlgCat.{u} Δ₁ ⥤ AlgCat.{u} Δ₂ where
  obj A := transportObj F η A
  map {X Y} f := (transportObjIso F η X).hom ≫ F.map f ≫ (transportObjIso F η Y).inv
  map_id _ := by simp
  map_comp _ _ := by simp

private theorem transportFunctor_map_apply {Δ₁ Δ₂ : OpSignature.{u, u}}
    (F : AlgCat.{u} Δ₁ ⥤ AlgCat.{u} Δ₂)
    (η : forget (AlgCat.{u} Δ₁) ≅ F ⋙ forget (AlgCat.{u} Δ₂))
    {X Y : AlgCat.{u} Δ₁} (f : X ⟶ Y) (x : X.carrier) :
    ((transportFunctor F η).map f : X.carrier → Y.carrier) x = f x := by
  have hnat : η.hom.app Y (f x) = F.map f (η.hom.app X x) :=
    ConcreteCategory.congr_hom (η.hom.naturality f) x
  have hinv : η.inv.app Y (η.hom.app Y (f x)) = f x :=
    ConcreteCategory.congr_hom (η.hom_inv_id_app Y) (f x)
  change (η.app Y).inv (F.map f ((η.app X).hom x)) = f x
  simpa only [Iso.app_hom, Iso.app_inv, ← hnat] using hinv

private theorem transportFunctor_comp_forget {Δ₁ Δ₂ : OpSignature.{u, u}}
    (F : AlgCat.{u} Δ₁ ⥤ AlgCat.{u} Δ₂)
    (η : forget (AlgCat.{u} Δ₁) ≅ F ⋙ forget (AlgCat.{u} Δ₂)) :
    transportFunctor F η ⋙ forget (AlgCat.{u} Δ₂) = forget (AlgCat.{u} Δ₁) := by
  refine Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  simp only [Functor.comp_map]; exact transportFunctor_map_apply F η f x

private lemma eqToHom_apply_of_carrier_eq {Δ : OpSignature.{u, u}} {X Y : AlgCat.{u} Δ}
    (h : X = Y) (hcar : X.carrier = Y.carrier) (x : X.carrier) :
    (eqToHom h : X ⟶ Y) x = cast hcar x := by subst h; rfl

private theorem transportFunctor_comp_eq_id {Δ₁ Δ₂ : OpSignature.{u, u}}
    (F : AlgCat.{u} Δ₁ ⥤ AlgCat.{u} Δ₂) (G : AlgCat.{u} Δ₂ ⥤ AlgCat.{u} Δ₁)
    (hFG : F ⋙ G = 𝟭 (AlgCat.{u} Δ₁))
    (η₁ : forget (AlgCat.{u} Δ₁) ≅ F ⋙ forget (AlgCat.{u} Δ₂))
    (η₂ : forget (AlgCat.{u} Δ₂) ≅ G ⋙ forget (AlgCat.{u} Δ₁))
    (hcomp : ∀ (A : AlgCat.{u} Δ₁) (x : A.carrier),
      ((forget (AlgCat.{u} Δ₁)).map (eqToHom (Functor.congr_obj hFG A)))
        (η₂.hom.app (F.obj A) (η₁.hom.app A x)) = x) :
    transportFunctor F η₁ ⋙ transportFunctor G η₂ = 𝟭 (AlgCat.{u} Δ₁) := by
  have hObj : ∀ A : AlgCat.{u} Δ₁,
      (transportFunctor G η₂).obj ((transportFunctor F η₁).obj A) = A := fun A ↦ by
    let φ : (transportFunctor G η₂).obj ((transportFunctor F η₁).obj A) ⟶ A :=
      (transportFunctor G η₂).map (transportObjIso F η₁ A).hom ≫
        (transportObjIso G η₂ (F.obj A)).hom ≫ eqToHom (Functor.congr_obj hFG A)
    refine ext_of_id_hom rfl φ fun x ↦ ?_
    have h1 := transportFunctor_map_apply G η₂ (transportObjIso F η₁ A).hom x
    change (eqToHom (Functor.congr_obj hFG A)) ((transportObjIso G η₂ (F.obj A)).hom
      (((transportFunctor G η₂).map (transportObjIso F η₁ A).hom :
        A.carrier → (F.obj A).carrier) x)) = x
    rw [h1]; exact hcomp A x
  refine Functor.ext hObj fun A₁ A₂ f ↦ ext fun x ↦ ?_
  have lhs_eq : (((transportFunctor F η₁ ⋙ transportFunctor G η₂).map f) :
      A₁.carrier → A₂.carrier) x = f x :=
    (transportFunctor_map_apply G η₂ ((transportFunctor F η₁).map f) x).trans
      (transportFunctor_map_apply F η₁ f x)
  have hx1 : (eqToHom (hObj A₁)) x = x := eqToHom_apply_of_carrier_eq (hObj A₁) rfl x
  have hx2 : (eqToHom (hObj A₂).symm) (f x) = f x :=
    eqToHom_apply_of_carrier_eq (hObj A₂).symm rfl (f x)
  change (((transportFunctor F η₁ ⋙ transportFunctor G η₂).map f) :
    A₁.carrier → A₂.carrier) x = (eqToHom (hObj A₂).symm) (f ((eqToHom (hObj A₁)) x))
  rw [lhs_eq, hx1, hx2]

/-- **Amnestic Strictification Theorem**: any categorical isomorphism
`e : Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ')` equipped with a natural isomorphism
`η : forget (AlgCat.{u} Δ) ≅ e.hom.toFunctor ⋙ forget (AlgCat.{u} Δ')` can be upgraded to a
strict concrete categorical isomorphism `e'` satisfying
`e'.hom.toFunctor ⋙ forget (AlgCat.{u} Δ') = forget (AlgCat.{u} Δ)` on the nose. -/
theorem exists_strictConcreteIso_of_natIso {Δ Δ' : OpSignature.{u, u}}
    (e : Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ'))
    (η : forget (AlgCat.{u} Δ) ≅ e.hom.toFunctor ⋙ forget (AlgCat.{u} Δ')) :
    ∃ e' : Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ'),
      e'.hom.toFunctor ⋙ forget (AlgCat.{u} Δ') = forget (AlgCat.{u} Δ) := by
  let F : AlgCat.{u} Δ ⥤ AlgCat.{u} Δ' := e.hom.toFunctor
  let G : AlgCat.{u} Δ' ⥤ AlgCat.{u} Δ := e.inv.toFunctor
  have hFG : F ⋙ G = 𝟭 (AlgCat.{u} Δ) := congrArg Cat.Hom.toFunctor e.hom_inv_id
  have hGF : G ⋙ F = 𝟭 (AlgCat.{u} Δ') := congrArg Cat.Hom.toFunctor e.inv_hom_id
  have hGF_forget : forget (AlgCat.{u} Δ') = G ⋙ F ⋙ forget (AlgCat.{u} Δ') := by
    rw [← Functor.assoc, hGF, Functor.id_comp]
  let η' : forget (AlgCat.{u} Δ') ≅ G ⋙ forget (AlgCat.{u} Δ) :=
    eqToIso hGF_forget ≪≫ Functor.isoWhiskerLeft G η.symm
  have hF'G' : transportFunctor F η ⋙ transportFunctor G η' = 𝟭 (AlgCat.{u} Δ) := by
    refine transportFunctor_comp_eq_id F G hFG η η' fun A x ↦ ?_
    have hA : G.obj (F.obj A) = A := Functor.congr_obj hFG A
    rw [eqToHom_map (forget (AlgCat.{u} Δ))]
    simp only [η', Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom, CategoryTheory.comp_apply]
    have hcongr := NatTrans.congr η.inv hA
    rw [eqToHom_map, eqToHom_map] at hcongr
    rw [ConcreteCategory.congr_hom hcongr
      ((eqToHom (Functor.congr_obj hGF_forget (F.obj A))) (η.hom.app A x))]
    simp only [CategoryTheory.comp_apply]
    rw [← CategoryTheory.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl,
      types_id_apply, ← CategoryTheory.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans,
      eqToHom_refl, types_id_apply, Iso.hom_inv_id_app_apply]
  have hG'F' : transportFunctor G η' ⋙ transportFunctor F η = 𝟭 (AlgCat.{u} Δ') := by
    refine transportFunctor_comp_eq_id G F hGF η' η fun B y ↦ ?_
    rw [eqToHom_map (forget (AlgCat.{u} Δ')) (Functor.congr_obj hGF B)]
    simp only [η', Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom,
      CategoryTheory.comp_apply, Iso.inv_hom_id_app_apply]
    rw [← CategoryTheory.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl,
      types_id_apply]
  exact ⟨⟨(transportFunctor F η).toCatHom, (transportFunctor G η').toCatHom,
    Cat.ext hF'G', Cat.ext hG'F'⟩, transportFunctor_comp_forget F η⟩

/-- Slice formulation of the Amnestic Strictification Theorem: any categorical isomorphism
`e : Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ')` equipped with a natural isomorphism
`η : forget (AlgCat.{u} Δ) ≅ e.hom.toFunctor ⋙ forget (AlgCat.{u} Δ')` yields an isomorphism
`Over.mk (forget (AlgCat.{u} Δ)).toCatHom ≅ Over.mk (forget (AlgCat.{u} Δ')).toCatHom` in
`Over (Cat.of (Type u))`. -/
theorem nonempty_overForgetIso_of_natIso {Δ Δ' : OpSignature.{u, u}}
    (e : Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ'))
    (η : forget (AlgCat.{u} Δ) ≅ e.hom.toFunctor ⋙ forget (AlgCat.{u} Δ')) :
    Nonempty (Over.mk (forget (AlgCat.{u} Δ)).toCatHom ≅
      Over.mk (forget (AlgCat.{u} Δ')).toCatHom) :=
  let ⟨e', he'⟩ := exists_strictConcreteIso_of_natIso e η
  ⟨Over.isoMk e' (Cat.ext he')⟩

end Strictification

end AlgCat

/-! ### Domain-Authentic Concrete Witnesses -/

section Witnesses
universe u v

/-- Countably infinitary algebra structure on `Set ℕ` over `OpSignature.countableInfinitary`,
interpreting the `ℕ`-ary operation symbol as countable union `α ↦ ⋃ n, α n`. -/
instance instInfinitaryAlgebraCountableInfinitarySetNat :
    InfinitaryAlgebra OpSignature.countableInfinitary.{u, v} (Set ℕ) := ⟨fun _ α ↦ ⋃ n, α n⟩

@[simp, grind =] theorem countableInfinitary_setNat_op
    (i : OpSignature.countableInfinitary.{u, v}.Idx)
    (α : OpSignature.countableInfinitary.{u, v}.Arity i → Set ℕ) :
    InfinitaryAlgebra.op i α = ⋃ n, α n := rfl

/-- Standard binary magma structure on `ℕ` over `OpSignature.magma` via addition. -/
instance instInfinitaryAlgebraMagmaNat :
    InfinitaryAlgebra OpSignature.magma.{u} ℕ := ⟨fun _ α ↦ α false + α true⟩

@[simp, grind =] theorem magma_nat_op (i : OpSignature.magma.{u}.Idx)
    (α : OpSignature.magma.{u}.Arity i → ℕ) :
    InfinitaryAlgebra.op i α = α false + α true := rfl

/-- Doubling `n ↦ 2 * n` is an injective `OpSignature.magma`-homomorphism `ℕ → ℕ`. -/
@[expose] def doubleMagmaNatHom : AlgHom OpSignature.magma.{u} ℕ ℕ :=
  ⟨fun n ↦ 2 * n, fun _ α ↦ Nat.mul_add 2 (α false) (α true)⟩

@[simp, grind =] theorem doubleMagmaNatHom_apply (n : ℕ) : doubleMagmaNatHom.{u} n = 2 * n := rfl

/-- Non-vacuity witness on `ℕ` over `OpSignature.magma`: `(doubleMagmaNatHom).range ≠ ⊤`. -/
theorem doubleMagmaNatHom_range_ne_top : (doubleMagmaNatHom.{u}).range ≠ ⊤ := by
  intro htop
  obtain ⟨k, hk⟩ := AlgHom.mem_range.mp (htop ▸ Subalgebra.mem_top 1)
  change 2 * k = 1 at hk; omega

/-- Infinitary-vs-finitary witness on `Set ℕ` over `OpSignature.countableInfinitary`: the single
countable-union operation applied to `n ↦ {n.down}` produces all of `Set.univ`. -/
theorem countableInfinitary_iUnion_singletons_eq_univ
    (i : OpSignature.countableInfinitary.{u, v}.Idx) :
    InfinitaryAlgebra.op (Δ := OpSignature.countableInfinitary.{u, v}) i
      (fun n ↦ ({n.down} : Set ℕ)) = Set.univ := by
  rw [countableInfinitary_setNat_op]
  ext k
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨ULift.up k, rfl⟩

end Witnesses

end PaperLib.UniversalAlgebra
