module

public import Mathlib.RingTheory.Morita.Matrix
public import TauCeti.Algebra.BrauerGroup.Quaternion

import TauCeti.Algebra.BrauerGroup.Division

/-!
# Morita Characterization of Brauer Equivalence and Division-Algebra Rigidity

This module establishes the Morita endomorphism transport API over commutative semirings, proves
unconditional division-algebra Morita rigidity `IsMoritaEquivalent R D E ↔ Nonempty (D ≃ₐ[R] E)`
over arbitrary commutative semirings without finite-dimensionality or centrality assumptions, and
deduces the categorical characterization of Brauer equivalence of finite-dimensional central simple
algebras over a field `K` as `K`-linear Morita equivalence.

## Main declarations

* `ModuleCat.endModuleEndAlgEquiv`: canonical `R`-algebra isomorphism
  `CategoryTheory.End X ≃ₐ[R] Module.End A X` for `X : ModuleCat A`.
* `ModuleCat.regularEndAlgEquiv` / `ModuleCat.regularEndOpAlgEquiv` /
  `ModuleCat.uliftRegularEndAlgEquiv`: canonical `R`-algebra isomorphisms identifying the regular
  endomorphism algebra of `A` (and `ULift.{w} A`) in `ModuleCat A` with `Aᵐᵒᵖ` (and its opposite
  with `A`).
* `ModuleCat.endCongrAlgEquiv`: conjugation `R`-algebra isomorphism
  `CategoryTheory.End X ≃ₐ[R] CategoryTheory.End Y` induced by `X ≅ Y` in `ModuleCat A`.
* `MoritaEquivalence.endAlgEquiv`: `R`-algebra isomorphism
  `CategoryTheory.End X ≃ₐ[R] CategoryTheory.End (e.eqv.functor.obj X)` induced by an `R`-Morita
  equivalence.
* `MoritaEquivalence.ofAlgEquivMatrix` / `IsMoritaEquivalent.of_algEquiv_matrix`: matrix algebra
  isomorphisms `Mₘ(A) ≃ₐ[R] Mₙ(B)` (`m, n ≠ 0`) induce `R`-Morita equivalence.
* `MoritaEquivalence.nonempty_algEquiv_of_divisionRing` /
  `MoritaEquivalence.toAlgEquivOfDivisionRing` /
  `isMoritaEquivalent_iff_nonempty_algEquiv_of_divisionRing`: division-algebra Morita rigidity over
  arbitrary commutative semirings across arbitrary universes.
* `TauCeti.isBrauerEquivalent_iff_isMoritaEquivalent` /
  `TauCeti.BrauerGroup.mk_eq_mk_iff_isMoritaEquivalent` /
  `TauCeti.isBrauerTrivial_iff_isMoritaEquivalent` /
  `TauCeti.BrauerGroup.mk_eq_one_iff_isMoritaEquivalent`: Brauer equivalence and Brauer triviality
  of central simple `K`-algebras coincide with `K`-Morita equivalence.
* `TauCeti.isMoritaEquivalent_matrix_two_real`, `TauCeti.not_nonempty_algEquiv_matrix_two_real`,
  `TauCeti.Quaternion.not_isMoritaEquivalent_real`: active positive and negative witnesses over `ℝ`.
-/

public section

open CategoryTheory
open scoped ModuleCat.Algebra Quaternion

universe u₀ u₁ u₂ u v w

/-! ### Regular endomorphism algebra and Morita endomorphism transport -/

namespace ModuleCat

section ObjectEnd

variable (R : Type u₀) [CommSemiring R] {A : Type u₁} [Ring A] [Algebra R A]

/-- For an object `X : ModuleCat A` over an `R`-algebra `A`, `CategoryTheory.End X` is canonically
isomorphic as an `R`-algebra to `Module.End A X`. -/
def endModuleEndAlgEquiv (X : ModuleCat.{v} A) :
    CategoryTheory.End X ≃ₐ[R] Module.End A X where
  toFun f := f.asHom.hom
  invFun g := .of (ofHom g)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolding equation for `ModuleCat.endModuleEndAlgEquiv`. -/
theorem endModuleEndAlgEquiv_def (X : ModuleCat.{v} A) (f : CategoryTheory.End X) :
    endModuleEndAlgEquiv R X f = f.asHom.hom :=
  (rfl)

/-- Evaluating `ModuleCat.endModuleEndAlgEquiv R X f` at `x : X` applies `f.asHom` to `x`. -/
@[simp, grind =]
theorem endModuleEndAlgEquiv_apply (X : ModuleCat.{v} A) (f : CategoryTheory.End X) (x : X) :
    endModuleEndAlgEquiv R X f x = f.asHom x :=
  (rfl)

/-- The inverse of `ModuleCat.endModuleEndAlgEquiv R X` packages an `A`-linear endomorphism `g` as a
categorical endomorphism `.of (ofHom g)`. -/
@[simp, grind =]
theorem endModuleEndAlgEquiv_symm_apply (X : ModuleCat.{v} A) (g : Module.End A X) :
    (endModuleEndAlgEquiv R X).symm g = .of (ofHom g) :=
  (rfl)

/-- Conjugation by an isomorphism `α : X ≅ Y` in `ModuleCat A` defines an `R`-algebra isomorphism
`CategoryTheory.End X ≃ₐ[R] CategoryTheory.End Y`. -/
def endCongrAlgEquiv {X Y : ModuleCat.{v} A} (α : X ≅ Y) :
    CategoryTheory.End X ≃ₐ[R] CategoryTheory.End Y where
  toFun f := .of (α.inv ≫ f.asHom ≫ α.hom)
  invFun g := .of (α.hom ≫ g.asHom ≫ α.inv)
  left_inv f := by ext : 1; simp
  right_inv g := by ext : 1; simp
  map_mul' f g := by ext : 1; simp
  map_add' f g := by ext : 1; simp
  map_smul' r f := by
    ext : 1
    change α.inv ≫ (r • f.asHom) ≫ α.hom = r • (α.inv ≫ f.asHom ≫ α.hom)
    simp

/-- Unfolding equation for `ModuleCat.endCongrAlgEquiv`. -/
theorem endCongrAlgEquiv_def {X Y : ModuleCat.{v} A} (α : X ≅ Y) (f : CategoryTheory.End X) :
    endCongrAlgEquiv R α f = .of (α.inv ≫ f.asHom ≫ α.hom) :=
  (rfl)

/-- Underlying morphism of `ModuleCat.endCongrAlgEquiv R α f` as `α.inv ≫ f.asHom ≫ α.hom`. -/
@[simp, grind =]
theorem endCongrAlgEquiv_apply_asHom {X Y : ModuleCat.{v} A} (α : X ≅ Y)
    (f : CategoryTheory.End X) :
    (endCongrAlgEquiv R α f).asHom = α.inv ≫ f.asHom ≫ α.hom :=
  (rfl)

/-- Underlying morphism of `(ModuleCat.endCongrAlgEquiv R α).symm g` as
`α.hom ≫ g.asHom ≫ α.inv`. -/
@[grind =]
theorem endCongrAlgEquiv_symm_apply_asHom {X Y : ModuleCat.{v} A} (α : X ≅ Y)
    (g : CategoryTheory.End Y) :
    ((endCongrAlgEquiv R α).symm g).asHom = α.hom ≫ g.asHom ≫ α.inv :=
  (rfl)

/-- Conjugating endomorphisms of `X : ModuleCat A` by `Iso.refl X` is the identity `R`-algebra
automorphism. -/
@[simp, grind =]
theorem endCongrAlgEquiv_refl (X : ModuleCat.{v} A) :
    endCongrAlgEquiv R (Iso.refl X) = AlgEquiv.refl := by
  ext f : 2
  simp

/-- Inverting `ModuleCat.endCongrAlgEquiv R α` coincides with conjugating by `α.symm`. -/
@[simp, grind =]
theorem endCongrAlgEquiv_symm {X Y : ModuleCat.{v} A} (α : X ≅ Y) :
    (endCongrAlgEquiv R α).symm = endCongrAlgEquiv R α.symm :=
  (rfl)

/-- Conjugating endomorphisms along a composite isomorphism `α ≪≫ β` factors as the composition of
`ModuleCat.endCongrAlgEquiv R α` and `ModuleCat.endCongrAlgEquiv R β`. -/
@[simp, grind =]
theorem endCongrAlgEquiv_trans {X Y Z : ModuleCat.{v} A} (α : X ≅ Y) (β : Y ≅ Z) :
    endCongrAlgEquiv R (α ≪≫ β) = (endCongrAlgEquiv R α).trans (endCongrAlgEquiv R β) := by
  ext f : 2
  simp

end ObjectEnd

section RegularEnd

variable (R : Type u₀) [CommSemiring R] (A : Type u₁) [Ring A] [Algebra R A]

/-- Right multiplication identifies `Aᵐᵒᵖ` with the endomorphism `R`-algebra
`CategoryTheory.End (ModuleCat.of A A)` under operator composition. -/
def regularEndAlgEquiv : Aᵐᵒᵖ ≃ₐ[R] CategoryTheory.End (ModuleCat.of A A) where
  toFun a := .of (ofHom (LinearMap.mulRight A a.unop))
  invFun f := MulOpposite.op (f.asHom (1 : A))
  left_inv a := MulOpposite.unop_injective (one_mul a.unop)
  right_inv f := by
    refine CategoryTheory.End.ext (hom_ext (LinearMap.ext fun x ↦ ?_))
    simpa using (f.asHom.hom.map_smul x (1 : A)).symm
  map_mul' a b := by
    refine CategoryTheory.End.ext (hom_ext (LinearMap.ext fun x ↦ ?_))
    exact (mul_assoc x b.unop a.unop).symm
  map_add' a b := by
    refine CategoryTheory.End.ext (hom_ext (LinearMap.ext fun x ↦ ?_))
    exact mul_add x a.unop b.unop
  map_smul' r a := by
    refine CategoryTheory.End.ext (hom_ext (LinearMap.ext fun x ↦ ?_))
    change x * (r • a.unop) = algebraMap R A r * (x * a.unop)
    rw [Algebra.smul_def, ← mul_assoc, ← Algebra.commutes, mul_assoc]

/-- Unfolding equation for `ModuleCat.regularEndAlgEquiv`. -/
theorem regularEndAlgEquiv_def (a : Aᵐᵒᵖ) :
    regularEndAlgEquiv R A a = .of (ofHom (LinearMap.mulRight A a.unop)) :=
  (rfl)

/-- Evaluating `ModuleCat.regularEndAlgEquiv R A a` at `x : A` right-multiplies `x` by `a.unop`. -/
@[simp, grind =]
theorem regularEndAlgEquiv_apply (a : Aᵐᵒᵖ) (x : A) :
    (regularEndAlgEquiv R A a).asHom x = x * a.unop :=
  (rfl)

/-- The inverse of `ModuleCat.regularEndAlgEquiv R A` evaluates a categorical endomorphism at `1` in
`Aᵐᵒᵖ`. -/
@[simp, grind =]
theorem regularEndAlgEquiv_symm_apply (f : CategoryTheory.End (ModuleCat.of A A)) :
    (regularEndAlgEquiv R A).symm f = MulOpposite.op (f.asHom (1 : A)) :=
  (rfl)

/-- Right multiplication identifies an `R`-algebra `A` with the opposite endomorphism algebra
`(CategoryTheory.End (ModuleCat.of A A))ᵐᵒᵖ`, with inverse given by evaluation at `1`. -/
def regularEndOpAlgEquiv : A ≃ₐ[R] (CategoryTheory.End (ModuleCat.of A A))ᵐᵒᵖ :=
  (AlgEquiv.opOp R A).trans (AlgEquiv.op (regularEndAlgEquiv R A))

/-- Unfolding equation for `ModuleCat.regularEndOpAlgEquiv`. -/
theorem regularEndOpAlgEquiv_def (a : A) :
    regularEndOpAlgEquiv R A a = MulOpposite.op (.of (ofHom (LinearMap.mulRight A a))) :=
  (rfl)

/-- Evaluating `(ModuleCat.regularEndOpAlgEquiv R A a).unop` at `x : A` right-multiplies `x` by
`a`. -/
@[simp, grind =]
theorem regularEndOpAlgEquiv_apply (a x : A) :
    (regularEndOpAlgEquiv R A a).unop.asHom x = x * a :=
  (rfl)

/-- The inverse of `ModuleCat.regularEndOpAlgEquiv R A` evaluates `f.unop` at `1 : A`. -/
@[simp, grind =]
theorem regularEndOpAlgEquiv_symm_apply (f : (CategoryTheory.End (ModuleCat.of A A))ᵐᵒᵖ) :
    (regularEndOpAlgEquiv R A).symm f = f.unop.asHom (1 : A) :=
  (rfl)

/-- Universe-lifted regular endomorphism `R`-algebra isomorphism
`Aᵐᵒᵖ ≃ₐ[R] CategoryTheory.End (ModuleCat.of A (ULift.{w} A))`. -/
def uliftRegularEndAlgEquiv :
    Aᵐᵒᵖ ≃ₐ[R] CategoryTheory.End (ModuleCat.of A (ULift.{w} A)) where
  toFun a := .of (ofHom
    { toFun x := ULift.up (x.down * a.unop)
      map_add' x y := congrArg ULift.up (add_mul x.down y.down a.unop)
      map_smul' b x := congrArg ULift.up (mul_assoc b x.down a.unop) })
  invFun f := MulOpposite.op (f.asHom (ULift.up 1)).down
  left_inv a := MulOpposite.unop_injective (one_mul a.unop)
  right_inv f := by
    refine CategoryTheory.End.ext (hom_ext (LinearMap.ext fun x ↦ ULift.ext ?_))
    have hx : x = x.down • ULift.up (1 : A) := ULift.ext (mul_one x.down).symm
    conv_rhs => rw [hx]
    exact (congrArg ULift.down (f.asHom.hom.map_smul x.down (ULift.up 1))).symm
  map_mul' a b := by
    refine CategoryTheory.End.ext (hom_ext (LinearMap.ext fun x ↦ ULift.ext ?_))
    exact (mul_assoc x.down b.unop a.unop).symm
  map_add' a b := by
    refine CategoryTheory.End.ext (hom_ext (LinearMap.ext fun x ↦ ULift.ext ?_))
    exact mul_add x.down a.unop b.unop
  map_smul' r a := by
    refine CategoryTheory.End.ext (hom_ext (LinearMap.ext fun x ↦ ULift.ext ?_))
    change x.down * (r • a.unop) = algebraMap R A r * (x.down * a.unop)
    rw [Algebra.smul_def, ← mul_assoc, ← Algebra.commutes, mul_assoc]

/-- Evaluation formula for `ModuleCat.uliftRegularEndAlgEquiv` after `ULift.down`. -/
theorem uliftRegularEndAlgEquiv_def (a : Aᵐᵒᵖ) (x : ULift.{w} A) :
    ((uliftRegularEndAlgEquiv.{u₀, u₁, w} R A a).asHom x).down = x.down * a.unop :=
  (rfl)

/-- Evaluating `ModuleCat.uliftRegularEndAlgEquiv R A a` at `x : ULift.{w} A` lifts
`x.down * a.unop`. -/
@[simp, grind =]
theorem uliftRegularEndAlgEquiv_apply (a : Aᵐᵒᵖ) (x : ULift.{w} A) :
    (uliftRegularEndAlgEquiv.{u₀, u₁, w} R A a).asHom x = ULift.up (x.down * a.unop) :=
  (rfl)

/-- The inverse of `ModuleCat.uliftRegularEndAlgEquiv R A` evaluates a lifted categorical
endomorphism at `ULift.up 1` in `Aᵐᵒᵖ`. -/
@[simp, grind =]
theorem uliftRegularEndAlgEquiv_symm_apply
    (f : CategoryTheory.End (ModuleCat.of A (ULift.{w} A))) :
    (uliftRegularEndAlgEquiv.{u₀, u₁, w} R A).symm f =
      MulOpposite.op (f.asHom (ULift.up 1)).down :=
  (rfl)

end RegularEnd

end ModuleCat

namespace MoritaEquivalence

section EndTransport

variable {R : Type u₀} [CommSemiring R]
variable {A : Type u₁} [Ring A] [Algebra R A] {B : Type u₂} [Ring B] [Algebra R B]

/-- An `R`-Morita equivalence `e : MoritaEquivalence R A B` induces an `R`-algebra isomorphism
`CategoryTheory.End X ≃ₐ[R] CategoryTheory.End (e.eqv.functor.obj X)` on endomorphism algebras for
every `X : ModuleCat.{max u₁ u₂} A`. -/
noncomputable def endAlgEquiv (e : MoritaEquivalence R A B) (X : ModuleCat.{max u₁ u₂} A) :
    CategoryTheory.End X ≃ₐ[R] CategoryTheory.End (e.eqv.functor.obj X) where
  toFun f := .of (e.eqv.functor.map f.asHom)
  invFun g := .of (e.eqv.fullyFaithfulFunctor.preimage g.asHom)
  left_inv f := by ext : 1; simp
  right_inv g := by ext : 1; simp
  map_mul' f g := by ext : 1; simp
  map_add' f g := by ext : 1; simp
  map_smul' r f := by
    ext : 1
    exact e.eqv.functor.map_smul r f.asHom

/-- Unfolding equation for `MoritaEquivalence.endAlgEquiv`. -/
theorem endAlgEquiv_def (e : MoritaEquivalence R A B) (X : ModuleCat.{max u₁ u₂} A)
    (f : CategoryTheory.End X) :
    e.endAlgEquiv X f = .of (e.eqv.functor.map f.asHom) :=
  (rfl)

/-- Underlying morphism of `e.endAlgEquiv X f` as `e.eqv.functor.map f.asHom`. -/
@[simp, grind =]
theorem endAlgEquiv_apply_asHom (e : MoritaEquivalence R A B) (X : ModuleCat.{max u₁ u₂} A)
    (f : CategoryTheory.End X) :
    (e.endAlgEquiv X f).asHom = e.eqv.functor.map f.asHom :=
  (rfl)

/-- Underlying morphism of `(e.endAlgEquiv X).symm g` via `e.eqv.fullyFaithfulFunctor.preimage`. -/
@[simp, grind =]
theorem endAlgEquiv_symm_apply_asHom (e : MoritaEquivalence R A B) (X : ModuleCat.{max u₁ u₂} A)
    (g : CategoryTheory.End (e.eqv.functor.obj X)) :
    ((e.endAlgEquiv X).symm g).asHom = e.eqv.fullyFaithfulFunctor.preimage g.asHom :=
  (rfl)

end EndTransport

section EndTransportFunctoriality

variable {R : Type u₀} [CommSemiring R]
variable {A B C : Type u₁} [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C] [Algebra R C]

/-- Endomorphism transport along `MoritaEquivalence.refl R A` is the identity `R`-algebra
automorphism. -/
@[simp, grind =]
theorem endAlgEquiv_refl (X : ModuleCat.{u₁} A) :
    (MoritaEquivalence.refl R A).endAlgEquiv X = AlgEquiv.refl := by
  ext f : 2
  rfl

/-- Endomorphism transport along a composite Morita equivalence `e.trans R e'` factors as the
composition of `e.endAlgEquiv X` and `e'.endAlgEquiv (e.eqv.functor.obj X)`. -/
@[simp, grind =]
theorem endAlgEquiv_trans (e : MoritaEquivalence R A B) (e' : MoritaEquivalence R B C)
    (X : ModuleCat.{u₁} A) :
    (e.trans R e').endAlgEquiv X =
      (e.endAlgEquiv X).trans (e'.endAlgEquiv (e.eqv.functor.obj X)) := by
  ext f : 2
  rfl

end EndTransportFunctoriality

/-! ### Matrix algebra isomorphisms induce Morita equivalence -/

section Matrix

variable {R : Type u₀} [CommRing R] {A B : Type u} [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- An `R`-algebra isomorphism `Mₘ(A) ≃ₐ[R] Mₙ(B)` with `m, n ≠ 0` between algebras in a common
universe over a commutative ring `R` induces an explicit `R`-Morita equivalence
`MoritaEquivalence R A B`. -/
noncomputable def ofAlgEquivMatrix {m n : ℕ} [NeZero m] [NeZero n]
    (f : Matrix (Fin m) (Fin m) A ≃ₐ[R] Matrix (Fin n) (Fin n) B) :
    MoritaEquivalence R A B :=
  ((moritaEquivalenceMatrix A R (0 : Fin m)).trans R (MoritaEquivalence.ofAlgEquiv f)).trans R
    ((moritaEquivalenceMatrix B R (0 : Fin n)).symm R)

/-- Unfolding equation for `MoritaEquivalence.ofAlgEquivMatrix`. -/
theorem ofAlgEquivMatrix_def {m n : ℕ} [NeZero m] [NeZero n]
    (f : Matrix (Fin m) (Fin m) A ≃ₐ[R] Matrix (Fin n) (Fin n) B) :
    ofAlgEquivMatrix f =
      ((moritaEquivalenceMatrix A R (0 : Fin m)).trans R (MoritaEquivalence.ofAlgEquiv f)).trans R
        ((moritaEquivalenceMatrix B R (0 : Fin n)).symm R) :=
  (rfl)

end Matrix

end MoritaEquivalence

namespace IsMoritaEquivalent

/-- If `Mₘ(A) ≃ₐ[R] Mₙ(B)` as `R`-algebras with `m ≠ 0` and `n ≠ 0` for `A, B` in a common
universe over a commutative ring `R`, then `A` and `B` are `R`-Morita equivalent. -/
theorem of_algEquiv_matrix {R : Type u₀} [CommRing R] {A B : Type u}
    [Ring A] [Algebra R A] [Ring B] [Algebra R B] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (f : Matrix (Fin m) (Fin m) A ≃ₐ[R] Matrix (Fin n) (Fin n) B) :
    IsMoritaEquivalent R A B := by
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  exact ⟨⟨MoritaEquivalence.ofAlgEquivMatrix f⟩⟩

end IsMoritaEquivalent

/-! ### Division-algebra Morita rigidity over commutative semirings -/

namespace MoritaEquivalence

section DivisionRing

variable {R : Type u₀} [CommSemiring R]
variable {D : Type u₁} [DivisionRing D] [Algebra R D]
variable {E : Type u₂} [DivisionRing E] [Algebra R E]

private lemma span_singleton_eq_top_of_domain_end {W : Type v} [AddCommGroup W] [Module E W]
    [IsDomain (CategoryTheory.End (ModuleCat.of E W))] {w₀ : W} (hw₀ : w₀ ≠ 0) :
    Submodule.span E {w₀} = ⊤ := by
  by_contra hne
  set P : Submodule E W := Submodule.span E {w₀}
  obtain ⟨C, hPC⟩ := P.exists_isCompl
  have hC_ne_bot : C ≠ ⊥ := by
    intro hC
    apply hne
    simpa [P, hC] using hPC.sup_eq_top
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne_bot
  let πP : W →ₗ[E] W := P.projection C hPC
  let πC : W →ₗ[E] W := C.projection P hPC.symm
  let eP : CategoryTheory.End (ModuleCat.of E W) := .of (ModuleCat.ofHom πP)
  let eC : CategoryTheory.End (ModuleCat.of E W) := .of (ModuleCat.ofHom πC)
  have heP_ne : eP ≠ 0 := by
    intro h0
    have hw : πP w₀ = 0 := congr(($h0).asHom w₀)
    rw [Submodule.projection_apply_of_mem_left hPC (Submodule.mem_span_singleton_self w₀)] at hw
    exact hw₀ hw
  have heC_ne : eC ≠ 0 := by
    intro h0
    have hc : πC c₀ = 0 := congr(($h0).asHom c₀)
    rw [Submodule.projection_apply_of_mem_left hPC.symm hc₀_mem] at hc
    exact hc₀_ne hc
  have hmul : eC * eP = 0 := by
    ext x
    change πC (πP x) = 0
    exact Submodule.projection_apply_of_mem_right hPC.symm (Submodule.projection_apply_mem hPC x)
  exact mul_ne_zero heC_ne heP_ne hmul

/-- **Division-algebra Morita rigidity**: an `R`-Morita equivalence between division rings `D` and
`E` over an arbitrary commutative semiring `R` (with no finite-dimensionality or centrality
assumptions, and across arbitrary universes) implies that `D` and `E` are isomorphic as
`R`-algebras. -/
theorem nonempty_algEquiv_of_divisionRing (e : MoritaEquivalence R D E) :
    Nonempty (D ≃ₐ[R] E) := by
  let X : ModuleCat.{max u₁ u₂} D := ModuleCat.of D (ULift.{u₂} D)
  let W : ModuleCat.{max u₁ u₂} E := e.eqv.functor.obj X
  let Φ : Dᵐᵒᵖ ≃ₐ[R] CategoryTheory.End W :=
    (ModuleCat.uliftRegularEndAlgEquiv.{u₀, u₁, u₂} R D).trans (e.endAlgEquiv X)
  have : Nontrivial X :=
    ⟨⟨ULift.up 1, ULift.up 0, fun h ↦ one_ne_zero (congrArg ULift.down h)⟩⟩
  have : Nontrivial W := inferInstance
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have : IsDomain (CategoryTheory.End W) :=
    Φ.symm.toMulEquiv.isDomain Dᵐᵒᵖ
  have hspan : Submodule.span E {w₀} = ⊤ := span_singleton_eq_top_of_domain_end hw₀
  let flin : ULift.{u₁} E →ₗ[E] W :=
    { toFun x := x.down • w₀
      map_add' x₁ x₂ := add_smul x₁.down x₂.down w₀
      map_smul' a x := mul_smul a x.down w₀ }
  have hbij : Function.Bijective flin := by
    refine ⟨fun x₁ x₂ h ↦ ULift.ext ?_, fun w ↦ ?_⟩
    · have hsub : (x₁.down - x₂.down) • w₀ = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact h
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw₀)
    · have hw : w ∈ Submodule.span E {w₀} := hspan ▸ Submodule.mem_top
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      exact ⟨ULift.up a, rfl⟩
  let isoW : ModuleCat.of E (ULift.{u₁} E) ≅ W :=
    (LinearEquiv.ofBijective flin hbij).toModuleIso
  let Ψ : Eᵐᵒᵖ ≃ₐ[R] CategoryTheory.End W :=
    (ModuleCat.uliftRegularEndAlgEquiv.{u₀, u₂, u₁} R E).trans (ModuleCat.endCongrAlgEquiv R isoW)
  exact ⟨AlgEquiv.unop (Φ.trans Ψ.symm)⟩

/-- Choice-extracted `R`-algebra isomorphism `D ≃ₐ[R] E` from an `R`-Morita equivalence between
division rings over a commutative semiring `R`. -/
noncomputable def toAlgEquivOfDivisionRing (e : MoritaEquivalence R D E) : D ≃ₐ[R] E :=
  Classical.choice e.nonempty_algEquiv_of_divisionRing

end DivisionRing

end MoritaEquivalence

/-- **Division-algebra Morita rigidity** (`iff` form): over any commutative semiring `R`, two
division rings `D` and `E` are `R`-Morita equivalent if and only if they are isomorphic as
`R`-algebras. -/
@[grind =]
theorem isMoritaEquivalent_iff_nonempty_algEquiv_of_divisionRing
    {R : Type u₀} [CommSemiring R] {D : Type u₁} [DivisionRing D] [Algebra R D]
    {E : Type u₂} [DivisionRing E] [Algebra R E] :
    IsMoritaEquivalent R D E ↔ Nonempty (D ≃ₐ[R] E) :=
  ⟨fun ⟨⟨e⟩⟩ ↦ e.nonempty_algEquiv_of_divisionRing, fun ⟨f⟩ ↦ IsMoritaEquivalent.of_algEquiv R f⟩

/-! ### Morita characterization of Brauer equivalence over fields -/

namespace TauCeti

section Field

variable {K : Type u} [Field K]

/-- **Morita characterization of Brauer equivalence**: two bundled finite-dimensional central
simple `K`-algebras in a common universe are Brauer equivalent if and only if they are `K`-Morita
equivalent. -/
theorem isBrauerEquivalent_iff_isMoritaEquivalent {A B : CSA.{u, v} K} :
    IsBrauerEquivalent A B ↔ IsMoritaEquivalent K A B := by
  constructor
  · rintro ⟨m, n, hm, hn, ⟨e⟩⟩
    exact IsMoritaEquivalent.of_algEquiv_matrix hm hn e
  · intro hAB
    obtain ⟨r, _, D, hD, hDalg, hDcent, hDfin, -, ⟨eA⟩⟩ :=
      IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
    obtain ⟨s, _, E, hE, hEalg, hEcent, hEfin, -, ⟨eB⟩⟩ :=
      IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K B
    let _ : DivisionRing D := hD
    let _ : Algebra K D := hDalg
    let _ : Algebra.IsCentral K D := hDcent
    let _ : FiniteDimensional K D := hDfin
    let _ : DivisionRing E := hE
    let _ : Algebra K E := hEalg
    let _ : Algebra.IsCentral K E := hEcent
    let _ : FiniteDimensional K E := hEfin
    have hDA : IsMoritaEquivalent K D A :=
      (IsMoritaEquivalent.matrix D K (ι := Fin r)).trans K
        (IsMoritaEquivalent.of_algEquiv K eA.symm)
    have hBE : IsMoritaEquivalent K B E :=
      (IsMoritaEquivalent.of_algEquiv K eB).trans K
        ((IsMoritaEquivalent.matrix E K (ι := Fin s)).symm K)
    have hDE : IsMoritaEquivalent K D E := (hDA.trans K hAB).trans K hBE
    obtain ⟨fDE⟩ := isMoritaEquivalent_iff_nonempty_algEquiv_of_divisionRing.mp hDE
    have hBrA : IsBrauerEquivalent A (CSA.of K D) :=
      (IsBrauerEquivalent.of_algEquiv K (A := A) (B := CSA.matrix (CSA.of K D) r) eA).trans
        (isBrauerEquivalent_matrix K (CSA.of K D) r)
    have hBrB : IsBrauerEquivalent B (CSA.of K E) :=
      (IsBrauerEquivalent.of_algEquiv K (A := B) (B := CSA.matrix (CSA.of K E) s) eB).trans
        (isBrauerEquivalent_matrix K (CSA.of K E) s)
    exact (hBrA.trans (BrauerGroup.isBrauerEquivalent_iff_nonempty_algEquiv.mpr ⟨fDE⟩)).trans
      hBrB.symm

/-- Two central simple `K`-algebras define the same class in `BrauerGroup K` if and only if they
are `K`-Morita equivalent. -/
theorem BrauerGroup.mk_eq_mk_iff_isMoritaEquivalent {A B : CSA.{u, v} K} :
    BrauerGroup.mk A = BrauerGroup.mk B ↔ IsMoritaEquivalent K A B :=
  BrauerGroup.mk_eq_mk_iff.trans isBrauerEquivalent_iff_isMoritaEquivalent

/-- A finite-dimensional central simple `K`-algebra in the universe of `K` is Brauer-trivial if and
only if it is `K`-Morita equivalent to `K`. -/
theorem isBrauerTrivial_iff_isMoritaEquivalent {A : CSA.{u, u} K} :
    IsBrauerTrivial A ↔ IsMoritaEquivalent K A K :=
  isBrauerEquivalent_iff_isMoritaEquivalent

/-- The Brauer class of `A : CSA.{u, u} K` is `1` in `BrauerGroup K` if and only if `A` is
`K`-Morita equivalent to `K`. -/
theorem BrauerGroup.mk_eq_one_iff_isMoritaEquivalent {A : CSA.{u, u} K} :
    BrauerGroup.mk A = 1 ↔ IsMoritaEquivalent K A K :=
  BrauerGroup.mk_eq_one_iff.trans isBrauerTrivial_iff_isMoritaEquivalent

end Field

/-- Unbundled Morita characterization of Brauer equivalence for finite-dimensional central simple
`K`-algebras `A, B : Type v`. -/
theorem isBrauerEquivalent_of_iff_isMoritaEquivalent (K : Type u) [Field K] (A B : Type v)
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    [Ring B] [Algebra K B] [Algebra.IsCentral K B] [IsSimpleRing B] [FiniteDimensional K B] :
    IsBrauerEquivalent (CSA.of K A) (CSA.of K B) ↔ IsMoritaEquivalent K A B :=
  isBrauerEquivalent_iff_isMoritaEquivalent

/-! ### Active positive and negative witnesses over `ℝ` -/

/-- `M₂(ℝ)` is `ℝ`-Morita equivalent to `ℝ`. -/
theorem isMoritaEquivalent_matrix_two_real :
    IsMoritaEquivalent ℝ (Matrix (Fin 2) (Fin 2) ℝ) ℝ :=
  isBrauerTrivial_iff_isMoritaEquivalent.mp (isBrauerTrivial_matrix ℝ 2)

/-- `M₂(ℝ)` and `ℝ` are not isomorphic as `ℝ`-algebras, witnessing that Morita equivalence is
strictly coarser than algebra isomorphism on central simple algebras. -/
theorem not_nonempty_algEquiv_matrix_two_real :
    ¬ Nonempty (Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ] ℝ) := by
  rintro ⟨e⟩
  have h := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] at h
  norm_num at h

/-- Hamilton's quaternion division algebra `ℍ[ℝ]` is not `ℝ`-Morita equivalent to `ℝ`. -/
theorem Quaternion.not_isMoritaEquivalent_real :
    ¬ IsMoritaEquivalent ℝ ℍ[ℝ] ℝ :=
  fun h ↦ Quaternion.mk_ne_one
    ((BrauerGroup.mk_eq_one_iff_isMoritaEquivalent (A := CSA.of ℝ ℍ[ℝ])).mpr h)

end TauCeti
