module

public import PaperLib.Algebra.Semiheap.Basic
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.Restrict

import Mathlib.Tactic.Abel

/-!
# Heap-Theoretic Affine Modules, Associative Affgebras, and Lie Affgebras

This module develops affine modules as abelian heaps with ternary ring actions, associative
affgebras, and Lie affgebras over commutative rings, together with their tangent Lie algebras,
morphisms, equivalences, and subaffgebras:

1. **Heap-theoretic affine modules (`Heap.AffineModule`)**: abelian heaps `H` with a ternary
   scalar action `haction : R → H → H → H` satisfying right and left heap-homomorphism laws,
   multiplicativity, base-change, and `0, 1` normalization (Breaz, Brzeziński, Rybołowicz, and
   Saracco, *Ann. Mat. Pura Appl.* 203 (2024), 403–445; Brzeziński and Papworth, *Bull. Belg.
   Math. Soc. Simon Stevin* 30 (2023), 683–704), tangent `R`-modules (`TangentSpace`), middle
   heap-linearity (`haction_middle_br`), and `AffineMap.equivAffineModuleHom`.
2. **Associative and Lie affgebras (`LieAlgebra.AssocAffgebra`, `LieAlgebra.Affgebra`)**:
   bi-affine associative multiplications and intrinsified Lie brackets `{·, ·}` on affine spaces,
   diagonal affinity (`ibracketDiag`), commutator Lie affgebras (`AssocAffgebra.toAffgebra`), and
   affine endomorphism instances (`AffineMap.endAssocAffgebra`, `AffineMap.endAffgebra`).
3. **Tangent Lie algebras, morphisms, equivalences, and subaffgebras** (`TangentFibre`,
   `tangentLieEquiv`, `Hom`, `Equiv`, `IsSubaffgebra`; Andruszkiewicz, Brzeziński, and
   Radziszewski, *Results Math.* 80 (2025), art. 61).

All declarations in this module rely only on standard Lean axioms.

## References

* Tarik Anowar, Ripan Saha, Sayan Thokdar, *Nilpotency and Engel-Type Theorems for Lie
  Affgebras*, arXiv:2608.15190 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Affine

/-! ### Section 1: Heap-Theoretic Affine Modules and Equivalence with Affine Spaces -/

namespace Heap

/-- Every ring `R` carries an abelian heap structure given by `⁅a, b, c⁆ = a - b + c`. -/
@[instance_reducible]
def ringHeap (R : Type*) [Ring R] : Heap R where
  br a b c := a - b + c
  br_assoc_left _ _ _ _ _ := by abel
  br_assoc_right _ _ _ _ _ := by abel
  br_self_left _ _ := by simp
  br_self_right _ _ := by simp

@[simp, grind =] theorem ringHeap_br {R : Type*} [Ring R] (a b c : R) :
    @Ternar.br R (ringHeap R).toTernar a b c = a - b + c := by rfl

/-- The additive heap `Heap.ringHeap R` of any ring `R` is abelian. -/
theorem ringHeap_isAbelian (R : Type*) [Ring R] :
    @Semiheap.IsAbelian R (ringHeap R).toTernar :=
  @Semiheap.IsAbelian.mk R (ringHeap R).toTernar fun _ _ _ ↦ by simp only [ringHeap_br]; abel

/-- A heap-theoretic *affine module* over a ring `R` is an abelian heap `H` equipped with a
ternary scalar operation `haction : R → H → H → H` acting as a heap homomorphism in the first
and third arguments, associative in `R`, compatible with basepoint change, and normalized at
`0` and `1`. -/
class AffineModule (R : Type*) [Ring R] (H : Type*) extends Heap H, Semiheap.IsAbelian H where
  /-- Ternary affine scalar action `(α, x, y) ↦ α ▷_x y` with basepoint `x`. -/
  haction : R → H → H → H
  /-- `haction α x` is a heap homomorphism in its third argument. -/
  haction_right_br (α : R) (x u v w : H) :
    haction α x (Ternar.br u v w) = Ternar.br (haction α x u) (haction α x v) (haction α x w)
  /-- `α ↦ haction α x y` is a heap homomorphism from `Heap.ringHeap R` to `H`. -/
  haction_left_br (α β γ : R) (x y : H) :
    haction (α - β + γ) x y = Ternar.br (haction α x y) (haction β x y) (haction γ x y)
  /-- Multiplicative associativity in the ring scalar. -/
  haction_mul (α β : R) (x y : H) : haction (α * β) x y = haction α x (haction β x y)
  /-- Basepoint-change identity relating `haction α x y` to basepoint `z`. -/
  haction_base_change (α : R) (x y z : H) :
    haction α x y = Ternar.br (haction α z y) (haction α z x) x
  /-- Acting by `0 : R` returns the basepoint `x`. -/
  haction_zero (x y : H) : haction 0 x y = x
  /-- Acting by `1 : R` returns the target point `y`. -/
  haction_one (x y : H) : haction 1 x y = y

namespace AffineModule

/-- Pointed tangent module carrier of an `AffineModule R H` at a chosen origin `o : H`. -/
structure TangentSpace (R : Type*) {H : Type*} (_o : H) where
  /-- Wraps a point of `H` in the tangent carrier at `o`. -/
  mk ::
  /-- Underlying point of `H`. -/
  raw : H

/-- Canonical identification from `H` to `TangentSpace R o`. -/
def toTangentSpace (R : Type*) {H : Type*} (o : H) : H ≃ TangentSpace R o :=
  ⟨TangentSpace.mk, TangentSpace.raw, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical identification from `TangentSpace R o` back to `H`. -/
def ofTangentSpace (R : Type*) {H : Type*} (o : H) : TangentSpace R o ≃ H :=
  (toTangentSpace R o).symm

@[simp] theorem toTangentSpace_ofTangentSpace {R H : Type*} (o : H) (a : TangentSpace R o) :
    toTangentSpace R o (ofTangentSpace R o a) = a := by rfl

@[simp] theorem ofTangentSpace_toTangentSpace {R H : Type*} (o : H) (x : H) :
    ofTangentSpace R o (toTangentSpace R o x) = x := by rfl

instance instZeroTangentSpace {R H : Type*} (o : H) : Zero (TangentSpace R o) :=
  ⟨toTangentSpace R o o⟩

@[simp] theorem ofTangentSpace_zero {R H : Type*} (o : H) : ofTangentSpace R o 0 = o := by rfl

@[simp] theorem toTangentSpace_self {R H : Type*} (o : H) : toTangentSpace R o o = 0 := by rfl

section General

variable {R H : Type*} [Ring R] [AffineModule R H]

@[simp, grind =] theorem haction_zero_apply (x y : H) :
    haction (0 : R) x y = x := haction_zero x y

@[simp, grind =] theorem haction_one_apply (x y : H) : haction (1 : R) x y = y := haction_one x y

/-- Acting at equal base and target fixes the point: `haction α x x = x`. -/
@[simp, grind =] theorem haction_self (α : R) (x : H) : haction α x x = x := by
  rw [haction_base_change α x x x, Heap.br_self_left]

instance instAddTangentSpace (o : H) : Add (TangentSpace R o) :=
  ⟨fun a b ↦ toTangentSpace R o (Ternar.br (ofTangentSpace R o a) o (ofTangentSpace R o b))⟩

instance instNegTangentSpace (o : H) : Neg (TangentSpace R o) :=
  ⟨fun a ↦ toTangentSpace R o (Ternar.br o (ofTangentSpace R o a) o)⟩

instance instSubTangentSpace (o : H) : Sub (TangentSpace R o) :=
  ⟨fun a b ↦ toTangentSpace R o (Ternar.br (ofTangentSpace R o a) (ofTangentSpace R o b) o)⟩

instance instAddCommGroupTangentSpace (o : H) : AddCommGroup (TangentSpace R o) where
  add_assoc a b c := by exact congrArg _ (Semiheap.br_assoc_right a.raw o b.raw o c.raw)
  zero_add a := by exact congrArg _ (Heap.br_self_left o a.raw)
  add_zero a := by exact congrArg _ (Heap.br_self_right o a.raw)
  neg_add_cancel a := by
    apply congrArg (toTangentSpace R o); change Ternar.br (Ternar.br o a.raw o) o a.raw = o
    rw [Semiheap.br_assoc_right, Heap.br_self_left, Heap.br_self_right]
  sub_eq_add_neg a b := by
    apply congrArg (toTangentSpace R o)
    change Ternar.br a.raw b.raw o = Ternar.br a.raw o (Ternar.br o b.raw o)
    rw [← Semiheap.br_assoc_mid_right, Heap.br_self_right]
  add_comm a b := by exact congrArg _ (Semiheap.IsAbelian.br_comm a.raw o b.raw)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem ofTangentSpace_add (o : H) (a b : TangentSpace R o) :
    ofTangentSpace R o (a + b) = Ternar.br (ofTangentSpace R o a) o (ofTangentSpace R o b) := by
  rfl

@[simp] theorem ofTangentSpace_neg (o : H) (a : TangentSpace R o) :
    ofTangentSpace R o (-a) = Ternar.br o (ofTangentSpace R o a) o := by rfl

@[simp] theorem ofTangentSpace_sub (o : H) (a b : TangentSpace R o) :
    ofTangentSpace R o (a - b) = Ternar.br (ofTangentSpace R o a) (ofTangentSpace R o b) o := by
  rfl

/-- In `TangentSpace R o`, the heap bracket becomes `a - b + c`. -/
@[simp] theorem toTangentSpace_br (o a b c : H) :
    toTangentSpace R o (Ternar.br a b c) =
      toTangentSpace R o a - toTangentSpace R o b + toTangentSpace R o c := by
  apply (ofTangentSpace R o).injective
  simp only [ofTangentSpace_add, ofTangentSpace_sub, ofTangentSpace_toTangentSpace]
  rw [Semiheap.br_assoc_right, Heap.br_self_left]

instance instSMulTangentSpace (o : H) : SMul R (TangentSpace R o) :=
  ⟨fun α a ↦ toTangentSpace R o (haction α o (ofTangentSpace R o a))⟩

instance instModuleTangentSpace (o : H) : Module R (TangentSpace R o) where
  one_smul a := by exact congrArg _ (haction_one o a.raw)
  mul_smul α β a := by exact congrArg _ (haction_mul α β o a.raw)
  smul_zero α := by exact congrArg _ (haction_self α o)
  smul_add α a b := by
    apply congrArg (toTangentSpace R o)
    change haction α o (Ternar.br a.raw o b.raw) =
      Ternar.br (haction α o a.raw) o (haction α o b.raw)
    rw [haction_right_br, haction_self]
  add_smul α β a := by
    apply congrArg (toTangentSpace R o)
    change haction (α + β) o a.raw = Ternar.br (haction α o a.raw) o (haction β o a.raw)
    simpa [sub_zero, haction_zero] using haction_left_br α 0 β o a.raw
  zero_smul a := by exact congrArg _ (haction_zero o a.raw)

@[simp] theorem ofTangentSpace_smul (o : H) (α : R) (a : TangentSpace R o) :
    ofTangentSpace R o (α • a) = haction α o (ofTangentSpace R o a) := by rfl

@[simp] theorem toTangentSpace_haction (o : H) (α : R) (x y : H) :
    toTangentSpace R o (haction α x y) =
      α • toTangentSpace R o y - α • toTangentSpace R o x + toTangentSpace R o x := by
  rw [haction_base_change α x y o, toTangentSpace_br]; rfl

variable (R) in
/-- `H` is an `AddTorsor` over `TangentSpace R o` for any chosen basepoint `o : H`. -/
@[instance_reducible]
def tangentSpaceAddTorsor (o : H) : AddTorsor (TangentSpace R o) H where
  nonempty := ⟨o⟩
  vadd v p := Ternar.br (ofTangentSpace R o v) o p
  zero_vadd p := by exact Heap.br_self_left o p
  add_vadd _ _ p := by exact Semiheap.br_assoc_right _ o _ o p
  vsub p₁ p₂ := toTangentSpace R o (Ternar.br p₁ p₂ o)
  vsub_vadd' p₁ p₂ := by
    change Ternar.br (Ternar.br p₁ p₂ o) o p₂ = p₁
    rw [Semiheap.br_assoc_right, Heap.br_self_left, Heap.br_self_right]
  vadd_vsub' v p := by
    apply congrArg (toTangentSpace R o); change Ternar.br (Ternar.br v.raw o p) p o = v.raw
    rw [Semiheap.br_assoc_right, Heap.br_self_left, Heap.br_self_right]

/-- The `AddTorsor` structure over `TangentSpace R o` recovers `(x -ᵥ y) +ᵥ z = ⁅x, y, z⁆`. -/
theorem tangentSpace_vsub_vadd_eq_br (o x y z : H) :
    (let _ := tangentSpaceAddTorsor R o; (x -ᵥ y : TangentSpace R o) +ᵥ z) =
      Ternar.br x y z := by
  change Ternar.br (Ternar.br x y o) o z = Ternar.br x y z
  rw [Semiheap.br_assoc_right, Heap.br_self_left]

/-- The `AddTorsor` structure over `TangentSpace R o` recovers `haction` as
`AffineMap.lineMap`. -/
theorem tangentSpace_lineMap_eq_haction (o : H) (α : R) (x y : H) :
    @AffineMap.lineMap R (TangentSpace R o) H _ _ _ (tangentSpaceAddTorsor R o) x y α =
      haction α x y := by
  let _ := tangentSpaceAddTorsor R o
  rw [AffineMap.lineMap_apply]
  change Ternar.br (haction α o (Ternar.br y x o)) o x = haction α x y
  rw [haction_right_br, haction_self, Semiheap.br_assoc_right, Heap.br_self_left,
    ← haction_base_change]

/-- `haction` is automatically a heap homomorphism in its middle (basepoint) argument. -/
theorem haction_middle_br (α : R) (x₁ x₂ x₃ y : H) :
    haction α (Ternar.br x₁ x₂ x₃) y =
      Ternar.br (haction α x₁ y) (haction α x₂ y) (haction α x₃ y) := by
  apply (toTangentSpace R y).injective
  simp only [toTangentSpace_haction, toTangentSpace_br, toTangentSpace_self, smul_zero, zero_sub,
    smul_add, smul_sub]
  abel

end General

/-- Canonical `Heap.AffineModule R P` structure on any affine space `P` over `R`, with heap
bracket `⁅x, y, z⁆ = (x -ᵥ y) +ᵥ z` and scalar `haction α x y = AffineMap.lineMap x y α`. -/
@[instance_reducible]
def ofAffineSpace (R : Type*) {V : Type*} (P : Type*) [Ring R] [AddCommGroup V] [Module R V]
    [AffineSpace V P] : AffineModule R P where
  br x y z := (x -ᵥ y) +ᵥ z
  br_assoc_left _ _ _ _ _ := by
    rw [← vsub_eq_zero_iff_eq]; simp [vsub_vadd_eq_vsub_sub, vadd_vsub_assoc]
  br_assoc_right _ _ _ _ _ := by
    rw [← vsub_eq_zero_iff_eq]; simp [vsub_vadd_eq_vsub_sub, vadd_vsub_assoc]
  br_self_left _ _ := by simp
  br_self_right _ _ := by simp
  br_comm x y z := by
    rw [← vsub_eq_zero_iff_eq, vadd_vsub_assoc, vsub_vadd_eq_vsub_sub,
      ← vsub_sub_vsub_cancel_right z x y]; abel
  haction α x y := AffineMap.lineMap x y α
  haction_right_br _ x u v _ := by
    rw [← vsub_eq_zero_iff_eq]
    simp only [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, vadd_vsub_assoc, smul_add,
      ← vsub_sub_vsub_cancel_right u v x, smul_sub]; abel
  haction_left_br _ _ _ _ _ := by
    rw [← vsub_eq_zero_iff_eq]; simp [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, add_smul,
      sub_smul]
  haction_mul _ _ _ _ := by simp [AffineMap.lineMap_apply, mul_smul]
  haction_base_change _ _ _ _ := by
    rw [← vsub_eq_zero_iff_eq]; simp [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, ← smul_sub]
  haction_zero _ _ := by simp
  haction_one _ _ := by simp

theorem ofAffineSpace_br (R : Type*) {V : Type*} (P : Type*) [Ring R] [AddCommGroup V]
    [Module R V] [AffineSpace V P] (x y z : P) :
    @Ternar.br P (ofAffineSpace R P).toTernar x y z = (x -ᵥ y) +ᵥ z := by rfl

theorem ofAffineSpace_haction (R : Type*) {V : Type*} (P : Type*) [Ring R] [AddCommGroup V]
    [Module R V] [AffineSpace V P] (α : R) (x y : P) :
    @haction R _ P (ofAffineSpace R P) α x y = AffineMap.lineMap x y α := by rfl

end AffineModule

/-- Bundled homomorphism of heap-theoretic affine modules over `R`: a `TernarHom` preserving
the ternary scalar action `AffineModule.haction`. -/
structure AffineModuleHom (R : Type*) [Ring R] (H₁ H₂ : Type*)
    [inst₁ : AffineModule R H₁] [inst₂ : AffineModule R H₂] extends TernarHom H₁ H₂ where
  /-- Preservation of `AffineModule.haction`. -/
  map_haction' : ∀ (α : R) (x y : H₁),
    toFun (AffineModule.haction α x y) = AffineModule.haction α (toFun x) (toFun y)

namespace AffineModuleHom

variable {R H₁ H₂ : Type*} [Ring R] [AffineModule R H₁] [AffineModule R H₂]

instance instFunLike : FunLike (AffineModuleHom R H₁ H₂) H₁ H₂ where
  coe f := f.toFun
  coe_injective f g h := by rcases f with ⟨⟨_, _⟩, _⟩; rcases g with ⟨⟨_, _⟩, _⟩; congr

@[simp] theorem coe_toTernarHom (f : AffineModuleHom R H₁ H₂) : ⇑f.toTernarHom = f := by rfl

@[ext] theorem ext {f g : AffineModuleHom R H₁ H₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem map_br (f : AffineModuleHom R H₁ H₂) (a b c : H₁) :
    f (Ternar.br a b c) = Ternar.br (f a) (f b) (f c) := f.map_br' a b c

@[simp, grind =] theorem map_haction (f : AffineModuleHom R H₁ H₂) (α : R) (x y : H₁) :
    f (AffineModule.haction α x y) = AffineModule.haction α (f x) (f y) := f.map_haction' α x y

variable (R H₁) in
/-- Identity `AffineModuleHom` on `H₁`. -/
def id : AffineModuleHom R H₁ H₁ := ⟨TernarHom.id H₁, fun _ _ _ ↦ rfl⟩

@[simp, grind =] theorem id_apply (x : H₁) : id R H₁ x = x := by rfl

/-- Composition of `AffineModuleHom`s. -/
def comp {H₃ : Type*} [AffineModule R H₃] (g : AffineModuleHom R H₂ H₃)
    (f : AffineModuleHom R H₁ H₂) : AffineModuleHom R H₁ H₃ :=
  ⟨g.toTernarHom.comp f.toTernarHom, fun _ _ _ ↦ by simp⟩

@[simp, grind =] theorem comp_apply {H₃ : Type*} [AffineModule R H₃] (g : AffineModuleHom R H₂ H₃)
    (f : AffineModuleHom R H₁ H₂) (x : H₁) : g.comp f x = g (f x) := by rfl

/-- Pointwise ternary heap combination `x ↦ ⁅f x, g x, h x⁆` of three `AffineModuleHom`s. -/
def ternar (f g h : AffineModuleHom R H₁ H₂) : AffineModuleHom R H₁ H₂ where
  toFun x := Ternar.br (f x) (g x) (h x)
  map_br' u _ _ := by
    apply (AffineModule.toTangentSpace R (f u)).injective
    simp only [map_br, AffineModule.toTangentSpace_br]; abel
  map_haction' _ x _ := by
    apply (AffineModule.toTangentSpace R (f x)).injective
    simp only [map_haction, AffineModule.toTangentSpace_br, AffineModule.toTangentSpace_haction,
      smul_add, smul_sub]; abel

theorem ternar_def (f g h : AffineModuleHom R H₁ H₂) :
    ⇑(ternar f g h) = fun x ↦ Ternar.br (f x) (g x) (h x) := by rfl

@[simp, grind =] theorem ternar_apply (f g h : AffineModuleHom R H₁ H₂) (x : H₁) :
    ternar f g h x = Ternar.br (f x) (g x) (h x) := by rfl

end AffineModuleHom

end Heap

namespace Prod

/-- Product of two heap-theoretic affine `R`-modules is canonically an affine `R`-module
via componentwise heap bracket and ternary scalar action. -/
instance instAffineModule {R H₁ H₂ : Type*} [Ring R] [Heap.AffineModule R H₁]
    [Heap.AffineModule R H₂] : Heap.AffineModule R (H₁ × H₂) where
  toHeap := inferInstance
  br_comm := Semiheap.IsAbelian.br_comm
  haction α x y := (Heap.AffineModule.haction α x.1 y.1, Heap.AffineModule.haction α x.2 y.2)
  haction_right_br α x u v w := by
    ext <;> exact Heap.AffineModule.haction_right_br α _ _ _ _
  haction_left_br α β γ x y := by
    ext <;> exact Heap.AffineModule.haction_left_br α β γ _ _
  haction_mul α β x y := by
    ext <;> exact Heap.AffineModule.haction_mul α β _ _
  haction_base_change α x y z := by
    ext <;> exact Heap.AffineModule.haction_base_change α _ _ _
  haction_zero x y := by
    ext <;> exact Heap.AffineModule.haction_zero _ _
  haction_one x y := by
    ext <;> exact Heap.AffineModule.haction_one _ _

end Prod

namespace AffineMap

section EquivAffineModuleHom

attribute [local instance] Heap.AffineModule.ofAffineSpace

/-- Canonical bijection between affine maps `P₁ →ᵃ[R] P₂` and heap-theoretic
`Heap.AffineModuleHom R P₁ P₂` with respect to `Heap.AffineModule.ofAffineSpace`. -/
noncomputable def equivAffineModuleHom (R : Type*) {V₁ V₂ : Type*} (P₁ P₂ : Type*) [Ring R]
    [AddCommGroup V₁] [Module R V₁] [AffineSpace V₁ P₁] [AddCommGroup V₂] [Module R V₂]
    [AffineSpace V₂ P₂] : (P₁ →ᵃ[R] P₂) ≃ Heap.AffineModuleHom R P₁ P₂ where
  toFun φ :=
    { toFun := φ
      map_br' := fun a b c ↦ by
        change φ ((a -ᵥ b) +ᵥ c) = (φ a -ᵥ φ b) +ᵥ φ c
        rw [φ.map_vadd, AffineMap.linear_apply_vsub]
      map_haction' := fun α x y ↦ φ.apply_lineMap x y α }
  invFun f :=
    let o : P₁ := Classical.arbitrary P₁
    { toFun := f
      linear :=
        { toFun := fun v ↦ f (v +ᵥ o) -ᵥ f o
          map_add' := fun v₁ v₂ ↦ by
            have hv : (v₁ + v₂) +ᵥ o = ((v₁ +ᵥ o) -ᵥ o) +ᵥ (v₂ +ᵥ o) := by
              rw [vadd_vsub, add_vadd]
            have hf : f (((v₁ +ᵥ o) -ᵥ o) +ᵥ (v₂ +ᵥ o)) =
                (f (v₁ +ᵥ o) -ᵥ f o) +ᵥ f (v₂ +ᵥ o) := f.map_br (v₁ +ᵥ o) o (v₂ +ᵥ o)
            rw [hv, hf, vadd_vsub_assoc]
          map_smul' := fun α v ↦ by
            have hv : (α • v) +ᵥ o = AffineMap.lineMap o (v +ᵥ o) α := by
              simp [AffineMap.lineMap_apply]
            have hf : f (AffineMap.lineMap o (v +ᵥ o) α) =
                AffineMap.lineMap (f o) (f (v +ᵥ o)) α := f.map_haction α o (v +ᵥ o)
            rw [hv, hf, AffineMap.lineMap_apply, vadd_vsub]; rfl }
      map_vadd' := fun p v ↦ by
        have hf : f (((v +ᵥ o) -ᵥ o) +ᵥ p) = (f (v +ᵥ o) -ᵥ f o) +ᵥ f p := f.map_br (v +ᵥ o) o p
        rw [vadd_vsub] at hf; exact hf }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp, grind =] theorem equivAffineModuleHom_apply (R : Type*) {V₁ V₂ : Type*} (P₁ P₂ : Type*)
    [Ring R] [AddCommGroup V₁] [Module R V₁] [AffineSpace V₁ P₁] [AddCommGroup V₂] [Module R V₂]
    [AffineSpace V₂ P₂] (φ : P₁ →ᵃ[R] P₂) (x : P₁) :
    equivAffineModuleHom R P₁ P₂ φ x = φ x := by rfl

@[simp, grind =] theorem equivAffineModuleHom_symm_apply (R : Type*) {V₁ V₂ : Type*}
    (P₁ P₂ : Type*) [Ring R] [AddCommGroup V₁] [Module R V₁] [AffineSpace V₁ P₁] [AddCommGroup V₂]
    [Module R V₂] [AffineSpace V₂ P₂] (f : Heap.AffineModuleHom R P₁ P₂) (x : P₁) :
    (equivAffineModuleHom R P₁ P₂).symm f x = f x := by rfl

end EquivAffineModuleHom

/-- Pointwise ternary affine combination `(f -ᵥ g) +ᵥ h` of three affine maps `P₁ →ᵃ[K] P₂`. -/
def ternarComb {K V₁ V₂ P₁ P₂ : Type*} [CommRing K] [AddCommGroup V₁] [Module K V₁]
    [AffineSpace V₁ P₁] [AddCommGroup V₂] [Module K V₂] [AffineSpace V₂ P₂]
    (f g h : P₁ →ᵃ[K] P₂) : P₁ →ᵃ[K] P₂ := (f -ᵥ g) +ᵥ h

theorem ternarComb_def {K V₁ V₂ P₁ P₂ : Type*} [CommRing K] [AddCommGroup V₁] [Module K V₁]
    [AffineSpace V₁ P₁] [AddCommGroup V₂] [Module K V₂] [AffineSpace V₂ P₂]
    (f g h : P₁ →ᵃ[K] P₂) : ternarComb f g h = (f -ᵥ g) +ᵥ h := by rfl

@[simp, grind =] theorem ternarComb_apply {K V₁ V₂ P₁ P₂ : Type*} [CommRing K] [AddCommGroup V₁]
    [Module K V₁] [AffineSpace V₁ P₁] [AddCommGroup V₂] [Module K V₂] [AffineSpace V₂ P₂]
    (f g h : P₁ →ᵃ[K] P₂) (x : P₁) : ternarComb f g h x = (f x -ᵥ g x) +ᵥ h x := by rfl

end AffineMap

/-! ### Section 2: Associative Affgebras and Lie Affgebras -/

namespace LieAlgebra

/-- An *associative affgebra* over a commutative ring `K` on an affine space `P` is an associative
binary operation `affMul : P → P → P` that is affine in each variable separately. -/
class AssocAffgebra (K : semiOutParam Type*) {V : outParam Type*} (P : Type*) [CommRing K]
    [AddCommGroup V] [Module K V] [AffineSpace V P] where
  /-- Bi-affine associative multiplication on `P`. -/
  affMul : P → P → P
  /-- Right multiplication `b ↦ affMul a b` bundled as an affine map. -/
  affMulRight (a : P) : P →ᵃ[K] P
  /-- Left multiplication `a ↦ affMul a b` bundled as an affine map. -/
  affMulLeft (b : P) : P →ᵃ[K] P
  /-- `affMulRight a` evaluates to `affMul a`. -/
  affMulRight_apply (a b : P) : affMulRight a b = affMul a b
  /-- `affMulLeft b` evaluates to `fun a ↦ affMul a b`. -/
  affMulLeft_apply (b a : P) : affMulLeft b a = affMul a b
  /-- Associativity of `affMul`. -/
  affMul_assoc (a b c : P) : affMul (affMul a b) c = affMul a (affMul b c)

attribute [simp, grind =] AssocAffgebra.affMulRight_apply AssocAffgebra.affMulLeft_apply

end LieAlgebra

namespace AffineMap

/-- Composition of affine endomorphisms `P →ᵃ[K] P` forms an associative affgebra over `K`. -/
@[instance_reducible]
def endAssocAffgebra (K : Type*) {V : Type*} (P : Type*) [CommRing K] [AddCommGroup V]
    [Module K V] [AffineSpace V P] : LieAlgebra.AssocAffgebra K (P →ᵃ[K] P) where
  affMul f g := f.comp g
  affMulRight f :=
    { toFun := fun g ↦ f.comp g
      linear := ⟨⟨fun v ↦ f.linear.toAffineMap.comp v, fun _ _ ↦ by ext; simp⟩,
        fun _ _ ↦ by ext; simp⟩
      map_vadd' := fun _ _ ↦ by ext; simp }
  affMulLeft g :=
    { toFun := fun f ↦ f.comp g
      linear := ⟨⟨fun v ↦ v.comp g, fun _ _ ↦ by ext; rfl⟩, fun _ _ ↦ by ext; rfl⟩
      map_vadd' := fun _ _ ↦ by ext; rfl }
  affMulRight_apply _ _ := by rfl
  affMulLeft_apply _ _ := by rfl
  affMul_assoc _ _ _ := by rfl

@[simp, grind =] theorem endAssocAffgebra_affMul (K : Type*) {V : Type*} (P : Type*) [CommRing K]
    [AddCommGroup V] [Module K V] [AffineSpace V P] (f g : P →ᵃ[K] P) :
    @LieAlgebra.AssocAffgebra.affMul K _ (P →ᵃ[K] P) _ _ _ _ (endAssocAffgebra K P) f g =
      f.comp g := by rfl

end AffineMap

namespace LieAlgebra

/-- A *Lie affgebra* over a commutative ring `K` on an affine space `P` is a bi-affine binary
operation `ibracket : P → P → P` (`{a, b}`) satisfying affine antisymmetry and the affine Jacobi
identity. -/
class Affgebra (K : semiOutParam Type*) {V : outParam Type*} (P : Type*) [CommRing K]
    [AddCommGroup V] [Module K V] [AffineSpace V P] where
  /-- Intrinsified bi-affine Lie bracket `{a, b}` on `P`. -/
  ibracket : P → P → P
  /-- Right bracket `b ↦ ibracket a b` bundled as an affine map. -/
  ibracketRight (a : P) : P →ᵃ[K] P
  /-- Left bracket `a ↦ ibracket a b` bundled as an affine map. -/
  ibracketLeft (b : P) : P →ᵃ[K] P
  /-- `ibracketRight a` evaluates to `ibracket a`. -/
  ibracketRight_apply (a b : P) : ibracketRight a b = ibracket a b
  /-- `ibracketLeft b` evaluates to `fun a ↦ ibracket a b`. -/
  ibracketLeft_apply (b a : P) : ibracketLeft b a = ibracket a b
  /-- Affine antisymmetry: `({a, b} -ᵥ {a, a}) +ᵥ {b, a} = {b, b}`. -/
  ibracket_antisymm (a b : P) : (ibracket a b -ᵥ ibracket a a) +ᵥ ibracket b a = ibracket b b
  /-- Affine Jacobi identity for `{·, ·}`. -/
  ibracket_jacobi (a b c : P) :
    (((ibracket a (ibracket b c) -ᵥ ibracket a (ibracket a a)) +ᵥ
      ibracket b (ibracket c a)) -ᵥ ibracket b (ibracket b b)) +ᵥ
      ibracket c (ibracket a b) = ibracket c (ibracket c c)

attribute [simp, grind =] Affgebra.ibracketRight_apply Affgebra.ibracketLeft_apply

namespace Affgebra

section Identities

variable {K V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [Affgebra K P]

/-- Rewritten form of affine antisymmetry solving for `ibracket a b`. -/
theorem ibracket_eq_alt (a b : P) :
    ibracket (K := K) a b =
      (ibracket (K := K) a a -ᵥ ibracket (K := K) b a) +ᵥ ibracket (K := K) b b := by
  have h := ibracket_antisymm (K := K) a b
  rw [← vsub_eq_zero_iff_eq, vadd_vsub_assoc,
    ← vsub_sub_vsub_cancel_right (ibracket (K := K) a b) (ibracket (K := K) a a)
      (ibracket (K := K) b b)] at h
  rw [← vsub_eq_zero_iff_eq, vsub_vadd_eq_vsub_sub,
    ← vsub_sub_vsub_cancel_right (ibracket (K := K) a a) (ibracket (K := K) b a)
      (ibracket (K := K) b b)]
  convert h using 1; abel

/-- Decomposition of the diagonal `ibracket a a` relative to any basepoint `o : P`. -/
theorem ibracket_self_eq (o a : P) :
    ibracket (K := K) a a =
      (ibracket (K := K) a o -ᵥ ibracket (K := K) o o) +ᵥ ibracket (K := K) o a := by
  have h := ibracket_antisymm (K := K) a o
  rw [← vsub_eq_zero_iff_eq, vadd_vsub_assoc,
    ← vsub_sub_vsub_cancel_right (ibracket (K := K) a o) (ibracket (K := K) a a)
      (ibracket (K := K) o o)] at h
  rw [← vsub_eq_zero_iff_eq, vsub_vadd_eq_vsub_sub,
    ← vsub_sub_vsub_cancel_right (ibracket (K := K) a a) (ibracket (K := K) o a)
      (ibracket (K := K) o o)]
  convert neg_eq_zero.mpr h using 1; abel

variable (K P) in
/-- The diagonal map `a ↦ ibracket a a` bundled as an affine map `P →ᵃ[K] P`. -/
def ibracketDiag (o : P) : P →ᵃ[K] P :=
  AffineMap.ternarComb (ibracketLeft o) (AffineMap.const K P (ibracket (K := K) o o))
    (ibracketRight o)

@[simp, grind =] theorem ibracketDiag_apply (o a : P) :
    ibracketDiag K P o a = ibracket (K := K) a a := by
  simpa [ibracketDiag] using (ibracket_self_eq (K := K) o a).symm

end Identities

end Affgebra

/-- Every associative affgebra `(P, affMul)` induces a commutator Lie affgebra with bracket
`{x, y} = (affMul x y -ᵥ affMul y x) +ᵥ y`. -/
@[instance_reducible]
def AssocAffgebra.toAffgebra (K : Type*) {V : Type*} (P : Type*) [CommRing K] [AddCommGroup V]
    [Module K V] [AffineSpace V P] [AssocAffgebra K P] : Affgebra K P where
  ibracket x y := (affMul (K := K) x y -ᵥ affMul (K := K) y x) +ᵥ y
  ibracketRight x := AffineMap.ternarComb (affMulRight x) (affMulLeft x) (AffineMap.id K P)
  ibracketLeft y := AffineMap.ternarComb (affMulLeft y) (affMulRight y) (AffineMap.const K P y)
  ibracketRight_apply _ _ := by simp [AffineMap.ternarComb_apply]
  ibracketLeft_apply _ _ := by simp [AffineMap.ternarComb_apply]
  ibracket_antisymm a b := by
    rw [← vsub_eq_zero_iff_eq]; simp only [vsub_self, zero_vadd, vadd_vsub_assoc]
    rw [← vsub_sub_vsub_cancel_right (affMul (K := K) a b) (affMul (K := K) b a) b,
      ← vsub_sub_vsub_cancel_right (affMul (K := K) b a) (affMul (K := K) a b) b,
      ← vsub_sub_vsub_cancel_right b a b, vsub_self]; abel
  ibracket_jacobi a b c := by
    have hter : ∀ p q r w : P, ((p -ᵥ q) +ᵥ r) -ᵥ w =
        (p -ᵥ a) - (q -ᵥ a) + (r -ᵥ a) - (w -ᵥ a) := fun p q r w ↦ by
      rw [vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right p q a,
        ← vsub_sub_vsub_cancel_right r w a]; abel
    have hmap : ∀ (F : P →ᵃ[K] P) (u v w : P),
        F ((u -ᵥ v) +ᵥ w) -ᵥ a = (F u -ᵥ a) - (F v -ᵥ a) + (F w -ᵥ a) := fun F u v w ↦ by
      rw [F.map_vadd, AffineMap.linear_apply_vsub, vadd_vsub_assoc,
        ← vsub_sub_vsub_cancel_right (F u) (F v) a]
    have hR : ∀ x u v w : P, affMul (K := K) x ((u -ᵥ v) +ᵥ w) -ᵥ a =
        (affMul (K := K) x u -ᵥ a) - (affMul (K := K) x v -ᵥ a) + (affMul (K := K) x w -ᵥ a) :=
      fun x u v w ↦ by simpa only [affMulRight_apply] using hmap (affMulRight (K := K) x) u v w
    have hL : ∀ x u v w : P, affMul (K := K) ((u -ᵥ v) +ᵥ w) x -ᵥ a =
        (affMul (K := K) u x -ᵥ a) - (affMul (K := K) v x -ᵥ a) + (affMul (K := K) w x -ᵥ a) :=
      fun x u v w ↦ by simpa only [affMulLeft_apply] using hmap (affMulLeft (K := K) x) u v w
    rw [← vsub_eq_zero_iff_eq, hter, hter]
    simp only [vsub_self, zero_vadd, hter, hR, hL, AssocAffgebra.affMul_assoc]; abel

@[simp, grind =] theorem AssocAffgebra.toAffgebra_ibracket (K : Type*) {V : Type*} (P : Type*)
    [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P] [AssocAffgebra K P] (x y : P) :
    @Affgebra.ibracket K _ P _ _ _ _ (AssocAffgebra.toAffgebra K P) x y =
      (affMul (K := K) x y -ᵥ affMul (K := K) y x) +ᵥ y := by rfl

end LieAlgebra

namespace AffineMap

/-- Affine endomorphisms `P →ᵃ[K] P` form a Lie affgebra via
`{f, g} = (f ∘ g -ᵥ g ∘ f) +ᵥ g`. -/
@[instance_reducible]
def endAffgebra (K : Type*) {V : Type*} (P : Type*) [CommRing K] [AddCommGroup V] [Module K V]
    [AffineSpace V P] : LieAlgebra.Affgebra K (P →ᵃ[K] P) :=
  @LieAlgebra.AssocAffgebra.toAffgebra K _ (P →ᵃ[K] P) _ _ _ _ (endAssocAffgebra K P)

theorem endAffgebra_ibracket (K : Type*) {V : Type*} (P : Type*) [CommRing K]
    [AddCommGroup V] [Module K V] [AffineSpace V P] (f g : P →ᵃ[K] P) :
    @LieAlgebra.Affgebra.ibracket K _ (P →ᵃ[K] P) _ _ _ _ (endAffgebra K P) f g =
      (f.comp g -ᵥ g.comp f) +ᵥ g := by rfl

end AffineMap

/-! ### Section 3: Tangent Lie Algebras, Morphisms, Equivalences, and Subaffgebras -/

namespace LieAlgebra

namespace Affgebra

/-- Tangent fibre of an affine space `P` modelled on `V` at a chosen origin `o : P`, carrying an
induced `K`-module structure with zero `o`, and a `K`-Lie algebra structure when `[Affgebra K P]`.
-/
structure TangentFibre (K : Type*) {V : Type*} (P : Type*) [AddCommGroup V] [AffineSpace V P]
    (_o : P) where
  /-- Wraps a point of `P` in the tangent fibre at `o`. -/
  mk ::
  /-- Underlying point of `P`. -/
  raw : P

/-- Canonical bijection from `P` to `TangentFibre K P o`. -/
def toTangent {K V P : Type*} [AddCommGroup V] [AffineSpace V P] (o : P) :
    P ≃ TangentFibre K P o :=
  ⟨TangentFibre.mk, TangentFibre.raw, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical bijection from `TangentFibre K P o` back to `P`. -/
def ofTangent {K V P : Type*} [AddCommGroup V] [AffineSpace V P] (o : P) :
    TangentFibre K P o ≃ P :=
  (toTangent (K := K) o).symm

@[simp] theorem toTangent_ofTangent {K V P : Type*} [AddCommGroup V] [AffineSpace V P]
    (o : P) (a : TangentFibre K P o) : toTangent (K := K) o (ofTangent o a) = a := by rfl

@[simp] theorem ofTangent_toTangent {K V P : Type*} [AddCommGroup V] [AffineSpace V P]
    (o : P) (x : P) : ofTangent (K := K) o (toTangent (K := K) o x) = x := by rfl

namespace TangentFibre

instance instZero {K V P : Type*} [AddCommGroup V] [AffineSpace V P] (o : P) :
    Zero (TangentFibre K P o) := ⟨toTangent (K := K) o o⟩

@[simp] theorem ofTangent_zero {K V P : Type*} [AddCommGroup V] [AffineSpace V P] (o : P) :
    ofTangent (K := K) o 0 = o := by rfl

@[simp] theorem toTangent_self {K V P : Type*} [AddCommGroup V] [AffineSpace V P] (o : P) :
    toTangent (K := K) o o = 0 := by rfl

section AddCommGroup

variable {K V P : Type*} [AddCommGroup V] [AffineSpace V P]

instance instAdd (o : P) : Add (TangentFibre K P o) :=
  ⟨fun a b ↦ toTangent (K := K) o ((ofTangent o a -ᵥ o) +ᵥ ofTangent o b)⟩

instance instNeg (o : P) : Neg (TangentFibre K P o) :=
  ⟨fun a ↦ toTangent (K := K) o (-(ofTangent o a -ᵥ o) +ᵥ o)⟩

instance instSub (o : P) : Sub (TangentFibre K P o) :=
  ⟨fun a b ↦ toTangent (K := K) o ((ofTangent o a -ᵥ ofTangent o b) +ᵥ o)⟩

instance instAddCommGroup (o : P) : AddCommGroup (TangentFibre K P o) where
  add_assoc a b c := by
    apply congrArg (toTangent (K := K) o)
    change (((a.raw -ᵥ o) +ᵥ b.raw) -ᵥ o) +ᵥ c.raw = (a.raw -ᵥ o) +ᵥ ((b.raw -ᵥ o) +ᵥ c.raw)
    rw [vadd_vsub_assoc, add_vadd]
  zero_add a := by apply congrArg (toTangent (K := K) o); change (o -ᵥ o) +ᵥ a.raw = a.raw; simp
  add_zero a := by apply congrArg (toTangent (K := K) o); change (a.raw -ᵥ o) +ᵥ o = a.raw; simp
  neg_add_cancel a := by
    apply congrArg (toTangent (K := K) o); change ((-(a.raw -ᵥ o) +ᵥ o) -ᵥ o) +ᵥ a.raw = o; simp
  sub_eq_add_neg a b := by
    apply congrArg (toTangent (K := K) o)
    change (a.raw -ᵥ b.raw) +ᵥ o = (a.raw -ᵥ o) +ᵥ (-(b.raw -ᵥ o) +ᵥ o)
    rw [vadd_vadd, ← sub_eq_add_neg, vsub_sub_vsub_cancel_right]
  add_comm a b := by
    apply congrArg (toTangent (K := K) o); change (a.raw -ᵥ o) +ᵥ b.raw = (b.raw -ᵥ o) +ᵥ a.raw
    rw [← vsub_eq_zero_iff_eq, vadd_vsub_assoc, vsub_vadd_eq_vsub_sub,
      ← vsub_sub_vsub_cancel_right b.raw a.raw o]; abel
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem ofTangent_add (o : P) (a b : TangentFibre K P o) :
    ofTangent o (a + b) = (ofTangent o a -ᵥ o) +ᵥ ofTangent o b := by rfl

@[simp] theorem ofTangent_neg (o : P) (a : TangentFibre K P o) :
    ofTangent o (-a) = -(ofTangent o a -ᵥ o) +ᵥ o := by rfl

@[simp] theorem ofTangent_sub (o : P) (a b : TangentFibre K P o) :
    ofTangent o (a - b) = (ofTangent o a -ᵥ ofTangent o b) +ᵥ o := by rfl

end AddCommGroup

section Module

variable {K V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]

instance instSMul (o : P) : SMul K (TangentFibre K P o) :=
  ⟨fun α a ↦ toTangent (K := K) o (AffineMap.lineMap o (ofTangent o a) α)⟩

instance instModule (o : P) : Module K (TangentFibre K P o) where
  one_smul a := by
    apply congrArg (toTangent (K := K) o); change AffineMap.lineMap o a.raw (1 : K) = a.raw; simp
  mul_smul α β a := by
    apply congrArg (toTangent (K := K) o)
    change AffineMap.lineMap o a.raw (α * β) = AffineMap.lineMap o (AffineMap.lineMap o a.raw β) α
    simp [AffineMap.lineMap_apply, mul_smul]
  smul_zero α := by
    apply congrArg (toTangent (K := K) o); change AffineMap.lineMap o o α = o; simp
  smul_add α a b := by
    apply congrArg (toTangent (K := K) o)
    change AffineMap.lineMap o ((a.raw -ᵥ o) +ᵥ b.raw) α =
      (AffineMap.lineMap o a.raw α -ᵥ o) +ᵥ AffineMap.lineMap o b.raw α
    simp [AffineMap.lineMap_apply, vadd_vsub_assoc, smul_add, vadd_vadd]
  add_smul α β a := by
    apply congrArg (toTangent (K := K) o)
    change AffineMap.lineMap o a.raw (α + β) =
      (AffineMap.lineMap o a.raw α -ᵥ o) +ᵥ AffineMap.lineMap o a.raw β
    simp [AffineMap.lineMap_apply, add_smul, vadd_vadd]
  zero_smul a := by
    apply congrArg (toTangent (K := K) o); change AffineMap.lineMap o a.raw (0 : K) = o; simp

@[simp] theorem ofTangent_smul (o : P) (α : K) (a : TangentFibre K P o) :
    ofTangent o (α • a) = AffineMap.lineMap o (ofTangent o a) α := by rfl

/-- Canonical `K`-linear equivalence `TangentFibre K P o ≃ₗ[K] V` sending `a` to
`ofTangent o a -ᵥ o` with inverse `v ↦ toTangent o (v +ᵥ o)`. -/
def toVectorLinearEquiv (o : P) : TangentFibre K P o ≃ₗ[K] V where
  toFun a := ofTangent o a -ᵥ o
  invFun v := toTangent o (v +ᵥ o)
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by simp [vadd_vsub_assoc]
  map_smul' _ _ := by simp [AffineMap.lineMap_apply]

@[simp, grind =] theorem toVectorLinearEquiv_apply (o : P) (a : TangentFibre K P o) :
    toVectorLinearEquiv (K := K) o a = ofTangent o a -ᵥ o := by rfl

@[simp, grind =] theorem toVectorLinearEquiv_symm_apply (o : P) (v : V) :
    (toVectorLinearEquiv (K := K) o).symm v = toTangent o (v +ᵥ o) := by rfl

@[simp] theorem toTangent_vsub_vadd (o a b c : P) :
    toTangent (K := K) o ((a -ᵥ b) +ᵥ c) =
      toTangent (K := K) o a - toTangent (K := K) o b + toTangent (K := K) o c := by
  apply (toVectorLinearEquiv (K := K) o).injective
  simp only [map_add, map_sub, toVectorLinearEquiv_apply, ofTangent_toTangent, vadd_vsub_assoc,
    ← vsub_sub_vsub_cancel_right a b o]

end Module

section Lie

variable {K V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [Affgebra K P]

private def muMap (o : P) : TangentFibre K P o →ₗ[K] TangentFibre K P o :=
  (toVectorLinearEquiv o).symm.toLinearMap.comp
    ((ibracketLeft (K := K) o).linear.comp (toVectorLinearEquiv o).toLinearMap)

private def lamMap (o : P) : TangentFibre K P o →ₗ[K] TangentFibre K P o :=
  (toVectorLinearEquiv o).symm.toLinearMap.comp
    ((ibracketRight (K := K) o).linear.comp (toVectorLinearEquiv o).toLinearMap)

private theorem muMap_apply (o : P) (a : TangentFibre K P o) :
    muMap o a = toTangent o (ibracket (K := K) (ofTangent o a) o) -
      toTangent o (ibracket (K := K) o o) := by
  apply (toVectorLinearEquiv (K := K) o).injective; simp [muMap]

private theorem lamMap_apply (o : P) (b : TangentFibre K P o) :
    lamMap o b = toTangent o (ibracket (K := K) o (ofTangent o b)) -
      toTangent o (ibracket (K := K) o o) := by
  apply (toVectorLinearEquiv (K := K) o).injective; simp [lamMap]

instance instBracket (o : P) : Bracket (TangentFibre K P o) (TangentFibre K P o) where
  bracket a b :=
    toTangent o (ibracket (K := K) (ofTangent o a) (ofTangent o b)) -
      toTangent o (ibracket (K := K) (ofTangent o a) o) +
      toTangent o (ibracket (K := K) o o) -
      toTangent o (ibracket (K := K) o (ofTangent o b))

theorem bracket_def (o : P) (a b : TangentFibre K P o) :
    ⁅a, b⁆ =
      toTangent o (ibracket (K := K) (ofTangent o a) (ofTangent o b)) -
        toTangent o (ibracket (K := K) (ofTangent o a) o) +
        toTangent o (ibracket (K := K) o o) -
        toTangent o (ibracket (K := K) o (ofTangent o b)) := by rfl

theorem toVectorLinearEquiv_lie (o : P) (a b : TangentFibre K P o) :
    toVectorLinearEquiv (K := K) o ⁅a, b⁆ =
      (ibracket (K := K) (ofTangent o a) (ofTangent o b) -ᵥ
        ibracket (K := K) (ofTangent o a) o) -
      (ibracket (K := K) o (ofTangent o b) -ᵥ ibracket (K := K) o o) := by
  simp only [bracket_def, map_sub, map_add, toVectorLinearEquiv_apply, ofTangent_toTangent]
  rw [← vsub_sub_vsub_cancel_right (ibracket (K := K) (ofTangent o a) (ofTangent o b))
    (ibracket (K := K) (ofTangent o a) o) o,
    ← vsub_sub_vsub_cancel_right (ibracket (K := K) o (ofTangent o b))
    (ibracket (K := K) o o) o]; abel

@[simp, grind =] theorem ofTangent_lie_vsub (o : P) (a b : TangentFibre K P o) :
    ofTangent (K := K) o ⁅a, b⁆ -ᵥ o =
      (ibracket (K := K) (ofTangent o a) (ofTangent o b) -ᵥ
        ibracket (K := K) (ofTangent o a) o) -
      (ibracket (K := K) o (ofTangent o b) -ᵥ ibracket (K := K) o o) :=
  toVectorLinearEquiv_lie o a b

private theorem toTangent_ibracket_decomp (o : P) (a b : TangentFibre K P o) :
    toTangent (K := K) o (ibracket (K := K) (ofTangent o a) (ofTangent o b)) =
      ⁅a, b⁆ + muMap o a + lamMap o b + toTangent o (ibracket (K := K) o o) := by
  rw [bracket_def, muMap_apply, lamMap_apply]; abel

private theorem rearrange_vsub (p₁₁ p₁₀ p₀₁ p₀₀ : P) :
    (p₁₁ -ᵥ p₁₀ : V) - (p₀₁ -ᵥ p₀₀) = (p₁₁ -ᵥ p₀₁) - (p₁₀ -ᵥ p₀₀) := by
  rw [← vsub_sub_vsub_cancel_right p₁₁ p₁₀ p₀₀, ← vsub_sub_vsub_cancel_right p₁₁ p₀₁ p₀₀]; abel

private theorem bracket_add_left (o : P) (a₁ a₂ b : TangentFibre K P o) :
    ⁅a₁ + a₂, b⁆ = ⁅a₁, b⁆ + ⁅a₂, b⁆ := by
  apply (toVectorLinearEquiv (K := K) o).injective
  have hL : ∀ q x : P, ibracket (K := K) x q -ᵥ ibracket (K := K) o q =
      (ibracketLeft (K := K) q).linear (x -ᵥ o) := fun _ _ ↦ by simp
  rw [map_add, toVectorLinearEquiv_lie, toVectorLinearEquiv_lie, toVectorLinearEquiv_lie,
    rearrange_vsub, rearrange_vsub (ibracket (K := K) (ofTangent o a₁) _),
    rearrange_vsub (ibracket (K := K) (ofTangent o a₂) _)]
  simp only [hL, ofTangent_add, vadd_vsub_assoc, map_add]; abel

private theorem bracket_smul_left (o : P) (α : K) (a b : TangentFibre K P o) :
    ⁅α • a, b⁆ = α • ⁅a, b⁆ := by
  apply (toVectorLinearEquiv (K := K) o).injective
  have hL : ∀ q x : P, ibracket (K := K) x q -ᵥ ibracket (K := K) o q =
      (ibracketLeft (K := K) q).linear (x -ᵥ o) := fun _ _ ↦ by simp
  rw [map_smul, toVectorLinearEquiv_lie, toVectorLinearEquiv_lie, rearrange_vsub,
    rearrange_vsub (ibracket (K := K) (ofTangent o a) _)]
  simp only [hL, ofTangent_smul, AffineMap.lineMap_apply, vadd_vsub, map_smul, smul_sub]

private theorem bracket_add_right (o : P) (a b₁ b₂ : TangentFibre K P o) :
    ⁅a, b₁ + b₂⁆ = ⁅a, b₁⁆ + ⁅a, b₂⁆ := by
  apply (toVectorLinearEquiv (K := K) o).injective
  have hR : ∀ p y : P, ibracket (K := K) p y -ᵥ ibracket (K := K) p o =
      (ibracketRight (K := K) p).linear (y -ᵥ o) := fun _ _ ↦ by simp
  simp only [map_add, toVectorLinearEquiv_lie, hR, ofTangent_add, vadd_vsub_assoc]; abel

private theorem bracket_smul_right (o : P) (α : K) (a b : TangentFibre K P o) :
    ⁅a, α • b⁆ = α • ⁅a, b⁆ := by
  apply (toVectorLinearEquiv (K := K) o).injective
  have hR : ∀ p y : P, ibracket (K := K) p y -ᵥ ibracket (K := K) p o =
      (ibracketRight (K := K) p).linear (y -ᵥ o) := fun _ _ ↦ by simp
  simp only [map_smul, toVectorLinearEquiv_lie, hR, ofTangent_smul, AffineMap.lineMap_apply,
    vadd_vsub, smul_sub]

private theorem bracket_self (o : P) (a : TangentFibre K P o) : ⁅a, a⁆ = 0 := by
  rw [bracket_def, ibracket_self_eq (K := K) o (ofTangent o a), toTangent_vsub_vadd]; abel

private theorem bracket_skew (o : P) (a b : TangentFibre K P o) : ⁅a, b⁆ + ⁅b, a⁆ = 0 := by
  have h := bracket_self o (a + b)
  rw [bracket_add_left, bracket_add_right, bracket_add_right, bracket_self, bracket_self,
    zero_add, add_zero] at h; exact h

private theorem jacobi_expanded (o : P) (x y z : TangentFibre K P o) :
    (⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) +
      (⁅x, muMap o y⁆ + ⁅x, lamMap o z⁆ - ⁅x, muMap o x + lamMap o x⁆ + lamMap o ⁅y, z⁆) +
      (⁅y, muMap o z⁆ + ⁅y, lamMap o x⁆ - ⁅y, muMap o y + lamMap o y⁆ + lamMap o ⁅z, x⁆) +
      (⁅z, muMap o x⁆ + ⁅z, lamMap o y⁆ - ⁅z, muMap o z + lamMap o z⁆ + lamMap o ⁅x, y⁆) = 0 := by
  let T := toTangent (K := K) o
  let F := ofTangent (K := K) o
  let s := T (ibracket (K := K) o o)
  have hj := sub_eq_zero.mpr <| congrArg T (ibracket_jacobi (K := K) (F x) (F y) (F z))
  simp only [T, F, toTangent_vsub_vadd] at hj
  have hterm : ∀ u v w : TangentFibre K P o,
      T (ibracket (K := K) (F u) (ibracket (K := K) (F v) (F w))) -
        T (ibracket (K := K) (F u) (ibracket (K := K) (F u) (F u))) =
      ⁅u, ⁅v, w⁆⁆ + ⁅u, muMap o v⁆ + ⁅u, lamMap o w⁆ - ⁅u, muMap o u + lamMap o u⁆ +
        lamMap o ⁅v, w⁆ + lamMap o (muMap o v - muMap o u) +
        lamMap o (lamMap o w - lamMap o u) := fun u v w ↦ by
    have hvw : ibracket (K := K) (F v) (F w) = F (⁅v, w⁆ + muMap o v + lamMap o w + s) := by
      rw [← ofTangent_toTangent (K := K) o (ibracket (K := K) (F v) (F w)),
        toTangent_ibracket_decomp]
    have huu : ibracket (K := K) (F u) (F u) = F (muMap o u + lamMap o u + s) := by
      rw [← ofTangent_toTangent (K := K) o (ibracket (K := K) (F u) (F u)),
        toTangent_ibracket_decomp, bracket_self, zero_add]
    simp only [T, F] at hvw huu ⊢
    rw [hvw, huu, toTangent_ibracket_decomp, toTangent_ibracket_decomp]
    simp only [bracket_add_right, map_add, map_sub]; abel
  have hj' : (T (ibracket (K := K) (F x) (ibracket (K := K) (F y) (F z))) -
        T (ibracket (K := K) (F x) (ibracket (K := K) (F x) (F x)))) +
      (T (ibracket (K := K) (F y) (ibracket (K := K) (F z) (F x))) -
        T (ibracket (K := K) (F y) (ibracket (K := K) (F y) (F y)))) +
      (T (ibracket (K := K) (F z) (ibracket (K := K) (F x) (F y))) -
        T (ibracket (K := K) (F z) (ibracket (K := K) (F z) (F z)))) = 0 := by
    simp only [T, F]; convert hj using 1; abel
  rw [hterm x y z, hterm y z x, hterm z x y] at hj'
  simp only [map_sub] at hj'; convert hj' using 1; abel

instance instLieRing (o : P) : LieRing (TangentFibre K P o) where
  add_lie a₁ a₂ b := by exact bracket_add_left o a₁ a₂ b
  lie_add a b₁ b₂ := by exact bracket_add_right o a b₁ b₂
  lie_self a := by exact bracket_self o a
  leibniz_lie x y z := by
    have hzL : ∀ b : TangentFibre K P o, ⁅(0 : TangentFibre K P o), b⁆ = 0 := fun b ↦ by
      simpa using bracket_smul_left o (0 : K) 0 b
    have hzR : ∀ a : TangentFibre K P o, ⁅a, (0 : TangentFibre K P o)⁆ = 0 := fun a ↦ by
      simpa using bracket_smul_right o (0 : K) a 0
    have hdiag : ∀ u : TangentFibre K P o, ⁅u, muMap o u + lamMap o u⁆ = 0 := fun u ↦ by
      have h0 := jacobi_expanded o 0 u 0
      simp only [hzL, hzR, map_zero, zero_add, add_zero, zero_sub, neg_zero] at h0
      exact neg_eq_zero.mp h0
    have hpair : ∀ u v : TangentFibre K P o,
        ⁅u, muMap o v⁆ + ⁅v, lamMap o u⁆ + lamMap o ⁅u, v⁆ = 0 := fun u v ↦ by
      have h0 := jacobi_expanded o u v 0
      simpa only [hdiag, hzL, hzR, map_zero, sub_zero, add_zero, zero_add] using h0
    have hjac := jacobi_expanded o x y z; simp only [hdiag, sub_zero] at hjac
    have hsum : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := by
      calc ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆
        _ = ((⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) +
            (⁅x, muMap o y⁆ + ⁅x, lamMap o z⁆ + lamMap o ⁅y, z⁆) +
            (⁅y, muMap o z⁆ + ⁅y, lamMap o x⁆ + lamMap o ⁅z, x⁆) +
            (⁅z, muMap o x⁆ + ⁅z, lamMap o y⁆ + lamMap o ⁅x, y⁆)) -
            (⁅x, muMap o y⁆ + ⁅y, lamMap o x⁆ + lamMap o ⁅x, y⁆) -
            (⁅y, muMap o z⁆ + ⁅z, lamMap o y⁆ + lamMap o ⁅y, z⁆) -
            (⁅z, muMap o x⁆ + ⁅x, lamMap o z⁆ + lamMap o ⁅z, x⁆) := by abel
        _ = 0 := by rw [hjac, hpair x y, hpair y z, hpair z x, sub_zero, sub_zero, sub_zero]
    have hnegR : ⁅y, -⁅x, z⁆⁆ = -⁅y, ⁅x, z⁆⁆ := by
      simpa using bracket_smul_right o (-1 : K) y ⁅x, z⁆
    rw [eq_neg_of_add_eq_zero_left (bracket_skew o z x), hnegR,
      eq_neg_of_add_eq_zero_left (bracket_skew o z ⁅x, y⁆)] at hsum
    calc ⁅x, ⁅y, z⁆⁆
      _ = (⁅x, ⁅y, z⁆⁆ + -⁅y, ⁅x, z⁆⁆ + -⁅⁅x, y⁆, z⁆) + (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆) := by abel
      _ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by rw [hsum, zero_add]

instance instLieAlgebra (o : P) : LieAlgebra K (TangentFibre K P o) where
  lie_smul α a b := by exact bracket_smul_right o α a b

end Lie

end TangentFibre

/-- Basepoint-change `K`-Lie algebra isomorphism between `TangentFibre K P o₁` and
`TangentFibre K P o₂` sending `a` to `toTangent o₂ ((ofTangent o₁ a -ᵥ o₁) +ᵥ o₂)`. -/
def tangentLieEquiv {K V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]
    [Affgebra K P] (o₁ o₂ : P) : TangentFibre K P o₁ ≃ₗ⁅K⁆ TangentFibre K P o₂ :=
  { (TangentFibre.toVectorLinearEquiv o₁).trans (TangentFibre.toVectorLinearEquiv o₂).symm with
    map_lie' := fun {a b} ↦ by
      let e₁ := TangentFibre.toVectorLinearEquiv (K := K) o₁
      let e₂ := TangentFibre.toVectorLinearEquiv (K := K) o₂
      apply e₂.injective; apply e₁.symm.injective
      change e₁.symm (e₂ (e₂.symm (e₁ ⁅a, b⁆))) =
        e₁.symm (e₂ ⁅e₂.symm (e₁ a), e₂.symm (e₁ b)⁆)
      have hdiff : ∀ p q r w : P, e₁.symm ((p -ᵥ q) - (r -ᵥ w)) =
          (toTangent o₁ p - toTangent o₁ q) -
            (toTangent o₁ r - toTangent o₁ w) := fun p q r w ↦ by
        apply e₁.injective
        simp only [e₁, LinearEquiv.apply_symm_apply, map_sub,
          TangentFibre.toVectorLinearEquiv_apply, ofTangent_toTangent,
          ← vsub_sub_vsub_cancel_right p q o₁, ← vsub_sub_vsub_cancel_right r w o₁]
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply,
        TangentFibre.toVectorLinearEquiv_lie, hdiff]
      let u := toTangent (K := K) o₁ o₂
      have ha₂ : ofTangent o₂ (e₂.symm (e₁ a)) = ofTangent o₁ (a + u) := by simp [e₁, e₂, u]
      have hb₂ : ofTangent o₂ (e₂.symm (e₁ b)) = ofTangent o₁ (b + u) := by simp [e₁, e₂, u]
      have ho₂ : o₂ = ofTangent o₁ u := by rfl
      rw [ha₂, hb₂, ho₂, TangentFibre.toTangent_ibracket_decomp,
        TangentFibre.toTangent_ibracket_decomp, TangentFibre.toTangent_ibracket_decomp,
        TangentFibre.toTangent_ibracket_decomp]
      simp only [map_add, add_lie, lie_add]; abel }

@[simp, grind =] theorem tangentLieEquiv_apply {K V P : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] [AffineSpace V P] [Affgebra K P] (o₁ o₂ : P) (a : TangentFibre K P o₁) :
    tangentLieEquiv o₁ o₂ a = toTangent o₂ ((ofTangent o₁ a -ᵥ o₁) +ᵥ o₂) := by rfl

@[simp, grind =] theorem tangentLieEquiv_symm_apply {K V P : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] [AffineSpace V P] [Affgebra K P] (o₁ o₂ : P) (b : TangentFibre K P o₂) :
    (tangentLieEquiv o₁ o₂).symm b = toTangent o₁ ((ofTangent o₂ b -ᵥ o₂) +ᵥ o₁) := by rfl

/-- Bundled homomorphism of Lie affgebras over `K`: an affine map `P₁ →ᵃ[K] P₂` preserving
`Affgebra.ibracket`. -/
structure Hom (K : Type*) {V₁ V₂ : Type*} (P₁ P₂ : Type*) [CommRing K] [AddCommGroup V₁]
    [Module K V₁] [AffineSpace V₁ P₁] [AddCommGroup V₂] [Module K V₂] [AffineSpace V₂ P₂]
    [inst₁ : Affgebra K P₁] [inst₂ : Affgebra K P₂] extends P₁ →ᵃ[K] P₂ where
  /-- Preservation of the Lie affgebra bracket `ibracket`. -/
  map_ibracket' : ∀ a b : P₁,
    toFun (ibracket (K := K) a b) = ibracket (K := K) (toFun a) (toFun b)

namespace Hom

variable {K V₁ V₂ P₁ P₂ : Type*} [CommRing K] [AddCommGroup V₁] [Module K V₁]
  [AffineSpace V₁ P₁] [AddCommGroup V₂] [Module K V₂] [AffineSpace V₂ P₂]
  [Affgebra K P₁] [Affgebra K P₂]

instance instFunLike : FunLike (Hom K P₁ P₂) P₁ P₂ where
  coe f := f.toAffineMap
  coe_injective f g h := by
    rcases f with ⟨_, _⟩; rcases g with ⟨_, _⟩; congr; exact DFunLike.coe_injective h

@[simp] theorem coe_toAffineMap (f : Hom K P₁ P₂) : ⇑f.toAffineMap = f := by rfl

@[ext] theorem ext {f g : Hom K P₁ P₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem map_ibracket (f : Hom K P₁ P₂) (a b : P₁) :
    f (ibracket (K := K) a b) = ibracket (K := K) (f a) (f b) := f.map_ibracket' a b

variable (K P₁) in
/-- Identity homomorphism of a Lie affgebra. -/
def id : Hom K P₁ P₁ := ⟨AffineMap.id K P₁, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem id_apply (x : P₁) : id K P₁ x = x := by rfl

/-- Composition of Lie affgebra homomorphisms. -/
def comp {V₃ P₃ : Type*} [AddCommGroup V₃] [Module K V₃] [AffineSpace V₃ P₃] [Affgebra K P₃]
    (g : Hom K P₂ P₃) (f : Hom K P₁ P₂) : Hom K P₁ P₃ where
  toAffineMap := g.toAffineMap.comp f.toAffineMap
  map_ibracket' a b := by
    change g (f (ibracket (K := K) a b)) = ibracket (K := K) (g (f a)) (g (f b))
    rw [f.map_ibracket, g.map_ibracket]

@[simp, grind =] theorem comp_apply {V₃ P₃ : Type*} [AddCommGroup V₃] [Module K V₃]
    [AffineSpace V₃ P₃] [Affgebra K P₃] (g : Hom K P₂ P₃) (f : Hom K P₁ P₂) (x : P₁) :
    g.comp f x = g (f x) := by rfl

end Hom

/-- Bundled isomorphism (equivalence) of Lie affgebras over `K`: an affine equivalence
`P₁ ≃ᵃ[K] P₂` preserving `Affgebra.ibracket`. -/
structure Equiv (K : Type*) {V₁ V₂ : Type*} (P₁ P₂ : Type*) [CommRing K] [AddCommGroup V₁]
    [Module K V₁] [AffineSpace V₁ P₁] [AddCommGroup V₂] [Module K V₂] [AffineSpace V₂ P₂]
    [inst₁ : Affgebra K P₁] [inst₂ : Affgebra K P₂] extends P₁ ≃ᵃ[K] P₂ where
  /-- Preservation of the Lie affgebra bracket `ibracket`. -/
  map_ibracket' : ∀ a b : P₁,
    toFun (ibracket (K := K) a b) = ibracket (K := K) (toFun a) (toFun b)

namespace Equiv

variable {K V₁ V₂ P₁ P₂ : Type*} [CommRing K] [AddCommGroup V₁] [Module K V₁]
  [AffineSpace V₁ P₁] [AddCommGroup V₂] [Module K V₂] [AffineSpace V₂ P₂]
  [Affgebra K P₁] [Affgebra K P₂]

instance instEquivLike : EquivLike (Equiv K P₁ P₂) P₁ P₂ where
  coe e := e.toAffineEquiv
  inv e := e.toAffineEquiv.symm
  left_inv e := e.toAffineEquiv.left_inv
  right_inv e := e.toAffineEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    rcases e₁ with ⟨_, _⟩; rcases e₂ with ⟨_, _⟩; congr; exact DFunLike.coe_injective h

@[simp] theorem coe_toAffineEquiv (e : Equiv K P₁ P₂) : ⇑e.toAffineEquiv = e := by rfl

/-- Underlying `Affgebra.Hom` of an `Affgebra.Equiv`. -/
def toHom (e : Equiv K P₁ P₂) : Hom K P₁ P₂ := ⟨e.toAffineEquiv.toAffineMap, e.map_ibracket'⟩

@[simp] theorem coe_toHom (e : Equiv K P₁ P₂) : ⇑e.toHom = e := by rfl

@[ext] theorem ext {e₁ e₂ : Equiv K P₁ P₂} (h : ∀ x, e₁ x = e₂ x) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem map_ibracket (e : Equiv K P₁ P₂) (a b : P₁) :
    e (ibracket (K := K) a b) = ibracket (K := K) (e a) (e b) := e.map_ibracket' a b

variable (K P₁) in
/-- Identity equivalence of a Lie affgebra. -/
def refl : Equiv K P₁ P₁ := ⟨AffineEquiv.refl K P₁, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem refl_apply (x : P₁) : refl K P₁ x = x := by rfl

/-- Inverse of a Lie affgebra equivalence. -/
def symm (e : Equiv K P₁ P₂) : Equiv K P₂ P₁ where
  toAffineEquiv := e.toAffineEquiv.symm
  map_ibracket' x y := by
    apply e.toAffineEquiv.injective
    have hap : ∀ z : P₂, e (e.toAffineEquiv.symm z) = z := e.toAffineEquiv.apply_symm_apply
    change e (e.toAffineEquiv.symm (ibracket (K := K) x y)) =
      e (ibracket (K := K) (e.toAffineEquiv.symm x) (e.toAffineEquiv.symm y))
    rw [e.map_ibracket, hap, hap, hap]

@[simp] theorem symm_apply_apply (e : Equiv K P₁ P₂) (x : P₁) : e.symm (e x) = x :=
  e.toAffineEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (e : Equiv K P₁ P₂) (y : P₂) : e (e.symm y) = y :=
  e.toAffineEquiv.apply_symm_apply y

/-- Transitive composition of Lie affgebra equivalences. -/
def trans {V₃ P₃ : Type*} [AddCommGroup V₃] [Module K V₃] [AffineSpace V₃ P₃] [Affgebra K P₃]
    (e₁ : Equiv K P₁ P₂) (e₂ : Equiv K P₂ P₃) : Equiv K P₁ P₃ where
  toAffineEquiv := e₁.toAffineEquiv.trans e₂.toAffineEquiv
  map_ibracket' a b := by
    change e₂ (e₁ (ibracket (K := K) a b)) = ibracket (K := K) (e₂ (e₁ a)) (e₂ (e₁ b))
    rw [e₁.map_ibracket, e₂.map_ibracket]

@[simp, grind =] theorem trans_apply {V₃ P₃ : Type*} [AddCommGroup V₃] [Module K V₃]
    [AffineSpace V₃ P₃] [Affgebra K P₃] (e₁ : Equiv K P₁ P₂) (e₂ : Equiv K P₂ P₃) (x : P₁) :
    e₁.trans e₂ x = e₂ (e₁ x) := by rfl

/-- A bijective Lie affgebra homomorphism upgrades to an `Affgebra.Equiv`. -/
noncomputable def ofBijective (f : Hom K P₁ P₂) (hf : Function.Bijective f) : Equiv K P₁ P₂ :=
  ⟨AffineEquiv.ofBijective (φ := f.toAffineMap) hf, f.map_ibracket'⟩

@[simp, grind =] theorem ofBijective_apply (f : Hom K P₁ P₂) (hf : Function.Bijective f)
    (x : P₁) : ofBijective f hf x = f x := by rfl

end Equiv

/-- An affine subspace `B : AffineSubspace K P` is a *Lie subaffgebra* if it is closed under
`Affgebra.ibracket`. -/
def IsSubaffgebra (K : Type*) {V P : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [AffineSpace V P] [Affgebra K P] (B : AffineSubspace K P) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ibracket (K := K) a b ∈ B

theorem isSubaffgebra_def (K : Type*) {V P : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [AffineSpace V P] [Affgebra K P] (B : AffineSubspace K P) :
    IsSubaffgebra K B ↔ ∀ a ∈ B, ∀ b ∈ B, ibracket (K := K) a b ∈ B := Iff.rfl

@[simp, grind =] theorem isSubaffgebra_iff {K V P : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] [AffineSpace V P] [Affgebra K P] {B : AffineSubspace K P} :
    IsSubaffgebra K B ↔ ∀ a ∈ B, ∀ b ∈ B, ibracket (K := K) a b ∈ B := Iff.rfl

namespace IsSubaffgebra

variable {K V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [Affgebra K P] {B : AffineSubspace K P}

/-- Every nonempty Lie subaffgebra `B : AffineSubspace K P` inherits an `Affgebra K B`
structure. -/
@[instance_reducible]
def affgebra [Nonempty B] (hB : IsSubaffgebra K B) : Affgebra K B where
  ibracket a b := ⟨ibracket (K := K) a.val b.val, hB a.val a.property b.val b.property⟩
  ibracketRight a :=
    (ibracketRight (K :=
        K) a.val).restrict <| by rintro _ ⟨b, hb, rfl⟩; simpa using hB a.val a.property b hb
  ibracketLeft b :=
    (ibracketLeft (K :=
        K) b.val).restrict <| by rintro _ ⟨a, ha, rfl⟩; simpa using hB a ha b.val b.property
  ibracketRight_apply a b := by exact Subtype.ext (ibracketRight_apply a.val b.val)
  ibracketLeft_apply b a := by exact Subtype.ext (ibracketLeft_apply b.val a.val)
  ibracket_antisymm a b := by
    apply Subtype.ext
    simpa only [AffineSubspace.coe_vadd, AffineSubspace.coe_vsub] using ibracket_antisymm a.val
        b.val
  ibracket_jacobi a b c := by
    apply Subtype.ext
    simpa only [AffineSubspace.coe_vadd, AffineSubspace.coe_vsub] using
      ibracket_jacobi a.val b.val c.val

@[simp, grind =] theorem coe_ibracket [Nonempty B] (hB : IsSubaffgebra K B) (a b : B) :
    ((@ibracket K _ B _ _ _ _ hB.affgebra a b : B) : P) = ibracket (K := K) a.val b.val := by rfl

/-- Canonical inclusion `Hom K B P` of a nonempty Lie subaffgebra `B` into `P`. -/
def inclusion [Nonempty B] (hB : IsSubaffgebra K B) :
    @Hom K B.direction V B P _ _ _ _ _ _ _ hB.affgebra inferInstance :=
  @Hom.mk K B.direction V B P _ _ _ _ _ _ _ hB.affgebra inferInstance B.subtype (fun _ _ ↦ by rfl)

@[simp, grind =] theorem inclusion_apply [Nonempty B] (hB : IsSubaffgebra K B) (x : B) :
    hB.inclusion x = x.val :=
  congrFun B.coe_subtype x

end IsSubaffgebra

end Affgebra

end LieAlgebra
