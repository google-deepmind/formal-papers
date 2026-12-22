module

public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.Algebra.AffineMonoid.Embedding
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.GroupTheory.MonoidLocalization.Finite
public import Mathlib.LinearAlgebra.FreeModule.PID

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Affine Monoids, Lattice Embeddings, Dimension, and Unit Quotients

This module develops structural characterizations, permanence properties, separating non-examples,
lattice embeddings, Grothendieck dimension formulas, and reduced unit quotients for affine
commutative monoids, extending `Mathlib.Algebra.AffineMonoid.Basic` and
`Mathlib.Algebra.AffineMonoid.Embedding`.

## Main declarations

- `isAffineAddMonoid_iff`, `isAffineMonoid_iff`, `AddEquiv.isAffineAddMonoid_iff`,
  `MulEquiv.isAffineMonoid_iff`: characterization and isomorphism invariance of affine monoids.
- `Finsupp.instAddMonoidFG`, `DFinsupp.instAddMonoidFG`, `DirectSum.instAddMonoidFG`,
  `AddSubmonoid.FG.isAffineAddMonoid`, `AffineAddMonoid.MaxBool`,
  `not_isAffineAddMonoid_rat`, `not_isAffineAddMonoid_zmod_two`,
  `AffineAddMonoid.not_isAffineAddMonoid_maxBool`: permanence properties and nontrivial separating
  non-examples for the three defining axioms of affine monoids.
- `Algebra.GrothendieckAddGroup.hasUniqueDiv_iff`,
  `Algebra.GrothendieckAddGroup.exists_eq_of_sub_of`, `AffineAddMonoid.grothendieckAddEquivPiInt`,
  `AffineAddMonoid.piIntEmbedding`, `isAffineAddMonoid_iff_exists_injective_fg_piInt`,
  `AffineAddMonoid.exists_injective_piInt_iff_dim_le`: Grothendieck freeness, lattice embedding
  characterization, and minimality of `AffineAddMonoid.dim`.
- `AffineAddMonoid.dim_congr`, `AffineAddMonoid.dim_eq_zero_iff_subsingleton`,
  `AffineAddMonoid.dim_prod`, `AffineAddMonoid.dim_nat`, `AffineAddMonoid.dim_int`,
  `AffineAddMonoid.dim_pi_nat`, `AffineAddMonoid.dim_pi_int`: dimension formulas.
- `AddMonoid.unitAddSubmonoid`, `AddCommMonoid.unitAddCon`, `AddCommMonoid.ReducedAddMonoid`,
  `AddCommMonoid.toReduced`, `AddCommMonoid.hasUniqueDiv_reducedAddMonoid_iff`: the unit
  submonoid, unit congruence, reduced unit quotient, and its torsion-freeness criterion.
- `AffineAddMonoid.torsionQuotientSubmonoid`,
  `AffineAddMonoid.not_hasUniqueDiv_reduced_torsionQuotientSubmonoid`,
  `AffineAddMonoid.not_isAffineAddMonoid_reduced_torsionQuotientSubmonoid`: explicit
  two-dimensional affine submonoid of `ℤ × ℤ` whose reduced quotient has nontrivial `2`-torsion.
-/

@[expose] public section

open Algebra Function
open scoped DirectSum

/-! ### Characterization, Permanence, and Separating Non-Examples -/

section Permanence

/-- An additive commutative monoid is an affine additive monoid if and only if it is cancellative,
finitely generated, and torsion-free (`HasUniqueDiv`). -/
theorem isAffineAddMonoid_iff (M : Type*) [AddCommMonoid M] :
    IsAffineAddMonoid M ↔ IsCancelAdd M ∧ AddMonoid.FG M ∧ HasUniqueDiv M :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ by let _ := h₁; let _ := h₂; let _ := h₃; infer_instance⟩

/-- A commutative monoid is an affine monoid if and only if it is cancellative, finitely generated,
and has unique roots (`HasUniqueRoots`). -/
@[to_additive existing]
theorem isAffineMonoid_iff (M : Type*) [CommMonoid M] :
    IsAffineMonoid M ↔ IsCancelMul M ∧ Monoid.FG M ∧ HasUniqueRoots M :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ by let _ := h₁; let _ := h₂; let _ := h₃; infer_instance⟩

private lemma isAffineAddMonoid_of_addEquiv {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (e : M ≃+ N) [IsAffineAddMonoid N] : IsAffineAddMonoid M := by
  rw [isAffineAddMonoid_iff M]
  refine ⟨e.injective.isCancelAdd e e.map_add,
    AddMonoid.fg_of_surjective e.symm.toAddMonoidHom e.symm.surjective,
    Function.Injective.hasUniqueDiv e.toAddMonoidHom e.injective⟩

private lemma isAffineMonoid_of_mulEquiv {M N : Type*} [CommMonoid M] [CommMonoid N]
    (e : M ≃* N) [IsAffineMonoid N] : IsAffineMonoid M := by
  rw [isAffineMonoid_iff M]
  refine ⟨e.injective.isCancelMul e e.map_mul,
    Monoid.fg_of_surjective e.symm.toMonoidHom e.symm.surjective,
    Function.Injective.hasUniqueRoots e.toMonoidHom e.injective⟩

/-- Additive monoid equivalences preserve the affine additive monoid property. -/
theorem AddEquiv.isAffineAddMonoid_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (e : M ≃+ N) : IsAffineAddMonoid M ↔ IsAffineAddMonoid N :=
  ⟨fun h ↦ by let _ := h; exact isAffineAddMonoid_of_addEquiv e.symm,
    fun h ↦ by let _ := h; exact isAffineAddMonoid_of_addEquiv e⟩

/-- Multiplicative monoid equivalences preserve the affine monoid property. -/
@[to_additive existing]
theorem MulEquiv.isAffineMonoid_iff {M N : Type*} [CommMonoid M] [CommMonoid N] (e : M ≃* N) :
    IsAffineMonoid M ↔ IsAffineMonoid N :=
  ⟨fun h ↦ by let _ := h; exact isAffineMonoid_of_mulEquiv e.symm,
    fun h ↦ by let _ := h; exact isAffineMonoid_of_mulEquiv e⟩

/-- The natural numbers `ℕ` form an affine additive monoid. -/
theorem Nat.isAffineAddMonoid : IsAffineAddMonoid ℕ := inferInstance

/-- The integers `ℤ` form an affine additive monoid. -/
theorem Int.isAffineAddMonoid : IsAffineAddMonoid ℤ := inferInstance

/-- Binary products of affine additive monoids are affine additive monoids. -/
theorem Prod.isAffineAddMonoid {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [IsAffineAddMonoid M] [IsAffineAddMonoid N] : IsAffineAddMonoid (M × N) :=
  inferInstance

/-- Finite indexed products of affine additive monoids are affine additive monoids. -/
theorem Pi.isAffineAddMonoid {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, IsAffineAddMonoid (M i)] :
    IsAffineAddMonoid (∀ i, M i) :=
  inferInstance

namespace Finsupp

/-- Finitely supported functions over a finite index type into a finitely generated additive monoid
form a finitely generated additive monoid. -/
instance instAddMonoidFG {ι M : Type*} [Finite ι] [AddMonoid M] [AddMonoid.FG M] :
    AddMonoid.FG (ι →₀ M) :=
  let e : (ι →₀ M) ≃+ (ι → M) := addEquivFunOnFinite
  AddMonoid.fg_of_surjective e.symm.toAddMonoidHom e.symm.surjective

end Finsupp

/-- Finitely supported direct sums over a finite index type into an affine additive monoid form an
affine additive monoid. -/
theorem Finsupp.isAffineAddMonoid {ι M : Type*} [Finite ι] [AddCommMonoid M]
    [IsAffineAddMonoid M] : IsAffineAddMonoid (ι →₀ M) :=
  inferInstance

namespace DFinsupp

/-- Dependent finitely supported functions into additive monoids with unique division inherit
unique division. -/
instance instHasUniqueDiv {ι : Type*} {M : ι → Type*} [∀ i, AddMonoid (M i)]
    [∀ i, HasUniqueDiv (M i)] : HasUniqueDiv (Π₀ i, M i) :=
  Function.Injective.hasUniqueDiv coeFnAddMonoidHom DFunLike.coe_injective

/-- Dependent finitely supported functions over a finite index type into finitely generated
additive monoids form a finitely generated additive monoid. -/
instance instAddMonoidFG {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddMonoid (M i)]
    [∀ i, AddMonoid.FG (M i)] : AddMonoid.FG (Π₀ i, M i) := by
  cases nonempty_fintype ι
  let e : (Π₀ i, M i) ≃+ (∀ i, M i) :=
    { equivFunOnFintype with map_add' := fun _ _ ↦ rfl }
  exact AddMonoid.fg_of_surjective e.symm.toAddMonoidHom e.symm.surjective

end DFinsupp

/-- Dependent finitely supported functions over a finite index type into affine additive monoids
form an affine additive monoid. -/
theorem DFinsupp.isAffineAddMonoid {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, IsAffineAddMonoid (M i)] :
    IsAffineAddMonoid (Π₀ i, M i) :=
  inferInstance

namespace DirectSum

/-- Direct sums of cancellative additive commutative monoids are cancellative. -/
instance instIsCancelAdd {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, IsCancelAdd (M i)] : IsCancelAdd (⨁ i, M i) :=
  DFunLike.coe_injective.isCancelAdd (coeFnAddMonoidHom M) (map_add _)

/-- Direct sums of additive commutative monoids with unique division inherit unique division. -/
instance instHasUniqueDiv {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, HasUniqueDiv (M i)] : HasUniqueDiv (⨁ i, M i) :=
  Function.Injective.hasUniqueDiv (coeFnAddMonoidHom M) DFunLike.coe_injective

/-- Direct sums over a finite index type of finitely generated additive commutative monoids are
finitely generated. -/
instance instAddMonoidFG {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, AddMonoid.FG (M i)] : AddMonoid.FG (⨁ i, M i) :=
  inferInstanceAs (AddMonoid.FG (Π₀ i, M i))

end DirectSum

/-- Direct sums over a finite index type of affine additive monoids form an affine additive
monoid. -/
theorem DirectSum.isAffineAddMonoid {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, IsAffineAddMonoid (M i)] :
    IsAffineAddMonoid (⨁ i, M i) :=
  inferInstance

/-- Passage to `Additive` preserves the affine monoid property. -/
theorem isAffineAddMonoid_additive_iff {M : Type*} [CommMonoid M] :
    IsAffineAddMonoid (Additive M) ↔ IsAffineMonoid M := by
  constructor
  · intro h
    let _ := h
    have hmul : IsAffineMonoid (Multiplicative (Additive M)) := by
      rw [isAffineMonoid_iff (Multiplicative (Additive M)), ← AddMonoid.fg_iff_mul_fg]
      exact ⟨inferInstance, inferInstance, inferInstance⟩
    let e : M ≃* Multiplicative (Additive M) :=
      { toFun := fun x ↦ Multiplicative.ofAdd (Additive.ofMul x)
        invFun := fun x ↦ Additive.toMul (Multiplicative.toAdd x)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact e.isAffineMonoid_iff.mpr hmul
  · intro h
    let _ := h
    rw [isAffineAddMonoid_iff (Additive M), ← Monoid.fg_iff_add_fg]
    exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Passage to `Multiplicative` preserves the affine additive monoid property. -/
theorem isAffineMonoid_multiplicative_iff {M : Type*} [AddCommMonoid M] :
    IsAffineMonoid (Multiplicative M) ↔ IsAffineAddMonoid M := by
  constructor
  · intro h
    let _ := h
    have hadd : IsAffineAddMonoid (Additive (Multiplicative M)) := by
      rw [isAffineAddMonoid_iff (Additive (Multiplicative M)), ← Monoid.fg_iff_add_fg]
      exact ⟨inferInstance, inferInstance, inferInstance⟩
    let e : M ≃+ Additive (Multiplicative M) :=
      { toFun := fun x ↦ Additive.ofMul (Multiplicative.ofAdd x)
        invFun := fun x ↦ Multiplicative.toAdd (Additive.toMul x)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact e.isAffineAddMonoid_iff.mpr hadd
  · intro h
    let _ := h
    rw [isAffineMonoid_iff (Multiplicative M), ← AddMonoid.fg_iff_mul_fg]
    exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Every finitely generated additive submonoid of a cancellative torsion-free additive commutative
monoid is an affine additive monoid. -/
theorem AddSubmonoid.FG.isAffineAddMonoid {G : Type*} [AddCancelCommMonoid G] [HasUniqueDiv G]
    {S : AddSubmonoid G} (hS : S.FG) : IsAffineAddMonoid S := by
  rw [isAffineAddMonoid_iff S]
  exact ⟨inferInstance, hS, Function.Injective.hasUniqueDiv S.subtype S.subtype_injective⟩

/-- The additive group `(ℚ, +, 0)` is not finitely generated, hence is not an affine additive
monoid despite being cancellative and torsion-free. -/
theorem not_isAffineAddMonoid_rat : ¬ IsAffineAddMonoid ℚ := by
  intro h
  let _ := h
  obtain ⟨S, hS⟩ := AddMonoid.exists_of_isAddFG ℚ
  let D : ℕ := ∏ s ∈ S, s.den
  have hD_pos : 0 < D := Finset.prod_pos fun s _ ↦ s.den_pos
  have hInt : ∀ q : ℚ, ∃ z : ℤ, (D : ℚ) * q = z := by
    refine AddSubmonoid.dense_induction (S : Set ℚ) hS (fun s hs ↦ ?_) ⟨0, by simp⟩ ?_
    · classical
      have hD_eq : D = (∏ t ∈ S.erase s, t.den) * s.den :=
        (Finset.prod_erase_mul S (fun t : ℚ ↦ t.den) hs).symm
      refine ⟨(∏ t ∈ S.erase s, t.den : ℕ) * s.num, ?_⟩
      rw [hD_eq]
      push_cast
      rw [mul_assoc, mul_comm (s.den : ℚ) s, Rat.mul_den_eq_num]
    · rintro x y ⟨zx, hzx⟩ ⟨zy, hzy⟩
      refine ⟨zx + zy, ?_⟩
      rw [mul_add, hzx, hzy]
      push_cast
      rfl
  obtain ⟨z, hz⟩ := hInt ((1 : ℚ) / (D + 1 : ℕ))
  have hD1_ne : ((D + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D)
  have hz' : (D : ℚ) = (z : ℚ) * (D + 1 : ℕ) := by
    have hmul := congrArg (· * ((D + 1 : ℕ) : ℚ)) hz
    rwa [mul_one_div, div_mul_cancel₀ _ hD1_ne] at hmul
  have hz_int : (D : ℤ) = z * (D + 1 : ℤ) := by exact_mod_cast hz'
  have hD_int : (0 : ℤ) < D := Int.natCast_pos.mpr hD_pos
  rcases le_or_gt z 0 with hz0 | hz1
  · nlinarith
  · have hz_ge : 1 ≤ z := hz1
    nlinarith

/-- The nontrivial finite group `ZMod 2` fails `HasUniqueDiv` because `2 • 1 = 2 • 0`. -/
theorem not_hasUniqueDiv_zmod_two : ¬ HasUniqueDiv (ZMod 2) := by
  intro h
  let _ := h
  have h2 : (2 : ℕ) • (1 : ZMod 2) = (2 : ℕ) • (0 : ZMod 2) := by decide
  exact one_ne_zero (nsmul_right_injective (by decide : (2 : ℕ) ≠ 0) h2)

/-- The cyclic group `ZMod 2` is cancellative and finitely generated, yet not an affine additive
monoid because it has nontrivial `2`-torsion. -/
theorem not_isAffineAddMonoid_zmod_two : ¬ IsAffineAddMonoid (ZMod 2) := by
  intro h
  let _ := h
  exact not_hasUniqueDiv_zmod_two inferInstance

namespace AffineAddMonoid

/-- The two-element idempotent additive commutative monoid `({0, 1}, max, 0)`, which is
nontrivial, finitely generated, and satisfies `HasUniqueDiv`, yet fails cancellativity. -/
inductive MaxBool : Type
  /-- The additive identity element `0`. -/
  | zero : MaxBool
  /-- The absorbing top element `1`. -/
  | top : MaxBool
  deriving DecidableEq

namespace MaxBool

/-- `MaxBool` has two distinct elements `zero` and `top`. -/
instance instNontrivial : Nontrivial MaxBool := ⟨⟨zero, top, nofun⟩⟩

/-- Equivalence between `MaxBool` and `Bool`, witnessing finiteness. -/
def equivBool : MaxBool ≃ Bool where
  toFun
    | zero => false
    | top => true
  invFun
    | false => zero
    | true => top
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- Evaluation of `equivBool` on `zero`. -/
@[simp]
lemma equivBool_zero : equivBool zero = false := rfl

/-- Evaluation of `equivBool` on `top`. -/
@[simp]
lemma equivBool_top : equivBool top = true := rfl

/-- Evaluation of `equivBool.symm` on `false`. -/
@[simp]
lemma equivBool_symm_false : equivBool.symm false = zero := rfl

/-- Evaluation of `equivBool.symm` on `true`. -/
@[simp]
lemma equivBool_symm_true : equivBool.symm true = top := rfl

/-- `MaxBool` is finite. -/
instance instFinite : Finite MaxBool := Finite.of_equiv Bool equivBool.symm

/-- Idempotent `max` addition on `MaxBool` with identity `zero` and absorbing element `top`. -/
instance instAddCommMonoid : AddCommMonoid MaxBool :=
  let addOp : MaxBool → MaxBool → MaxBool
    | zero, x => x
    | top, _ => top
  { zero := zero
    add := addOp
    nsmul := @nsmulRec MaxBool ⟨zero⟩ ⟨addOp⟩
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    zero_add := fun a ↦ by cases a <;> rfl
    add_zero := fun a ↦ by cases a <;> rfl
    add_assoc := fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl
    add_comm := fun a b ↦ by cases a <;> cases b <;> rfl }

private lemma nsmul_eq_self {n : ℕ} (hn : n ≠ 0) (a : MaxBool) : n • a = a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  clear hn
  induction k with
  | zero => exact one_nsmul a
  | succ k ih =>
    rw [succ_nsmul, ih]
    cases a <;> rfl

/-- `MaxBool` satisfies `HasUniqueDiv` because `n • a = a` for every `n ≠ 0`. -/
instance instHasUniqueDiv : HasUniqueDiv MaxBool where
  nsmul_right_injective _ hn a b hab := by
    dsimp only at hab
    rwa [nsmul_eq_self hn, nsmul_eq_self hn] at hab

end MaxBool

/-- `MaxBool` is finitely generated and satisfies `HasUniqueDiv`, but fails `IsCancelAdd`. -/
theorem not_isCancelAdd_maxBool : ¬ IsCancelAdd MaxBool := by
  intro h
  let _ := h
  have heq : MaxBool.top + MaxBool.zero = MaxBool.top + MaxBool.top := rfl
  exact absurd (add_left_cancel heq) nofun

/-- `MaxBool` is not an affine additive monoid because addition is not cancellative. -/
theorem not_isAffineAddMonoid_maxBool : ¬ IsAffineAddMonoid MaxBool := by
  intro h
  let _ := h
  exact not_isCancelAdd_maxBool inferInstance

end AffineAddMonoid

end Permanence

/-! ### Grothendieck Group Freeness, Lattice Embeddings, and Dimension -/

section LatticeCharacterization

namespace Algebra.GrothendieckAddGroup

/-- For a cancellative additive commutative monoid `M`, the Grothendieck group completion
`GrothendieckAddGroup M` has unique division if and only if `M` has unique division. -/
theorem hasUniqueDiv_iff {M : Type*} [AddCancelCommMonoid M] :
    HasUniqueDiv (GrothendieckAddGroup M) ↔ HasUniqueDiv M :=
  ⟨fun h ↦ by
      let _ := h
      exact Function.Injective.hasUniqueDiv of (of_injective (M := M)),
    fun h ↦ by let _ := h; infer_instance⟩

/-- Every element of `GrothendieckAddGroup M` can be written as a formal difference
`of a - of b` of images of elements of `M`. -/
theorem exists_eq_of_sub_of {M : Type*} [AddCommMonoid M] (x : GrothendieckAddGroup M) :
    ∃ a b : M, x = of a - of b := by
  induction x using AddLocalization.induction_on with
  | H p =>
    refine ⟨p.1, p.2.val, ?_⟩
    change AddLocalization.mk p.1 p.2 = AddLocalization.mk p.1 0 - AddLocalization.mk p.2.val 0
    rw [mk_sub_mk]
    simp

/-- The Grothendieck group of a finitely generated additive commutative monoid is a finitely
generated `ℤ`-module. -/
theorem moduleFinite_int (M : Type*) [AddCommMonoid M] [AddMonoid.FG M] :
    Module.Finite ℤ (GrothendieckAddGroup M) :=
  inferInstance

/-- The Grothendieck group of an affine additive monoid is a free `ℤ`-module. -/
theorem moduleFree_int (M : Type*) [AddCancelCommMonoid M] [AddMonoid.FG M] [HasUniqueDiv M] :
    Module.Free ℤ (GrothendieckAddGroup M) :=
  inferInstance

end Algebra.GrothendieckAddGroup

namespace AffineAddMonoid

private lemma lift_of {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (f : M →+ G) (m : M) :
    GrothendieckAddGroup.lift f (GrothendieckAddGroup.of m) = f m :=
  DFunLike.congr_fun ((GrothendieckAddGroup.lift_symm_apply _).symm.trans
    (GrothendieckAddGroup.lift.symm_apply_apply f)) m

private lemma grothendieck_hom_ext {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    {f g : GrothendieckAddGroup M →+ G}
    (h : ∀ m : M, f (GrothendieckAddGroup.of m) = g (GrothendieckAddGroup.of m)) : f = g :=
  GrothendieckAddGroup.lift.symm.injective (AddMonoidHom.ext h)

section DimCongr

variable {M N : Type*} [AddCancelCommMonoid M] [AddCancelCommMonoid N]

private noncomputable def grothendieckCongr (e : M ≃+ N) :
    GrothendieckAddGroup M ≃+ GrothendieckAddGroup N :=
  AddMonoidHom.toAddEquiv
    (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp e.toAddMonoidHom))
    (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp e.symm.toAddMonoidHom))
    (grothendieck_hom_ext fun m ↦ by
      rw [AddMonoidHom.comp_apply, lift_of, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        lift_of, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, e.symm_apply_apply,
        AddMonoidHom.id_apply])
    (grothendieck_hom_ext fun n ↦ by
      rw [AddMonoidHom.comp_apply, lift_of, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        lift_of, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, e.apply_symm_apply,
        AddMonoidHom.id_apply])

/-- Additive equivalences of cancellative additive commutative monoids preserve Grothendieck
dimension. -/
theorem dim_congr (e : M ≃+ N) : dim M = dim N :=
  (grothendieckCongr e).toIntLinearEquiv.finrank_eq

end DimCongr

section DimAPI

variable {M N : Type*} [AddCancelCommMonoid M] [AddMonoid.FG M] [HasUniqueDiv M]
  [AddCancelCommMonoid N] [AddMonoid.FG N] [HasUniqueDiv N]

variable (M) in
/-- Canonical additive equivalence between the Grothendieck group of an affine additive monoid `M`
and the integer lattice `Fin (dim M) → ℤ`. -/
noncomputable def grothendieckAddEquivPiInt :
    GrothendieckAddGroup M ≃+ (Fin (dim M) → ℤ) :=
  (Module.finBasis ℤ (GrothendieckAddGroup M)).equivFun.toAddEquiv

/-- Definitional unfolding of `grothendieckAddEquivPiInt`. -/
lemma grothendieckAddEquivPiInt_def :
    grothendieckAddEquivPiInt M =
      (Module.finBasis ℤ (GrothendieckAddGroup M)).equivFun.toAddEquiv :=
  rfl

variable (M) in
/-- Canonical injective additive homomorphism from an affine additive monoid `M` into the integer
lattice `Fin (dim M) → ℤ`. -/
noncomputable def piIntEmbedding : M →+ (Fin (dim M) → ℤ) :=
  (grothendieckAddEquivPiInt M).toAddMonoidHom.comp GrothendieckAddGroup.of

/-- Definitional unfolding of `piIntEmbedding`. -/
lemma piIntEmbedding_def :
    piIntEmbedding M =
      (grothendieckAddEquivPiInt M).toAddMonoidHom.comp GrothendieckAddGroup.of :=
  rfl

/-- Evaluation of `piIntEmbedding` on an element of `M`. -/
@[simp, grind =]
lemma piIntEmbedding_apply (m : M) :
    piIntEmbedding M m = grothendieckAddEquivPiInt M (GrothendieckAddGroup.of m) :=
  rfl

/-- The lattice embedding `piIntEmbedding M : M →+ (Fin (dim M) → ℤ)` is injective. -/
theorem piIntEmbedding_injective : Injective (piIntEmbedding M) :=
  (grothendieckAddEquivPiInt M).injective.comp GrothendieckAddGroup.of_injective

/-- The image of `piIntEmbedding M` inside `Fin (dim M) → ℤ` is a finitely generated additive
submonoid. -/
theorem fg_mrange_piIntEmbedding : (AddMonoidHom.mrange (piIntEmbedding M)).FG :=
  inferInstance

/-- Minimality of Grothendieck dimension: an affine additive monoid `M` embeds into `Fin n → ℤ`
if and only if `dim M ≤ n`. -/
theorem exists_injective_piInt_iff_dim_le (n : ℕ) :
    (∃ f : M →+ (Fin n → ℤ), Injective f) ↔ dim M ≤ n := by
  constructor
  · rintro ⟨f, hf⟩
    let φ : GrothendieckAddGroup M →+ (Fin n → ℤ) := GrothendieckAddGroup.lift f
    have hφ_inj : Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of x
      have hab : f a = f b := by
        have hsub : φ (GrothendieckAddGroup.of a) - φ (GrothendieckAddGroup.of b) = 0 := by
          rwa [← map_sub]
        rw [lift_of, lift_of] at hsub
        exact sub_eq_zero.mp hsub
      rw [hf hab, sub_self]
    have hle :=
      (finrank_le_iff_exists_linearMap (R := ℤ) (M := GrothendieckAddGroup M)
        (M' := Fin n → ℤ)).mpr ⟨φ.toIntLinearMap, hφ_inj⟩
    simpa only [Module.finrank_fin_fun] using hle
  · intro h
    let extHom : (Fin (dim M) → ℤ) →+ (Fin n → ℤ) :=
      { toFun := fun v j ↦ if hj : j.val < dim M then v ⟨j.val, hj⟩ else 0
        map_zero' := by ext j; simp
        map_add' := fun u v ↦ by
          ext j
          dsimp only [Pi.add_apply]
          split_ifs <;> simp }
    have hext_inj : Injective extHom := by
      intro u v huv
      ext ⟨i, hi⟩
      have hi' := congrFun huv ⟨i, lt_of_lt_of_le hi h⟩
      simpa [extHom, hi] using hi'
    exact ⟨extHom.comp (piIntEmbedding M), hext_inj.comp piIntEmbedding_injective⟩

/-- An affine additive monoid has dimension `0` if and only if it is a subsingleton. -/
theorem dim_eq_zero_iff_subsingleton : dim M = 0 ↔ Subsingleton M := by
  rw [Module.finrank_zero_iff]
  refine ⟨fun _ ↦ GrothendieckAddGroup.of_injective.subsingleton, fun h ↦ ?_⟩
  let _ := h
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of x
  obtain ⟨c, d, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of y
  rw [Subsingleton.elim a b, Subsingleton.elim c d, sub_self, sub_self]

private noncomputable def grothendieckProdEquiv :
    GrothendieckAddGroup (M × N) ≃+ GrothendieckAddGroup M × GrothendieckAddGroup N :=
  AddMonoidHom.toAddEquiv
    ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp (AddMonoidHom.fst M N))).prod
      (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp (AddMonoidHom.snd M N))))
    ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp (AddMonoidHom.inl M N))).coprod
      (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp (AddMonoidHom.inr M N))))
    (grothendieck_hom_ext fun ⟨m, n⟩ ↦ by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.prod_apply, lift_of, lift_of,
        AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_fst,
        AddMonoidHom.coe_snd, AddMonoidHom.coprod_apply, lift_of, lift_of,
        AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply,
        AddMonoidHom.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add,
        AddMonoidHom.id_apply])
    (AddMonoidHom.ext fun ⟨x, y⟩ ↦ by
      obtain ⟨m₁, m₂, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of x
      obtain ⟨n₁, n₂, rfl⟩ := GrothendieckAddGroup.exists_eq_of_sub_of y
      rw [AddMonoidHom.comp_apply, AddMonoidHom.coprod_apply, map_sub, map_sub, lift_of, lift_of,
        lift_of, lift_of, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply,
        AddMonoidHom.inl_apply, AddMonoidHom.inr_apply, AddMonoidHom.inr_apply,
        AddMonoidHom.prod_apply, map_add, map_add, map_sub, map_sub, map_sub, map_sub,
        lift_of, lift_of, lift_of, lift_of, lift_of, lift_of, lift_of, lift_of]
      simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_mk, AddHom.toFun_eq_coe, ZeroHom.coe_mk,
        AddMonoidHom.coe_fst, comp_apply, map_zero, sub_self, add_zero, AddMonoidHom.coe_snd,
        zero_add, AddSubmonoid.LocalizationMap.toAddMonoidHom_apply, AddMonoidHom.id_apply,
        Prod.mk.injEq]
      exact ⟨rfl, rfl⟩)

/-- Grothendieck dimension is additive over binary products of affine additive monoids. -/
theorem dim_prod : dim (M × N) = dim M + dim N :=
  (grothendieckProdEquiv (M := M) (N := N)).toIntLinearEquiv.finrank_eq.trans
    (Module.finrank_prod (R := ℤ) (M := GrothendieckAddGroup M) (M' := GrothendieckAddGroup N))

end DimAPI

/-- The Grothendieck dimension of `ℤ` is `1`. -/
theorem dim_int : dim ℤ = 1 := by
  have e : GrothendieckAddGroup ℤ ≃+ ℤ :=
    AddMonoidHom.toAddEquiv (GrothendieckAddGroup.lift (AddMonoidHom.id ℤ)) GrothendieckAddGroup.of
      (grothendieck_hom_ext fun z ↦ by
        rw [AddMonoidHom.comp_apply, lift_of, AddMonoidHom.id_apply, AddMonoidHom.id_apply])
      (AddMonoidHom.ext fun z ↦ by
        rw [AddMonoidHom.comp_apply, lift_of, AddMonoidHom.id_apply])
  exact e.toIntLinearEquiv.finrank_eq.trans (Module.finrank_self ℤ)

/-- The Grothendieck dimension of `ℕ` is `1`. -/
theorem dim_nat : dim ℕ = 1 := by
  have e : GrothendieckAddGroup ℕ ≃+ ℤ :=
    AddMonoidHom.toAddEquiv (GrothendieckAddGroup.lift (Nat.castAddMonoidHom ℤ))
      (zmultiplesHom (GrothendieckAddGroup ℕ) (GrothendieckAddGroup.of 1))
      (grothendieck_hom_ext fun k ↦ by
        rw [AddMonoidHom.comp_apply, lift_of, Nat.coe_castAddMonoidHom, zmultiplesHom_apply,
          natCast_zsmul, ← map_nsmul, smul_eq_mul, mul_one, AddMonoidHom.id_apply])
      (AddMonoidHom.ext fun z ↦ by
        rw [AddMonoidHom.comp_apply, zmultiplesHom_apply, map_zsmul, lift_of,
          Nat.coe_castAddMonoidHom, Nat.cast_one, smul_eq_mul, mul_one, AddMonoidHom.id_apply])
  exact e.toIntLinearEquiv.finrank_eq.trans (Module.finrank_self ℤ)

private def piFinSuccAddEquiv (A : Type*) [AddCommMonoid A] (d : ℕ) :
    (Fin (d + 1) → A) ≃+ A × (Fin d → A) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by ext <;> simp
  map_add' _ _ := rfl

/-- The Grothendieck dimension of `Fin d → ℕ` is `d`. -/
theorem dim_pi_nat (d : ℕ) : dim (Fin d → ℕ) = d := by
  induction d with
  | zero => exact dim_eq_zero_iff_subsingleton.mpr inferInstance
  | succ d ih =>
    rw [dim_congr (piFinSuccAddEquiv ℕ d), dim_prod, dim_nat, ih, Nat.add_comm]

/-- The Grothendieck dimension of `Fin d → ℤ` is `d`. -/
theorem dim_pi_int (d : ℕ) : dim (Fin d → ℤ) = d := by
  induction d with
  | zero => exact dim_eq_zero_iff_subsingleton.mpr inferInstance
  | succ d ih =>
    rw [dim_congr (piFinSuccAddEquiv ℤ d), dim_prod, dim_int, ih, Nat.add_comm]

end AffineAddMonoid

/-- Lattice characterization of affine additive monoids: an additive commutative monoid `M` is an
affine additive monoid if and only if it embeds into `Fin n → ℤ` for some `n : ℕ` with finitely
generated image. -/
theorem isAffineAddMonoid_iff_exists_injective_fg_piInt {M : Type*} [AddCommMonoid M] :
    IsAffineAddMonoid M ↔
      ∃ (n : ℕ) (f : M →+ (Fin n → ℤ)), Injective f ∧ (AddMonoidHom.mrange f).FG := by
  constructor
  · intro h
    let _ := h
    let _ : AddCancelCommMonoid M :=
      { ‹AddCommMonoid M› with add_left_cancel := fun _ _ _ ↦ add_left_cancel }
    exact ⟨AffineAddMonoid.dim M, AffineAddMonoid.piIntEmbedding M,
      AffineAddMonoid.piIntEmbedding_injective, AffineAddMonoid.fg_mrange_piIntEmbedding⟩
  · rintro ⟨n, f, hf, hfg⟩
    have hRange : IsAffineAddMonoid (AddMonoidHom.mrange f) := hfg.isAffineAddMonoid
    let e : M ≃+ AddMonoidHom.mrange f :=
      AddEquiv.ofBijective f.mrangeRestrict
        ⟨fun a b hab ↦ hf (congrArg Subtype.val hab), f.mrangeRestrict_surjective⟩
    exact (e.isAffineAddMonoid_iff).mpr hRange

end LatticeCharacterization

/-! ### Unit Submonoid, Unit Congruence, and Reduced Unit Quotient -/

section UnitQuotient

namespace AddMonoid

/-- The additive submonoid `{x : M | IsAddUnit x}` of invertible elements of an additive
commutative monoid `M`. -/
def unitAddSubmonoid (M : Type*) [AddCommMonoid M] : AddSubmonoid M where
  carrier := {x : M | IsAddUnit x}
  zero_mem' := isAddUnit_zero
  add_mem' hx hy := hx.add hy

/-- Definitional unfolding of `unitAddSubmonoid`. -/
lemma unitAddSubmonoid_def (M : Type*) [AddCommMonoid M] :
    unitAddSubmonoid M =
      { carrier := {x : M | IsAddUnit x}
        zero_mem' := isAddUnit_zero
        add_mem' := fun hx hy ↦ hx.add hy } :=
  rfl

/-- Membership in `unitAddSubmonoid M` is equivalent to `IsAddUnit`. -/
@[simp, grind =]
lemma mem_unitAddSubmonoid_iff {M : Type*} [AddCommMonoid M] {x : M} :
    x ∈ unitAddSubmonoid M ↔ IsAddUnit x :=
  Iff.rfl

end AddMonoid

namespace AddCommMonoid

section General

variable (M : Type*) [AddCommMonoid M]

/-- The additive unit congruence on an additive commutative monoid `M`, relating `a` and `b`
whenever `a + u = b` for some additive unit `u : AddUnits M`. -/
def unitAddCon : AddCon M where
  r a b := ∃ u : AddUnits M, a + (u : M) = b
  iseqv :=
    { refl := fun a ↦ ⟨0, add_zero a⟩
      symm := fun ⟨u, hu⟩ ↦ ⟨-u, by rw [← hu, add_assoc, AddUnits.add_neg, add_zero]⟩
      trans := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, by rw [← hv, ← hu, AddUnits.val_add, add_assoc]⟩ }
  add' := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, by rw [← hu, ← hv, AddUnits.val_add]; ac_rfl⟩

/-- Definitional unfolding of `unitAddCon`. -/
lemma unitAddCon_def :
    unitAddCon M =
      { r := fun a b ↦ ∃ u : AddUnits M, a + (u : M) = b
        iseqv :=
          { refl := fun a ↦ ⟨0, add_zero a⟩
            symm := fun ⟨u, hu⟩ ↦ ⟨-u, by rw [← hu, add_assoc, AddUnits.add_neg, add_zero]⟩
            trans := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦
              ⟨u + v, by rw [← hv, ← hu, AddUnits.val_add, add_assoc]⟩ }
        add' := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦
          ⟨u + v, by rw [← hu, ← hv, AddUnits.val_add]; ac_rfl⟩ } :=
  rfl

variable {M} in
/-- Two elements are related by `unitAddCon M` if and only if they differ by an additive unit. -/
@[grind =]
lemma unitAddCon_rel {a b : M} :
    unitAddCon M a b ↔ ∃ u : AddUnits M, a + (u : M) = b :=
  Iff.rfl

variable {M} in
/-- Relation under `unitAddCon M` expressed via `AddMonoid.unitAddSubmonoid M`. -/
lemma unitAddCon_rel_iff_mem_unitAddSubmonoid {a b : M} :
    unitAddCon M a b ↔ ∃ u ∈ AddMonoid.unitAddSubmonoid M, a + u = b :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u, u.isAddUnit, hu⟩, fun ⟨_, hu, hab⟩ ↦ ⟨hu.addUnit, hab⟩⟩

/-- The reduced (unit-free) quotient monoid `M / ≡_{M^×}` of an additive commutative monoid `M` by
its additive unit congruence `unitAddCon M`. -/
def ReducedAddMonoid : Type _ :=
  (unitAddCon M).Quotient

/-- Additive commutative monoid structure on `ReducedAddMonoid M`. -/
instance instAddCommMonoidReducedAddMonoid : AddCommMonoid (ReducedAddMonoid M) :=
  inferInstanceAs (AddCommMonoid (unitAddCon M).Quotient)

variable {M}

/-- Canonical surjective additive homomorphism `M →+ ReducedAddMonoid M` onto the reduced unit
quotient. -/
def toReduced : M →+ ReducedAddMonoid M :=
  (unitAddCon M).mk'

/-- Definitional unfolding of `toReduced`. -/
lemma toReduced_def : (toReduced : M →+ ReducedAddMonoid M) = (unitAddCon M).mk' :=
  rfl

/-- The quotient projection `toReduced : M →+ ReducedAddMonoid M` is surjective. -/
theorem toReduced_surjective : Surjective (toReduced (M := M)) :=
  AddCon.mk'_surjective

/-- Quotient induction principle for `ReducedAddMonoid M`. -/
@[elab_as_elim]
theorem ReducedAddMonoid.induction_on {C : ReducedAddMonoid M → Prop} (x : ReducedAddMonoid M)
    (h : ∀ a : M, C (toReduced a)) : C x :=
  AddCon.induction_on x h

/-- Equality in `ReducedAddMonoid M` holds if and only if the representatives differ by a unit. -/
@[grind =]
theorem toReduced_eq_iff {a b : M} :
    toReduced a = toReduced b ↔ ∃ u : AddUnits M, a + (u : M) = b :=
  (AddCon.eq (unitAddCon M)).trans unitAddCon_rel

/-- An element maps to `0` in `ReducedAddMonoid M` if and only if it is an additive unit. -/
@[simp, grind =]
theorem toReduced_eq_zero_iff {a : M} : toReduced a = 0 ↔ IsAddUnit a := by
  rw [← map_zero toReduced, toReduced_eq_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨⟨a, (u : M), hu, add_comm a (u : M) ▸ hu⟩, rfl⟩,
    fun ha ↦ ⟨-ha.addUnit, by simp⟩⟩

/-- Finite generation passes to the reduced unit quotient `ReducedAddMonoid M`. -/
instance instAddMonoidFGReducedAddMonoid [AddMonoid.FG M] : AddMonoid.FG (ReducedAddMonoid M) :=
  AddMonoid.fg_of_surjective toReduced toReduced_surjective

/-- Cancellativity passes to the reduced unit quotient `ReducedAddMonoid M`. -/
instance instIsCancelAddReducedAddMonoid [IsCancelAdd M] : IsCancelAdd (ReducedAddMonoid M) := by
  have hLeft : ∀ x y z : ReducedAddMonoid M, x + y = x + z → y = z := by
    intro x y z hxyz
    obtain ⟨c, rfl⟩ := toReduced_surjective x
    obtain ⟨a, rfl⟩ := toReduced_surjective y
    obtain ⟨b, rfl⟩ := toReduced_surjective z
    rw [← map_add, ← map_add, toReduced_eq_iff] at hxyz
    obtain ⟨u, hu⟩ := hxyz
    exact toReduced_eq_iff.mpr ⟨u, add_left_cancel (a := c) ((add_assoc c a (u : M)).symm.trans hu)⟩
  exact { add_left_cancel := hLeft
          add_right_cancel := fun x y z h ↦
            hLeft x y z (by dsimp only at h; rw [add_comm x y, add_comm x z]; exact h) }

/-- The reduced unit quotient `ReducedAddMonoid M` is pointed: its group of additive units is a
subsingleton. -/
instance instSubsingletonAddUnitsReducedAddMonoid :
    Subsingleton (AddUnits (ReducedAddMonoid M)) := by
  refine ⟨fun u₁ u₂ ↦ ?_⟩
  have hu : ∀ u : AddUnits (ReducedAddMonoid M), (u : ReducedAddMonoid M) = 0 := by
    intro u
    obtain ⟨a, ha⟩ := toReduced_surjective (u : ReducedAddMonoid M)
    obtain ⟨b, hb⟩ :=
      toReduced_surjective ((-u : AddUnits (ReducedAddMonoid M)) : ReducedAddMonoid M)
    have hab0 : toReduced (a + b) = 0 := by
      rw [map_add, ha, hb, AddUnits.add_neg]
    obtain ⟨w, hw⟩ := toReduced_eq_zero_iff.mp hab0
    have h0 : a + (b + (-w : AddUnits M)) = 0 := by
      rw [← add_assoc, ← hw, AddUnits.add_neg]
    have hunit : IsAddUnit a :=
      ⟨⟨a, b + (-w : AddUnits M), h0, add_comm a (b + (-w : AddUnits M)) ▸ h0⟩, rfl⟩
    rw [← ha, toReduced_eq_zero_iff]
    exact hunit
  exact AddUnits.ext ((hu u₁).trans (hu u₂).symm)

/-- Criterion for torsion-freeness (`HasUniqueDiv`) of the reduced unit quotient
`ReducedAddMonoid M` in terms of saturation of unit congruence under positive multiples. -/
theorem hasUniqueDiv_reducedAddMonoid_iff :
    HasUniqueDiv (ReducedAddMonoid M) ↔
      ∀ (a b : M) (k : ℕ), 0 < k →
        (∃ u : AddUnits M, k • a + (u : M) = k • b) →
          ∃ v : AddUnits M, a + (v : M) = b := by
  rw [hasUniqueDiv_iff]
  constructor
  · intro h a b k hk hab
    have hrel : k • toReduced a = k • toReduced b := by
      rw [← map_nsmul, ← map_nsmul, toReduced_eq_iff]
      exact hab
    exact toReduced_eq_iff.mp (h hk.ne' hrel)
  · intro h k hk x y hxy
    dsimp only at hxy
    obtain ⟨a, rfl⟩ := toReduced_surjective x
    obtain ⟨b, rfl⟩ := toReduced_surjective y
    rw [← map_nsmul, ← map_nsmul, toReduced_eq_iff] at hxy
    exact toReduced_eq_iff.mpr (h a b k (Nat.pos_of_ne_zero hk) hxy)

end General

end AddCommMonoid

namespace AffineAddMonoid

/-- The two-dimensional affine additive submonoid of `ℤ × ℤ` generated by
`{(2, 0), (-2, 0), (0, 1), (1, 1)}`, whose reduced unit quotient has nontrivial `2`-torsion. -/
def torsionQuotientSubmonoid : AddSubmonoid (ℤ × ℤ) :=
  AddSubmonoid.closure {(2, 0), (-2, 0), (0, 1), (1, 1)}

/-- Definitional unfolding of `torsionQuotientSubmonoid`. -/
lemma torsionQuotientSubmonoid_def :
    torsionQuotientSubmonoid = AddSubmonoid.closure {(2, 0), (-2, 0), (0, 1), (1, 1)} :=
  rfl

/-- `torsionQuotientSubmonoid` is finitely generated as an additive submonoid of `ℤ × ℤ`. -/
theorem fg_torsionQuotientSubmonoid : torsionQuotientSubmonoid.FG :=
  AddSubmonoid.isAddFG_iff.mpr
    ⟨{(2, 0), (-2, 0), (0, 1), (1, 1)}, by simp [torsionQuotientSubmonoid]⟩

/-- Cancellative additive commutative monoid structure on `torsionQuotientSubmonoid`. -/
scoped instance instAddCancelCommMonoidTorsionQuotientSubmonoid :
    AddCancelCommMonoid torsionQuotientSubmonoid :=
  { torsionQuotientSubmonoid.toAddCommMonoid with
    add_left_cancel := fun _ _ _ ↦ add_left_cancel }

/-- Finite generation instance on `torsionQuotientSubmonoid`. -/
scoped instance instAddMonoidFGTorsionQuotientSubmonoid :
    AddMonoid.FG torsionQuotientSubmonoid :=
  fg_torsionQuotientSubmonoid

/-- Torsion-freeness (`HasUniqueDiv`) instance on `torsionQuotientSubmonoid`. -/
scoped instance instHasUniqueDivTorsionQuotientSubmonoid :
    HasUniqueDiv torsionQuotientSubmonoid :=
  Function.Injective.hasUniqueDiv torsionQuotientSubmonoid.subtype
    torsionQuotientSubmonoid.subtype_injective

/-- `torsionQuotientSubmonoid` is an affine additive monoid. -/
theorem isAffineAddMonoid_torsionQuotientSubmonoid :
    IsAffineAddMonoid torsionQuotientSubmonoid :=
  fg_torsionQuotientSubmonoid.isAffineAddMonoid

private lemma snd_nonneg_and_even_of_mem_torsionQuotientSubmonoid {p : ℤ × ℤ}
    (hp : p ∈ torsionQuotientSubmonoid) : 0 ≤ p.2 ∧ (p.2 = 0 → 2 ∣ p.1) := by
  refine AddSubmonoid.closure_induction
    (fun x hx ↦ ?_) ⟨le_rfl, fun _ ↦ dvd_zero 2⟩ (fun x y _ _ hx hy ↦ ?_) hp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, fun _ ↦ dvd_refl 2⟩
    · exact ⟨le_rfl, fun _ ↦ ⟨-1, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
  · refine ⟨add_nonneg hx.1 hy.1, fun h0 ↦ ?_⟩
    rw [Prod.snd_add] at h0
    have hx0 : x.2 = 0 := by linarith [hx.1, hy.1]
    have hy0 : y.2 = 0 := by linarith [hx.1, hy.1]
    rw [Prod.fst_add]
    exact dvd_add (hx.2 hx0) (hy.2 hy0)

private lemma two_mul_zero_mem_torsionQuotientSubmonoid (k : ℤ) :
    (2 * k, (0 : ℤ)) ∈ torsionQuotientSubmonoid := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · have hmem : ((2 : ℤ), (0 : ℤ)) ∈ torsionQuotientSubmonoid :=
      AddSubmonoid.subset_closure (by simp)
    simpa [Prod.smul_mk, smul_eq_mul, mul_comm] using nsmul_mem hmem n
  · have hmem : ((-2 : ℤ), (0 : ℤ)) ∈ torsionQuotientSubmonoid :=
      AddSubmonoid.subset_closure (by simp)
    simpa [Prod.smul_mk, smul_eq_mul, mul_comm, mul_neg] using nsmul_mem hmem n

/-- An element `(x, y)` of `torsionQuotientSubmonoid` is an additive unit in
`torsionQuotientSubmonoid` if and only if `y = 0` and `2 ∣ x`. -/
theorem isAddUnit_torsionQuotientSubmonoid_iff (p : torsionQuotientSubmonoid) :
    IsAddUnit p ↔ (p : ℤ × ℤ).2 = 0 ∧ 2 ∣ (p : ℤ × ℤ).1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hp :=
      snd_nonneg_and_even_of_mem_torsionQuotientSubmonoid (u : torsionQuotientSubmonoid).property
    have hq := snd_nonneg_and_even_of_mem_torsionQuotientSubmonoid
      ((-u : AddUnits torsionQuotientSubmonoid) : torsionQuotientSubmonoid).property
    have hsum : ((u : torsionQuotientSubmonoid) : ℤ × ℤ).2 +
        (((-u : AddUnits torsionQuotientSubmonoid) : torsionQuotientSubmonoid) : ℤ × ℤ).2 = 0 :=
      congrArg Prod.snd (congrArg Subtype.val u.add_neg)
    have hy0 : ((u : torsionQuotientSubmonoid) : ℤ × ℤ).2 = 0 := by linarith [hp.1, hq.1]
    exact ⟨hy0, hp.2 hy0⟩
  · rintro ⟨hy0, k, hxk⟩
    have hneg : -(p : ℤ × ℤ) ∈ torsionQuotientSubmonoid := by
      have heq : -(p : ℤ × ℤ) = (2 * (-k), 0) := by
        ext
        · simp [hxk]
        · simp [hy0]
      rw [heq]
      exact two_mul_zero_mem_torsionQuotientSubmonoid (-k)
    exact ⟨⟨p, ⟨-(p : ℤ × ℤ), hneg⟩, Subtype.ext (add_neg_cancel _),
      Subtype.ext (neg_add_cancel _)⟩, rfl⟩

/-- `torsionQuotientSubmonoid` has Grothendieck dimension `2`. -/
theorem dim_torsionQuotientSubmonoid : dim torsionQuotientSubmonoid = 2 := by
  let e20 : torsionQuotientSubmonoid := ⟨(2, 0), AddSubmonoid.subset_closure (by simp)⟩
  let em20 : torsionQuotientSubmonoid := ⟨(-2, 0), AddSubmonoid.subset_closure (by simp)⟩
  let e01 : torsionQuotientSubmonoid := ⟨(0, 1), AddSubmonoid.subset_closure (by simp)⟩
  let e11 : torsionQuotientSubmonoid := ⟨(1, 1), AddSubmonoid.subset_closure (by simp)⟩
  let Φ : GrothendieckAddGroup torsionQuotientSubmonoid →+ ℤ × ℤ :=
    GrothendieckAddGroup.lift torsionQuotientSubmonoid.subtype
  let Ψ : ℤ × ℤ →+ GrothendieckAddGroup torsionQuotientSubmonoid :=
    (zmultiplesHom _ (GrothendieckAddGroup.of e11 - GrothendieckAddGroup.of e01)).coprod
      (zmultiplesHom _ (GrothendieckAddGroup.of e01))
  have hΨ_sub : ∀ p : torsionQuotientSubmonoid,
      Ψ (p : ℤ × ℤ) = GrothendieckAddGroup.of p := by
    intro ⟨p, hp⟩
    refine AddSubmonoid.closure_induction
      (motive := fun (x : ℤ × ℤ) (hx : x ∈ torsionQuotientSubmonoid) ↦
        Ψ x = GrothendieckAddGroup.of ⟨x, hx⟩)
      (fun x hx ↦ ?_) ?_
      (fun x y hx hy ihx ihy ↦ by
        rw [map_add, ihx, ihy, ← map_add]; rfl) hp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have hrel : (2 : ℕ) • e11 = e20 + (2 : ℕ) • e01 := Subtype.ext (by decide)
        have hof := congrArg GrothendieckAddGroup.of hrel
        rw [map_nsmul, map_add, map_nsmul] at hof
        simp only [Ψ, AddMonoidHom.coprod_apply, zmultiplesHom_apply, zero_smul, add_zero]
        change (2 : ℕ) • (GrothendieckAddGroup.of e11 - GrothendieckAddGroup.of e01) =
          GrothendieckAddGroup.of e20
        rw [smul_sub, sub_eq_iff_eq_add]
        exact hof
      · have hrel : em20 + (2 : ℕ) • e11 = (2 : ℕ) • e01 := Subtype.ext (by decide)
        have hof := congrArg GrothendieckAddGroup.of hrel
        rw [map_add, map_nsmul, map_nsmul] at hof
        simp only [Ψ, AddMonoidHom.coprod_apply, zmultiplesHom_apply, zero_smul, add_zero]
        change -((2 : ℕ) • (GrothendieckAddGroup.of e11 - GrothendieckAddGroup.of e01)) =
          GrothendieckAddGroup.of em20
        rw [smul_sub, neg_sub, sub_eq_iff_eq_add]
        exact hof.symm
      · simp [Ψ, e01]
      · simp [Ψ, e11]
    · have h0 : (⟨(0 : ℤ × ℤ), AddSubmonoid.zero_mem _⟩ : torsionQuotientSubmonoid) = 0 := rfl
      rw [h0, map_zero, map_zero]
  have e : GrothendieckAddGroup torsionQuotientSubmonoid ≃+ ℤ × ℤ :=
    AddMonoidHom.toAddEquiv Φ Ψ
      (grothendieck_hom_ext fun p ↦ by
        rw [AddMonoidHom.comp_apply, show Φ (GrothendieckAddGroup.of p) = (p : ℤ × ℤ) from
          lift_of torsionQuotientSubmonoid.subtype p, hΨ_sub, AddMonoidHom.id_apply])
      (AddMonoidHom.ext fun ⟨x, y⟩ ↦ by
        have he11 : Φ (GrothendieckAddGroup.of e11) = (1, 1) :=
          lift_of torsionQuotientSubmonoid.subtype e11
        have he01 : Φ (GrothendieckAddGroup.of e01) = (0, 1) :=
          lift_of torsionQuotientSubmonoid.subtype e01
        rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
        simp only [Ψ, AddMonoidHom.coprod_apply, zmultiplesHom_apply, map_add, map_zsmul, map_sub,
          he11, he01]
        ext <;> simp)
  exact e.toIntLinearEquiv.finrank_eq.trans
    ((Module.finrank_prod (R := ℤ) (M := ℤ) (M' := ℤ)).trans (by rw [Module.finrank_self]))

/-- The reduced unit quotient of `torsionQuotientSubmonoid` is nontrivial. -/
scoped instance instNontrivialReducedTorsionQuotientSubmonoid :
    Nontrivial (AddCommMonoid.ReducedAddMonoid torsionQuotientSubmonoid) := by
  let a : torsionQuotientSubmonoid := ⟨(0, 1), AddSubmonoid.subset_closure (by simp)⟩
  refine ⟨⟨AddCommMonoid.toReduced a, 0, ?_⟩⟩
  rw [Ne, AddCommMonoid.toReduced_eq_zero_iff, isAddUnit_torsionQuotientSubmonoid_iff]
  decide

/-- The reduced unit quotient of `torsionQuotientSubmonoid` fails `HasUniqueDiv` (`2`-torsion
between the classes of `(0, 1)` and `(1, 1)`). -/
theorem not_hasUniqueDiv_reduced_torsionQuotientSubmonoid :
    ¬ HasUniqueDiv (AddCommMonoid.ReducedAddMonoid torsionQuotientSubmonoid) := by
  rw [AddCommMonoid.hasUniqueDiv_reducedAddMonoid_iff]
  push Not
  let a : torsionQuotientSubmonoid := ⟨(0, 1), AddSubmonoid.subset_closure (by simp)⟩
  let b : torsionQuotientSubmonoid := ⟨(1, 1), AddSubmonoid.subset_closure (by simp)⟩
  let u20 : AddUnits torsionQuotientSubmonoid :=
    ⟨⟨(2, 0), AddSubmonoid.subset_closure (by simp)⟩,
      ⟨(-2, 0), AddSubmonoid.subset_closure (by simp)⟩,
      Subtype.ext (by decide), Subtype.ext (by decide)⟩
  refine ⟨a, b, 2, by decide, ⟨u20, Subtype.ext (by decide)⟩, ?_⟩
  intro v hv
  have hv_unit : IsAddUnit (v : torsionQuotientSubmonoid) := v.isAddUnit
  rw [isAddUnit_torsionQuotientSubmonoid_iff] at hv_unit
  have hv1 : ((v : torsionQuotientSubmonoid) : ℤ × ℤ).1 = 1 := by
    have hfst := congrArg (fun x : torsionQuotientSubmonoid ↦ (x : ℤ × ℤ).1) hv
    dsimp only [a, b] at hfst
    change (0 : ℤ) + ((v : torsionQuotientSubmonoid) : ℤ × ℤ).1 = 1 at hfst
    linarith
  obtain ⟨k, hk⟩ := hv_unit.2
  omega

/-- The reduced unit quotient of an affine additive monoid need not be an affine additive monoid:
`ReducedAddMonoid torsionQuotientSubmonoid` is finitely generated and cancellative, but not
torsion-free. -/
theorem not_isAffineAddMonoid_reduced_torsionQuotientSubmonoid :
    ¬ IsAffineAddMonoid (AddCommMonoid.ReducedAddMonoid torsionQuotientSubmonoid) := by
  intro h
  let _ := h
  exact not_hasUniqueDiv_reduced_torsionQuotientSubmonoid inferInstance

end AffineAddMonoid

end UnitQuotient

