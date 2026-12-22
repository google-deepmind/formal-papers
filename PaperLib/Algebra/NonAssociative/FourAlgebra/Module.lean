module

public import PaperLib.Algebra.NonAssociative.FourAlgebra.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.Rat.Cast.Defs

/-!
# Modules, Representations, Eilenberg Trivial Extensions, and Semidirect Groups for $4$-Algebras

Eilenberg module and representation theory for commutative `4`-algebras `(a²)² = 0`:
- `IsModule` and `IsRepresentation` predicates and their equivalence,
- the regular module criterion under `IsUnit (c ^ 3 - c)` (and `Invertible (3 : R)`) together with
  its failure on the `5`-dimensional `ZMod 3` Guzzo–Benh counterexample,
- Eilenberg's split null extension `TrivialExt act` with its split exact sequence
  `0 → AbelianAlg V → TrivialExt act → A → 0` and characterization
  `IsFourAlgebra (TrivialExt act) ↔ IsModule act` when `2` is invertible,
- the linear semidirect product group `LinearSemidirectGroup R A V` modeling
  `Hom_R(A, V) ⋊ GL_R(A)` and its explicit group isomorphism `equivSemidirectProduct` with
  Mathlib's `SemidirectProduct`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `FourAlgebra.IsModule`, `FourAlgebra.isModule_def`, `FourAlgebra.isModule_iff`,
  `FourAlgebra.IsRepresentation`, `FourAlgebra.isRepresentation_def`,
  `FourAlgebra.isRepresentation_iff`, `FourAlgebra.isModule_iff_isRepresentation`,
  `FourAlgebra.IsModule.regular_of_isUnit_cube_sub`, `FourAlgebra.IsModule.regular`,
  `FourAlgebra.not_isModule_char3GuzzoCounterexample`, `FourAlgebra.exists_nontrivial_isModule_rat`
- `FourAlgebra.TrivialExt`, `FourAlgebra.TrivialExt.inl`, `FourAlgebra.TrivialExt.inr`,
  `FourAlgebra.TrivialExt.sndHom`, `FourAlgebra.TrivialExt.exact_seq`,
  `FourAlgebra.IsModule.isFourAlgebra_trivialExt`, `FourAlgebra.isFourAlgebra_trivialExt_iff`
- `FourAlgebra.LinearSemidirectGroup`, `FourAlgebra.precompInvMulAut`,
  `FourAlgebra.LinearSemidirectGroup.equivSemidirectProduct`,
  `FourAlgebra.LinearSemidirectGroup.exists_not_comm_rat`

## References

* G. Militaru, *Crossed products of 4-algebras. Applications*, arXiv:2204.09474 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace FourAlgebra

/-! ### 1. Modules and representations over `4`-algebras -/

section ModulesAndReps

variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommMonoid V] [Module R V] [SMulCommClass R R V]

/-- An `R`-bilinear action `act : A →ₗ[R] V →ₗ[R] V` makes `V` a module over a `4`-algebra `A`
(in the sense of Eilenberg) when `act (a * a) (act a x) = 0` for all `a : A` and `x : V`. -/
def IsModule (act : A →ₗ[R] V →ₗ[R] V) : Prop :=
  ∀ (a : A) (x : V), act (a * a) (act a x) = 0

/-- Definitional unfolding of `IsModule`. -/
theorem isModule_def (act : A →ₗ[R] V →ₗ[R] V) :
    IsModule act = ∀ (a : A) (x : V), act (a * a) (act a x) = 0 := by rfl

/-- Characterization of `IsModule`. -/
theorem isModule_iff (act : A →ₗ[R] V →ₗ[R] V) :
    IsModule act ↔ ∀ (a : A) (x : V), act (a * a) (act a x) = 0 := Iff.rfl

/-- An `R`-linear map `φ : A →ₗ[R] Module.End R V` is a representation of a `4`-algebra `A` when
`φ (a * a) ∘ₗ φ a = 0` for all `a : A`. -/
def IsRepresentation (φ : A →ₗ[R] Module.End R V) : Prop :=
  ∀ a : A, φ (a * a) ∘ₗ φ a = 0

/-- Definitional unfolding of `IsRepresentation`. -/
theorem isRepresentation_def (φ : A →ₗ[R] Module.End R V) :
    IsRepresentation φ = ∀ a : A, φ (a * a) ∘ₗ φ a = 0 := by rfl

/-- Characterization of `IsRepresentation`. -/
theorem isRepresentation_iff (φ : A →ₗ[R] Module.End R V) :
    IsRepresentation φ ↔ ∀ a : A, φ (a * a) ∘ₗ φ a = 0 := Iff.rfl

/-- A bilinear action `act : A →ₗ[R] V →ₗ[R] V` is a `4`-algebra module if and only if it is a
`4`-algebra representation `A →ₗ[R] Module.End R V`. -/
theorem isModule_iff_isRepresentation (act : A →ₗ[R] V →ₗ[R] V) :
    IsModule act ↔ IsRepresentation (act : A →ₗ[R] Module.End R V) := by
  rw [isModule_iff, isRepresentation_iff]
  exact ⟨fun h a ↦ LinearMap.ext fun x ↦ h a x, fun h a x ↦ LinearMap.congr_fun (h a) x⟩

end ModulesAndReps

section RegularModule

/-- The regular action `mulBilin R A` of a `4`-algebra `A` is a `4`-algebra module whenever `2`
is invertible and some `c : R` satisfies `IsUnit (c ^ 3 - c)`. -/
theorem IsModule.regular_of_isUnit_cube_sub {R A : Type*} [Ring R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R R A] [IsScalarTower R A A]
    [SMulCommClass R A A] [IsFourAlgebra A] {c : R} (hc : IsUnit (c ^ 3 - c)) :
    IsModule (mulBilin R A) := fun a b ↦ by
  rw [mulBilin_apply, mulBilin_apply]
  exact sq_mul_mul_eq_zero_of_isUnit_cube_sub hc a b

/-- The regular action `mulBilin R A` of a `4`-algebra `A` is a `4`-algebra module whenever `2`
and `3` are invertible in `R`. -/
theorem IsModule.regular {R A : Type*} [Ring R] [Invertible (2 : R)] [Invertible (3 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R R A] [IsScalarTower R A A]
    [SMulCommClass R A A] [IsFourAlgebra A] :
    IsModule (mulBilin R A) := fun a b ↦ by
  rw [mulBilin_apply, mulBilin_apply]
  exact sq_mul_mul_eq_zero (R := R) a b

/-- The regular action of the `5`-dimensional `ZMod 3` Guzzo–Benh `4`-algebra is not a
`4`-algebra module. -/
theorem not_isModule_char3GuzzoCounterexample :
    ¬ IsModule (mulBilin (ZMod 3) (LinearMap.BilinAlg char3GuzzoCounterexampleMul)) := fun h ↦ by
  obtain ⟨a, b, hab⟩ := char3GuzzoCounterexample_witness_ne_zero
  have hab' := h a b
  rw [mulBilin_apply, mulBilin_apply] at hab'
  exact hab hab'

/-- Positive nontrivial witness for `IsModule`: a nonzero action of `AbelianAlg ℚ` on `ℚ`. -/
theorem exists_nontrivial_isModule_rat :
    ∃ act : AbelianAlg ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ, act ≠ 0 ∧ IsModule act := by
  let act : AbelianAlg ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ :=
    (mulBilin ℚ ℚ).comp (toAbelianAlg ℚ ℚ).symm.toLinearMap
  refine ⟨act, fun h ↦ ?_, fun a x ↦ ?_⟩
  · have h1 := congrArg (fun f : AbelianAlg ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ ↦ f (toAbelianAlg ℚ ℚ 1) 1) h
    change mulBilin ℚ ℚ ((toAbelianAlg ℚ ℚ).symm (toAbelianAlg ℚ ℚ 1)) 1 = 0 at h1
    rw [LinearEquiv.symm_apply_apply, mulBilin_apply] at h1
    norm_num at h1
  · rw [AbelianAlg.mul_eq_zero]
    simp only [act, LinearMap.comp_apply, map_zero, LinearMap.zero_apply]

end RegularModule

/-! ### 2. Eilenberg trivial extensions `TrivialExt` -/

section TrivialExtension

/-- Eilenberg's split null (trivial) extension `V ⊕ A` attached to an `R`-bilinear action
`act : A →ₗ[R] V →ₗ[R] V`, with multiplication
`(x, a) * (y, b) = (act a y + act b x, a * b)`. -/
@[ext]
structure TrivialExt {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [AddCommMonoid V] [Module R V] [SMulCommClass R R V] (_act : A →ₗ[R] V →ₗ[R] V) where
  /-- Module component in `V`. -/
  fst : V
  /-- Algebra component in `A`. -/
  snd : A

namespace TrivialExt

section AddCommMonoid
variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommMonoid V] [Module R V] [SMulCommClass R R V]
variable {act : A →ₗ[R] V →ₗ[R] V}

/-- Zero element of `TrivialExt act`. -/
instance instZero : Zero (TrivialExt act) := ⟨⟨0, 0⟩⟩

/-- Inhabited instance for `TrivialExt act`. -/
instance instInhabited : Inhabited (TrivialExt act) := ⟨0⟩

/-- Componentwise addition on `TrivialExt act`. -/
instance instAdd : Add (TrivialExt act) := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩

/-- Componentwise `R`-scalar multiplication on `TrivialExt act`. -/
instance instSMul : SMul R (TrivialExt act) := ⟨fun r u ↦ ⟨r • u.fst, r • u.snd⟩⟩

/-- Split null extension multiplication on `TrivialExt act`. -/
instance instMul : Mul (TrivialExt act) :=
  ⟨fun u v ↦ ⟨act u.snd v.fst + act v.snd u.fst, u.snd * v.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : TrivialExt act).fst = 0 := rfl

@[simp, grind =] theorem zero_snd : (0 : TrivialExt act).snd = 0 := rfl

@[simp, grind =] theorem add_fst (u v : TrivialExt act) : (u + v).fst = u.fst + v.fst := rfl

@[simp, grind =] theorem add_snd (u v : TrivialExt act) : (u + v).snd = u.snd + v.snd := rfl

@[simp, grind =] theorem smul_fst (r : R) (u : TrivialExt act) : (r • u).fst = r • u.fst := rfl

@[simp, grind =] theorem smul_snd (r : R) (u : TrivialExt act) : (r • u).snd = r • u.snd := rfl

@[simp, grind =] theorem mul_fst (u v : TrivialExt act) :
    (u * v).fst = act u.snd v.fst + act v.snd u.fst := rfl

@[simp, grind =] theorem mul_snd (u v : TrivialExt act) : (u * v).snd = u.snd * v.snd := rfl

/-- Additive commutative monoid structure on `TrivialExt act`. -/
instance instAddCommMonoid : AddCommMonoid (TrivialExt act) where
  add_assoc u v w := by ext <;> exact add_assoc _ _ _
  zero_add u := by ext <;> exact zero_add _
  add_zero u := by ext <;> exact add_zero _
  nsmul n u := ⟨n • u.fst, n • u.snd⟩
  nsmul_zero u := by ext <;> exact zero_nsmul _
  nsmul_succ n u := by ext <;> exact succ_nsmul _ n
  add_comm u v := by ext <;> exact add_comm _ _

@[simp] theorem nsmul_fst (n : ℕ) (u : TrivialExt act) : (n • u).fst = n • u.fst := rfl

@[simp] theorem nsmul_snd (n : ℕ) (u : TrivialExt act) : (n • u).snd = n • u.snd := rfl

/-- `R`-module structure on `TrivialExt act`. -/
instance instModule : Module R (TrivialExt act) where
  one_smul u := by ext <;> exact one_smul R _
  mul_smul r s u := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r u v := by ext <;> exact smul_add r _ _
  add_smul r s u := by ext <;> exact add_smul r s _
  zero_smul u := by ext <;> exact zero_smul R _

/-- `NonUnitalNonAssocSemiring` structure on `TrivialExt act`. -/
instance instNonUnitalNonAssocSemiring : NonUnitalNonAssocSemiring (TrivialExt act) :=
  { instAddCommMonoid with
    mul := (· * ·)
    left_distrib := fun u v w ↦ by
      ext
      · simp only [mul_fst, add_fst, add_snd, map_add, LinearMap.add_apply]
        exact add_add_add_comm _ _ _ _
      · exact mul_add u.snd v.snd w.snd
    right_distrib := fun u v w ↦ by
      ext
      · simp only [mul_fst, add_fst, add_snd, map_add, LinearMap.add_apply]
        exact add_add_add_comm _ _ _ _
      · exact add_mul u.snd v.snd w.snd
    zero_mul := fun u ↦ by ext <;> simp
    mul_zero := fun u ↦ by ext <;> simp }

/-- Left `R`-scalar compatibility on `TrivialExt act`. -/
instance instIsScalarTower [IsScalarTower R A A] :
    IsScalarTower R (TrivialExt act) (TrivialExt act) :=
  ⟨fun r u v ↦ by
    change (r • u) * v = r • (u * v)
    ext
    · simp only [mul_fst, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, smul_add]
    · exact smul_mul_assoc r u.snd v.snd⟩

/-- Right `R`-scalar compatibility on `TrivialExt act`. -/
instance instSMulCommClass [SMulCommClass R A A] :
    SMulCommClass R (TrivialExt act) (TrivialExt act) :=
  ⟨fun r u v ↦ by
    change r • (u * v) = u * (r • v)
    ext
    · simp only [mul_fst, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, smul_add]
    · exact (mul_smul_comm r u.snd v.snd).symm⟩

/-- `TrivialExt act` is nontrivial whenever `V` is nontrivial. -/
instance instNontrivialLeft [Nontrivial V] : Nontrivial (TrivialExt act) :=
  ⟨let ⟨x, y, h⟩ := exists_pair_ne V; ⟨⟨x, 0⟩, ⟨y, 0⟩, fun heq ↦ h (congrArg fst heq)⟩⟩

/-- `TrivialExt act` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivialRight [Nontrivial A] : Nontrivial (TrivialExt act) :=
  ⟨let ⟨a, b, h⟩ := exists_pair_ne A; ⟨⟨0, a⟩, ⟨0, b⟩, fun heq ↦ h (congrArg snd heq)⟩⟩

/-- `TrivialExt act` is nontrivial whenever `V` or `A` is nontrivial. -/
theorem nontrivial_of_or (h : Nontrivial V ∨ Nontrivial A) : Nontrivial (TrivialExt act) :=
  h.elim (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)

/-- Canonical inclusion `AbelianAlg V →ₙₐ[R] TrivialExt act` of the abelian ideal. -/
def inl : AbelianAlg V →ₙₐ[R] TrivialExt act where
  toFun x := ⟨(toAbelianAlg R V).symm x, 0⟩
  map_mul' _ _ := by
    ext
    · simp only [AbelianAlg.mul_eq_zero, map_zero, mul_fst, LinearMap.zero_apply, add_zero]
    · simp only [mul_snd, mul_zero]
  map_zero' := by
    ext
    · exact map_zero (toAbelianAlg R V).symm
    · rfl
  map_add' _ _ := by
    ext
    · exact map_add (toAbelianAlg R V).symm _ _
    · exact (add_zero (0 : A)).symm
  map_smul' _ _ := by
    ext
    · exact map_smul (toAbelianAlg R V).symm _ _
    · exact (smul_zero _).symm

/-- Canonical algebra section `A →ₙₐ[R] TrivialExt act` splitting `sndHom`. -/
def inr : A →ₙₐ[R] TrivialExt act where
  toFun a := ⟨0, a⟩
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Canonical projection `TrivialExt act →ₙₐ[R] A`. -/
def sndHom : TrivialExt act →ₙₐ[R] A where
  toFun u := u.snd
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem inl_fst (x : AbelianAlg V) :
    (inl (act := act) x).fst = (toAbelianAlg R V).symm x := by rfl

@[simp, grind =] theorem inl_snd (x : AbelianAlg V) : (inl (act := act) x).snd = 0 := by rfl

@[simp, grind =] theorem inr_fst (a : A) : (inr (act := act) a).fst = 0 := by rfl

@[simp, grind =] theorem inr_snd (a : A) : (inr (act := act) a).snd = a := by rfl

@[simp, grind =] theorem sndHom_apply (u : TrivialExt act) : sndHom u = u.snd := by rfl

/-- `inl` is injective. -/
theorem inl_injective : Function.Injective (inl (act := act)) :=
  fun _ _ h ↦ (toAbelianAlg R V).symm.injective (congrArg fst h)

/-- `sndHom` is surjective (split by `inr`). -/
theorem sndHom_surjective : Function.Surjective (sndHom (act := act)) :=
  fun a ↦ ⟨inr a, rfl⟩

/-- `sndHom ∘ inr = id`. -/
@[simp] theorem sndHom_comp_inr :
    (sndHom (act := act)).comp inr = NonUnitalAlgHom.id R A := by
  ext a; rfl

/-- `sndHom ∘ inl = 0`. -/
@[simp] theorem sndHom_comp_inl : (sndHom (act := act)).comp inl = 0 := by
  ext x; rfl

/-- Exactness of `0 → AbelianAlg V →[inl] TrivialExt act →[sndHom] A → 0` at `TrivialExt act`. -/
theorem exact_seq : Function.Exact (inl (act := act)) (sndHom (act := act)) := by
  intro u
  refine ⟨fun h ↦ ⟨toAbelianAlg R V u.fst, ?_⟩, fun ⟨x, hx⟩ ↦ by rw [← hx]; rfl⟩
  ext
  · rw [inl_fst, LinearEquiv.symm_apply_apply]
  · exact h.symm

end AddCommMonoid

section AddCommGroup
variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V] [SMulCommClass R R V]
variable {act : A →ₗ[R] V →ₗ[R] V}

/-- Componentwise negation on `TrivialExt act`. -/
instance instNeg : Neg (TrivialExt act) := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩

/-- Componentwise subtraction on `TrivialExt act`. -/
instance instSub : Sub (TrivialExt act) := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩

@[simp, grind =] theorem neg_fst (u : TrivialExt act) : (-u).fst = -u.fst := rfl

@[simp, grind =] theorem neg_snd (u : TrivialExt act) : (-u).snd = -u.snd := rfl

@[simp, grind =] theorem sub_fst (u v : TrivialExt act) : (u - v).fst = u.fst - v.fst := rfl

@[simp, grind =] theorem sub_snd (u v : TrivialExt act) : (u - v).snd = u.snd - v.snd := rfl

/-- Additive commutative group structure on `TrivialExt act`. -/
instance instAddCommGroup : AddCommGroup (TrivialExt act) :=
  { instAddCommMonoid (act := act) with
    neg := Neg.neg
    sub := Sub.sub
    sub_eq_add_neg := fun u v ↦ by ext <;> exact sub_eq_add_neg _ _
    zsmul := fun z u ↦ ⟨z • u.fst, z • u.snd⟩
    zsmul_zero' := fun u ↦ by ext <;> exact zero_zsmul _
    zsmul_succ' := fun n u ↦ by
      ext
      · change ((n : ℤ) + 1) • u.fst = (n : ℤ) • u.fst + u.fst; rw [add_zsmul, one_zsmul]
      · change ((n : ℤ) + 1) • u.snd = (n : ℤ) • u.snd + u.snd; rw [add_zsmul, one_zsmul]
    zsmul_neg' := fun n u ↦ by
      ext
      · change Int.negSucc n • u.fst = -(((n : ℤ) + 1) • u.fst)
        rw [negSucc_zsmul, ← natCast_zsmul, Nat.cast_add, Nat.cast_one]
      · change Int.negSucc n • u.snd = -(((n : ℤ) + 1) • u.snd)
        rw [negSucc_zsmul, ← natCast_zsmul, Nat.cast_add, Nat.cast_one]
    neg_add_cancel := fun u ↦ by ext <;> exact neg_add_cancel _ }

@[simp] theorem zsmul_fst (z : ℤ) (u : TrivialExt act) : (z • u).fst = z • u.fst := rfl

@[simp] theorem zsmul_snd (z : ℤ) (u : TrivialExt act) : (z • u).snd = z • u.snd := rfl

/-- `NonUnitalNonAssocRing` structure on `TrivialExt act`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (TrivialExt act) :=
  { instAddCommGroup (act := act), instNonUnitalNonAssocSemiring (act := act) with }

end AddCommGroup

end TrivialExt

private theorem sq_sq_trivialExt_fst {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [AddCommMonoid V] [Module R V] [SMulCommClass R R V]
    (act : A →ₗ[R] V →ₗ[R] V) (u : TrivialExt act) :
    ((u * u) * (u * u)).fst = (2 : R) • ((2 : R) • act (u.snd * u.snd) (act u.snd u.fst)) := by
  simp only [TrivialExt.mul_fst, TrivialExt.mul_snd, map_add, two_smul]

/-- For any `4`-algebra module action `act`, the Eilenberg trivial extension `TrivialExt act` is
a `4`-algebra (without inverting `2`). -/
theorem IsModule.isFourAlgebra_trivialExt {R A V : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsFourAlgebra A]
    [AddCommMonoid V] [Module R V] [SMulCommClass R R V]
    {act : A →ₗ[R] V →ₗ[R] V} (h : IsModule act) :
    IsFourAlgebra (TrivialExt act) where
  mul_comm u v := by
    ext
    · exact add_comm _ _
    · exact IsFourAlgebra.mul_comm u.snd v.snd
  sq_sq_zero u := by
    ext
    · rw [sq_sq_trivialExt_fst, h u.snd u.fst, smul_zero, smul_zero]; rfl
    · exact IsFourAlgebra.sq_sq_zero u.snd

/-- Eilenberg's characterization of `4`-algebra modules when `2` is invertible: the split null
extension `TrivialExt act` is a `4`-algebra if and only if `IsModule act`. -/
theorem isFourAlgebra_trivialExt_iff {R A V : Type*} [Semiring R] [Invertible (2 : R)]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsFourAlgebra A]
    [AddCommMonoid V] [Module R V] [SMulCommClass R R V]
    (act : A →ₗ[R] V →ₗ[R] V) :
    IsFourAlgebra (TrivialExt act) ↔ IsModule act := by
  refine ⟨fun h a x ↦ ?_, fun h ↦ h.isFourAlgebra_trivialExt⟩
  have h0 : ((⟨x, a⟩ * ⟨x, a⟩ : TrivialExt act) * (⟨x, a⟩ * ⟨x, a⟩)).fst = 0 :=
    congrArg TrivialExt.fst (h.sq_sq_zero ⟨x, a⟩)
  rw [sq_sq_trivialExt_fst] at h0
  have cancel2 : ∀ {y : V}, (2 : R) • y = 0 → y = 0 := fun {y} hy ↦ by
    rw [← one_smul R y, ← invOf_mul_self (2 : R), mul_smul, hy, smul_zero]
  exact cancel2 (cancel2 h0)

end TrivialExtension

/-! ### 3. Linear semidirect product group `Hom_R(A, V) ⋊ GL_R(A)` -/

section LinearSemidirect

/-- The linear semidirect product group `Hom_R(A, V) ⋊ GL_R(A)` with multiplication
`(r, α) * (r', α') = (r' + r ∘ α', α * α')`. -/
@[ext]
structure LinearSemidirectGroup (R A V : Type*) [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommGroup V] [Module R V] where
  /-- Linear map component in `A →ₗ[R] V`. -/
  lin : A →ₗ[R] V
  /-- Automorphism component in `GL_R(A)`. -/
  aut : LinearMap.GeneralLinearGroup R A

namespace LinearSemidirectGroup

variable {R A V : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Identity element `(0, 1)` of `LinearSemidirectGroup R A V`. -/
instance instOne : One (LinearSemidirectGroup R A V) := ⟨⟨0, 1⟩⟩

/-- Inhabited instance for `LinearSemidirectGroup R A V`. -/
instance instInhabited : Inhabited (LinearSemidirectGroup R A V) := ⟨1⟩

/-- Multiplication `(r, α) * (r', α') = (r' + r ∘ α', α * α')`. -/
instance instMul : Mul (LinearSemidirectGroup R A V) :=
  ⟨fun p q ↦ ⟨q.lin + p.lin.comp (q.aut : A →ₗ[R] A), p.aut * q.aut⟩⟩

/-- Inversion `(r, α)⁻¹ = (-(r ∘ α⁻¹), α⁻¹)`. -/
instance instInv : Inv (LinearSemidirectGroup R A V) :=
  ⟨fun p ↦ ⟨-(p.lin.comp (↑p.aut⁻¹ : A →ₗ[R] A)), p.aut⁻¹⟩⟩

@[simp, grind =] theorem one_lin : (1 : LinearSemidirectGroup R A V).lin = 0 := rfl

@[simp, grind =] theorem one_aut : (1 : LinearSemidirectGroup R A V).aut = 1 := rfl

@[simp, grind =] theorem mul_lin (p q : LinearSemidirectGroup R A V) :
    (p * q).lin = q.lin + p.lin.comp (q.aut : A →ₗ[R] A) := rfl

@[simp, grind =] theorem mul_aut (p q : LinearSemidirectGroup R A V) :
    (p * q).aut = p.aut * q.aut := rfl

@[simp, grind =] theorem inv_lin (p : LinearSemidirectGroup R A V) :
    p⁻¹.lin = -(p.lin.comp (↑p.aut⁻¹ : A →ₗ[R] A)) := rfl

@[simp, grind =] theorem inv_aut (p : LinearSemidirectGroup R A V) : p⁻¹.aut = p.aut⁻¹ := rfl

private theorem val_mul_eq_comp (α β : LinearMap.GeneralLinearGroup R A) :
    ((α * β : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) =
      (α : A →ₗ[R] A).comp (β : A →ₗ[R] A) := rfl

private theorem val_one_eq_id :
    ((1 : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) = LinearMap.id := rfl

/-- Group structure on `LinearSemidirectGroup R A V`. -/
instance instGroup : Group (LinearSemidirectGroup R A V) where
  mul_assoc p q s := by
    ext x
    · simp only [mul_lin, mul_aut, LinearMap.add_apply, LinearMap.comp_apply, val_mul_eq_comp,
        add_assoc]
    · exact congrArg (fun g : LinearMap.GeneralLinearGroup R A ↦ (g : A →ₗ[R] A) x)
        (mul_assoc p.aut q.aut s.aut)
  one_mul p := by
    ext x
    · simp only [mul_lin, one_lin, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.zero_apply, add_zero]
    · simp [mul_aut]
  mul_one p := by
    ext x
    · simp only [mul_lin, one_lin, one_aut, val_one_eq_id, LinearMap.comp_apply,
        LinearMap.id_apply, zero_add]
    · simp [mul_aut]
  inv_mul_cancel p := by
    ext x
    · simp only [mul_lin, inv_lin, one_lin, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, LinearMap.zero_apply]
      have hcomp : ((↑p.aut⁻¹ : A →ₗ[R] A) ((p.aut : A →ₗ[R] A) x)) = x := by
        change ((p.aut⁻¹ * p.aut : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) x = x
        rw [inv_mul_cancel, val_one_eq_id, LinearMap.id_apply]
      rw [hcomp, add_neg_cancel]
    · simp [mul_aut]

end LinearSemidirectGroup

/-- Left group action of `GL_R(A)` on `Multiplicative (A →ₗ[R] V)` by precomposition with `α⁻¹`. -/
def precompInvMulAut (R A V : Type*) [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommGroup V] [Module R V] :
    LinearMap.GeneralLinearGroup R A →* MulAut (Multiplicative (A →ₗ[R] V)) where
  toFun α :=
    { toFun := fun φ ↦ Multiplicative.ofAdd ((Multiplicative.toAdd φ).comp (↑α⁻¹ : A →ₗ[R] A))
      invFun := fun φ ↦ Multiplicative.ofAdd ((Multiplicative.toAdd φ).comp (α : A →ₗ[R] A))
      left_inv := fun φ ↦ by
        apply Multiplicative.toAdd.injective
        ext x
        change (Multiplicative.toAdd φ)
          (((α⁻¹ * α : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) x) = _
        rw [inv_mul_cancel]; rfl
      right_inv := fun φ ↦ by
        apply Multiplicative.toAdd.injective
        ext x
        change (Multiplicative.toAdd φ)
          (((α * α⁻¹ : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) x) = _
        rw [mul_inv_cancel]; rfl
      map_mul' := fun φ ψ ↦ by
        apply Multiplicative.toAdd.injective
        ext x
        simp [LinearMap.comp_apply] }
  map_one' := by
    apply MulEquiv.ext
    intro φ
    apply Multiplicative.toAdd.injective
    ext x
    change (Multiplicative.toAdd φ)
      ((↑(1 : LinearMap.GeneralLinearGroup R A)⁻¹ : A →ₗ[R] A) x) = _
    rw [inv_one]; rfl
  map_mul' α β := by
    apply MulEquiv.ext
    intro φ
    apply Multiplicative.toAdd.injective
    ext x
    change (Multiplicative.toAdd φ)
      ((((α * β)⁻¹ : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) x) =
      (Multiplicative.toAdd φ)
        ((((β⁻¹ * α⁻¹ : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) x))
    rw [mul_inv_rev]

@[simp, grind =] theorem precompInvMulAut_apply {R A V : Type*} [Semiring R] [AddCommMonoid A]
    [Module R A] [AddCommGroup V] [Module R V]
    (α : LinearMap.GeneralLinearGroup R A) (φ : Multiplicative (A →ₗ[R] V)) :
    precompInvMulAut R A V α φ =
      Multiplicative.ofAdd ((Multiplicative.toAdd φ).comp (↑α⁻¹ : A →ₗ[R] A)) := by rfl

namespace LinearSemidirectGroup

/-- Canonical group isomorphism between `LinearSemidirectGroup R A V` and Mathlib's
`SemidirectProduct` `Multiplicative (A →ₗ[R] V) ⋊[precompInvMulAut R A V] GL_R(A)`. -/
def equivSemidirectProduct (R A V : Type*) [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommGroup V] [Module R V] :
    LinearSemidirectGroup R A V ≃*
      Multiplicative (A →ₗ[R] V) ⋊[precompInvMulAut R A V]
        LinearMap.GeneralLinearGroup R A where
  toFun p := ⟨Multiplicative.ofAdd (p.lin.comp (↑p.aut⁻¹ : A →ₗ[R] A)), p.aut⟩
  invFun s := ⟨(Multiplicative.toAdd s.left).comp (s.right : A →ₗ[R] A), s.right⟩
  left_inv p := by
    ext x
    · change p.lin (((p.aut⁻¹ * p.aut : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) x) = _
      rw [inv_mul_cancel]; rfl
    · rfl
  right_inv s := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      ext x
      change (Multiplicative.toAdd s.left)
        (((s.right * s.right⁻¹ : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) x) = _
      rw [mul_inv_cancel]; rfl
    · rfl
  map_mul' p q := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      ext x
      simp only [mul_lin, mul_aut, SemidirectProduct.mul_left, precompInvMulAut_apply,
        toAdd_mul, toAdd_ofAdd, LinearMap.add_apply, LinearMap.comp_apply]
      have hinv : (((p.aut * q.aut)⁻¹ : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A) x =
          (↑q.aut⁻¹ : A →ₗ[R] A) ((↑p.aut⁻¹ : A →ₗ[R] A) x) := by
        rw [mul_inv_rev]; rfl
      have hcancel : (q.aut : A →ₗ[R] A) ((↑q.aut⁻¹ : A →ₗ[R] A) ((↑p.aut⁻¹ : A →ₗ[R] A) x)) =
          (↑p.aut⁻¹ : A →ₗ[R] A) x := by
        change ((q.aut * q.aut⁻¹ : LinearMap.GeneralLinearGroup R A) : A →ₗ[R] A)
          ((↑p.aut⁻¹ : A →ₗ[R] A) x) = _
        rw [mul_inv_cancel]; rfl
      rw [hinv, hcancel, add_comm]
    · rfl

@[simp, grind =] theorem equivSemidirectProduct_left {R A V : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [AddCommGroup V] [Module R V]
    (p : LinearSemidirectGroup R A V) :
    (equivSemidirectProduct R A V p).left =
      Multiplicative.ofAdd (p.lin.comp (↑p.aut⁻¹ : A →ₗ[R] A)) := by rfl

@[simp, grind =] theorem equivSemidirectProduct_right {R A V : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [AddCommGroup V] [Module R V]
    (p : LinearSemidirectGroup R A V) :
    (equivSemidirectProduct R A V p).right = p.aut := by rfl

@[simp, grind =] theorem equivSemidirectProduct_symm_lin {R A V : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [AddCommGroup V] [Module R V]
    (s : Multiplicative (A →ₗ[R] V) ⋊[precompInvMulAut R A V]
      LinearMap.GeneralLinearGroup R A) :
    ((equivSemidirectProduct R A V).symm s).lin =
      (Multiplicative.toAdd s.left).comp (s.right : A →ₗ[R] A) := by rfl

@[simp, grind =] theorem equivSemidirectProduct_symm_aut {R A V : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [AddCommGroup V] [Module R V]
    (s : Multiplicative (A →ₗ[R] V) ⋊[precompInvMulAut R A V]
      LinearMap.GeneralLinearGroup R A) :
    ((equivSemidirectProduct R A V).symm s).aut = s.right := by rfl

/-- Non-abelian witness: `LinearSemidirectGroup ℚ ℚ ℚ` is non-commutative. -/
theorem exists_not_comm_rat :
    ∃ p q : LinearSemidirectGroup ℚ ℚ ℚ, p * q ≠ q * p := by
  let α : LinearMap.GeneralLinearGroup ℚ ℚ :=
    { val := (2 : ℚ) • LinearMap.id
      inv := (2⁻¹ : ℚ) • LinearMap.id
      val_inv := by ext; simp
      inv_val := by ext; simp }
  refine ⟨⟨LinearMap.id, 1⟩, ⟨0, α⟩, fun h ↦ ?_⟩
  have h1 := congrArg (fun g : LinearSemidirectGroup ℚ ℚ ℚ ↦ g.lin 1) h
  simp [α] at h1

end LinearSemidirectGroup

end LinearSemidirect

end FourAlgebra
