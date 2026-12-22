module

public import Mathlib.Algebra.LieRinehartAlgebra.Subalgebra

/-!
# Lie–Rinehart Modules, Invariant Submodules, Quotients, and Module Homomorphisms

This module develops the representation-theoretic foundation of Lie–Rinehart rings `(A, L)` over
arbitrary commutative rings `A`:

1. **Lie–Rinehart modules**: `LieRinehartModule A L M`, canonical self-action
   `LieRinehartModule.instSelf`, and restriction to subalgebras `LieRinehartModule.instSubalgebra`.
2. **Invariant submodules and quotients**: `LieRinehartSubmodule A L M` with its complete lattice
   `LieRinehartSubmodule.instCompleteLattice`, restricted module instances, and quotients
   `LieRinehartSubmodule.Quotient` (`M ⧸ N`).
3. **Equivariant module homomorphisms**: `LieRinehartModuleHom A L M₁ M₂` with identity,
   composition, submodule inclusions `subtype`, quotient projections `mkQ`, `ker`, and `range`.

## Main declarations

- `LieRinehartModule`, `LieRinehartModule.instSelf`, `LieRinehartModule.instSubalgebra`
- `LieRinehartSubmodule`, `LieRinehartSubmodule.instCompleteLattice`,
  `LieRinehartSubmodule.Quotient`, `LieRinehartSubmodule.instHasQuotient`
- `LieRinehartModuleHom`, `LieRinehartModuleHom.id`, `LieRinehartModuleHom.comp`,
  `LieRinehartModuleHom.subtype`, `LieRinehartModuleHom.mkQ`, `LieRinehartModuleHom.ker`,
  `LieRinehartModuleHom.range`
-/

@[expose] public section

open scoped LieRinehartAlgebra

/-! ### Lie–Rinehart modules, submodules, quotients, and module homomorphisms -/

/-- A Lie–Rinehart module over `(A, L)` is an `A`-module `M` with a Lie ring module action of `L`
satisfying left `A`-linearity (`⁅a • x, m⁆ = a • ⁅x, m⁆`) and the anchor Leibniz rule
(`⁅x, a • m⁆ = ⁅x, a⁆ • m + a • ⁅x, m⁆`). -/
class LieRinehartModule (A L M : Type*) [CommRing A] [LieRing L] [Module A L]
    [LieRingModule L A] [AddCommGroup M] [Module A M] [LieRingModule L M] : Prop where
  /-- Left `A`-linearity in the `L`-slot: `⁅a • x, m⁆ = a • ⁅x, m⁆`. -/
  smul_lie_eq_smul' (a : A) (x : L) (m : M) : ⁅a • x, m⁆ = a • ⁅x, m⁆
  /-- Anchor Leibniz rule in the `M`-slot: `⁅x, a • m⁆ = ⁅x, a⁆ • m + a • ⁅x, m⁆`. -/
  leibniz_smul' (x : L) (a : A) (m : M) : ⁅x, a • m⁆ = ⁅x, a⁆ • m + a • ⁅x, m⁆

namespace LieRinehartModule
section Basic
variable {A L M : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [AddCommGroup M] [Module A M] [LieRingModule L M]

@[simp, grind =] theorem smul_lie [LieRinehartModule A L M] (a : A) (x : L) (m : M) :
    ⁅a • x, m⁆ = a • ⁅x, m⁆ := LieRinehartModule.smul_lie_eq_smul' a x m

@[simp, grind =] theorem leibniz_smul [LieRinehartModule A L M] (x : L) (a : A) (m : M) :
    ⁅x, a • m⁆ = ⁅x, a⁆ • m + a • ⁅x, m⁆ := LieRinehartModule.leibniz_smul' x a m

/-- The base commutative ring `A` of a Lie–Rinehart ring `(A, L)` is a Lie–Rinehart module over
`(A, L)` via the anchor action. -/
instance instSelf [LieRinehartRing A L] : LieRinehartModule A L A where
  smul_lie_eq_smul' _ _ _ := by simp [smul_eq_mul]
  leibniz_smul' _ _ _ := by
    simp only [smul_eq_mul, LieRinehartRing.leibniz_mul_right]; exact add_comm _ _

/-- Restricting a Lie–Rinehart module `M` over `(A, L)` along `L' : LieRinehartSubalgebra A L`
yields a Lie–Rinehart module over `(A, L')`. -/
instance instSubalgebra (L' : LieRinehartSubalgebra A L) [LieRinehartModule A L M] :
    LieRinehartModule A L' M where
  smul_lie_eq_smul' a x m := LieRinehartModule.smul_lie a (x : L) m
  leibniz_smul' x a m := LieRinehartModule.leibniz_smul (x : L) a m
end Basic
end LieRinehartModule

/-- A Lie–Rinehart submodule of `M` is an `A`-submodule invariant under the action of `L`. -/
structure LieRinehartSubmodule (A L M : Type*) [CommRing A] [LieRing L]
    [AddCommGroup M] [Module A M] [LieRingModule L M] extends Submodule A M where
  /-- Closure of the underlying carrier under the action of every `x : L`. -/
  lie_mem' : ∀ (x : L) {m : M}, m ∈ carrier → ⁅x, m⁆ ∈ carrier

namespace LieRinehartSubmodule
section Basic
variable {A L M : Type*} [CommRing A] [LieRing L] [AddCommGroup M] [Module A M] [LieRingModule L M]

/-- Membership of elements of `M` in a `LieRinehartSubmodule`. -/
instance instSetLike : SetLike (LieRinehartSubmodule A L M) M where
  coe N := N.carrier
  coe_injective N₁ N₂ h := by cases N₁; cases N₂; congr; exact SetLike.coe_injective h

/-- Partial order by inclusion on `LieRinehartSubmodule A L M`. -/
instance instPartialOrder : PartialOrder (LieRinehartSubmodule A L M) :=
  .ofSetLike (LieRinehartSubmodule A L M)

/-- Additive subgroup membership class on `LieRinehartSubmodule A L M`. -/
instance instAddSubgroupClass : AddSubgroupClass (LieRinehartSubmodule A L M) M where
  add_mem {N} := N.toSubmodule.add_mem
  zero_mem N := N.toSubmodule.zero_mem
  neg_mem {N} x hx := show -x ∈ N.toSubmodule from neg_mem hx

/-- `A`-scalar multiplication membership class on `LieRinehartSubmodule A L M`. -/
instance instSMulMemClass : SMulMemClass (LieRinehartSubmodule A L M) A M where
  smul_mem {N} c _ hm := N.toSubmodule.smul_mem c hm

/-- Two Lie–Rinehart submodules are equal if and only if they have the same elements. -/
@[ext] theorem ext {N₁ N₂ : LieRinehartSubmodule A L M} (h : ∀ m, m ∈ N₁ ↔ m ∈ N₂) : N₁ = N₂ :=
  SetLike.ext h

@[simp, grind =] theorem mem_toSubmodule (N : LieRinehartSubmodule A L M) {m : M} :
    m ∈ N.toSubmodule ↔ m ∈ N := Iff.rfl

@[simp, grind =] theorem mem_mk (p : Submodule A M) (h) {m : M} :
    m ∈ (⟨p, h⟩ : LieRinehartSubmodule A L M) ↔ m ∈ p := Iff.rfl

@[simp] theorem coe_toSubmodule (N : LieRinehartSubmodule A L M) :
    (N.toSubmodule : Set M) = N := rfl

/-- `LieRinehartSubmodule.toSubmodule` is injective. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : LieRinehartSubmodule A L M → Submodule A M) :=
  fun N₁ N₂ h ↦ by cases N₁; cases N₂; congr

@[simp, grind =] theorem toSubmodule_inj {N₁ N₂ : LieRinehartSubmodule A L M} :
    N₁.toSubmodule = N₂.toSubmodule ↔ N₁ = N₂ := toSubmodule_injective.eq_iff

/-- Closure of `N : LieRinehartSubmodule A L M` under the action of `L`. -/
theorem lie_mem (N : LieRinehartSubmodule A L M) (x : L) {m : M} (hm : m ∈ N) : ⁅x, m⁆ ∈ N :=
  N.lie_mem' x hm

/-- Complete lattice structure on `LieRinehartSubmodule A L M` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (LieRinehartSubmodule A L M) where
  bot := { (⊥ : Submodule A M) with
    lie_mem' := fun x {_} hm ↦ by
      rw [(Submodule.mem_bot A).mp hm, lie_zero]; exact (⊥ : Submodule A M).zero_mem }
  bot_le N _ hm := by rw [(Submodule.mem_bot A).mp hm]; exact N.toSubmodule.zero_mem
  top := { (⊤ : Submodule A M) with lie_mem' := fun _ {_} _ ↦ Submodule.mem_top }
  le_top _ _ _ := Submodule.mem_top
  inf N₁ N₂ := { N₁.toSubmodule ⊓ N₂.toSubmodule with
    lie_mem' := fun x {_} hm ↦ ⟨N₁.lie_mem' x hm.1, N₂.lie_mem' x hm.2⟩ }
  inf_le_left _ _ _ hm := hm.1
  inf_le_right _ _ _ hm := hm.2
  le_inf _ _ _ h₁ h₂ _ hm := ⟨h₁ hm, h₂ hm⟩
  sup N₁ N₂ := { N₁.toSubmodule ⊔ N₂.toSubmodule with
    lie_mem' := fun x {m} hm ↦ by
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hm
      rw [lie_add]; exact Submodule.add_mem_sup (N₁.lie_mem' x hy) (N₂.lie_mem' x hz) }
  le_sup_left N₁ N₂ := (le_sup_left : N₁.toSubmodule ≤ N₁.toSubmodule ⊔ N₂.toSubmodule)
  le_sup_right N₁ N₂ := (le_sup_right : N₂.toSubmodule ≤ N₁.toSubmodule ⊔ N₂.toSubmodule)
  sup_le N₁ N₂ N₃ h₁ h₂ := (sup_le h₁ h₂ : N₁.toSubmodule ⊔ N₂.toSubmodule ≤ N₃.toSubmodule)
  sInf S := { sInf (toSubmodule '' S) with
    lie_mem' := fun x {_} hm ↦ Submodule.mem_sInf.mpr fun _ ⟨N, hN, hN_eq⟩ ↦
      hN_eq ▸ N.lie_mem' x (Submodule.mem_sInf.mp hm N.toSubmodule ⟨N, hN, rfl⟩) }
  isGLB_sInf S :=
    ⟨fun N hN ↦ (sInf_le ⟨N, hN, rfl⟩ : sInf (toSubmodule '' S) ≤ N.toSubmodule),
     fun N hN ↦ (le_sInf (by rintro _ ⟨N', hN', rfl⟩; exact hN hN') :
       N.toSubmodule ≤ sInf (toSubmodule '' S))⟩
  sSup S := { sSup (toSubmodule '' S) with
    lie_mem' := fun x {m} hm ↦ by
      change ⁅x, m⁆ ∈ (sSup (toSubmodule '' S) : Submodule A M)
      change m ∈ (sSup (toSubmodule '' S) : Submodule A M) at hm
      obtain ⟨s, hs, hsm⟩ := Submodule.mem_sSup_iff_exists_finset.mp hm
      clear hm
      induction s using Finset.induction_on generalizing m with
      | empty =>
        have hm0 : m = 0 := by simpa using hsm
        simp [hm0]
      | insert q t _ ih =>
        rw [Finset.iSup_insert] at hsm
        obtain ⟨m', hm', u, hu, rfl⟩ := Submodule.mem_sup.mp hsm
        rw [lie_add]; refine add_mem ?_ (ih (Set.Subset.trans (by simp) hs) hu)
        obtain ⟨N, hN, rfl⟩ := hs (Finset.mem_insert_self q t)
        have hle : N.toSubmodule ≤ sSup (toSubmodule '' S) := le_sSup ⟨N, hN, rfl⟩
        exact hle (N.lie_mem' x hm') }
  isLUB_sSup S :=
    ⟨fun N hN ↦ (le_sSup ⟨N, hN, rfl⟩ : N.toSubmodule ≤ sSup (toSubmodule '' S)),
     fun N hN ↦ (sSup_le (by rintro _ ⟨N', hN', rfl⟩; exact hN hN') :
       sSup (toSubmodule '' S) ≤ N.toSubmodule)⟩

/-- Zero element of `LieRinehartSubmodule A L M`, coinciding with `⊥`. -/
instance instZero : Zero (LieRinehartSubmodule A L M) := ⟨⊥⟩

/-- Default inhabited instance on `LieRinehartSubmodule A L M`. -/
instance instInhabited : Inhabited (LieRinehartSubmodule A L M) := ⟨⊥⟩

@[simp, grind =] theorem mem_bot {m : M} : m ∈ (⊥ : LieRinehartSubmodule A L M) ↔ m = 0 :=
  Submodule.mem_bot A

@[simp] theorem mem_top (m : M) : m ∈ (⊤ : LieRinehartSubmodule A L M) := Submodule.mem_top

@[simp, grind =] theorem mem_inf {N₁ N₂ : LieRinehartSubmodule A L M} {m : M} :
    m ∈ N₁ ⊓ N₂ ↔ m ∈ N₁ ∧ m ∈ N₂ := Iff.rfl

@[simp] theorem bot_toSubmodule : (⊥ : LieRinehartSubmodule A L M).toSubmodule = ⊥ := rfl

@[simp] theorem top_toSubmodule : (⊤ : LieRinehartSubmodule A L M).toSubmodule = ⊤ := rfl

@[simp] theorem inf_toSubmodule (N₁ N₂ : LieRinehartSubmodule A L M) :
    (N₁ ⊓ N₂).toSubmodule = N₁.toSubmodule ⊓ N₂.toSubmodule := rfl

@[simp] theorem sup_toSubmodule (N₁ N₂ : LieRinehartSubmodule A L M) :
    (N₁ ⊔ N₂).toSubmodule = N₁.toSubmodule ⊔ N₂.toSubmodule := rfl

/-- Restricted `LieRingModule L N` action on a Lie–Rinehart submodule `N`. -/
instance instLieRingModule (N : LieRinehartSubmodule A L M) : LieRingModule L N where
  bracket x m := ⟨⁅x, m.val⁆, N.lie_mem x m.property⟩
  add_lie x y m := Subtype.ext (add_lie x y m.val)
  lie_add x m₁ m₂ := Subtype.ext (lie_add x m₁.val m₂.val)
  leibniz_lie x y m := Subtype.ext (leibniz_lie x y m.val)

@[simp, norm_cast, grind =] theorem coe_bracket (N : LieRinehartSubmodule A L M) (x : L) (m : N) :
    ((⁅x, m⁆ : N) : M) = ⁅x, (m : M)⁆ := rfl

/-- Restricted `LieModule R L N` structure on a Lie–Rinehart submodule `N`. -/
instance instLieModule {R : Type*} [CommRing R] [LieAlgebra R L] [SMul R A] [Module R M]
    [IsScalarTower R A M] [LieModule R L M] (N : LieRinehartSubmodule A L M) :
    LieModule R L N where
  smul_lie r x m := Subtype.ext (smul_lie r x m.val)
  lie_smul r x m := Subtype.ext (lie_smul r x m.val)

/-- Restricted `LieRinehartModule A L N` structure on a Lie–Rinehart submodule `N`. -/
instance instLieRinehartModule [Module A L] [LieRingModule L A] [LieRinehartModule A L M]
    (N : LieRinehartSubmodule A L M) : LieRinehartModule A L N where
  smul_lie_eq_smul' a x m := Subtype.ext (LieRinehartModule.smul_lie a x m.val)
  leibniz_smul' x a m := Subtype.ext (LieRinehartModule.leibniz_smul x a m.val)

/-- Standard quotient notation `M ⧸ N` for a Lie–Rinehart submodule `N` of `M`. -/
instance instHasQuotient : HasQuotient M (LieRinehartSubmodule A L M) :=
  ⟨fun N ↦ M ⧸ N.toSubmodule⟩

/-- The quotient `M ⧸ N` (`= M ⧸ N.toSubmodule`) of `M` by a Lie–Rinehart submodule `N`. -/
abbrev Quotient (N : LieRinehartSubmodule A L M) : Type _ := M ⧸ N

namespace Quotient
/-- Additive commutative group structure on `N.Quotient`. -/
instance instAddCommGroup (N : LieRinehartSubmodule A L M) : AddCommGroup N.Quotient :=
  Submodule.Quotient.addCommGroup N.toSubmodule

/-- Compatible `S`-module structure on `N.Quotient` for any scalar ring `S` forming a tower with
`A` on `M` (covering `Module R N.Quotient` when `[Algebra R A] [IsScalarTower R A M]`). -/
instance instModuleOfTower {S : Type*} [Semiring S] [SMul S A] [Module S M]
    [IsScalarTower S A M] (N : LieRinehartSubmodule A L M) : Module S N.Quotient :=
  Submodule.Quotient.module' N.toSubmodule

/-- `A`-module structure on `N.Quotient`. -/
instance instModule (N : LieRinehartSubmodule A L M) : Module A N.Quotient :=
  Submodule.Quotient.module N.toSubmodule

/-- Scalar tower compatibility `IsScalarTower S T N.Quotient` inherited from `M`. -/
instance instIsScalarTower {S T : Type*} [Semiring S] [Semiring T] [SMul S A] [Module S M]
    [IsScalarTower S A M] [SMul T A] [Module T M] [IsScalarTower T A M] [SMul S T]
    [IsScalarTower S T M] (N : LieRinehartSubmodule A L M) : IsScalarTower S T N.Quotient :=
  Submodule.Quotient.isScalarTower N.toSubmodule T

/-- Default `Inhabited` instance on `N.Quotient` given by `0`. -/
instance instInhabited (N : LieRinehartSubmodule A L M) : Inhabited N.Quotient := ⟨0⟩

/-- Canonical `A`-linear quotient projection `M →ₗ[A] N.Quotient`. -/
def mk (N : LieRinehartSubmodule A L M) : M →ₗ[A] N.Quotient := N.toSubmodule.mkQ

/-- Definitional unfolding of `LieRinehartSubmodule.Quotient.mk`. -/
theorem mk_def (N : LieRinehartSubmodule A L M) (m : M) :
    mk N m = Submodule.Quotient.mk (p := N.toSubmodule) m := rfl

/-- The quotient projection `LieRinehartSubmodule.Quotient.mk N` is surjective. -/
theorem mk_surjective (N : LieRinehartSubmodule A L M) : Function.Surjective (mk N) :=
  Submodule.Quotient.mk_surjective N.toSubmodule

@[simp, grind =] theorem mk_eq_zero (N : LieRinehartSubmodule A L M) {m : M} :
    mk N m = 0 ↔ m ∈ N := Submodule.Quotient.mk_eq_zero N.toSubmodule

/-- Two elements have the same image in `N.Quotient` if and only if their difference lies in `N`. -/
theorem mk_eq_mk_iff (N : LieRinehartSubmodule A L M) {m₁ m₂ : M} :
    mk N m₁ = mk N m₂ ↔ m₁ - m₂ ∈ N := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]

/-- Induced bracket action of `L` on `N.Quotient`. -/
instance instBracket (N : LieRinehartSubmodule A L M) : Bracket L N.Quotient where
  bracket x := _root_.Quotient.map' (⁅x, ·⁆) fun _ _ h ↦ by
    rw [Submodule.quotientRel_def] at h ⊢; rw [← lie_sub]; exact N.lie_mem x h

@[simp, grind =] theorem mk_lie (N : LieRinehartSubmodule A L M) (x : L) (m : M) :
    ⁅x, mk N m⁆ = mk N ⁅x, m⁆ := rfl

/-- Induced `LieRingModule L N.Quotient` structure on the quotient by a Lie–Rinehart submodule. -/
instance instLieRingModule (N : LieRinehartSubmodule A L M) : LieRingModule L N.Quotient where
  add_lie x y q := by
    obtain ⟨m, rfl⟩ := mk_surjective N q; rw [mk_lie, mk_lie, mk_lie, add_lie, map_add]
  lie_add x q₁ q₂ := by
    obtain ⟨m₁, rfl⟩ := mk_surjective N q₁; obtain ⟨m₂, rfl⟩ := mk_surjective N q₂
    rw [← map_add, mk_lie, mk_lie, mk_lie, lie_add, map_add]
  leibniz_lie x y q := by
    obtain ⟨m, rfl⟩ := mk_surjective N q
    rw [mk_lie, mk_lie, mk_lie, mk_lie, mk_lie, leibniz_lie, map_add]

/-- Induced `LieModule R L N.Quotient` structure on the quotient by a Lie–Rinehart submodule. -/
instance instLieModule {R : Type*} [CommRing R] [LieAlgebra R L] [SMul R A] [Module R M]
    [IsScalarTower R A M] [LieModule R L M] (N : LieRinehartSubmodule A L M) :
    LieModule R L N.Quotient where
  smul_lie r x q := by
    obtain ⟨m, rfl⟩ := mk_surjective N q; rw [mk_lie, mk_lie, smul_lie, LinearMap.map_smul_of_tower]
  lie_smul r x q := by
    obtain ⟨m, rfl⟩ := mk_surjective N q
    rw [← LinearMap.map_smul_of_tower (mk N), mk_lie, mk_lie, lie_smul, LinearMap.map_smul_of_tower]

/-- Induced `LieRinehartModule A L N.Quotient` structure on the quotient of a Lie–Rinehart module
`M` by a Lie–Rinehart submodule `N`. -/
instance instLieRinehartModule [Module A L] [LieRingModule L A] [LieRinehartModule A L M]
    (N : LieRinehartSubmodule A L M) : LieRinehartModule A L N.Quotient where
  smul_lie_eq_smul' a x q := by
    obtain ⟨m, rfl⟩ := mk_surjective N q; rw [mk_lie, mk_lie, LieRinehartModule.smul_lie, map_smul]
  leibniz_smul' x a q := by
    obtain ⟨m, rfl⟩ := mk_surjective N q
    rw [← map_smul, mk_lie, mk_lie, LieRinehartModule.leibniz_smul, map_add, map_smul, map_smul]
end Quotient
end Basic
end LieRinehartSubmodule

/-- An equivariant `A`-linear homomorphism between modules carrying actions of `L`. -/
structure LieRinehartModuleHom (A L M₁ M₂ : Type*) [CommRing A] [LieRing L]
    [AddCommGroup M₁] [Module A M₁] [LieRingModule L M₁]
    [AddCommGroup M₂] [Module A M₂] [LieRingModule L M₂] extends M₁ →ₗ[A] M₂ where
  /-- Equivariance with respect to the action of `L`: `φ ⁅x, m⁆ = ⁅x, φ m⁆`. -/
  map_lie' : ∀ (x : L) (m : M₁), toLinearMap ⁅x, m⁆ = ⁅x, toLinearMap m⁆

namespace LieRinehartModuleHom
section Basic
variable {A L M₁ M₂ M₃ : Type*} [CommRing A] [LieRing L]
  [AddCommGroup M₁] [Module A M₁] [LieRingModule L M₁]
  [AddCommGroup M₂] [Module A M₂] [LieRingModule L M₂]
  [AddCommGroup M₃] [Module A M₃] [LieRingModule L M₃]

/-- Function-like coercion for `LieRinehartModuleHom`. -/
instance instFunLike : FunLike (LieRinehartModuleHom A L M₁ M₂) M₁ M₂ where
  coe φ := φ.toLinearMap
  coe_injective φ₁ φ₂ h := by cases φ₁; cases φ₂; congr; exact DFunLike.coe_injective h

/-- `A`-linear map class instance for `LieRinehartModuleHom`. -/
instance instLinearMapClass : LinearMapClass (LieRinehartModuleHom A L M₁ M₂) A M₁ M₂ where
  map_add φ := φ.toLinearMap.map_add'
  map_smulₛₗ φ := φ.toLinearMap.map_smul'

/-- Two Lie–Rinehart module homomorphisms are equal if they agree pointwise on `M₁`. -/
@[ext] theorem ext {φ₁ φ₂ : LieRinehartModuleHom A L M₁ M₂} (h : ∀ m, φ₁ m = φ₂ m) : φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ h

@[simp, grind =] theorem coe_mk (f : M₁ →ₗ[A] M₂) (h) :
    ⇑(⟨f, h⟩ : LieRinehartModuleHom A L M₁ M₂) = f := rfl

@[simp, grind =] theorem coe_toLinearMap (φ : LieRinehartModuleHom A L M₁ M₂) :
    ⇑φ.toLinearMap = φ := rfl

@[simp, grind =] theorem map_lie (φ : LieRinehartModuleHom A L M₁ M₂) (x : L) (m : M₁) :
    φ ⁅x, m⁆ = ⁅x, φ m⁆ := φ.map_lie' x m

/-- Identity Lie–Rinehart module homomorphism on `M₁`. -/
protected def id : LieRinehartModuleHom A L M₁ M₁ :=
  { toLinearMap := LinearMap.id, map_lie' := fun _ _ ↦ rfl }

@[simp, grind =] theorem id_apply (m : M₁) :
    (LieRinehartModuleHom.id : LieRinehartModuleHom A L M₁ M₁) m = m := rfl

/-- Composition of Lie–Rinehart module homomorphisms. -/
def comp (ψ : LieRinehartModuleHom A L M₂ M₃) (φ : LieRinehartModuleHom A L M₁ M₂) :
    LieRinehartModuleHom A L M₁ M₃ :=
  { toLinearMap := ψ.toLinearMap.comp φ.toLinearMap, map_lie' := fun _ _ ↦ by simp }

@[simp, grind =] theorem comp_apply (ψ : LieRinehartModuleHom A L M₂ M₃)
    (φ : LieRinehartModuleHom A L M₁ M₂) (m : M₁) : ψ.comp φ m = ψ (φ m) := rfl

/-- Inclusion of a `LieRinehartSubmodule` as a `LieRinehartModuleHom`. -/
def subtype (N : LieRinehartSubmodule A L M₁) : LieRinehartModuleHom A L N M₁ :=
  { toLinearMap := N.toSubmodule.subtype, map_lie' := fun _ _ ↦ rfl }

@[simp, grind =] theorem subtype_apply (N : LieRinehartSubmodule A L M₁) (m : N) :
    subtype N m = (m : M₁) := rfl

/-- Canonical quotient projection onto `N.Quotient` as a `LieRinehartModuleHom`. -/
def mkQ (N : LieRinehartSubmodule A L M₁) : LieRinehartModuleHom A L M₁ N.Quotient :=
  { toLinearMap := LieRinehartSubmodule.Quotient.mk N, map_lie' := fun _ _ ↦ rfl }

@[simp, grind =] theorem mkQ_apply (N : LieRinehartSubmodule A L M₁) (m : M₁) :
    mkQ N m = LieRinehartSubmodule.Quotient.mk N m := rfl

/-- Kernel of a `LieRinehartModuleHom` as a `LieRinehartSubmodule`. -/
def ker (φ : LieRinehartModuleHom A L M₁ M₂) : LieRinehartSubmodule A L M₁ where
  toSubmodule := LinearMap.ker φ.toLinearMap
  lie_mem' x {m} hm := by change φ ⁅x, m⁆ = 0; change φ m = 0 at hm; rw [φ.map_lie, hm, lie_zero]

@[simp, grind =] theorem mem_ker (φ : LieRinehartModuleHom A L M₁ M₂) {m : M₁} :
    m ∈ φ.ker ↔ φ m = 0 := Iff.rfl

/-- Range of a `LieRinehartModuleHom` as a `LieRinehartSubmodule`. -/
def range (φ : LieRinehartModuleHom A L M₁ M₂) : LieRinehartSubmodule A L M₂ where
  toSubmodule := LinearMap.range φ.toLinearMap
  lie_mem' x {m₂} hm₂ := by rcases hm₂ with ⟨m₁, rfl⟩; exact ⟨⁅x, m₁⁆, φ.map_lie x m₁⟩

@[simp, grind =] theorem mem_range (φ : LieRinehartModuleHom A L M₁ M₂) {m₂ : M₂} :
    m₂ ∈ φ.range ↔ ∃ m₁, φ m₁ = m₂ := Iff.rfl
end Basic
end LieRinehartModuleHom
