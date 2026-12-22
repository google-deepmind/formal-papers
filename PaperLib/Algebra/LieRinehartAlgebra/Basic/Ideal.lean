module

public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Equiv
public import Mathlib.Algebra.LieRinehartAlgebra.Subalgebra
public import Mathlib.Algebra.LieRinehartAlgebra.StrictIdeal
public import Mathlib.Algebra.LieRinehartAlgebra.Quotient

/-!
# Lie–Rinehart Subalgebra and Ideal Lattices, Isotropy, Quotients, and First Isomorphism

Building on `PaperLib.Algebra.LieRinehartAlgebra.Basic.Equiv` and Mathlib's
`LieRinehartSubalgebra`, `StrictLieRinehartIdeal`, and `Quotient`, this module develops the
lattice-theoretic and quotient isomorphism theory of Lie–Rinehart rings and algebras `(R, A, L)`
over arbitrary commutative rings:

1. **Complete subalgebra lattice and preimages**:
   `LieRinehartSubalgebra.instCompleteLattice` together with `LieRinehartAlgebra.Hom.range_def` and
   `LieRinehartAlgebra.Hom.comap`.
2. **Vertical ideals and isotropy Lie `A`-algebra**: complete lattice
   `StrictLieRinehartIdeal.instCompleteLattice` on `StrictLieRinehartIdeal A L` whose top element is
   the anchor kernel `LieRinehartAlgebra.isotropy A L`, equipped with its `LieAlgebra A` structure
   `LieRinehartAlgebra.instLieAlgebraIsotropy`.
3. **Quotients and First Isomorphism Theorem**: `LieRinehartAlgebra` instance on `L ⧸ I`,
   universal property `StrictLieRinehartIdeal.liftQ` and `StrictLieRinehartIdeal.liftQEquiv`,
   and the First Isomorphism Theorem `LieRinehartAlgebra.Hom.quotKerEquivRange`.

## Main declarations

- `LieRinehartSubalgebra.instCompleteLattice`, `LieRinehartAlgebra.Hom.range_def`,
  `LieRinehartAlgebra.Hom.comap`, `LieRinehartAlgebra.Hom.ker_def`,
  `LieRinehartAlgebra.Hom.quotKerEquivRange`
- `StrictLieRinehartIdeal.toLieRinehartSubalgebra`, `StrictLieRinehartIdeal.instCompleteLattice`,
  `LieRinehartAlgebra.isotropy`, `LieRinehartAlgebra.instLieAlgebraIsotropy`,
  `LieRinehartAlgebra.instLieRinehartAlgebraQuotient`, `StrictLieRinehartIdeal.liftQ`,
  `StrictLieRinehartIdeal.liftQEquiv`
-/

@[expose] public section

open scoped LieRinehartAlgebra

/-! ### Complete subalgebra lattice, images, and preimages -/

namespace LieRinehartSubalgebra
section CompleteLattice
variable {A L : Type*} [CommRing A] [LieRing L] [Module A L]

/-- Bottom Lie–Rinehart subalgebra `⊥ = {0}`. -/
instance instBot : Bot (LieRinehartSubalgebra A L) := ⟨0⟩

/-- Binary intersection `S₁ ⊓ S₂` of Lie–Rinehart subalgebras. -/
instance instMin : Min (LieRinehartSubalgebra A L) :=
  ⟨fun S₁ S₂ ↦ ⟨S₁.toSubmodule ⊓ S₂.toSubmodule,
    fun hx hy ↦ ⟨S₁.lie_mem hx.1 hy.1, S₂.lie_mem hx.2 hy.2⟩⟩⟩

/-- Arbitrary intersection `sInf S` of Lie–Rinehart subalgebras. -/
instance instInfSet : InfSet (LieRinehartSubalgebra A L) :=
  ⟨fun S ↦ ⟨⨅ T : S, (T : LieRinehartSubalgebra A L).toSubmodule, fun {x y} hx hy ↦ by
    change x ∈ ⨅ T : S, (T : LieRinehartSubalgebra A L).toSubmodule at hx
    change y ∈ ⨅ T : S, (T : LieRinehartSubalgebra A L).toSubmodule at hy
    change ⁅x, y⁆ ∈ ⨅ T : S, (T : LieRinehartSubalgebra A L).toSubmodule
    rw [Submodule.mem_iInf] at hx hy ⊢; exact fun T ↦ T.val.lie_mem (hx T) (hy T)⟩⟩

/-- Arbitrary supremum `sSup S` of Lie–Rinehart subalgebras as intersection of upper bounds. -/
instance instSupSet : SupSet (LieRinehartSubalgebra A L) :=
  ⟨fun S ↦ sInf {T : LieRinehartSubalgebra A L | ∀ U ∈ S, U ≤ T}⟩

/-- Binary join `S₁ ⊔ S₂` of Lie–Rinehart subalgebras. -/
instance instMax : Max (LieRinehartSubalgebra A L) := ⟨fun S₁ S₂ ↦ sSup {S₁, S₂}⟩

@[simp, grind =] theorem mem_bot {x : L} : x ∈ (⊥ : LieRinehartSubalgebra A L) ↔ x = 0 :=
  Submodule.mem_bot A

@[simp, grind =] theorem mem_inf {S₁ S₂ : LieRinehartSubalgebra A L} {x : L} :
    x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl

@[simp, grind =] theorem mem_sInf {S : Set (LieRinehartSubalgebra A L)} {x : L} :
    x ∈ sInf S ↔ ∀ T ∈ S, x ∈ T := by
  change x ∈ (⨅ T : S, (T : LieRinehartSubalgebra A L).toSubmodule) ↔ ∀ T ∈ S, x ∈ T
  rw [Submodule.mem_iInf]; exact ⟨fun h T hT ↦ h ⟨T, hT⟩, fun h ⟨T, hT⟩ ↦ h T hT⟩

@[simp] theorem toSubmodule_bot : (⊥ : LieRinehartSubalgebra A L).toSubmodule = ⊥ := rfl

@[simp] theorem toSubmodule_inf (S₁ S₂ : LieRinehartSubalgebra A L) :
    (S₁ ⊓ S₂).toSubmodule = S₁.toSubmodule ⊓ S₂.toSubmodule := rfl

/-- Complete lattice structure on `LieRinehartSubalgebra A L` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (LieRinehartSubalgebra A L) where
  __ := completeLatticeOfInf (LieRinehartSubalgebra A L) fun _ ↦
    ⟨fun T hT _ hx ↦ mem_sInf.mp hx T hT, fun _ hB _ hx ↦ mem_sInf.mpr fun T hT ↦ hB hT hx⟩
  top := ⊤; le_top _ _ _ := mem_top _ _
  bot := ⊥; bot_le S _ hx := by rw [mem_bot.mp hx]; exact S.zero_mem
  inf := (· ⊓ ·); inf_le_left _ _ _ hx := hx.1; inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sSup := SupSet.sSup
  sup := (· ⊔ ·)
  le_sup_left S₁ S₂ _ hx :=
    mem_sInf.mpr fun T (hT : ∀ V ∈ ({S₁, S₂} : Set _), V ≤ T) ↦ hT S₁ (Or.inl rfl) hx
  le_sup_right S₁ S₂ _ hx :=
    mem_sInf.mpr fun T (hT : ∀ V ∈ ({S₁, S₂} : Set _), V ≤ T) ↦ hT S₂ (Or.inr rfl) hx
  sup_le _ _ T _ _ _ hx := mem_sInf.mp hx T (fun U hU ↦ by rcases hU with rfl | rfl <;> assumption)
end CompleteLattice
end LieRinehartSubalgebra

namespace LieRinehartAlgebra
section SubalgebraOps
variable {R A L₁ L₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L₁] [Module A L₁] [LieRingModule L₁ A] [LieAlgebra R L₁]
  [LieRing L₂] [Module A L₂] [LieRingModule L₂ A] [LieAlgebra R L₂]

/-- The underlying submodule of `Hom.range f` is `LinearMap.range (Hom.toBaseLinearMap f)`. -/
theorem Hom.range_def (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) :
    (Hom.range f).toSubmodule = LinearMap.range (Hom.toBaseLinearMap f) := by
  ext y
  rw [LieRinehartSubalgebra.mem_toSubmodule, Hom.mem_range, LinearMap.mem_range]
  rfl

/-- Preimage of a Lie–Rinehart subalgebra `S` along a base-preserving morphism `f`. -/
def Hom.comap (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (S : LieRinehartSubalgebra A L₂) :
    LieRinehartSubalgebra A L₁ where
  toSubmodule := S.toSubmodule.comap (Hom.toBaseLinearMap f)
  lie_mem' {x y} hx hy := by change f ⁅x, y⁆ ∈ S; rw [f.map_lie]; exact S.lie_mem hx hy

/-- The underlying submodule of `Hom.comap f S` is the linear preimage of `S.toSubmodule`. -/
theorem Hom.comap_def (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (S : LieRinehartSubalgebra A L₂) :
    (Hom.comap f S).toSubmodule = S.toSubmodule.comap (Hom.toBaseLinearMap f) := rfl

@[simp, grind =] theorem Hom.mem_comap_iff (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂)
    (S : LieRinehartSubalgebra A L₂) {x : L₁} : x ∈ Hom.comap f S ↔ f x ∈ S := Iff.rfl
end SubalgebraOps
end LieRinehartAlgebra

/-! ### Vertical Lie–Rinehart ideals, isotropy Lie `A`-algebra, quotients, and First Isomorphism -/

namespace StrictLieRinehartIdeal
section Basic
variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]

/-- Every strict Lie–Rinehart ideal is in particular a Lie–Rinehart subalgebra. -/
def toLieRinehartSubalgebra (I : StrictLieRinehartIdeal A L) : LieRinehartSubalgebra A L :=
  ⟨I.toSubmodule, fun {x _} _ hy ↦ LieRinehartAlgebra.lie_mem_of_right x hy⟩

/-- `I.toLieRinehartSubalgebra` has the same underlying `A`-submodule as `I`. -/
theorem toLieRinehartSubalgebra_def (I : StrictLieRinehartIdeal A L) :
    I.toLieRinehartSubalgebra.toSubmodule = I.toSubmodule := rfl

@[simp, grind =] theorem mem_toLieRinehartSubalgebra {I : StrictLieRinehartIdeal A L} {x : L} :
    x ∈ I.toLieRinehartSubalgebra ↔ x ∈ I := Iff.rfl

/-- Zero Lie–Rinehart ideal `⊥ = {0}`. -/
instance instBot : Bot (StrictLieRinehartIdeal A L) := ⟨0⟩

/-- Binary intersection `I ⊓ J` of strict Lie–Rinehart ideals. -/
instance instMin : Min (StrictLieRinehartIdeal A L) :=
  ⟨fun I J ↦ ⟨I.toSubmodule ⊓ J.toSubmodule,
    fun {_ y} hx ↦ ⟨LieRinehartAlgebra.lie_mem_of_left hx.1 y,
      LieRinehartAlgebra.lie_mem_of_left hx.2 y⟩,
    fun _ a hy ↦ LieRinehartAlgebra.isotropic hy.1 a⟩⟩

@[simp, grind =] theorem mem_bot {x : L} : x ∈ (⊥ : StrictLieRinehartIdeal A L) ↔ x = 0 :=
  Submodule.mem_bot A

@[simp, grind =] theorem mem_inf {I J : StrictLieRinehartIdeal A L} {x : L} :
    x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl
end Basic

section CompleteLattice
variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L]

/-- Top strict Lie–Rinehart ideal `⊤`, equal to the isotropy kernel
`{y : L | ∀ a : A, ⁅y, a⁆ = 0}`. -/
instance instTop : Top (StrictLieRinehartIdeal A L) :=
  ⟨{ toSubmodule :=
       { carrier := {y : L | ∀ a : A, ⁅y, a⁆ = 0}
         add_mem' := fun hx hy a ↦ by rw [add_lie, hx a, hy a, add_zero]
         zero_mem' := fun a ↦ zero_lie a
         smul_mem' := fun c _ hx a ↦ by rw [LieRinehartRing.lie_smul_eq_mul, hx a, mul_zero] }
     lie_mem_of_left' := fun {x y} hx a ↦ by
       rw [← lie_skew x y, neg_lie, lie_lie, hx a, lie_zero, hx ⁅y, a⁆, sub_self, neg_zero]
     isotropic' := fun _ a hx ↦ hx a }⟩

/-- Arbitrary intersection `sInf S` of strict Lie–Rinehart ideals inside a Lie–Rinehart ring
`(A, L)`. -/
instance instInfSet : InfSet (StrictLieRinehartIdeal A L) :=
  ⟨fun S ↦
    { toSubmodule := (⊤ : StrictLieRinehartIdeal A L).toSubmodule ⊓
        ⨅ I : S, (I : StrictLieRinehartIdeal A L).toSubmodule
      lie_mem_of_left' := fun {x y} hx ↦ by
        refine ⟨LieRinehartAlgebra.lie_mem_of_left hx.1 y, ?_⟩
        have hxS : x ∈ ⨅ I : S, (I : StrictLieRinehartIdeal A L).toSubmodule := hx.2
        change ⁅x, y⁆ ∈ ⨅ I : S, (I : StrictLieRinehartIdeal A L).toSubmodule
        rw [Submodule.mem_iInf] at hxS ⊢
        exact fun I ↦ LieRinehartAlgebra.lie_mem_of_left (hxS I) y
      isotropic' := fun _ a hx ↦ LieRinehartAlgebra.isotropic hx.1 a }⟩

/-- Arbitrary supremum `sSup S` of strict Lie–Rinehart ideals. -/
instance instSupSet : SupSet (StrictLieRinehartIdeal A L) :=
  ⟨fun S ↦ sInf {J : StrictLieRinehartIdeal A L | ∀ I ∈ S, I ≤ J}⟩

/-- Binary supremum `I ⊔ J` of strict Lie–Rinehart ideals. -/
instance instMax : Max (StrictLieRinehartIdeal A L) := ⟨fun I J ↦ sSup {I, J}⟩

@[simp, grind =] theorem mem_top_iff {x : L} :
    x ∈ (⊤ : StrictLieRinehartIdeal A L) ↔ ∀ a : A, ⁅x, a⁆ = 0 := Iff.rfl

@[simp, grind =] theorem mem_sInf {S : Set (StrictLieRinehartIdeal A L)} {x : L} :
    x ∈ sInf S ↔ (∀ a : A, ⁅x, a⁆ = 0) ∧ ∀ I ∈ S, x ∈ I := by
  change x ∈ (⊤ : StrictLieRinehartIdeal A L).toSubmodule ∧
    x ∈ (⨅ I : S, (I : StrictLieRinehartIdeal A L).toSubmodule) ↔ _
  rw [LieRinehartAlgebra.mem_toSubmodule, mem_top_iff, Submodule.mem_iInf]
  exact and_congr_right' ⟨fun h I hI ↦ h ⟨I, hI⟩, fun h ⟨I, hI⟩ ↦ h I hI⟩

/-- Complete lattice structure on `StrictLieRinehartIdeal A L` with `⊤ = isotropy A L`. -/
instance instCompleteLattice : CompleteLattice (StrictLieRinehartIdeal A L) where
  __ := completeLatticeOfInf (StrictLieRinehartIdeal A L) fun _ ↦
    ⟨fun I hI _ hx ↦ (mem_sInf.mp hx).2 I hI,
     fun J hJ _ hx ↦ mem_sInf.mpr ⟨fun a ↦ LieRinehartAlgebra.isotropic hx a, fun I hI ↦ hJ hI hx⟩⟩
  top := ⊤; le_top _ _ hx a := LieRinehartAlgebra.isotropic hx a
  bot := ⊥; bot_le I _ hx := by rw [mem_bot.mp hx]; exact zero_mem I
  inf := (· ⊓ ·); inf_le_left _ _ _ hx := hx.1; inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sSup := SupSet.sSup
  sup := (· ⊔ ·)
  le_sup_left I J _ hx := mem_sInf.mpr ⟨fun a ↦ LieRinehartAlgebra.isotropic hx a,
    fun K (hK : ∀ U ∈ ({I, J} : Set _), U ≤ K) ↦ hK I (Or.inl rfl) hx⟩
  le_sup_right I J _ hx := mem_sInf.mpr ⟨fun a ↦ LieRinehartAlgebra.isotropic hx a,
    fun K (hK : ∀ U ∈ ({I, J} : Set _), U ≤ K) ↦ hK J (Or.inr rfl) hx⟩
  sup_le _ _ K _ _ _ hx :=
    (mem_sInf.mp hx).2 K (fun U hU ↦ by rcases hU with rfl | rfl <;> assumption)
end CompleteLattice
end StrictLieRinehartIdeal

namespace LieRinehartAlgebra
section Isotropy
variable (A L : Type*) [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L]

/-- The isotropy Lie–Rinehart ideal `Iso_A(L) = {x : L | ∀ a : A, ⁅x, a⁆ = 0}` (anchor kernel). -/
def isotropy : StrictLieRinehartIdeal A L := ⊤

/-- `isotropy A L` is definitionally the top strict Lie–Rinehart ideal
`⊤ : StrictLieRinehartIdeal A L`. -/
theorem isotropy_def : isotropy A L = (⊤ : StrictLieRinehartIdeal A L) := rfl

variable {A L}

@[simp, grind =] theorem mem_isotropy_iff {x : L} : x ∈ isotropy A L ↔ ∀ a : A, ⁅x, a⁆ = 0 :=
  Iff.rfl

/-- Right `A`-linearity of the Lie bracket on the isotropy ideal. -/
theorem isotropy_lie_smul {x : L} (hx : x ∈ isotropy A L) (a : A) (y : L) :
    ⁅x, a • y⁆ = a • ⁅x, y⁆ := by
  rw [LieRinehartRing.leibniz_smul_right, mem_isotropy_iff.mp hx a, zero_smul, add_zero]

/-- Left `A`-linearity of the Lie bracket on the isotropy ideal. -/
theorem isotropy_smul_lie (a : A) (x : L) {y : L} (hy : y ∈ isotropy A L) :
    ⁅a • x, y⁆ = a • ⁅x, y⁆ := by
  rw [LieRinehartRing.smul_lie_left, mem_isotropy_iff.mp hy a, zero_smul, sub_zero]

/-- The restricted Lie bracket on `(isotropy A L).toLieRinehartSubalgebra` is `A`-bilinear, making
the isotropy subalgebra a Lie `A`-algebra. -/
instance instLieAlgebraIsotropy : LieAlgebra A (isotropy A L).toLieRinehartSubalgebra where
  lie_smul a x y :=
    Subtype.ext <|
      isotropy_lie_smul (StrictLieRinehartIdeal.mem_toLieRinehartSubalgebra.mp x.property) a y.val
end Isotropy

section QuotientInstances
variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieAlgebra R L]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L] (s : StrictLieRinehartIdeal A L)

/-- Scalar tower `IsScalarTower R A (L ⧸ s)` inherited from `L`. -/
instance instIsScalarTowerQuotient : IsScalarTower R A (L ⧸ s) :=
  Submodule.Quotient.isScalarTower s.toSubmodule A

/-- Induced `R`-linear Lie module action of `L ⧸ s` on `A`. -/
instance instLieModuleQuotient : LieModule R (L ⧸ s) A where
  smul_lie r u a := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective s.toSubmodule u
    change ⁅r • LieRinehartAlgebra.mkQ s x, a⁆ = r • ⁅LieRinehartAlgebra.mkQ s x, a⁆
    rw [← LieRinehartAlgebra.mk'_apply (R := R), ← (LieRinehartAlgebra.mk' s R).map_smul r x]
    simp_rw [LieRinehartAlgebra.mk'_apply]
    exact smul_lie r x a
  lie_smul r u a := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective s.toSubmodule u
    exact lie_smul r x a

/-- Induced `LieRinehartAlgebra R A (L ⧸ s)` structure on the quotient by a strict Lie–Rinehart
ideal. -/
instance instLieRinehartAlgebraQuotient : LieRinehartAlgebra R A (L ⧸ s) where
end QuotientInstances
end LieRinehartAlgebra

namespace StrictLieRinehartIdeal
section QuotientMorphism
variable {R A L L₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieAlgebra R L]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
  [LieRing L₂] [Module A L₂] [LieRingModule L₂ A] [LieAlgebra R L₂]

/-- Descend a base-preserving morphism `f : L →ₗ⁅AlgHom.id R A⁆ L₂` vanishing on `I` to
`(L ⧸ I) →ₗ⁅AlgHom.id R A⁆ L₂`. -/
def liftQ (I : StrictLieRinehartIdeal A L) (f : L →ₗ⁅AlgHom.id R A⁆ L₂) (hf : ∀ x ∈ I, f x = 0) :
    (L ⧸ I) →ₗ⁅AlgHom.id R A⁆ L₂ :=
  let φ : (L ⧸ I.toSubmodule) →ₗ[A] L₂ :=
    I.toSubmodule.liftQ (LieRinehartAlgebra.Hom.toBaseLinearMap f)
      (fun x hx ↦ LinearMap.mem_ker.mpr (show LieRinehartAlgebra.Hom.toBaseLinearMap f x = 0 from
        hf x hx))
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := fun r u ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule u
      change φ (r • LieRinehartAlgebra.mkQ I x) = r • f x
      rw [← LieRinehartAlgebra.mk'_apply (R := R), ← (LieRinehartAlgebra.mk' I R).map_smul r x,
        LieRinehartAlgebra.mk'_apply]
      exact f.map_smul r x
    map_lie' := fun {u v} ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule u
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule v
      change φ ⁅LieRinehartAlgebra.mkQ I x, LieRinehartAlgebra.mkQ I y⁆ = ⁅f x, f y⁆
      rw [← LieRinehartAlgebra.mkQ_bracket]
      exact f.map_lie x y
    map_smul_apply' := fun a u ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule u
      exact φ.map_smul a (Submodule.Quotient.mk x)
    apply_lie' := fun a u ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule u
      change (AlgHom.id R A) ⁅LieRinehartAlgebra.mkQ I x, a⁆ = ⁅f x, (AlgHom.id R A) a⁆
      exact f.apply_lie a x }

@[simp, grind =] theorem liftQ_mkQ (I : StrictLieRinehartIdeal A L) (f : L →ₗ⁅AlgHom.id R A⁆ L₂)
    (hf : ∀ x ∈ I, f x = 0) (x : L) :
    I.liftQ f hf (LieRinehartAlgebra.mkQ I x) = f x := rfl

@[simp, grind =] theorem mk'_comp_liftQ (I : StrictLieRinehartIdeal A L)
    (f : L →ₗ⁅AlgHom.id R A⁆ L₂) (hf : ∀ x ∈ I, f x = 0) :
    (LieRinehartAlgebra.mk' I R).comp (I.liftQ f hf) = f := by
  ext x
  change I.liftQ f hf ((LieRinehartAlgebra.mk' I R) x) = f x
  rw [LieRinehartAlgebra.mk'_apply, liftQ_mkQ]

/-- Universal property equivalence for quotients by a strict Lie–Rinehart ideal: base-preserving
morphisms `(L ⧸ I) →ₗ⁅AlgHom.id R A⁆ L₂` correspond bijectively via precomposition with
`LieRinehartAlgebra.mk' I R` to base-preserving morphisms `L →ₗ⁅AlgHom.id R A⁆ L₂` vanishing on
`I`. -/
def liftQEquiv (I : StrictLieRinehartIdeal A L) :
    ((L ⧸ I) →ₗ⁅AlgHom.id R A⁆ L₂) ≃ {f : L →ₗ⁅AlgHom.id R A⁆ L₂ // ∀ x ∈ I, f x = 0} where
  toFun g := ⟨(LieRinehartAlgebra.mk' I R).comp g, fun x hx ↦ by
    change g ((LieRinehartAlgebra.mk' I R) x) = 0
    rw [LieRinehartAlgebra.mk'_apply, LieRinehartAlgebra.mkQ_eq_zero.mpr hx, g.map_zero]⟩
  invFun f := I.liftQ f.val f.property
  left_inv g := by
    ext q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule q
    change (I.liftQ ((LieRinehartAlgebra.mk' I R).comp g) _) (LieRinehartAlgebra.mkQ I x) =
      g (LieRinehartAlgebra.mkQ I x)
    have hl : (I.liftQ ((LieRinehartAlgebra.mk' I R).comp g) (fun x hx ↦ by
        change g ((LieRinehartAlgebra.mk' I R) x) = 0
        rw [LieRinehartAlgebra.mk'_apply, LieRinehartAlgebra.mkQ_eq_zero.mpr hx, g.map_zero]))
        (LieRinehartAlgebra.mkQ I x) = ((LieRinehartAlgebra.mk' I R).comp g) x := rfl
    rw [hl]
    change g ((LieRinehartAlgebra.mk' I R) x) = g (LieRinehartAlgebra.mkQ I x)
    rw [LieRinehartAlgebra.mk'_apply]
  right_inv f := Subtype.ext <| I.mk'_comp_liftQ f.val f.property

@[simp, grind =] theorem liftQEquiv_apply (I : StrictLieRinehartIdeal A L)
    (g : (L ⧸ I) →ₗ⁅AlgHom.id R A⁆ L₂) :
    (I.liftQEquiv g).val = (LieRinehartAlgebra.mk' I R).comp g := rfl

@[simp, grind =] theorem liftQEquiv_symm_apply (I : StrictLieRinehartIdeal A L)
    (f : {f : L →ₗ⁅AlgHom.id R A⁆ L₂ // ∀ x ∈ I, f x = 0}) :
    I.liftQEquiv.symm f = I.liftQ f.val f.property := rfl
end QuotientMorphism
end StrictLieRinehartIdeal

namespace LieRinehartAlgebra
section FirstIsomorphism
variable {R A L₁ L₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L₁] [Module A L₁] [LieRingModule L₁ A] [LieAlgebra R L₁]
  [LieRing L₂] [Module A L₂] [LieRingModule L₂ A] [LieAlgebra R L₂]

/-- The underlying submodule of `Hom.ker f` is `LinearMap.ker (Hom.toBaseLinearMap f)`. -/
theorem Hom.ker_def (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) :
    (Hom.ker f).toSubmodule = LinearMap.ker (Hom.toBaseLinearMap f) := by
  ext x
  rw [LieRinehartAlgebra.mem_toSubmodule, Hom.mem_ker, LinearMap.mem_ker]
  rfl

/-- Corestriction of a base-preserving Lie–Rinehart morphism `f` onto its image `Hom.range f`. -/
def Hom.rangeRestrict [LieRinehartRing A L₂] [LieRinehartAlgebra R A L₂]
    (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) : L₁ →ₗ⁅AlgHom.id R A⁆ Hom.range f where
  toFun x := ⟨f x, (Hom.mem_range f).mpr ⟨x, rfl⟩⟩
  map_add' x y := Subtype.ext (f.map_add x y); map_smul' r x := Subtype.ext (f.map_smul r x)
  map_lie' {x y} := Subtype.ext (f.map_lie x y)
  map_smul_apply' a x := Subtype.ext (f.map_smul_id a x); apply_lie' a x := f.apply_lie a x

@[simp, grind =] theorem Hom.coe_rangeRestrict_apply [LieRinehartRing A L₂]
    [LieRinehartAlgebra R A L₂] (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (x : L₁) :
    (Hom.rangeRestrict f x : L₂) = f x := rfl

/-- **First Isomorphism Theorem for Lie–Rinehart algebras**: for every base-preserving morphism
`f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂`, `L₁ ⧸ Hom.ker f` is canonically equivalent over `AlgEquiv.refl`
to `Hom.range f`. -/
noncomputable def Hom.quotKerEquivRange [LieRinehartRing A L₁] [LieRinehartAlgebra R A L₁]
    [LieRinehartRing A L₂] [LieRinehartAlgebra R A L₂] (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) :
    (L₁ ⧸ Hom.ker f) ≃ₗ⁅(AlgEquiv.refl : A ≃ₐ[R] A)⁆ Hom.range f :=
  Equiv.ofBijective
    ((Hom.ker f).liftQ (Hom.rangeRestrict f) fun _ hx ↦ Subtype.ext ((Hom.mem_ker f).mp hx))
    ⟨fun u v huv ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (Hom.ker f).toSubmodule u
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (Hom.ker f).toSubmodule v
      change LieRinehartAlgebra.mkQ (Hom.ker f) x = LieRinehartAlgebra.mkQ (Hom.ker f) y
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, LieRinehartAlgebra.mkQ_eq_zero,
        Hom.mem_ker, map_sub, sub_eq_zero]
      exact congrArg Subtype.val huv,
     fun y ↦ by
      obtain ⟨x, hx⟩ := (Hom.mem_range f).mp y.property
      exact ⟨LieRinehartAlgebra.mkQ (Hom.ker f) x, Subtype.ext hx⟩⟩

@[simp, grind =] theorem Hom.coe_quotKerEquivRange_of [LieRinehartRing A L₁]
    [LieRinehartAlgebra R A L₁] [LieRinehartRing A L₂] [LieRinehartAlgebra R A L₂]
    (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (x : L₁) :
    (Hom.quotKerEquivRange f (LieRinehartAlgebra.mkQ (Hom.ker f) x) : L₂) = f x := rfl
end FirstIsomorphism
end LieRinehartAlgebra
