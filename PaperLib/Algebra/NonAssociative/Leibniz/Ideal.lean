module

public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Left Leibniz Subalgebras, Ideals, Quotients, Centers, and Schur Bounds

This module develops the substructure, quotient, central, and derived-ideal theory of left
Leibniz algebras over arbitrary commutative rings, together with Lie algebra bridges, Schur
dimension bounds over arbitrary fields without assuming global finite-dimensionality, and a
canonical two-dimensional non-Lie non-symmetric witness.

## Main declarations

- `LeftLeibnizSubalgebra`: left Leibniz subalgebras over `R`, with `CompleteLattice`, induced
  `LeftLeibnizRing`/`LeftLeibnizAlgebra` structure, and `LeftLeibnizSubalgebra.incl`.
- `LeftLeibnizIdeal`, `LeibnizHom.ker`, `LeftLeibnizAlgebra.leibnizKernelIdeal`: two-sided ideals
  with full `CompleteLattice`, `toLeftLeibnizSubalgebra`, `incl`, `map`, `comap`, and the Leibniz
  kernel ideal.
- `LeftLeibnizIdeal.Quotient`, `LeftLeibnizIdeal.mkQ`, `LeftLeibnizIdeal.liftQ`,
  `LeftLeibnizIdeal.mapQ`, `LeftLeibnizIdeal.quotientQuotientEquivQuotient`,
  `LeftLeibnizIdeal.Quotient.toLieRingOfQuotient`: quotient left Leibniz algebras, universal
  factorization, isomorphism correspondence, and Lie criterion when `leibnizKernel ≤ I`.
- `LeftLeibnizAlgebra.bracketSubmodule`, `LeftLeibnizAlgebra.leftCenter`,
  `LeftLeibnizAlgebra.rightCenter`, `LeftLeibnizAlgebra.center`,
  `LeftLeibnizAlgebra.derivedIdeal`: bracket of submodules, left/right/two-sided centers, and
  derived ideal.
- `LieSubalgebra.toLeftLeibnizSubalgebra`, `LieIdeal.toLeftLeibnizIdeal`,
  `LeftLeibnizIdeal.toLieIdeal`, `LeftLeibnizAlgebra.center_toSubmodule_eq_lieCenter`,
  `LeftLeibnizAlgebra.derivedIdeal_toSubmodule_eq_derivedSeries_one`,
  `LeftLeibnizIdeal.Quotient.lieEquivQuotient`: Lie algebra bridges.
- `LeftLeibnizAlgebra.finiteDimensional_derivedIdeal_of_codim_left_right`,
  `LeftLeibnizAlgebra.finiteDimensional_derivedIdeal_of_finiteDimensional_quotient_center`,
  `LieAlgebra.finiteDimensional_derivedSeries_one_of_finiteDimensional_quotient_center`:
  Schur bounds for left Leibniz and Lie algebras.
- `LeftLeibnizWitness`: concrete 2-dimensional non-Lie left Leibniz algebra separating left and
  right centers and showing the right center need not be a two-sided ideal.

## References

* Aleksandr A. Pypka, *Relationships between the generalized central series of Leibniz
  algebras*, arXiv:2105.02610 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w w₁

/-! ### Left Leibniz subalgebras -/

/-- A left Leibniz subalgebra of a left Leibniz `R`-algebra `L` is an `R`-submodule closed under
the left Leibniz bracket. -/
structure LeftLeibnizSubalgebra (R : Type u) (L : Type v) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] extends Submodule R L where
  /-- A left Leibniz subalgebra is closed under the left Leibniz bracket. -/
  lie_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → ⁅x, y⁆ ∈ carrier

namespace LeftLeibnizSubalgebra

section Basic

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- `SetLike` instance on `LeftLeibnizSubalgebra`. -/
instance instSetLike : SetLike (LeftLeibnizSubalgebra R L) L where
  coe K := K.carrier
  coe_injective K₁ K₂ h := by
    rcases K₁ with ⟨⟨⟩⟩; rcases K₂ with ⟨⟨⟩⟩; congr; exact SetLike.coe_injective h

/-- Coercion from a left Leibniz subalgebra to its underlying `R`-submodule. -/
instance (priority := mid) instCoeOutSubmodule :
    CoeOut (LeftLeibnizSubalgebra R L) (Submodule R L) :=
  ⟨LeftLeibnizSubalgebra.toSubmodule⟩

/-- `PartialOrder` instance on `LeftLeibnizSubalgebra` induced by set inclusion. -/
instance instPartialOrder : PartialOrder (LeftLeibnizSubalgebra R L) :=
  .ofSetLike (LeftLeibnizSubalgebra R L)

/-- `AddSubgroupClass` instance on `LeftLeibnizSubalgebra`. -/
instance instAddSubgroupClass : AddSubgroupClass (LeftLeibnizSubalgebra R L) L where
  add_mem := Submodule.add_mem _
  zero_mem K := K.zero_mem'
  neg_mem {K} _ hx := show -_ ∈ K.toSubmodule from neg_mem hx

/-- `SMulMemClass` instance on `LeftLeibnizSubalgebra`. -/
instance instSMulMemClass : SMulMemClass (LeftLeibnizSubalgebra R L) R L where
  smul_mem {K} := SMulMemClass.smul_mem (s := K.toSubmodule)

/-- Every left Leibniz subalgebra is a left Leibniz ring under the restricted operations. -/
instance instLeftLeibnizRing (K : LeftLeibnizSubalgebra R L) : LeftLeibnizRing ↥K where
  bracket x y := ⟨⁅x.val, y.val⁆, K.lie_mem' x.property y.property⟩
  add_lie _ _ _ := Subtype.ext (LeftLeibnizRing.add_lie _ _ _)
  lie_add _ _ _ := Subtype.ext (LeftLeibnizRing.lie_add _ _ _)
  leibniz_lie _ _ _ := Subtype.ext (LeftLeibnizRing.leibniz_lie _ _ _)

/-- Every left Leibniz subalgebra is a left Leibniz `R`-algebra under the restricted operations. -/
instance instLeftLeibnizAlgebra (K : LeftLeibnizSubalgebra R L) : LeftLeibnizAlgebra R ↥K where
  smul_lie _ _ _ := Subtype.ext (LeftLeibnizAlgebra.smul_lie _ _ _)
  lie_smul _ _ _ := Subtype.ext (LeftLeibnizAlgebra.lie_smul _ _ _)

@[simp, norm_cast] theorem coe_bracket (K : LeftLeibnizSubalgebra R L) (x y : K) :
    ((⁅x, y⁆ : K) : L) = ⁅(x : L), (y : L)⁆ := rfl

@[simp] theorem mem_toSubmodule (K : LeftLeibnizSubalgebra R L) {x : L} :
    x ∈ K.toSubmodule ↔ x ∈ K := Iff.rfl

@[simp] theorem mem_mk_iff (p : Submodule R L) (h) {x : L} :
    x ∈ (⟨p, h⟩ : LeftLeibnizSubalgebra R L) ↔ x ∈ p := Iff.rfl

@[simp] theorem toSubmodule_mk (p : Submodule R L) (h) :
    (⟨p, h⟩ : LeftLeibnizSubalgebra R L).toSubmodule = p := rfl

@[ext] theorem ext {K₁ K₂ : LeftLeibnizSubalgebra R L} (h : ∀ x, x ∈ K₁ ↔ x ∈ K₂) : K₁ = K₂ :=
  SetLike.ext h

/-- Injectivity of the forgetful map `toSubmodule` on `LeftLeibnizSubalgebra`. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : LeftLeibnizSubalgebra R L → Submodule R L) :=
  fun _ _ h ↦ by ext x; rw [← mem_toSubmodule, ← mem_toSubmodule, h]

@[simp] theorem toSubmodule_inj {K₁ K₂ : LeftLeibnizSubalgebra R L} :
    K₁.toSubmodule = K₂.toSubmodule ↔ K₁ = K₂ := toSubmodule_injective.eq_iff

/-- Ordering on left Leibniz subalgebras agrees with inclusion of sets. -/
theorem le_def {K₁ K₂ : LeftLeibnizSubalgebra R L} : K₁ ≤ K₂ ↔ (K₁ : Set L) ⊆ K₂ := Iff.rfl

@[simp] theorem toSubmodule_le_toSubmodule {K₁ K₂ : LeftLeibnizSubalgebra R L} :
    K₁.toSubmodule ≤ K₂.toSubmodule ↔ K₁ ≤ K₂ := Iff.rfl

/-- Closure of a left Leibniz subalgebra under the bracket. -/
theorem lie_mem (K : LeftLeibnizSubalgebra R L) {x y : L} (hx : x ∈ K) (hy : y ∈ K) :
    ⁅x, y⁆ ∈ K := K.lie_mem' hx hy

/-- Bottom left Leibniz subalgebra `{0}`. -/
instance instBot : Bot (LeftLeibnizSubalgebra R L) where
  bot :=
    { toSubmodule := ⊥
      lie_mem' := fun hx _ ↦ by
        rw [(Submodule.mem_bot R).mp hx, LeftLeibnizRing.zero_lie]; exact Submodule.zero_mem _ }

/-- Zero element `⊥` of `LeftLeibnizSubalgebra R L`. -/
instance instZero : Zero (LeftLeibnizSubalgebra R L) := ⟨⊥⟩

/-- `LeftLeibnizSubalgebra R L` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (LeftLeibnizSubalgebra R L) := ⟨⊥⟩

/-- Top left Leibniz subalgebra `L`. -/
instance instTop : Top (LeftLeibnizSubalgebra R L) where
  top := { toSubmodule := ⊤, lie_mem' := fun _ _ ↦ Set.mem_univ _ }

/-- Binary infimum `K₁ ⊓ K₂` of left Leibniz subalgebras. -/
instance instMin : Min (LeftLeibnizSubalgebra R L) where
  min K₁ K₂ :=
    { K₁.toSubmodule ⊓ K₂.toSubmodule with
      lie_mem' := fun hx hy ↦ ⟨K₁.lie_mem hx.1 hy.1, K₂.lie_mem hx.2 hy.2⟩ }

/-- Arbitrary infimum `sInf S` of a set of left Leibniz subalgebras. -/
instance instInfSet : InfSet (LeftLeibnizSubalgebra R L) where
  sInf S :=
    { sInf (toSubmodule '' S) with
      lie_mem' := fun {x y} hx hy ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx hy ⊢
        exact fun K hK ↦ K.lie_mem (hx K hK) (hy K hK) }

@[simp] theorem bot_toSubmodule : (⊥ : LeftLeibnizSubalgebra R L).toSubmodule = ⊥ := rfl

@[simp] theorem mem_bot {x : L} : x ∈ (⊥ : LeftLeibnizSubalgebra R L) ↔ x = 0 := Submodule.mem_bot R

@[simp] theorem top_toSubmodule : (⊤ : LeftLeibnizSubalgebra R L).toSubmodule = ⊤ := rfl

@[simp] theorem mem_top (x : L) : x ∈ (⊤ : LeftLeibnizSubalgebra R L) := trivial

@[simp] theorem inf_toSubmodule (K₁ K₂ : LeftLeibnizSubalgebra R L) :
    (K₁ ⊓ K₂).toSubmodule = K₁.toSubmodule ⊓ K₂.toSubmodule := rfl

@[simp] theorem mem_inf {K₁ K₂ : LeftLeibnizSubalgebra R L} {x : L} :
    x ∈ K₁ ⊓ K₂ ↔ x ∈ K₁ ∧ x ∈ K₂ := Iff.rfl

@[simp] theorem sInf_toSubmodule (S : Set (LeftLeibnizSubalgebra R L)) :
    (sInf S).toSubmodule = sInf (toSubmodule '' S) := rfl

@[simp] theorem coe_sInf (S : Set (LeftLeibnizSubalgebra R L)) :
    ((sInf S : LeftLeibnizSubalgebra R L) : Set L) = ⋂ K ∈ S, (K : Set L) := by
  ext x; simp only [SetLike.mem_coe, ← mem_toSubmodule, sInf_toSubmodule, Submodule.mem_sInf,
    Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Set.mem_iInter]

theorem sInf_glb (S : Set (LeftLeibnizSubalgebra R L)) : IsGLB S (sInf S) := by
  have h : ∀ K K' : LeftLeibnizSubalgebra R L, (K : Set L) ≤ K' ↔ K ≤ K' := fun _ _ ↦ Iff.rfl
  apply IsGLB.of_image @h; simp only [coe_sInf]; exact isGLB_biInf

/-- Complete lattice instance on `LeftLeibnizSubalgebra R L`. -/
instance instCompleteLattice : CompleteLattice (LeftLeibnizSubalgebra R L) :=
  { completeLatticeOfInf _ sInf_glb with
    bot := ⊥, bot_le := fun K _ hx ↦ by rw [mem_bot.mp hx]; exact zero_mem K
    top := ⊤, le_top := fun _ _ _ ↦ trivial
    inf := (· ⊓ ·), le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right }

/-- Canonical inclusion homomorphism `K → L` of a left Leibniz subalgebra. -/
def incl (K : LeftLeibnizSubalgebra R L) : LeibnizHom R ↥K L where
  toLinearMap := K.toSubmodule.subtype
  map_lie' _ _ := rfl

@[simp] theorem toLinearMap_incl (K : LeftLeibnizSubalgebra R L) :
    (K.incl : ↥K →ₗ[R] L) = K.toSubmodule.subtype := rfl

@[simp, grind =] theorem incl_apply (K : LeftLeibnizSubalgebra R L) (x : K) : K.incl x = x := rfl

@[simp] theorem coe_incl (K : LeftLeibnizSubalgebra R L) : ⇑K.incl = ((↑) : K → L) := rfl

/-- The inclusion homomorphism `K.incl` is injective. -/
theorem incl_injective (K : LeftLeibnizSubalgebra R L) : Function.Injective K.incl :=
  Subtype.coe_injective

end Basic

section Hom

variable {R : Type u} {L : Type v} {L₂ : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]

/-- Preimage of a left Leibniz subalgebra under a `LeibnizHom`. -/
def comap (f : LeibnizHom R L L₂) (K₂ : LeftLeibnizSubalgebra R L₂) :
    LeftLeibnizSubalgebra R L where
  toSubmodule := K₂.toSubmodule.comap f.toLinearMap
  lie_mem' {x y} hx hy := by
    change f ⁅x, y⁆ ∈ K₂; rw [f.map_lie]; exact K₂.lie_mem hx hy

@[simp] theorem mem_comap (f : LeibnizHom R L L₂) (K₂ : LeftLeibnizSubalgebra R L₂) {x : L} :
    x ∈ K₂.comap f ↔ f x ∈ K₂ := Iff.rfl

@[simp] theorem comap_toSubmodule (f : LeibnizHom R L L₂) (K₂ : LeftLeibnizSubalgebra R L₂) :
    (K₂.comap f).toSubmodule = K₂.toSubmodule.comap f.toLinearMap := rfl

/-- Forward image of a left Leibniz subalgebra under a `LeibnizHom`. -/
def map (f : LeibnizHom R L L₂) (K : LeftLeibnizSubalgebra R L) :
    LeftLeibnizSubalgebra R L₂ where
  toSubmodule := K.toSubmodule.map f.toLinearMap
  lie_mem' {x y} hx hy := by
    obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨⁅x', y'⁆, K.lie_mem hx' hy', f.map_lie x' y'⟩

@[simp] theorem mem_map (f : LeibnizHom R L L₂) (K : LeftLeibnizSubalgebra R L) {x : L₂} :
    x ∈ K.map f ↔ ∃ y ∈ K, f y = x := Submodule.mem_map

@[simp] theorem map_toSubmodule (f : LeibnizHom R L L₂) (K : LeftLeibnizSubalgebra R L) :
    (K.map f).toSubmodule = K.toSubmodule.map f.toLinearMap := rfl

/-- The range of the inclusion map `K.incl` equals `K.toSubmodule`. -/
theorem incl_range (K : LeftLeibnizSubalgebra R L) :
    LinearMap.range (K.incl : ↥K →ₗ[R] L) = K.toSubmodule := K.toSubmodule.range_subtype

end Hom

end LeftLeibnizSubalgebra

/-! ### Left Leibniz ideals, kernels, and quotients -/

/-- A two-sided ideal of a left Leibniz `R`-algebra `L` is an `R`-submodule closed under left and
right multiplication by arbitrary ambient elements of `L`. -/
structure LeftLeibnizIdeal (R : Type u) (L : Type v) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] extends Submodule R L where
  /-- Closure under right multiplication: if `x ∈ I`, then `⁅x, y⁆ ∈ I`. -/
  lie_mem_left' : ∀ {x y : L}, x ∈ carrier → ⁅x, y⁆ ∈ carrier
  /-- Closure under left multiplication: if `y ∈ I`, then `⁅x, y⁆ ∈ I`. -/
  lie_mem_right' : ∀ {x y : L}, y ∈ carrier → ⁅x, y⁆ ∈ carrier

namespace LeftLeibnizIdeal

section Basic

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- `SetLike` instance on `LeftLeibnizIdeal`. -/
instance instSetLike : SetLike (LeftLeibnizIdeal R L) L where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by
    rcases I₁ with ⟨⟨⟩⟩; rcases I₂ with ⟨⟨⟩⟩; congr; exact SetLike.coe_injective h

/-- Coercion from a left Leibniz ideal to its underlying `R`-submodule. -/
instance (priority := mid) instCoeOutSubmodule : CoeOut (LeftLeibnizIdeal R L) (Submodule R L) :=
  ⟨LeftLeibnizIdeal.toSubmodule⟩

/-- Forgetful map viewing a two-sided left Leibniz ideal as a left Leibniz subalgebra. -/
@[coe]
def toLeftLeibnizSubalgebra (I : LeftLeibnizIdeal R L) : LeftLeibnizSubalgebra R L :=
  { I.toSubmodule with lie_mem' := fun hx _ ↦ I.lie_mem_left' hx }

/-- Coercion from a left Leibniz ideal to a left Leibniz subalgebra. -/
instance (priority := mid) instCoeOutSubalgebra :
    CoeOut (LeftLeibnizIdeal R L) (LeftLeibnizSubalgebra R L) := ⟨toLeftLeibnizSubalgebra⟩

/-- `PartialOrder` instance on `LeftLeibnizIdeal`. -/
instance instPartialOrder : PartialOrder (LeftLeibnizIdeal R L) := .ofSetLike (LeftLeibnizIdeal R L)

/-- `AddSubgroupClass` instance on `LeftLeibnizIdeal`. -/
instance instAddSubgroupClass : AddSubgroupClass (LeftLeibnizIdeal R L) L where
  add_mem := Submodule.add_mem _
  zero_mem I := I.zero_mem'
  neg_mem {I} _ hx := show -_ ∈ I.toSubmodule from neg_mem hx

/-- `SMulMemClass` instance on `LeftLeibnizIdeal`. -/
instance instSMulMemClass : SMulMemClass (LeftLeibnizIdeal R L) R L where
  smul_mem {I} := SMulMemClass.smul_mem (s := I.toSubmodule)

/-- Every left Leibniz ideal is a left Leibniz ring under the restricted operations. -/
instance instLeftLeibnizRing (I : LeftLeibnizIdeal R L) : LeftLeibnizRing ↥I where
  bracket x y := ⟨⁅x.val, y.val⁆, I.lie_mem_left' x.property⟩
  add_lie _ _ _ := Subtype.ext (LeftLeibnizRing.add_lie _ _ _)
  lie_add _ _ _ := Subtype.ext (LeftLeibnizRing.lie_add _ _ _)
  leibniz_lie _ _ _ := Subtype.ext (LeftLeibnizRing.leibniz_lie _ _ _)

/-- Every left Leibniz ideal is a left Leibniz `R`-algebra under the restricted operations. -/
instance instLeftLeibnizAlgebra (I : LeftLeibnizIdeal R L) : LeftLeibnizAlgebra R ↥I where
  smul_lie _ _ _ := Subtype.ext (LeftLeibnizAlgebra.smul_lie _ _ _)
  lie_smul _ _ _ := Subtype.ext (LeftLeibnizAlgebra.lie_smul _ _ _)

@[simp, norm_cast] theorem coe_bracket (I : LeftLeibnizIdeal R L) (x y : I) :
    ((⁅x, y⁆ : I) : L) = ⁅(x : L), (y : L)⁆ := rfl

@[simp] theorem mem_toSubmodule (I : LeftLeibnizIdeal R L) {x : L} :
    x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

@[simp] theorem mem_toLeftLeibnizSubalgebra (I : LeftLeibnizIdeal R L) {x : L} :
    x ∈ I.toLeftLeibnizSubalgebra ↔ x ∈ I := Iff.rfl

@[simp] theorem toLeftLeibnizSubalgebra_toSubmodule (I : LeftLeibnizIdeal R L) :
    I.toLeftLeibnizSubalgebra.toSubmodule = I.toSubmodule := rfl

@[simp] theorem mem_mk_iff (p : Submodule R L) (hl hr) {x : L} :
    x ∈ (⟨p, hl, hr⟩ : LeftLeibnizIdeal R L) ↔ x ∈ p := Iff.rfl

@[simp] theorem toSubmodule_mk (p : Submodule R L) (hl hr) :
    (⟨p, hl, hr⟩ : LeftLeibnizIdeal R L).toSubmodule = p := rfl

@[ext] theorem ext {I₁ I₂ : LeftLeibnizIdeal R L} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

/-- Injectivity of `toSubmodule` on `LeftLeibnizIdeal`. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : LeftLeibnizIdeal R L → Submodule R L) :=
  fun _ _ h ↦ by ext x; rw [← mem_toSubmodule, ← mem_toSubmodule, h]

@[simp] theorem toSubmodule_inj {I₁ I₂ : LeftLeibnizIdeal R L} :
    I₁.toSubmodule = I₂.toSubmodule ↔ I₁ = I₂ := toSubmodule_injective.eq_iff

/-- Ordering on left Leibniz ideals agrees with inclusion of sets. -/
theorem le_def {I₁ I₂ : LeftLeibnizIdeal R L} : I₁ ≤ I₂ ↔ (I₁ : Set L) ⊆ I₂ := Iff.rfl

@[simp] theorem toSubmodule_le_toSubmodule {I₁ I₂ : LeftLeibnizIdeal R L} :
    I₁.toSubmodule ≤ I₂.toSubmodule ↔ I₁ ≤ I₂ := Iff.rfl

/-- Left ideal closure: if `x ∈ I`, then `⁅x, y⁆ ∈ I`. -/
theorem lie_mem_left (I : LeftLeibnizIdeal R L) {x y : L} (hx : x ∈ I) : ⁅x, y⁆ ∈ I :=
  I.lie_mem_left' hx

/-- Right ideal closure: if `y ∈ I`, then `⁅x, y⁆ ∈ I`. -/
theorem lie_mem_right (I : LeftLeibnizIdeal R L) {x y : L} (hy : y ∈ I) : ⁅x, y⁆ ∈ I :=
  I.lie_mem_right' hy

/-- Subalgebra closure for a left Leibniz ideal. -/
theorem lie_mem (I : LeftLeibnizIdeal R L) {x y : L} (hx : x ∈ I) (_ : y ∈ I) : ⁅x, y⁆ ∈ I :=
  I.lie_mem_left' hx

/-- Bottom left Leibniz ideal `{0}`. -/
instance instBot : Bot (LeftLeibnizIdeal R L) where
  bot :=
    { toSubmodule := ⊥
      lie_mem_left' := fun {x y} hx ↦ by
        rw [(Submodule.mem_bot R).mp hx, LeftLeibnizRing.zero_lie]; exact Submodule.zero_mem _
      lie_mem_right' := fun {x y} hy ↦ by
        rw [(Submodule.mem_bot R).mp hy, LeftLeibnizRing.lie_zero]; exact Submodule.zero_mem _ }

/-- Zero element `⊥` of `LeftLeibnizIdeal R L`. -/
instance instZero : Zero (LeftLeibnizIdeal R L) := ⟨⊥⟩

/-- `LeftLeibnizIdeal R L` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (LeftLeibnizIdeal R L) := ⟨⊥⟩

/-- Top left Leibniz ideal `L`. -/
instance instTop : Top (LeftLeibnizIdeal R L) where
  top := { toSubmodule := ⊤, lie_mem_left' := fun _ ↦ Set.mem_univ _,
           lie_mem_right' := fun _ ↦ Set.mem_univ _ }

/-- Binary infimum `I ⊓ J` of left Leibniz ideals. -/
instance instMin : Min (LeftLeibnizIdeal R L) where
  min I J :=
    { toSubmodule := I.toSubmodule ⊓ J.toSubmodule
      lie_mem_left' := fun hx ↦ ⟨I.lie_mem_left hx.1, J.lie_mem_left hx.2⟩
      lie_mem_right' := fun hy ↦ ⟨I.lie_mem_right hy.1, J.lie_mem_right hy.2⟩ }

/-- Binary supremum `I ⊔ J` of left Leibniz ideals. -/
instance instMax : Max (LeftLeibnizIdeal R L) where
  max I J :=
    { toSubmodule := I.toSubmodule ⊔ J.toSubmodule
      lie_mem_left' := fun {x y} hx ↦ by
        change x ∈ I.toSubmodule ⊔ J.toSubmodule at hx
        change ⁅x, y⁆ ∈ I.toSubmodule ⊔ J.toSubmodule
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        rw [LeftLeibnizRing.add_lie]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (I.lie_mem_left ha))
          (Submodule.mem_sup_right (J.lie_mem_left hb))
      lie_mem_right' := fun {x y} hy ↦ by
        change y ∈ I.toSubmodule ⊔ J.toSubmodule at hy
        change ⁅x, y⁆ ∈ I.toSubmodule ⊔ J.toSubmodule
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
        rw [LeftLeibnizRing.lie_add]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (I.lie_mem_right ha))
          (Submodule.mem_sup_right (J.lie_mem_right hb)) }

/-- Arbitrary infimum `sInf S` of left Leibniz ideals. -/
instance instInfSet : InfSet (LeftLeibnizIdeal R L) where
  sInf S :=
    { toSubmodule := sInf (toSubmodule '' S)
      lie_mem_left' := fun {x y} hx ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx ⊢
        exact fun I hI ↦ I.lie_mem_left (hx I hI)
      lie_mem_right' := fun {x y} hy ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hy ⊢
        exact fun I hI ↦ I.lie_mem_right (hy I hI) }

theorem lie_mem_sSup_aux (S : Set (LeftLeibnizIdeal R L)) {x : L}
    (hx : x ∈ sSup (toSubmodule '' S)) (f : L → L)
    (hf0 : f 0 = 0) (hfadd : ∀ a b, f (a + b) = f a + f b)
    (hmem : ∀ I ∈ S, ∀ a ∈ I, f a ∈ I) : f x ∈ sSup (toSubmodule '' S) := by
  obtain ⟨s, hs, hxs⟩ := Submodule.mem_sSup_iff_exists_finset.mp hx; clear hx
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have hx0 : x = 0 := by simpa using hxs
    rw [hx0, hf0]; exact Submodule.zero_mem _
  | insert q t _ ih =>
    rw [Finset.iSup_insert] at hxs
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hxs
    rw [hfadd]
    refine Submodule.add_mem _ ?_ (ih (Set.Subset.trans (by simp) hs) hb)
    obtain ⟨I, hI, rfl⟩ : ∃ I ∈ S, I.toSubmodule = q := hs (Finset.mem_insert_self q t)
    exact (le_sSup (Set.mem_image_of_mem toSubmodule hI) : I.toSubmodule ≤ _) (hmem I hI a ha)

/-- Arbitrary supremum `sSup S` of left Leibniz ideals. -/
instance instSupSet : SupSet (LeftLeibnizIdeal R L) where
  sSup S :=
    { toSubmodule := sSup (toSubmodule '' S)
      lie_mem_left' := fun {_ y} hx ↦
        lie_mem_sSup_aux S hx (fun a ↦ ⁅a, y⁆) (LeftLeibnizRing.zero_lie y)
          (fun a b ↦ LeftLeibnizRing.add_lie a b y) (fun I _ _ ha ↦ I.lie_mem_left ha)
      lie_mem_right' := fun {x _} hy ↦
        lie_mem_sSup_aux S hy (fun b ↦ ⁅x, b⁆) (LeftLeibnizRing.lie_zero x)
          (fun a b ↦ LeftLeibnizRing.lie_add x a b) (fun I _ _ ha ↦ I.lie_mem_right ha) }

@[simp] theorem bot_toSubmodule : (⊥ : LeftLeibnizIdeal R L).toSubmodule = ⊥ := rfl

@[simp] theorem mem_bot {x : L} : x ∈ (⊥ : LeftLeibnizIdeal R L) ↔ x = 0 := Submodule.mem_bot R

@[simp] theorem top_toSubmodule : (⊤ : LeftLeibnizIdeal R L).toSubmodule = ⊤ := rfl

@[simp] theorem mem_top (x : L) : x ∈ (⊤ : LeftLeibnizIdeal R L) := trivial

@[simp] theorem inf_toSubmodule (I J : LeftLeibnizIdeal R L) :
    (I ⊓ J).toSubmodule = I.toSubmodule ⊓ J.toSubmodule := rfl

@[simp] theorem mem_inf {I J : LeftLeibnizIdeal R L} {x : L} :
    x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

@[simp] theorem sup_toSubmodule (I J : LeftLeibnizIdeal R L) :
    (I ⊔ J).toSubmodule = I.toSubmodule ⊔ J.toSubmodule := rfl

theorem mem_sup {I J : LeftLeibnizIdeal R L} {x : L} :
    x ∈ I ⊔ J ↔ ∃ y ∈ I, ∃ z ∈ J, y + z = x := Submodule.mem_sup

@[simp] theorem sInf_toSubmodule (S : Set (LeftLeibnizIdeal R L)) :
    (sInf S).toSubmodule = sInf (toSubmodule '' S) := rfl

@[simp] theorem sSup_toSubmodule (S : Set (LeftLeibnizIdeal R L)) :
    (sSup S).toSubmodule = sSup (toSubmodule '' S) := rfl

theorem sSup_toSubmodule_eq_iSup (S : Set (LeftLeibnizIdeal R L)) :
    (sSup S).toSubmodule = ⨆ I ∈ S, I.toSubmodule := by rw [sSup_toSubmodule, sSup_image]

theorem sInf_toSubmodule_eq_iInf (S : Set (LeftLeibnizIdeal R L)) :
    (sInf S).toSubmodule = ⨅ I ∈ S, I.toSubmodule := by rw [sInf_toSubmodule, sInf_image]

/-- Full complete lattice instance on `LeftLeibnizIdeal R L`. -/
instance instCompleteLattice : CompleteLattice (LeftLeibnizIdeal R L) :=
  toSubmodule_injective.completeLattice toSubmodule .rfl .rfl sup_toSubmodule inf_toSubmodule
    sSup_toSubmodule_eq_iSup sInf_toSubmodule_eq_iInf rfl rfl

@[simp] theorem iInf_toSubmodule {ι : Sort*} (p : ι → LeftLeibnizIdeal R L) :
    (⨅ i, p i).toSubmodule = ⨅ i, (p i).toSubmodule := by rw [iInf, sInf_toSubmodule]; ext; simp

@[simp] theorem iSup_toSubmodule {ι : Sort*} (p : ι → LeftLeibnizIdeal R L) :
    (⨆ i, p i).toSubmodule = ⨆ i, (p i).toSubmodule := by
  rw [iSup, sSup_toSubmodule]; ext; simp [Submodule.mem_sSup, Submodule.mem_iSup]

/-- Canonical inclusion homomorphism `I → L` of a left Leibniz ideal. -/
def incl (I : LeftLeibnizIdeal R L) : LeibnizHom R ↥I L where
  toLinearMap := I.toSubmodule.subtype
  map_lie' _ _ := rfl

@[simp] theorem toLinearMap_incl (I : LeftLeibnizIdeal R L) :
    (I.incl : ↥I →ₗ[R] L) = I.toSubmodule.subtype := rfl

@[simp, grind =] theorem incl_apply (I : LeftLeibnizIdeal R L) (x : I) : I.incl x = x := rfl

@[simp] theorem coe_incl (I : LeftLeibnizIdeal R L) : ⇑I.incl = ((↑) : I → L) := rfl

/-- The inclusion homomorphism `I.incl` is injective. -/
theorem incl_injective (I : LeftLeibnizIdeal R L) : Function.Injective I.incl :=
  Subtype.coe_injective

variable (R L) in
/-- Smallest left Leibniz ideal of `L` containing a subset `s`. -/
def idealSpan (s : Set L) : LeftLeibnizIdeal R L := sInf {I : LeftLeibnizIdeal R L | s ⊆ I}

/-- A subset `s` is contained in `idealSpan R L s`. -/
theorem subset_idealSpan {s : Set L} : s ⊆ idealSpan R L s := fun _ hx ↦ by
  rw [idealSpan, SetLike.mem_coe, ← mem_toSubmodule, sInf_toSubmodule, Submodule.mem_sInf]
  rintro _ ⟨I, hI, rfl⟩; exact hI hx

/-- `idealSpan R L s ≤ I` if and only if `s ⊆ I`. -/
theorem idealSpan_le {s : Set L} {I : LeftLeibnizIdeal R L} : idealSpan R L s ≤ I ↔ s ⊆ I :=
  ⟨fun h ↦ Set.Subset.trans subset_idealSpan h, fun h ↦ by
    rw [idealSpan]; exact sInf_le (s := {J : LeftLeibnizIdeal R L | s ⊆ J}) h⟩

end Basic

section Hom

variable {R : Type u} {L : Type v} {L₂ : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]

/-- Preimage of a left Leibniz ideal under a `LeibnizHom`. -/
def comap (f : LeibnizHom R L L₂) (J : LeftLeibnizIdeal R L₂) : LeftLeibnizIdeal R L where
  toSubmodule := J.toSubmodule.comap f.toLinearMap
  lie_mem_left' {x y} hx := by change f ⁅x, y⁆ ∈ J; rw [f.map_lie]; exact J.lie_mem_left hx
  lie_mem_right' {x y} hy := by change f ⁅x, y⁆ ∈ J; rw [f.map_lie]; exact J.lie_mem_right hy

@[simp] theorem mem_comap (f : LeibnizHom R L L₂) (J : LeftLeibnizIdeal R L₂) {x : L} :
    x ∈ J.comap f ↔ f x ∈ J := Iff.rfl

@[simp] theorem comap_toSubmodule (f : LeibnizHom R L L₂) (J : LeftLeibnizIdeal R L₂) :
    (J.comap f).toSubmodule = J.toSubmodule.comap f.toLinearMap := rfl

/-- Pushforward ideal generated by the image of `I` under `f : LeibnizHom R L L₂`. -/
def map (f : LeibnizHom R L L₂) (I : LeftLeibnizIdeal R L) : LeftLeibnizIdeal R L₂ :=
  idealSpan R L₂ (f '' I)

/-- Galois connection between `LeftLeibnizIdeal.map f` and `LeftLeibnizIdeal.comap f`. -/
theorem map_le_iff_le_comap {f : LeibnizHom R L L₂} {I : LeftLeibnizIdeal R L}
    {J : LeftLeibnizIdeal R L₂} : I.map f ≤ J ↔ I ≤ J.comap f := by
  rw [map, idealSpan_le, Set.image_subset_iff]; rfl

/-- Every element `f x` with `x ∈ I` lies in `I.map f`. -/
theorem mem_map (f : LeibnizHom R L L₂) {I : LeftLeibnizIdeal R L} {x : L} (hx : x ∈ I) :
    f x ∈ I.map f := subset_idealSpan ⟨x, hx, rfl⟩

/-- When `f` is surjective, the underlying submodule of `I.map f` is `I.toSubmodule.map f`. -/
theorem map_toSubmodule_of_surjective {f : LeibnizHom R L L₂} (hf : Function.Surjective f)
    (I : LeftLeibnizIdeal R L) : (I.map f).toSubmodule = I.toSubmodule.map f.toLinearMap := by
  let J : LeftLeibnizIdeal R L₂ :=
    { toSubmodule := I.toSubmodule.map f.toLinearMap
      lie_mem_left' := fun {x y} hx ↦ by
        obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', rfl⟩ := hf y
        exact ⟨⁅x', y'⁆, I.lie_mem_left hx', f.map_lie x' y'⟩
      lie_mem_right' := fun {x y} hy ↦ by
        obtain ⟨y', hy', rfl⟩ := hy; obtain ⟨x', rfl⟩ := hf x
        exact ⟨⁅x', y'⁆, I.lie_mem_right hy', f.map_lie x' y'⟩ }
  refine le_antisymm (idealSpan_le (I := J) |>.mpr fun _ ⟨x, hx, hfx⟩ ↦ ⟨x, hx, hfx⟩) ?_
  rintro _ ⟨x, hx, rfl⟩; exact mem_map f hx

/-- Membership in `I.map f` when `f` is surjective. -/
theorem mem_map_of_surjective {f : LeibnizHom R L L₂} (hf : Function.Surjective f)
    {I : LeftLeibnizIdeal R L} {y : L₂} : y ∈ I.map f ↔ ∃ x ∈ I, f x = y := by
  rw [← mem_toSubmodule, map_toSubmodule_of_surjective hf I, Submodule.mem_map]; rfl

end Hom

end LeftLeibnizIdeal

namespace LeibnizHom

variable {R : Type u} {L : Type v} {L₂ : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]

/-- The kernel of a left Leibniz algebra homomorphism as a two-sided ideal of the domain. -/
def ker (f : LeibnizHom R L L₂) : LeftLeibnizIdeal R L := LeftLeibnizIdeal.comap f ⊥

@[simp] theorem ker_toSubmodule (f : LeibnizHom R L L₂) :
    f.ker.toSubmodule = LinearMap.ker f.toLinearMap := by simp [ker]

@[simp, grind =] theorem mem_ker (f : LeibnizHom R L L₂) {x : L} : x ∈ f.ker ↔ f x = 0 := by
  rw [← LeftLeibnizIdeal.mem_toSubmodule, ker_toSubmodule, LinearMap.mem_ker]; rfl

/-- `f.ker = ⊥` if and only if `f` is injective. -/
theorem ker_eq_bot (f : LeibnizHom R L L₂) : f.ker = ⊥ ↔ Function.Injective f := by
  rw [← LeftLeibnizIdeal.toSubmodule_inj, ker_toSubmodule, LeftLeibnizIdeal.bot_toSubmodule,
    LinearMap.ker_eq_bot, LeibnizHom.coe_toLinearMap]

end LeibnizHom

namespace LeftLeibnizAlgebra

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- The Leibniz kernel `leibnizKernel R L` bundled as a two-sided `LeftLeibnizIdeal R L`. -/
def leibnizKernelIdeal : LeftLeibnizIdeal R L where
  toSubmodule := leibnizKernel R L
  lie_mem_left' {x y} hx := by
    rw [lie_eq_zero_of_mem_leibnizKernel hx y]; exact Submodule.zero_mem _
  lie_mem_right' {x y} hy := lie_mem_leibnizKernel_right x hy

@[simp] theorem leibnizKernelIdeal_toSubmodule :
    (leibnizKernelIdeal R L).toSubmodule = leibnizKernel R L := rfl

@[simp] theorem mem_leibnizKernelIdeal {x : L} :
    x ∈ leibnizKernelIdeal R L ↔ x ∈ leibnizKernel R L := Iff.rfl

end LeftLeibnizAlgebra

/-! ### Quotients of left Leibniz algebras by two-sided ideals -/

namespace LeftLeibnizIdeal

section QuotientInst

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Quotient of a left Leibniz algebra by a two-sided ideal. -/
instance instHasQuotient : HasQuotient L (LeftLeibnizIdeal R L) := ⟨fun I ↦ L ⧸ I.toSubmodule⟩

namespace Quotient

variable (I : LeftLeibnizIdeal R L)

/-- Additive commutative group structure on `L ⧸ I`. -/
instance addCommGroup : AddCommGroup (L ⧸ I) := Submodule.Quotient.addCommGroup I.toSubmodule

/-- `R`-module structure on `L ⧸ I`. -/
instance module : Module R (L ⧸ I) := Submodule.Quotient.module I.toSubmodule

/-- `L ⧸ I` is inhabited by `0`. -/
instance inhabited : Inhabited (L ⧸ I) := ⟨0⟩

/-- Canonical quotient map `L → L ⧸ I`. -/
abbrev mk {I : LeftLeibnizIdeal R L} : L → L ⧸ I := Submodule.Quotient.mk

/-- Bracket operation on the quotient `L ⧸ I`. -/
instance bracket : Bracket (L ⧸ I) (L ⧸ I) where
  bracket x y :=
    Quotient.liftOn₂' x y (fun a b ↦ (mk ⁅a, b⁆ : L ⧸ I)) fun x₁ x₂ y₁ y₂ h₁ h₂ ↦ by
      apply (Submodule.Quotient.eq I.toSubmodule).mpr
      rw [Submodule.quotientRel_def] at h₁ h₂
      have hdiff : ⁅x₁, x₂⁆ - ⁅y₁, y₂⁆ = ⁅x₁, x₂ - y₂⁆ + ⁅x₁ - y₁, y₂⁆ := by
        simp only [LeftLeibnizRing.lie_sub, LeftLeibnizRing.sub_lie]; abel
      rw [hdiff]; exact Submodule.add_mem _ (I.lie_mem_right h₂) (I.lie_mem_left h₁)

@[simp] theorem mk_bracket {I : LeftLeibnizIdeal R L} (x y : L) :
    (mk ⁅x, y⁆ : L ⧸ I) = ⁅(mk x : L ⧸ I), (mk y : L ⧸ I)⁆ := rfl

private theorem quotient_mk_eq (x : L) : Quotient.mk'' x = (mk x : L ⧸ I) := rfl

/-- `LeftLeibnizRing` instance on `L ⧸ I`. -/
instance leftLeibnizRing : LeftLeibnizRing (L ⧸ I) where
  add_lie x y z := by
    induction x, y, z using Quotient.inductionOn₃ with | _ a b c =>
    simp only [quotient_mk_eq, ← mk_bracket]; exact congrArg mk (LeftLeibnizRing.add_lie a b c)
  lie_add x y z := by
    induction x, y, z using Quotient.inductionOn₃ with | _ a b c =>
    simp only [quotient_mk_eq, ← mk_bracket]; exact congrArg mk (LeftLeibnizRing.lie_add a b c)
  leibniz_lie x y z := by
    induction x, y, z using Quotient.inductionOn₃ with | _ a b c =>
    simp only [quotient_mk_eq, ← mk_bracket]; exact congrArg mk (leibniz_lie a b c)

/-- `LeftLeibnizAlgebra R` instance on `L ⧸ I`. -/
instance leftLeibnizAlgebra : LeftLeibnizAlgebra R (L ⧸ I) where
  smul_lie r x y := by
    induction x, y using Quotient.inductionOn₂ with | _ a b =>
    simp only [quotient_mk_eq, ← mk_bracket]; exact congrArg mk (LeftLeibnizAlgebra.smul_lie r a b)
  lie_smul r x y := by
    induction x, y using Quotient.inductionOn₂ with | _ a b =>
    simp only [quotient_mk_eq, ← mk_bracket]; exact congrArg mk (LeftLeibnizAlgebra.lie_smul r a b)

/-- If `leibnizKernel R L ≤ I.toSubmodule`, the quotient `L ⧸ I` is a Lie ring. -/
@[instance_reducible]
def toLieRingOfQuotient {I : LeftLeibnizIdeal R L}
    (h : LeftLeibnizAlgebra.leibnizKernel R L ≤ I.toSubmodule) : LieRing (L ⧸ I) :=
  LeftLeibnizRing.toLieRingOfLieSelf fun q ↦ by
    induction q using Submodule.Quotient.induction_on with | _ x =>
    rw [← mk_bracket, Submodule.Quotient.mk_eq_zero]
    exact h (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel x)

/-- If `leibnizKernel R L ≤ I.toSubmodule`, the quotient `L ⧸ I` is a Lie `R`-algebra. -/
@[instance_reducible]
def toLieAlgebraOfQuotient {I : LeftLeibnizIdeal R L}
    (h : LeftLeibnizAlgebra.leibnizKernel R L ≤ I.toSubmodule) :
    @LieAlgebra R (L ⧸ I) _ (toLieRingOfQuotient h) :=
  @LieAlgebra.mk R (L ⧸ I) _ (toLieRingOfQuotient h) (Quotient.module I)
    (fun r x y ↦ LeftLeibnizAlgebra.lie_smul r x y)

@[simp, grind =] theorem mk_eq_zero {I : LeftLeibnizIdeal R L} {x : L} :
    (mk x : L ⧸ I) = 0 ↔ x ∈ I := by
  change (Submodule.Quotient.mk x : L ⧸ I.toSubmodule) = (0 : L ⧸ I.toSubmodule) ↔
    x ∈ I.toSubmodule
  exact Submodule.Quotient.mk_eq_zero I.toSubmodule

end Quotient

/-- Canonical quotient homomorphism `L → L ⧸ I` of left Leibniz `R`-algebras. -/
def mkQ (I : LeftLeibnizIdeal R L) : LeibnizHom R L (L ⧸ I) where
  toLinearMap := I.toSubmodule.mkQ
  map_lie' _ _ := rfl

@[simp] theorem toLinearMap_mkQ (I : LeftLeibnizIdeal R L) :
    (I.mkQ : L →ₗ[R] L ⧸ I) = I.toSubmodule.mkQ := rfl

/-- Evaluating `I.mkQ` at `x` yields the quotient coset `Quotient.mk x`. -/
theorem mkQ_apply (I : LeftLeibnizIdeal R L) (x : L) :
    I.mkQ x = (Quotient.mk x : L ⧸ I) := rfl

/-- The quotient homomorphism `I.mkQ` is surjective. -/
theorem mkQ_surjective (I : LeftLeibnizIdeal R L) : Function.Surjective I.mkQ :=
  Submodule.Quotient.mk_surjective I.toSubmodule

@[simp] theorem mkQ_eq_zero_iff (I : LeftLeibnizIdeal R L) {x : L} : I.mkQ x = 0 ↔ x ∈ I := by
  rw [mkQ_apply, Quotient.mk_eq_zero]

@[simp] theorem ker_mkQ (I : LeftLeibnizIdeal R L) : I.mkQ.ker = I := by ext x; simp

/-- Universal lift of a `LeibnizHom` vanishing on `I` to the quotient `L ⧸ I`. -/
def liftQ {L₂ : Type w} [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
    (I : LeftLeibnizIdeal R L) (f : LeibnizHom R L L₂) (h : I ≤ f.ker) :
    LeibnizHom R (L ⧸ I) L₂ where
  toLinearMap := I.toSubmodule.liftQ f.toLinearMap (by rwa [← LeibnizHom.ker_toSubmodule])
  map_lie' x y := by
    induction x, y using Quotient.inductionOn₂ with | _ a b =>
    change f ⁅a, b⁆ = ⁅f a, f b⁆; exact f.map_lie a b

@[simp, grind =] theorem liftQ_apply {L₂ : Type w} [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
    (I : LeftLeibnizIdeal R L) (f : LeibnizHom R L L₂) (h : I ≤ f.ker) (x : L) :
    I.liftQ f h (I.mkQ x) = f x := rfl

@[simp] theorem liftQ_mkQ {L₂ : Type w} [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
    (I : LeftLeibnizIdeal R L) (f : LeibnizHom R L L₂) (h : I ≤ f.ker) :
    (I.liftQ f h).comp I.mkQ = f := by ext; rfl

/-- Uniqueness characterization of `I.liftQ f h`. -/
theorem eq_liftQ {L₂ : Type w} [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
    (I : LeftLeibnizIdeal R L) (f : LeibnizHom R L L₂) (h : I ≤ f.ker)
    (g : LeibnizHom R (L ⧸ I) L₂) : g = I.liftQ f h ↔ g.comp I.mkQ = f := by
  refine ⟨fun hg ↦ hg ▸ liftQ_mkQ I f h, fun hg ↦ ?_⟩
  ext q; induction q using Submodule.Quotient.induction_on with | _ x =>
  change g (I.mkQ x) = I.liftQ f h (I.mkQ x); rw [liftQ_apply, ← LeibnizHom.comp_apply, hg]

/-- Induced homomorphism between quotients `L ⧸ I → L₂ ⧸ J` along `f` with `I ≤ J.comap f`. -/
def mapQ {L₂ : Type w} [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
    (I : LeftLeibnizIdeal R L) (J : LeftLeibnizIdeal R L₂) (f : LeibnizHom R L L₂)
    (h : I ≤ J.comap f) : LeibnizHom R (L ⧸ I) (L₂ ⧸ J) :=
  I.liftQ (J.mkQ.comp f) fun x hx ↦ by
    rw [LeibnizHom.mem_ker, LeibnizHom.comp_apply, mkQ_eq_zero_iff]; exact h hx

@[simp, grind =] theorem mapQ_apply {L₂ : Type w} [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
    (I : LeftLeibnizIdeal R L) (J : LeftLeibnizIdeal R L₂) (f : LeibnizHom R L L₂)
    (h : I ≤ J.comap f) (x : L) : I.mapQ J f h (I.mkQ x) = J.mkQ (f x) := rfl

/-- Compatibility of `mapQ` with quotient projections. -/
theorem mapQ_mkQ {L₂ : Type w} [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
    (I : LeftLeibnizIdeal R L) (J : LeftLeibnizIdeal R L₂) (f : LeibnizHom R L L₂)
    (h : I ≤ J.comap f) : (I.mapQ J f h).comp I.mkQ = J.mkQ.comp f := by ext; rfl

/-- Third isomorphism theorem for left Leibniz algebras: `(L ⧸ I) ⧸ J.map I.mkQ ≃ L ⧸ J` for
`I ≤ J`. -/
def quotientQuotientEquivQuotient {I J : LeftLeibnizIdeal R L} (h : I ≤ J) :
    LeibnizEquiv R ((L ⧸ I) ⧸ J.map I.mkQ) (L ⧸ J) :=
  let fwd : LeibnizHom R ((L ⧸ I) ⧸ J.map I.mkQ) (L ⧸ J) :=
    (J.map I.mkQ).liftQ (I.mapQ J LeibnizHom.id (fun _ hx ↦ (mem_comap _ _).mpr (h hx)))
      fun q hq ↦ by
        rw [LeibnizHom.mem_ker]
        rw [mem_map_of_surjective I.mkQ_surjective] at hq
        obtain ⟨x, hx, rfl⟩ := hq
        rw [mapQ_apply, LeibnizHom.id_apply, mkQ_eq_zero_iff]; exact hx
  let inv : LeibnizHom R (L ⧸ J) ((L ⧸ I) ⧸ J.map I.mkQ) :=
    J.liftQ ((J.map I.mkQ).mkQ.comp I.mkQ) fun x hx ↦ by
      rw [LeibnizHom.mem_ker, LeibnizHom.comp_apply, mkQ_eq_zero_iff]; exact mem_map I.mkQ hx
  { toLinearEquiv :=
      LinearEquiv.ofLinearMap fwd.toLinearMap inv.toLinearMap
        (by ext q; induction q using Submodule.Quotient.induction_on with | _ x => rfl)
        (by ext q; induction q using Submodule.Quotient.induction_on with | _ q' =>
            induction q' using Submodule.Quotient.induction_on with | _ x => rfl)
    map_lie' := fwd.map_lie }

@[simp] theorem quotientQuotientEquivQuotient_mk_mk {I J : LeftLeibnizIdeal R L} (h : I ≤ J)
    (x : L) : quotientQuotientEquivQuotient h ((J.map I.mkQ).mkQ (I.mkQ x)) = J.mkQ x := rfl

@[simp] theorem quotientQuotientEquivQuotient_symm_mk {I J : LeftLeibnizIdeal R L} (h : I ≤ J)
    (x : L) : (quotientQuotientEquivQuotient h).symm (J.mkQ x) = (J.map I.mkQ).mkQ (I.mkQ x) := rfl

/-- Ideal correspondence theorem: left Leibniz ideals of `L ⧸ I` correspond order-isomorphically
to left Leibniz ideals of `L` containing `I`. -/
def comapMkQRelIso (I : LeftLeibnizIdeal R L) : LeftLeibnizIdeal R (L ⧸ I) ≃o Set.Ici I where
  toFun K := ⟨K.comap I.mkQ, fun x hx ↦ by
    change I.mkQ x ∈ K; rw [(I.mkQ_eq_zero_iff).mpr hx]; exact zero_mem K⟩
  invFun J := J.val.map I.mkQ
  left_inv K := by
    ext q; induction q using Submodule.Quotient.induction_on with | _ x =>
    rw [mem_map_of_surjective I.mkQ_surjective]
    exact ⟨fun ⟨y, hy, hyq⟩ ↦ hyq ▸ hy, fun hq ↦ ⟨x, hq, rfl⟩⟩
  right_inv J := Subtype.ext <| by
    ext x; rw [mem_comap, mem_map_of_surjective I.mkQ_surjective]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hxy : x - y ∈ I := by rw [← I.mkQ_eq_zero_iff, map_sub, hyx, sub_self]
    exact sub_add_cancel x y ▸ add_mem (J.property hxy) hy
  map_rel_iff' {K₁ K₂} := by
    refine ⟨fun h q hq ↦ ?_, fun h x hx ↦ h hx⟩
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q; exact h hq

end QuotientInst

end LeftLeibnizIdeal

/-! ### Centers, bracket submodules, and derived ideal -/

namespace LeftLeibnizAlgebra

section CentersAndDerived

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- The `R`-submodule spanned by all brackets `⁅u, v⁆` with `u ∈ U` and `v ∈ V`. -/
def bracketSubmodule (U V : Submodule R L) : Submodule R L :=
  Submodule.span R {w : L | ∃ u ∈ U, ∃ v ∈ V, ⁅u, v⁆ = w}

/-- The left center `ζˡ(L) = {x ∈ L | ∀ y, ⁅x, y⁆ = 0}` as a two-sided ideal of `L`. -/
def leftCenter : LeftLeibnizIdeal R L where
  carrier := {x : L | ∀ y : L, ⁅x, y⁆ = 0}
  zero_mem' y := LeftLeibnizRing.zero_lie y
  add_mem' hx hy z := by rw [LeftLeibnizRing.add_lie, hx z, hy z, add_zero]
  smul_mem' r x hx y := by rw [LeftLeibnizAlgebra.smul_lie, hx y, smul_zero]
  lie_mem_left' {x y} hx z := by rw [hx y, LeftLeibnizRing.zero_lie]
  lie_mem_right' {x y} hy z := by
    have h := leibniz_lie x y z
    rw [hy z, hy ⁅x, z⁆, LeftLeibnizRing.lie_zero, add_zero] at h
    exact h.symm

/-- The right center `ζʳ(L) = {x ∈ L | ∀ y, ⁅y, x⁆ = 0}` as a left Leibniz subalgebra of `L`. -/
def rightCenter : LeftLeibnizSubalgebra R L where
  carrier := {x : L | ∀ y : L, ⁅y, x⁆ = 0}
  zero_mem' y := LeftLeibnizRing.lie_zero y
  add_mem' hx hy z := by rw [LeftLeibnizRing.lie_add, hx z, hy z, add_zero]
  smul_mem' r x hx y := by rw [LeftLeibnizAlgebra.lie_smul, hx y, smul_zero]
  lie_mem' {_ y} _ hy z := by rw [hy _, LeftLeibnizRing.lie_zero]

/-- The two-sided center `ζ(L) = {x ∈ L | (∀ y, ⁅x, y⁆ = 0) ∧ (∀ y, ⁅y, x⁆ = 0)}` as a
two-sided ideal of `L`. -/
def center : LeftLeibnizIdeal R L where
  carrier := {x : L | (∀ y : L, ⁅x, y⁆ = 0) ∧ (∀ y : L, ⁅y, x⁆ = 0)}
  zero_mem' := ⟨fun y ↦ LeftLeibnizRing.zero_lie y, fun y ↦ LeftLeibnizRing.lie_zero y⟩
  add_mem' hx hy :=
    ⟨fun z ↦ by rw [LeftLeibnizRing.add_lie, hx.1 z, hy.1 z, add_zero],
     fun z ↦ by rw [LeftLeibnizRing.lie_add, hx.2 z, hy.2 z, add_zero]⟩
  smul_mem' r x hx :=
    ⟨fun z ↦ by rw [LeftLeibnizAlgebra.smul_lie, hx.1 z, smul_zero],
     fun z ↦ by rw [LeftLeibnizAlgebra.lie_smul, hx.2 z, smul_zero]⟩
  lie_mem_left' {x y} hx := by
    rw [hx.1 y]
    exact ⟨fun z ↦ LeftLeibnizRing.zero_lie z, fun z ↦ LeftLeibnizRing.lie_zero z⟩
  lie_mem_right' {x y} hy := by
    rw [hy.2 x]
    exact ⟨fun z ↦ LeftLeibnizRing.zero_lie z, fun z ↦ LeftLeibnizRing.lie_zero z⟩

/-- The derived ideal `[L, L]` as a two-sided `LeftLeibnizIdeal R L`. -/
def derivedIdeal : LeftLeibnizIdeal R L where
  toSubmodule := bracketSubmodule R L ⊤ ⊤
  lie_mem_left' _ := Submodule.subset_span ⟨_, Submodule.mem_top, _, Submodule.mem_top, rfl⟩
  lie_mem_right' _ := Submodule.subset_span ⟨_, Submodule.mem_top, _, Submodule.mem_top, rfl⟩

variable {R L}

/-- Definitional span expression for `bracketSubmodule R L U V`. -/
theorem bracketSubmodule_def (U V : Submodule R L) :
    bracketSubmodule R L U V = Submodule.span R {w : L | ∃ u ∈ U, ∃ v ∈ V, ⁅u, v⁆ = w} := rfl

/-- Every bracket `⁅u, v⁆` with `u ∈ U` and `v ∈ V` lies in `bracketSubmodule R L U V`. -/
theorem lie_mem_bracketSubmodule {U V : Submodule R L} {u v : L} (hu : u ∈ U) (hv : v ∈ V) :
    ⁅u, v⁆ ∈ bracketSubmodule R L U V := Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

/-- `bracketSubmodule R L U V ≤ W` iff `⁅u, v⁆ ∈ W` for all `u ∈ U, v ∈ V`. -/
theorem bracketSubmodule_le_iff {U V W : Submodule R L} :
    bracketSubmodule R L U V ≤ W ↔ ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ W := by
  rw [bracketSubmodule_def, Submodule.span_le]
  exact ⟨fun h u hu v hv ↦ h ⟨u, hu, v, hv, rfl⟩, fun h _ ⟨u, hu, v, hv, hw⟩ ↦ hw ▸ h u hu v hv⟩

/-- Monotonicity of `bracketSubmodule` in both arguments. -/
theorem bracketSubmodule_mono {U₁ U₂ V₁ V₂ : Submodule R L} (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    bracketSubmodule R L U₁ V₁ ≤ bracketSubmodule R L U₂ V₂ :=
  bracketSubmodule_le_iff.mpr fun _ hu _ hv ↦ lie_mem_bracketSubmodule (hU hu) (hV hv)

@[simp] theorem bracketSubmodule_bot_left (V : Submodule R L) : bracketSubmodule R L ⊥ V = ⊥ :=
  eq_bot_iff.mpr <| bracketSubmodule_le_iff.mpr fun _ hu _ _ ↦ by
    rw [(Submodule.mem_bot R).mp hu, LeftLeibnizRing.zero_lie]; exact Submodule.zero_mem _

@[simp] theorem bracketSubmodule_bot_right (U : Submodule R L) : bracketSubmodule R L U ⊥ = ⊥ :=
  eq_bot_iff.mpr <| bracketSubmodule_le_iff.mpr fun _ _ _ hv ↦ by
    rw [(Submodule.mem_bot R).mp hv, LeftLeibnizRing.lie_zero]; exact Submodule.zero_mem _

/-- `bracketSubmodule` distributes over `⊔` in the first argument. -/
theorem bracketSubmodule_sup_left (U₁ U₂ V : Submodule R L) :
    bracketSubmodule R L (U₁ ⊔ U₂) V = bracketSubmodule R L U₁ V ⊔ bracketSubmodule R L U₂ V := by
  refine le_antisymm (bracketSubmodule_le_iff.mpr fun u hu v hv ↦ ?_)
    (sup_le (bracketSubmodule_mono le_sup_left le_rfl) (bracketSubmodule_mono le_sup_right le_rfl))
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
  rw [LeftLeibnizRing.add_lie]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (lie_mem_bracketSubmodule hu₁ hv))
    (Submodule.mem_sup_right (lie_mem_bracketSubmodule hu₂ hv))

/-- `bracketSubmodule` distributes over `⊔` in the second argument. -/
theorem bracketSubmodule_sup_right (U V₁ V₂ : Submodule R L) :
    bracketSubmodule R L U (V₁ ⊔ V₂) = bracketSubmodule R L U V₁ ⊔ bracketSubmodule R L U V₂ := by
  refine le_antisymm (bracketSubmodule_le_iff.mpr fun u hu v hv ↦ ?_)
    (sup_le (bracketSubmodule_mono le_rfl le_sup_left) (bracketSubmodule_mono le_rfl le_sup_right))
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
  rw [LeftLeibnizRing.lie_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (lie_mem_bracketSubmodule hu hv₁))
    (Submodule.mem_sup_right (lie_mem_bracketSubmodule hu hv₂))

theorem leftCenter_def : (leftCenter R L : Set L) = {x : L | ∀ y : L, ⁅x, y⁆ = 0} := rfl

@[simp, grind =] theorem mem_leftCenter_iff {x : L} :
    x ∈ leftCenter R L ↔ ∀ y : L, ⁅x, y⁆ = 0 := Iff.rfl

theorem rightCenter_def : (rightCenter R L : Set L) = {x : L | ∀ y : L, ⁅y, x⁆ = 0} := rfl

@[simp, grind =] theorem mem_rightCenter_iff {x : L} :
    x ∈ rightCenter R L ↔ ∀ y : L, ⁅y, x⁆ = 0 := Iff.rfl

theorem center_def :
    (center R L : Set L) = {x : L | (∀ y : L, ⁅x, y⁆ = 0) ∧ (∀ y : L, ⁅y, x⁆ = 0)} := rfl

@[simp, grind =] theorem mem_center_iff {x : L} :
    x ∈ center R L ↔ (∀ y : L, ⁅x, y⁆ = 0) ∧ (∀ y : L, ⁅y, x⁆ = 0) := Iff.rfl

/-- The two-sided center equals the intersection of the left and right centers. -/
theorem center_eq_leftCenter_inf_rightCenter :
    (center R L).toLeftLeibnizSubalgebra =
      (leftCenter R L).toLeftLeibnizSubalgebra ⊓ rightCenter R L := rfl

/-- Underlying submodule of `center R L` equals the infimum of left and right center submodules. -/
theorem center_toSubmodule_eq_inf :
    (center R L).toSubmodule = (leftCenter R L).toSubmodule ⊓ (rightCenter R L).toSubmodule := rfl

/-- The two-sided center is contained in the left center. -/
theorem center_le_leftCenter : center R L ≤ leftCenter R L := fun _ hx ↦ hx.1

/-- The underlying submodule of `center R L` is contained in `(rightCenter R L).toSubmodule`. -/
theorem center_toSubmodule_le_rightCenter :
    (center R L).toSubmodule ≤ (rightCenter R L).toSubmodule := fun _ hx ↦ hx.2

/-- The Leibniz kernel is contained in the left center. -/
theorem leibnizKernel_le_leftCenter : leibnizKernel R L ≤ (leftCenter R L).toSubmodule :=
  fun _ hu z ↦ lie_eq_zero_of_mem_leibnizKernel hu z

/-- The Leibniz kernel ideal is contained in the left center. -/
theorem leibnizKernelIdeal_le_leftCenter : leibnizKernelIdeal R L ≤ leftCenter R L :=
  leibnizKernel_le_leftCenter

/-- Definitional identity `(derivedIdeal R L).toSubmodule = bracketSubmodule R L ⊤ ⊤`. -/
theorem derivedIdeal_def : (derivedIdeal R L).toSubmodule = bracketSubmodule R L ⊤ ⊤ := rfl

@[simp] theorem derivedIdeal_toSubmodule :
    (derivedIdeal R L).toSubmodule = bracketSubmodule R L ⊤ ⊤ := rfl

/-- Every bracket `⁅x, y⁆` lies in `derivedIdeal R L`. -/
theorem lie_mem_derivedIdeal (x y : L) : ⁅x, y⁆ ∈ derivedIdeal R L :=
  lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top

/-- `derivedIdeal R L ≤ I` iff `⁅x, y⁆ ∈ I` for all `x, y : L`. -/
theorem derivedIdeal_le_iff {I : LeftLeibnizIdeal R L} :
    derivedIdeal R L ≤ I ↔ ∀ x y : L, ⁅x, y⁆ ∈ I := by
  rw [← LeftLeibnizIdeal.toSubmodule_le_toSubmodule, derivedIdeal_toSubmodule,
    bracketSubmodule_le_iff]
  simp

/-- The Leibniz kernel is contained in the derived ideal. -/
theorem leibnizKernel_le_derivedIdeal : leibnizKernel R L ≤ (derivedIdeal R L).toSubmodule := by
  rw [leibnizKernel_def, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact lie_mem_derivedIdeal x x

/-- The Leibniz kernel ideal is contained in the derived ideal. -/
theorem leibnizKernelIdeal_le_derivedIdeal : leibnizKernelIdeal R L ≤ derivedIdeal R L :=
  leibnizKernel_le_derivedIdeal

/-- Every bracket vanishes in the abelianization quotient `L ⧸ derivedIdeal R L`. -/
@[simp] theorem quotient_derivedIdeal_bracket_eq_zero (x y : L ⧸ derivedIdeal R L) :
    ⁅x, y⁆ = 0 := by
  induction x, y using Quotient.inductionOn₂ with | _ a b =>
  change (LeftLeibnizIdeal.Quotient.mk ⁅a, b⁆ : L ⧸ derivedIdeal R L) = 0
  exact (Submodule.Quotient.mk_eq_zero (derivedIdeal R L).toSubmodule).mpr
    (lie_mem_derivedIdeal a b)

end CentersAndDerived

end LeftLeibnizAlgebra

/-! ### Bridges with Lie algebras -/

section LieBridges

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Reinterprets a `LieSubalgebra R L` as a `LeftLeibnizSubalgebra R L`. -/
def LieSubalgebra.toLeftLeibnizSubalgebra (K : LieSubalgebra R L) : LeftLeibnizSubalgebra R L where
  toSubmodule := K.toSubmodule
  lie_mem' hx hy := K.lie_mem hx hy

@[simp] theorem LieSubalgebra.toLeftLeibnizSubalgebra_toSubmodule (K : LieSubalgebra R L) :
    K.toLeftLeibnizSubalgebra.toSubmodule = K.toSubmodule := rfl

@[simp] theorem LieSubalgebra.mem_toLeftLeibnizSubalgebra (K : LieSubalgebra R L) {x : L} :
    x ∈ K.toLeftLeibnizSubalgebra ↔ x ∈ K := Iff.rfl

/-- Reinterprets a `LieIdeal R L` as a `LeftLeibnizIdeal R L`. -/
def LieIdeal.toLeftLeibnizIdeal (I : LieIdeal R L) : LeftLeibnizIdeal R L where
  toSubmodule := I.toSubmodule
  lie_mem_left' hx := _root_.lie_mem_left R L I _ _ hx
  lie_mem_right' hy := _root_.lie_mem_right R L I _ _ hy

@[simp] theorem LieIdeal.toLeftLeibnizIdeal_toSubmodule (I : LieIdeal R L) :
    I.toLeftLeibnizIdeal.toSubmodule = I.toSubmodule := rfl

@[simp] theorem LieIdeal.mem_toLeftLeibnizIdeal (I : LieIdeal R L) {x : L} :
    x ∈ I.toLeftLeibnizIdeal ↔ x ∈ I := Iff.rfl

/-- Reinterprets a `LeftLeibnizIdeal R L` of a Lie algebra as a `LieIdeal R L`. -/
def LeftLeibnizIdeal.toLieIdeal (I : LeftLeibnizIdeal R L) : LieIdeal R L where
  toSubmodule := I.toSubmodule
  lie_mem hm := I.lie_mem_right hm

@[simp] theorem LeftLeibnizIdeal.toLieIdeal_toSubmodule (I : LeftLeibnizIdeal R L) :
    I.toLieIdeal.toSubmodule = I.toSubmodule := rfl

@[simp] theorem LeftLeibnizIdeal.mem_toLieIdeal (I : LeftLeibnizIdeal R L) {x : L} :
    x ∈ I.toLieIdeal ↔ x ∈ I := Iff.rfl

@[simp] theorem LieIdeal.toLieIdeal_toLeftLeibnizIdeal (I : LieIdeal R L) :
    I.toLeftLeibnizIdeal.toLieIdeal = I := by ext; rfl

@[simp] theorem LeftLeibnizIdeal.toLeftLeibnizIdeal_toLieIdeal (I : LeftLeibnizIdeal R L) :
    I.toLieIdeal.toLeftLeibnizIdeal = I := by ext; rfl

/-- On any Lie algebra, the Leibniz two-sided center has the same underlying submodule as
`LieAlgebra.center R L`. -/
theorem LeftLeibnizAlgebra.center_toSubmodule_eq_lieCenter :
    (LeftLeibnizAlgebra.center R L).toSubmodule = (LieAlgebra.center R L).toSubmodule := by
  ext x
  simp only [LeftLeibnizIdeal.mem_toSubmodule, LeftLeibnizAlgebra.mem_center_iff,
    LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun y ↦ ?_, h⟩⟩
  rw [← lie_skew, h y, neg_zero]

/-- On any Lie algebra, the Leibniz derived ideal has the same underlying submodule as
`LieAlgebra.derivedSeries R L 1`. -/
theorem LeftLeibnizAlgebra.derivedIdeal_toSubmodule_eq_derivedSeries_one :
    (LeftLeibnizAlgebra.derivedIdeal R L).toSubmodule =
      (LieAlgebra.derivedSeries R L 1).toSubmodule := by
  rw [LeftLeibnizAlgebra.derivedIdeal_toSubmodule, LeftLeibnizAlgebra.bracketSubmodule_def,
    LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span']
  congr 2

/-- Canonical Leibniz equivalence between the `LeftLeibnizIdeal` quotient `L ⧸ I` and the
Mathlib `LieIdeal` quotient `L ⧸ I.toLieIdeal` for a Lie algebra `L`. -/
def LeftLeibnizIdeal.Quotient.lieEquivQuotient (I : LeftLeibnizIdeal R L) :
    LeibnizEquiv R (L ⧸ I) (L ⧸ I.toLieIdeal) where
  toLinearEquiv := LinearEquiv.refl R (L ⧸ I.toSubmodule)
  map_lie' x y := by
    induction x, y using Quotient.inductionOn₂ with | _ a b => rfl

@[simp] theorem LeftLeibnizIdeal.Quotient.lieEquivQuotient_mk (I : LeftLeibnizIdeal R L)
    (x : L) :
    LeftLeibnizIdeal.Quotient.lieEquivQuotient I (I.mkQ x) = I.toLieIdeal.mkQ x := rfl

@[simp] theorem LeftLeibnizIdeal.Quotient.lieEquivQuotient_symm_mk (I : LeftLeibnizIdeal R L)
    (x : L) :
    (LeftLeibnizIdeal.Quotient.lieEquivQuotient I).symm (I.toLieIdeal.mkQ x) = I.mkQ x := rfl

end LieBridges

/-! ### Schur bounds for left Leibniz and Lie algebras -/

namespace LeftLeibnizAlgebra

section LeftLeibnizSchur

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- Descended `F`-bilinear bracket from `(L ⧸ leftCenter F L)` and
`(L ⧸ (rightCenter F L).toSubmodule)` into `L`. -/
def bracketQuotBil :
    (L ⧸ leftCenter F L) →ₗ[F] (L ⧸ (rightCenter F L).toSubmodule) →ₗ[F] L :=
  Submodule.liftQ (leftCenter F L).toSubmodule
    { toFun := fun x ↦
        Submodule.liftQ (rightCenter F L).toSubmodule (bracketBil F L x)
          fun y hy ↦ by
            rw [LinearMap.mem_ker, bracketBil_apply]
            exact hy x
      map_add' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp }
    fun x hx ↦ by
      rw [LinearMap.mem_ker]
      exact Submodule.linearMap_qext _ <| LinearMap.ext fun y ↦ by
        change ⁅x, y⁆ = 0
        exact hx y

@[simp] theorem bracketQuotBil_mk (x y : L) :
    bracketQuotBil (F := F) (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = ⁅x, y⁆ := rfl

/-- Schur's theorem for left Leibniz algebras via left and right center codimensions:
if `L ⧸ leftCenter F L` and `L ⧸ (rightCenter F L).toSubmodule` are finite-dimensional, then
`derivedIdeal F L` is finite-dimensional of dimension at most the product of their dimensions. -/
theorem finiteDimensional_derivedIdeal_of_codim_left_right
    [FiniteDimensional F (L ⧸ leftCenter F L)]
    [FiniteDimensional F (L ⧸ (rightCenter F L).toSubmodule)] :
    FiniteDimensional F (derivedIdeal F L) ∧
      Module.finrank F (derivedIdeal F L) ≤
        Module.finrank F (L ⧸ leftCenter F L) *
          Module.finrank F (L ⧸ (rightCenter F L).toSubmodule) := by
  let Q₁ := L ⧸ (leftCenter F L).toSubmodule
  let Q₂ := L ⧸ (rightCenter F L).toSubmodule
  let b₁ := Module.finBasis F Q₁
  let b₂ := Module.finBasis F Q₂
  let g : Fin (Module.finrank F Q₁) × Fin (Module.finrank F Q₂) → L :=
    fun p ↦ bracketQuotBil (F := F) (b₁ p.1) (b₂ p.2)
  have hle : (derivedIdeal F L).toSubmodule ≤ Submodule.span F (Set.range g) := by
    rw [derivedIdeal_toSubmodule, bracketSubmodule_le_iff]
    intro x _ y _
    rw [← bracketQuotBil_mk (F := F) x y]
    rw [← b₁.sum_repr (Submodule.Quotient.mk x), ← b₂.sum_repr (Submodule.Quotient.mk y)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨(i, j), rfl⟩
  have : FiniteDimensional F (Submodule.span F (Set.range g)) :=
    Module.Finite.span_of_finite F (Set.finite_range g)
  have hfin : FiniteDimensional F (derivedIdeal F L) :=
    Submodule.finiteDimensional_of_le (S₁ := (derivedIdeal F L).toSubmodule) hle
  have hrank : Module.finrank F (derivedIdeal F L) ≤
      Module.finrank F Q₁ * Module.finrank F Q₂ := by
    calc
      Module.finrank F (derivedIdeal F L) ≤ Module.finrank F (Submodule.span F (Set.range g)) :=
        Submodule.finrank_mono hle
      _ ≤ Fintype.card (Fin (Module.finrank F Q₁) × Fin (Module.finrank F Q₂)) :=
        finrank_range_le_card g
      _ = Module.finrank F Q₁ * Module.finrank F Q₂ := by simp
  exact ⟨hfin, hrank⟩

/-- Weakened Schur bound `dim [L, L] ≤ l * (l + r)` for left Leibniz algebras. -/
theorem finrank_derivedIdeal_le_codim_left_mul_add
    [FiniteDimensional F (L ⧸ leftCenter F L)]
    [FiniteDimensional F (L ⧸ (rightCenter F L).toSubmodule)] :
    Module.finrank F (derivedIdeal F L) ≤
      Module.finrank F (L ⧸ leftCenter F L) *
        (Module.finrank F (L ⧸ leftCenter F L) +
          Module.finrank F (L ⧸ (rightCenter F L).toSubmodule)) :=
  (finiteDimensional_derivedIdeal_of_codim_left_right (F := F) (L := L)).2.trans
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

/-- Schur's theorem for left Leibniz algebras via two-sided center codimension:
if `L ⧸ center F L` is finite-dimensional of dimension `t`, then `derivedIdeal F L` is
finite-dimensional of dimension at most `t ^ 2`. -/
theorem finiteDimensional_derivedIdeal_of_finiteDimensional_quotient_center
    [FiniteDimensional F (L ⧸ center F L)] :
    FiniteDimensional F (derivedIdeal F L) ∧
      Module.finrank F (derivedIdeal F L) ≤ (Module.finrank F (L ⧸ center F L)) ^ 2 := by
  let f₁ : (L ⧸ center F L) →ₗ[F] (L ⧸ leftCenter F L) :=
    Submodule.factor (center_le_leftCenter : center F L ≤ leftCenter F L)
  let f₂ : (L ⧸ center F L) →ₗ[F] (L ⧸ (rightCenter F L).toSubmodule) :=
    Submodule.factor (center_toSubmodule_le_rightCenter (R := F) (L := L))
  have : FiniteDimensional F (L ⧸ leftCenter F L) :=
    FiniteDimensional.of_surjective f₁ (Submodule.factor_surjective _)
  have : FiniteDimensional F (L ⧸ (rightCenter F L).toSubmodule) :=
    FiniteDimensional.of_surjective f₂ (Submodule.factor_surjective _)
  obtain ⟨hfin, hrank⟩ := finiteDimensional_derivedIdeal_of_codim_left_right (F := F) (L := L)
  have hl : Module.finrank F (L ⧸ leftCenter F L) ≤ Module.finrank F (L ⧸ center F L) :=
    LinearMap.finrank_le_finrank_of_surjective (f := f₁) (Submodule.factor_surjective _)
  have hr : Module.finrank F (L ⧸ (rightCenter F L).toSubmodule) ≤
      Module.finrank F (L ⧸ center F L) :=
    LinearMap.finrank_le_finrank_of_surjective (f := f₂) (Submodule.factor_surjective _)
  refine ⟨hfin, hrank.trans ?_⟩
  rw [sq]
  exact Nat.mul_le_mul hl hr

end LeftLeibnizSchur

end LeftLeibnizAlgebra

namespace LieAlgebra

section LieSchur

variable {F : Type u} {L : Type v} [Field F] [LieRing L] [LieAlgebra F L]

/-- Schur's theorem for Lie algebras: if `L ⧸ LieAlgebra.center F L` is finite-dimensional of
dimension `t`, then `LieAlgebra.derivedSeries F L 1` is finite-dimensional of dimension at most
`t * (t - 1) / 2`. -/
theorem finiteDimensional_derivedSeries_one_of_finiteDimensional_quotient_center
    [FiniteDimensional F (L ⧸ LieAlgebra.center F L)] :
    FiniteDimensional F (LieAlgebra.derivedSeries F L 1) ∧
      Module.finrank F (LieAlgebra.derivedSeries F L 1) ≤
        Module.finrank F (L ⧸ LieAlgebra.center F L) *
          (Module.finrank F (L ⧸ LieAlgebra.center F L) - 1) / 2 := by
  let Q := L ⧸ (LieAlgebra.center F L).toSubmodule
  let t := Module.finrank F Q
  let b := Module.finBasis F Q
  let B : Q →ₗ[F] Q →ₗ[F] L :=
    Submodule.liftQ (LieAlgebra.center F L).toSubmodule
      { toFun := fun x ↦
          Submodule.liftQ (LieAlgebra.center F L).toSubmodule
            (LeftLeibnizAlgebra.bracketBil F L x)
            fun y hy ↦ by
              rw [LinearMap.mem_ker, LeftLeibnizAlgebra.bracketBil_apply]
              exact hy x
        map_add' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp }
      fun x hx ↦ by
        rw [LinearMap.mem_ker]
        exact Submodule.linearMap_qext _ <| LinearMap.ext fun y ↦ by
          change ⁅x, y⁆ = 0
          rw [← lie_skew, hx y, neg_zero]
  have hBself : ∀ q : Q, B q q = 0 := fun q ↦ by
    induction q using Submodule.Quotient.induction_on with | _ x => exact lie_self x
  have hBskew : ∀ q₁ q₂ : Q, B q₁ q₂ = -B q₂ q₁ := fun q₁ q₂ ↦ by
    induction q₁ using Submodule.Quotient.induction_on with | _ x =>
    induction q₂ using Submodule.Quotient.induction_on with | _ y =>
    exact (lie_skew x y).symm
  let ι := {p : Fin t × Fin t // p.1 < p.2}
  let g : ι → L := fun p ↦ B (b p.val.1) (b p.val.2)
  have hle : (LieAlgebra.derivedSeries F L 1).toSubmodule ≤ Submodule.span F (Set.range g) := by
    rw [← LeftLeibnizAlgebra.derivedIdeal_toSubmodule_eq_derivedSeries_one,
      LeftLeibnizAlgebra.derivedIdeal_toSubmodule, LeftLeibnizAlgebra.bracketSubmodule_le_iff]
    intro x _ y _
    have hxy : ⁅x, y⁆ = B (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) := rfl
    rw [hxy, ← b.sum_repr (Submodule.Quotient.mk x), ← b.sum_repr (Submodule.Quotient.mk y)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact Submodule.subset_span ⟨⟨(i, j), hij⟩, rfl⟩
    · rw [hBself]; exact Submodule.zero_mem _
    · rw [hBskew, neg_mem_iff]
      exact Submodule.subset_span ⟨⟨(j, i), hij⟩, rfl⟩
  have hcard : Fintype.card ι = t * (t - 1) / 2 := by
    classical
    have hbij : ι ≃ Σ j : Fin t, Finset.Iio j :=
      { toFun := fun p ↦ ⟨p.val.2, p.val.1, Finset.mem_Iio.mpr p.property⟩
        invFun := fun q ↦ ⟨(q.2.val, q.1), Finset.mem_Iio.mp q.2.property⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [Fintype.card_congr hbij, Fintype.card_sigma]
    simp only [Fintype.card_coe, Fin.card_Iio]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) t, Finset.sum_range_id]
  have : FiniteDimensional F (Submodule.span F (Set.range g)) :=
    Module.Finite.span_of_finite F (Set.finite_range g)
  have hfin : FiniteDimensional F (LieAlgebra.derivedSeries F L 1) :=
    Submodule.finiteDimensional_of_le (S₁ := (LieAlgebra.derivedSeries F L 1).toSubmodule) hle
  have hrank : Module.finrank F (LieAlgebra.derivedSeries F L 1) ≤ t * (t - 1) / 2 := by
    calc
      Module.finrank F (LieAlgebra.derivedSeries F L 1) ≤
          Module.finrank F (Submodule.span F (Set.range g)) := Submodule.finrank_mono hle
      _ ≤ Fintype.card ι := finrank_range_le_card g
      _ = t * (t - 1) / 2 := hcard
  exact ⟨hfin, hrank⟩

/-- Weakened Schur bound `dim [L, L] ≤ t * (t + 1) / 2` for Lie algebras. -/
theorem finrank_derivedSeries_one_le_mul_succ_div_two
    [FiniteDimensional F (L ⧸ LieAlgebra.center F L)] :
    Module.finrank F (LieAlgebra.derivedSeries F L 1) ≤
      Module.finrank F (L ⧸ LieAlgebra.center F L) *
        (Module.finrank F (L ⧸ LieAlgebra.center F L) + 1) / 2 :=
  (finiteDimensional_derivedSeries_one_of_finiteDimensional_quotient_center
    (F := F) (L := L)).2.trans
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le _ 1 |>.trans (Nat.le_succ _))))

end LieSchur

end LieAlgebra

/-! ### Two-dimensional non-Lie non-symmetric left Leibniz witness -/

/-- The 2-dimensional left Leibniz `R`-algebra on `R × R` with bracket
`⁅(a₁, b₁), (a₂, b₂)⁆ = (0, a₁ * b₂)`. Over any nontrivial commutative ring `R`, this algebra is
non-Lie, its left and right centers are distinct, and its right center is not a two-sided ideal. -/
def LeftLeibnizWitness (R : Type u) : Type u := R × R

namespace LeftLeibnizWitness

section PairAPI

variable {R : Type u}

/-- Pair constructor on `LeftLeibnizWitness R`. -/
def mk (a b : R) : LeftLeibnizWitness R := (a, b)

@[simp] theorem fst_mk (a b : R) : (mk a b).1 = a := rfl

@[simp] theorem snd_mk (a b : R) : (mk a b).2 = b := rfl

end PairAPI

section AlgebraStructure

variable {R : Type u} [CommRing R]

/-- Additive commutative group structure on `LeftLeibnizWitness R`. -/
instance instAddCommGroup : AddCommGroup (LeftLeibnizWitness R) :=
  inferInstanceAs (AddCommGroup (R × R))

/-- `R`-module structure on `LeftLeibnizWitness R`. -/
instance instModule : Module R (LeftLeibnizWitness R) := inferInstanceAs (Module R (R × R))

/-- Bracket `⁅(a₁, b₁), (a₂, b₂)⁆ = (0, a₁ * b₂)` on `LeftLeibnizWitness R`. -/
instance instBracket : Bracket (LeftLeibnizWitness R) (LeftLeibnizWitness R) :=
  ⟨fun x y ↦ (0, x.1 * y.2)⟩

@[simp] theorem zero_fst : (0 : LeftLeibnizWitness R).1 = 0 := rfl

@[simp] theorem zero_snd : (0 : LeftLeibnizWitness R).2 = 0 := rfl

@[simp] theorem fst_lie (x y : LeftLeibnizWitness R) : (⁅x, y⁆ : LeftLeibnizWitness R).1 = 0 := rfl

@[simp] theorem snd_lie (x y : LeftLeibnizWitness R) :
    (⁅x, y⁆ : LeftLeibnizWitness R).2 = x.1 * y.2 := rfl

@[simp] theorem mk_lie_mk (a₁ b₁ a₂ b₂ : R) : ⁅mk a₁ b₁, mk a₂ b₂⁆ = mk 0 (a₁ * b₂) := rfl

/-- `LeftLeibnizRing` structure on `LeftLeibnizWitness R`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (LeftLeibnizWitness R) where
  add_lie _ _ _ := Prod.ext (add_zero 0).symm (add_mul _ _ _)
  lie_add _ _ _ := Prod.ext (add_zero 0).symm (mul_add _ _ _)
  leibniz_lie _ _ _ := Prod.ext (add_zero 0).symm <| by
    change _ * (_ * _) = 0 * _ + _ * (_ * _)
    rw [zero_mul, zero_add, mul_left_comm]

/-- `LeftLeibnizAlgebra R` structure on `LeftLeibnizWitness R`. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra R (LeftLeibnizWitness R) where
  smul_lie _ _ _ := Prod.ext (smul_zero _).symm (smul_mul_assoc _ _ _)
  lie_smul _ _ _ := Prod.ext (smul_zero _).symm (mul_smul_comm _ _ _)

/-- Membership in `leftCenter` of `LeftLeibnizWitness R` is vanishing of the first coordinate. -/
theorem mem_leftCenter_iff {x : LeftLeibnizWitness R} :
    x ∈ LeftLeibnizAlgebra.leftCenter R (LeftLeibnizWitness R) ↔ x.1 = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx y ↦ Prod.ext rfl (by simp [hx])⟩
  simpa using congrArg Prod.snd (hx (mk 0 1))

/-- Membership in `rightCenter` of `LeftLeibnizWitness R` is vanishing of the second coordinate. -/
theorem mem_rightCenter_iff {x : LeftLeibnizWitness R} :
    x ∈ LeftLeibnizAlgebra.rightCenter R (LeftLeibnizWitness R) ↔ x.2 = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx y ↦ Prod.ext rfl (by simp [hx])⟩
  simpa using congrArg Prod.snd (hx (mk 1 0))

/-- Over any commutative ring `R`, `LeftLeibnizWitness R` has trivial two-sided center. -/
theorem center_eq_bot :
    LeftLeibnizAlgebra.center R (LeftLeibnizWitness R) = ⊥ := by
  ext x
  simp only [LeftLeibnizAlgebra.mem_center_iff, LeftLeibnizIdeal.mem_bot]
  refine ⟨fun hx ↦ Prod.ext ?_ ?_, fun hx ↦ by subst hx; simp⟩
  · simpa using congrArg Prod.snd (hx.1 (mk 0 1))
  · simpa using congrArg Prod.snd (hx.2 (mk 1 0))

/-- Over a nontrivial commutative ring `R`, `LeftLeibnizWitness R` has a nonzero diagonal bracket
and is therefore not a Lie algebra. -/
theorem exists_lie_self_ne_zero [Nontrivial R] :
    ∃ x : LeftLeibnizWitness R, ⁅x, x⁆ ≠ 0 :=
  ⟨mk 1 1, fun h ↦ one_ne_zero (α := R) (by simpa using congrArg Prod.snd h)⟩

/-- Over a nontrivial commutative ring `R`, the Leibniz kernel of `LeftLeibnizWitness R` is
nontrivial. -/
theorem leibnizKernel_ne_bot [Nontrivial R] :
    LeftLeibnizAlgebra.leibnizKernel R (LeftLeibnizWitness R) ≠ ⊥ := by
  rw [ne_eq, LeftLeibnizAlgebra.leibnizKernel_eq_bot_iff, not_forall]
  exact exists_lie_self_ne_zero

/-- Over a nontrivial commutative ring `R`, the left center and right center of
`LeftLeibnizWitness R` are distinct. -/
theorem leftCenter_ne_rightCenter [Nontrivial R] :
    (LeftLeibnizAlgebra.leftCenter R (LeftLeibnizWitness R)).toLeftLeibnizSubalgebra ≠
      LeftLeibnizAlgebra.rightCenter R (LeftLeibnizWitness R) := by
  intro h
  have hmem : mk 1 0 ∈
      (LeftLeibnizAlgebra.leftCenter R (LeftLeibnizWitness R)).toLeftLeibnizSubalgebra := by
    rw [h, mem_rightCenter_iff, snd_mk]
  rw [LeftLeibnizIdeal.mem_toLeftLeibnizSubalgebra, mem_leftCenter_iff, fst_mk] at hmem
  exact one_ne_zero hmem

/-- Over a nontrivial commutative ring `R`, `rightCenter` of `LeftLeibnizWitness R` is not closed
under right multiplication by ambient elements, hence is not a two-sided ideal. -/
theorem exists_lie_notMem_rightCenter [Nontrivial R] :
    ∃ x ∈ LeftLeibnizAlgebra.rightCenter R (LeftLeibnizWitness R),
      ∃ y : LeftLeibnizWitness R,
        ⁅x, y⁆ ∉ LeftLeibnizAlgebra.rightCenter R (LeftLeibnizWitness R) := by
  refine ⟨mk 1 0, ?_, mk 0 1, ?_⟩
  · exact mem_rightCenter_iff.mpr rfl
  · rw [mem_rightCenter_iff, mk_lie_mk, snd_mk, mul_one]
    exact one_ne_zero

/-- Over a nontrivial commutative ring `R`, no two-sided ideal of `LeftLeibnizWitness R` has
underlying subalgebra equal to `rightCenter`. -/
theorem not_exists_ideal_eq_rightCenter [Nontrivial R] :
    ¬ ∃ I : LeftLeibnizIdeal R (LeftLeibnizWitness R),
      I.toLeftLeibnizSubalgebra = LeftLeibnizAlgebra.rightCenter R (LeftLeibnizWitness R) := by
  rintro ⟨I, hI⟩
  obtain ⟨x, hx, y, hy⟩ := exists_lie_notMem_rightCenter (R := R)
  have hxI : x ∈ I := by rwa [← LeftLeibnizIdeal.mem_toLeftLeibnizSubalgebra, hI]
  exact hy (by rw [← hI]; exact I.lie_mem_left hxI)

end AlgebraStructure

end LeftLeibnizWitness
