module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Pi.Basic

import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.RepresentationTheory.Irreducible

/-!
# Equivariant Endomorphism Algebras, Automorphism Groups, and Isotypic Block Decomposition

For a representation `ρ : Representation R G V` of a monoid `G` on an `R`-module `V`, the
`G`-equivariant linear endomorphisms form a unital subring `ρ.endSubring ≤ Module.End R V` (and a
`k`-subalgebra `ρ.endSubalgebra` when `k` is commutative) whose unit group identifies with the
subgroup `ρ.equivariantGL ≤ (V ≃ₗ[R] V)` of `G`-equivariant linear automorphisms.

Over a field `k`, Schur's lemma makes `ρ.endSubring` a division ring when `ρ` is irreducible. A
representation is of *real type* (`ρ.IsOfRealType`) when `V` is nontrivial and
`algebraMap k ρ.endSubalgebra` is surjective; over a field `k`, this map is injective whenever `V`
is nontrivial, characterizing `ρ.IsOfRealType` via bijectivity of `algebraMap k ρ.endSubalgebra`,
`Nonempty (k ≃ₐ[k] ρ.endSubalgebra)`, and `Module.finrank k ρ.endSubalgebra = 1`, with descent
along arbitrary field extensions `K / k`. Combining finite-power matrix identifications with Schur
orthogonality gives the Wedderburn block decomposition of `τ.endSubalgebra` and `τ.equivariantGL`.

## Main declarations

* `Representation.endSubring`, `Representation.endSubringEquivOfEquiv`: subring of `G`-equivariant
  endomorphisms and transport along `Representation.Equiv`.
* `Representation.endSubalgebra`, `Representation.endSubalgebraAlgEquivOfEquiv`,
  `Representation.intertwiningAlgEquivEndSubalgebra`,
  `Representation.intertwiningLinearEquivEndSubalgebra`: `k`-subalgebra of `G`-equivariant
  endomorphisms and identifications with `ρ.IntertwiningMap ρ`.
* `Representation.IsOfRealType`, `Representation.Equiv.isOfRealType_iff`: real-type predicate and
  invariance under `Representation.Equiv`.
* `Representation.IsIrreducible.bijective_of_mem_endSubring`,
  `Representation.IsIrreducible.divisionRingEndSubring`: Schur's division-ring structure.
* `Representation.algebraMap_endSubalgebra_injective`, `Representation.IsOfRealType.algEquivSelf`,
  `Representation.isOfRealType_iff_bijective_algebraMap`,
  `Representation.isOfRealType_iff_nonempty_algEquiv_self`,
  `Representation.isOfRealType_iff_finrank_eq_one`,
  `Representation.IsIrreducible.isOfRealType_of_isAlgClosed`: scalar-map injectivity and field
  characterizations of `IsOfRealType`.
* `Representation.isIrreducible_of_baseChange`, `Representation.isOfRealType_of_baseChange`,
  `Representation.isOfRealType_of_baseChange_isIrreducible`: scalar-extension descent over fields.
* `Representation.equivariantGL`, `Representation.equivariantGLMulEquivUnits`,
  `Representation.equivariantGLMulEquivOfEquiv`: equivariant general linear group and transport.
* `Representation.piEndSubringEquivMatrix`, `Representation.piEndSubalgebraEquivMatrix`,
  `Representation.piEquivariantGLMulEquivMatrixGL`: finite-power matrix identifications.
* `Representation.isotypicEndSubalgebraEquiv`, `Representation.isotypicEquivariantGLMulEquiv`:
  isotypic Wedderburn block decompositions of equivariant endomorphisms and automorphisms.
* `Representation.zmodFourRotation`, `Representation.isIrreducible_zmodFourRotation`,
  `Representation.not_isOfRealType_zmodFourRotation`, `Representation.exists_isOfRealType_rat`,
  `Representation.exists_isIrreducible_and_not_isOfRealType_rat`: nontrivial `ℚ`-witnesses.
-/

public section

open DirectSum
open scoped TensorProduct

namespace Representation

/-! ### Equivariant endomorphism subrings -/

section EndSubring

variable {R G V W U : Type*} [Ring R] [Monoid G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- The unital subring `End_G(V) ≤ Module.End R V` of `G`-equivariant `R`-linear endomorphisms of
a representation `ρ : Representation R G V`. -/
def endSubring (ρ : Representation R G V) : Subring (Module.End R V) where
  carrier := {f : Module.End R V | ∀ g : G, f ∘ₗ ρ g = ρ g ∘ₗ f}
  mul_mem' {f₁ f₂} hf₁ hf₂ g := by
    change (f₁ ∘ₗ f₂) ∘ₗ ρ g = ρ g ∘ₗ (f₁ ∘ₗ f₂)
    rw [LinearMap.comp_assoc, hf₂ g, ← LinearMap.comp_assoc, hf₁ g, LinearMap.comp_assoc]
  one_mem' _ := rfl
  add_mem' {_ _} h₁ h₂ g := by simp [LinearMap.add_comp, LinearMap.comp_add, h₁ g, h₂ g]
  zero_mem' _ := by simp
  neg_mem' {_} h g := by simp [LinearMap.neg_comp, LinearMap.comp_neg, h g]

/-- Underlying set characterization of `Representation.endSubring`. -/
theorem endSubring_def (ρ : Representation R G V) : (ρ.endSubring : Set (Module.End R V)) =
    {f : Module.End R V | ∀ g : G, f ∘ₗ ρ g = ρ g ∘ₗ f} := (rfl)

/-- Membership characterization for `Representation.endSubring`. -/
@[simp, grind =] theorem mem_endSubring_iff {ρ : Representation R G V} {f : Module.End R V} :
    f ∈ ρ.endSubring ↔ ∀ g : G, f ∘ₗ ρ g = ρ g ∘ₗ f := Iff.rfl

/-- Pointwise characterization of membership in `Representation.endSubring`. -/
theorem mem_endSubring_iff_apply {ρ : Representation R G V} {f : Module.End R V} :
    f ∈ ρ.endSubring ↔ ∀ (g : G) (v : V), f (ρ g v) = ρ g (f v) := by simp [LinearMap.ext_iff]

section Transport

variable {ρ : Representation R G V} {σ : Representation R G W} {τ : Representation R G U}

private theorem conj_mem_endSubring (e : ρ.Equiv σ) {f : Module.End R V} (hf : f ∈ ρ.endSubring) :
    (e.toLinearEquiv : V →ₗ[R] W) ∘ₗ f ∘ₗ (e.symm.toLinearEquiv : W →ₗ[R] V) ∈ σ.endSubring :=
  fun g ↦ LinearMap.ext fun w ↦ by
    have hsymm := IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g w
    have hfw := LinearMap.congr_fun (hf g) (e.symm w)
    have he := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g (f (e.symm w))
    simpa using (congrArg e ((congrArg f hsymm).trans hfw)).trans he

/-- Conjugation by `e : ρ.Equiv σ` transports equivariant endomorphism subrings via
`f ↦ e ∘ₗ f ∘ₗ e.symm`. -/
def endSubringEquivOfEquiv (e : ρ.Equiv σ) : ρ.endSubring ≃+* σ.endSubring where
  toFun f := ⟨(e.toLinearEquiv : V →ₗ[R] W) ∘ₗ f.val ∘ₗ (e.symm.toLinearEquiv : W →ₗ[R] V),
    conj_mem_endSubring e f.property⟩
  invFun f := ⟨(e.symm.toLinearEquiv : W →ₗ[R] V) ∘ₗ f.val ∘ₗ (e.toLinearEquiv : V →ₗ[R] W),
    conj_mem_endSubring e.symm f.property⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_mul' _ _ := by ext; simp
  map_add' _ _ := by ext; simp

/-- Underlying `Module.End` conjugation formula for `Representation.endSubringEquivOfEquiv`. -/
theorem endSubringEquivOfEquiv_def (e : ρ.Equiv σ) (f : ρ.endSubring) :
    (endSubringEquivOfEquiv e f : Module.End R W) =
      (e.toLinearEquiv : V →ₗ[R] W) ∘ₗ f.val ∘ₗ (e.symm.toLinearEquiv : W →ₗ[R] V) := (rfl)

/-- Pointwise evaluation of `Representation.endSubringEquivOfEquiv`. -/
@[simp, grind =] theorem coe_endSubringEquivOfEquiv_apply (e : ρ.Equiv σ)
    (f : ρ.endSubring) (w : W) :
    (endSubringEquivOfEquiv e f : Module.End R W) w = e (f.val (e.symm w)) := (rfl)

/-- Pointwise evaluation of the inverse of `Representation.endSubringEquivOfEquiv`. -/
@[grind =] theorem coe_endSubringEquivOfEquiv_symm_apply (e : ρ.Equiv σ)
    (f : σ.endSubring) (v : V) :
    ((endSubringEquivOfEquiv e).symm f : Module.End R V) v = e.symm (f.val (e v)) := (rfl)

/-- Transporting `Representation.endSubring` along `Equiv.refl` is the identity ring equivalence. -/
@[simp] theorem endSubringEquivOfEquiv_refl (ρ : Representation R G V) :
    endSubringEquivOfEquiv (Equiv.refl ρ) = RingEquiv.refl ρ.endSubring := by ext f v; rfl

/-- Inversion formula for `Representation.endSubringEquivOfEquiv`. -/
@[simp] theorem endSubringEquivOfEquiv_symm (e : ρ.Equiv σ) :
    (endSubringEquivOfEquiv e).symm = endSubringEquivOfEquiv e.symm := by ext f v; rfl

/-- Functoriality of `Representation.endSubringEquivOfEquiv` under composition of equivalences. -/
theorem endSubringEquivOfEquiv_trans (e₁ : ρ.Equiv σ) (e₂ : σ.Equiv τ) :
    (endSubringEquivOfEquiv e₁).trans (endSubringEquivOfEquiv e₂) =
      endSubringEquivOfEquiv (e₁.trans e₂) := by ext f u; rfl

end Transport

end EndSubring

/-! ### Equivariant endomorphism subalgebras and real-type predicate -/

section EndSubalgebra

variable {k G V W U : Type*} [CommRing k] [Monoid G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

/-- Over a commutative ring `k`, the `G`-equivariant linear endomorphisms of `ρ` form a
`k`-subalgebra `ρ.endSubalgebra ≤ₐ[k] Module.End k V` extending `ρ.endSubring`. -/
def endSubalgebra (ρ : Representation k G V) : Subalgebra k (Module.End k V) where
  __ := ρ.endSubring
  algebraMap_mem' _ _ := by ext v; simp [Module.algebraMap_end_apply]

/-- Underlying set characterization of `Representation.endSubalgebra`. -/
theorem endSubalgebra_def (ρ : Representation k G V) :
    (ρ.endSubalgebra : Set (Module.End k V)) =
      {f : Module.End k V | ∀ g : G, f ∘ₗ ρ g = ρ g ∘ₗ f} := (rfl)

/-- Underlying subring of `Representation.endSubalgebra` is `Representation.endSubring`. -/
@[simp, grind =] theorem toSubring_endSubalgebra (ρ : Representation k G V) :
    ρ.endSubalgebra.toSubring = ρ.endSubring := (rfl)

/-- Membership characterization for `Representation.endSubalgebra`. -/
@[simp, grind =] theorem mem_endSubalgebra_iff {ρ : Representation k G V} {f : Module.End k V} :
    f ∈ ρ.endSubalgebra ↔ ∀ g : G, f ∘ₗ ρ g = ρ g ∘ₗ f := Iff.rfl

/-- Pointwise characterization of membership in `Representation.endSubalgebra`. -/
theorem mem_endSubalgebra_iff_apply {ρ : Representation k G V} {f : Module.End k V} :
    f ∈ ρ.endSubalgebra ↔ ∀ (g : G) (v : V), f (ρ g v) = ρ g (f v) := by simp [LinearMap.ext_iff]

/-- Scalar-multiplication action of `algebraMap k ρ.endSubalgebra c` on `V`. -/
theorem coe_algebraMap_endSubalgebra_apply (ρ : Representation k G V) (c : k) (v : V) :
    (algebraMap k ρ.endSubalgebra c : Module.End k V) v = c • v := (rfl)

section Transport

variable {ρ : Representation k G V} {σ : Representation k G W} {τ : Representation k G U}

/-- Conjugation by `e : ρ.Equiv σ` transports equivariant endomorphism subalgebras as `k`-algebras
via `f ↦ e ∘ₗ f ∘ₗ e.symm`. -/
def endSubalgebraAlgEquivOfEquiv (e : ρ.Equiv σ) : ρ.endSubalgebra ≃ₐ[k] σ.endSubalgebra where
  __ := endSubringEquivOfEquiv e
  map_smul' c f := by
    ext w
    change e (c • f.val (e.symm w)) = c • e (f.val (e.symm w))
    rw [map_smul]

/-- Underlying `Module.End` conjugation formula for
`Representation.endSubalgebraAlgEquivOfEquiv`. -/
theorem endSubalgebraAlgEquivOfEquiv_def (e : ρ.Equiv σ) (f : ρ.endSubalgebra) :
    (endSubalgebraAlgEquivOfEquiv e f : Module.End k W) =
      (e.toLinearEquiv : V →ₗ[k] W) ∘ₗ f.val ∘ₗ (e.symm.toLinearEquiv : W →ₗ[k] V) := (rfl)

/-- Pointwise evaluation of `Representation.endSubalgebraAlgEquivOfEquiv`. -/
@[simp, grind =] theorem coe_endSubalgebraAlgEquivOfEquiv_apply (e : ρ.Equiv σ)
    (f : ρ.endSubalgebra) (w : W) :
    (endSubalgebraAlgEquivOfEquiv e f : Module.End k W) w = e (f.val (e.symm w)) := (rfl)

/-- Pointwise evaluation of the inverse of `Representation.endSubalgebraAlgEquivOfEquiv`. -/
@[grind =] theorem coe_endSubalgebraAlgEquivOfEquiv_symm_apply (e : ρ.Equiv σ)
    (f : σ.endSubalgebra) (v : V) :
    ((endSubalgebraAlgEquivOfEquiv e).symm f : Module.End k V) v = e.symm (f.val (e v)) := (rfl)

/-- Transporting `Representation.endSubalgebra` along `Equiv.refl` is the identity algebra
equivalence. -/
@[simp] theorem endSubalgebraAlgEquivOfEquiv_refl (ρ : Representation k G V) :
    endSubalgebraAlgEquivOfEquiv (Equiv.refl ρ) = AlgEquiv.refl := by ext f v; rfl

/-- Inversion formula for `Representation.endSubalgebraAlgEquivOfEquiv`. -/
@[simp] theorem endSubalgebraAlgEquivOfEquiv_symm (e : ρ.Equiv σ) :
    (endSubalgebraAlgEquivOfEquiv e).symm = endSubalgebraAlgEquivOfEquiv e.symm := by ext f v; rfl

/-- Functoriality of `Representation.endSubalgebraAlgEquivOfEquiv` under composition of
equivalences. -/
theorem endSubalgebraAlgEquivOfEquiv_trans (e₁ : ρ.Equiv σ) (e₂ : σ.Equiv τ) :
    (endSubalgebraAlgEquivOfEquiv e₁).trans (endSubalgebraAlgEquivOfEquiv e₂) =
      endSubalgebraAlgEquivOfEquiv (e₁.trans e₂) := by ext f u; rfl

end Transport

section IntertwiningEquiv

variable (ρ : Representation k G V)

/-- Canonical `k`-algebra isomorphism between `ρ.IntertwiningMap ρ` and `ρ.endSubalgebra`. -/
def intertwiningAlgEquivEndSubalgebra : ρ.IntertwiningMap ρ ≃ₐ[k] ρ.endSubalgebra where
  toFun f := ⟨f.toLinearMap, f.isIntertwining'⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Underlying endomorphism of `Representation.intertwiningAlgEquivEndSubalgebra`. -/
@[simp, grind =] theorem coe_intertwiningAlgEquivEndSubalgebra_apply (f : ρ.IntertwiningMap ρ) :
    (ρ.intertwiningAlgEquivEndSubalgebra f : Module.End k V) = f.toLinearMap := (rfl)

/-- Underlying linear map of the inverse of `Representation.intertwiningAlgEquivEndSubalgebra`. -/
@[simp, grind =] theorem toLinearMap_intertwiningAlgEquivEndSubalgebra_symm_apply
    (f : ρ.endSubalgebra) :
    (ρ.intertwiningAlgEquivEndSubalgebra.symm f).toLinearMap = f.val := (rfl)

/-- Canonical `k`-linear isomorphism between `ρ.IntertwiningMap ρ` and `ρ.endSubalgebra`. -/
def intertwiningLinearEquivEndSubalgebra : ρ.IntertwiningMap ρ ≃ₗ[k] ρ.endSubalgebra :=
  ρ.intertwiningAlgEquivEndSubalgebra.toLinearEquiv

/-- Definitional expansion of `Representation.intertwiningLinearEquivEndSubalgebra`. -/
theorem intertwiningLinearEquivEndSubalgebra_def : ρ.intertwiningLinearEquivEndSubalgebra =
    ρ.intertwiningAlgEquivEndSubalgebra.toLinearEquiv := (rfl)

/-- Underlying endomorphism of `Representation.intertwiningLinearEquivEndSubalgebra`. -/
@[simp, grind =] theorem coe_intertwiningLinearEquivEndSubalgebra_apply
    (f : ρ.IntertwiningMap ρ) :
    (ρ.intertwiningLinearEquivEndSubalgebra f : Module.End k V) = f.toLinearMap := (rfl)

/-- Underlying linear map of the inverse of `Representation.intertwiningLinearEquivEndSubalgebra`.
-/
@[simp, grind =] theorem toLinearMap_intertwiningLinearEquivEndSubalgebra_symm_apply
    (f : ρ.endSubalgebra) :
    (ρ.intertwiningLinearEquivEndSubalgebra.symm f).toLinearMap = f.val := (rfl)

/-- When `V` is finitely generated and Noetherian over `k`, `ρ.endSubalgebra` is module-finite. -/
instance instModuleFiniteEndSubalgebra [Module.Finite k V] [IsNoetherian k V] :
    Module.Finite k ρ.endSubalgebra :=
  Module.Finite.equiv ρ.intertwiningLinearEquivEndSubalgebra

end IntertwiningEquiv

/-- A `k`-representation `ρ` over a commutative ring `k` is *of real type* (scalar-endomorphism
type) if `V` is nontrivial and `algebraMap k ρ.endSubalgebra` is surjective. -/
def IsOfRealType (ρ : Representation k G V) : Prop :=
  Nontrivial V ∧ Function.Surjective (algebraMap k ρ.endSubalgebra)

/-- Unfolding equivalence for `Representation.IsOfRealType`. -/
@[simp, grind =] theorem isOfRealType_iff (ρ : Representation k G V) :
    ρ.IsOfRealType ↔ Nontrivial V ∧ Function.Surjective (algebraMap k ρ.endSubalgebra) := Iff.rfl

/-- A representation of real type has a nontrivial underlying module. -/
theorem IsOfRealType.nontrivial {ρ : Representation k G V} (hρ : ρ.IsOfRealType) : Nontrivial V :=
  hρ.1

/-- Every equivariant endomorphism of a real-type representation acts by a scalar from `k`. -/
theorem IsOfRealType.exists_smul_eq {ρ : Representation k G V} (hρ : ρ.IsOfRealType)
    (f : ρ.endSubalgebra) : ∃ c : k, ∀ v : V, f.val v = c • v := by
  obtain ⟨c, hc⟩ := hρ.2 f
  exact ⟨c, fun v ↦ (LinearMap.congr_fun (congrArg Subtype.val hc) v).symm⟩

private theorem Equiv.isOfRealType {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) (h : ρ.IsOfRealType) : σ.IsOfRealType := by
  refine ⟨e.toLinearEquiv.symm.toEquiv.nontrivial_congr.mpr h.1, fun f ↦ ?_⟩
  obtain ⟨c, hc⟩ := h.2 ((endSubalgebraAlgEquivOfEquiv e).symm f)
  exact ⟨c, by rw [← (endSubalgebraAlgEquivOfEquiv e).commutes c, hc, AlgEquiv.apply_symm_apply]⟩

/-- Being of real type is invariant under equivalence of `k`-representations. -/
theorem Equiv.isOfRealType_iff {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) : ρ.IsOfRealType ↔ σ.IsOfRealType :=
  ⟨e.isOfRealType, e.symm.isOfRealType⟩

end EndSubalgebra

/-! ### Schur's division ring, real-type characterizations, and scalar-extension descent -/

section SchurAndRealType

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

private theorem nontrivial_endSubalgebra_iff (ρ : Representation k G V) :
    Nontrivial ρ.endSubalgebra ↔ Nontrivial V := by
  refine ⟨fun h ↦ by contrapose! h; infer_instance, fun _ ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  exact ⟨⟨0, 1, fun h01 ↦
    hv₀ (by simpa using LinearMap.congr_fun (congrArg Subtype.val h01).symm v₀)⟩⟩

/-- **Schur's lemma (automorphism form)**: for an irreducible representation `ρ` over a field `k`,
every nonzero `f ∈ ρ.endSubring` is bijective on `V`. -/
theorem IsIrreducible.bijective_of_mem_endSubring {ρ : Representation k G V} [ρ.IsIrreducible]
    {f : Module.End k V} (hf : f ∈ ρ.endSubring) (hne : f ≠ 0) : Function.Bijective f :=
  (IsIrreducible.bijective_or_eq_zero (⟨f, mem_endSubring_iff.mp hf⟩ : ρ.IntertwiningMap ρ))
    |>.resolve_right fun h0 ↦ hne (congrArg IntertwiningMap.toLinearMap h0)

/-- **Schur's division ring**: for irreducible `ρ` over a field `k`, `ρ.endSubring` is a division
ring (`@[instance_reducible]` def rather than `instance` to avoid `CommRing` diamonds). -/
@[instance_reducible] noncomputable def IsIrreducible.divisionRingEndSubring
    (ρ : Representation k G V) [hρ : ρ.IsIrreducible] : DivisionRing ρ.endSubring := by
  classical
  have : Nontrivial ρ.endSubring := (nontrivial_endSubalgebra_iff ρ).mpr hρ.nontrivial
  refine DivisionRing.ofIsUnitOrEqZero fun f ↦ or_iff_not_imp_right.mpr fun hf ↦ ?_
  let e : ρ.Equiv ρ := IntertwiningMap.ofBijective ⟨f.val, f.property⟩
    (IsIrreducible.bijective_of_mem_endSubring f.property fun h0 ↦ hf (Subtype.ext h0))
  exact ⟨⟨f, ⟨(e.symm.toLinearEquiv : V →ₗ[k] V), e.symm.isIntertwining'⟩,
    Subtype.ext (LinearMap.ext e.apply_symm_apply),
    Subtype.ext (LinearMap.ext e.symm_apply_apply)⟩, rfl⟩

/-- Over a field `k`, when `V` is nontrivial, `algebraMap k ρ.endSubalgebra` is injective. -/
theorem algebraMap_endSubalgebra_injective (ρ : Representation k G V) [Nontrivial V] :
    Function.Injective (algebraMap k ρ.endSubalgebra) :=
  let _ : Nontrivial ρ.endSubalgebra := (nontrivial_endSubalgebra_iff ρ).mpr ‹_›
  RingHom.injective (algebraMap k ρ.endSubalgebra)

/-- Over a field `k`, `ρ` is of real type iff `algebraMap k ρ.endSubalgebra` is bijective. -/
theorem isOfRealType_iff_bijective_algebraMap (ρ : Representation k G V) :
    ρ.IsOfRealType ↔ Function.Bijective (algebraMap k ρ.endSubalgebra) := by
  rw [isOfRealType_iff]
  refine ⟨fun ⟨hV, hs⟩ ↦ ⟨have := hV; algebraMap_endSubalgebra_injective ρ, hs⟩, fun hb ↦ ?_⟩
  exact ⟨(nontrivial_endSubalgebra_iff ρ).mp hb.injective.nontrivial, hb.surjective⟩

/-- For `ρ` of real type over a field `k`, `algebraMap` upgrades to `k ≃ₐ[k] ρ.endSubalgebra`. -/
noncomputable def IsOfRealType.algEquivSelf {ρ : Representation k G V} (hρ : ρ.IsOfRealType) :
    k ≃ₐ[k] ρ.endSubalgebra :=
  AlgEquiv.ofBijective (Algebra.ofId k ρ.endSubalgebra)
    ((isOfRealType_iff_bijective_algebraMap ρ).mp hρ)

/-- Action of `Representation.IsOfRealType.algEquivSelf` on scalars. -/
@[simp, grind =] theorem IsOfRealType.algEquivSelf_apply {ρ : Representation k G V}
    (hρ : ρ.IsOfRealType) (c : k) : hρ.algEquivSelf c = algebraMap k ρ.endSubalgebra c := (rfl)

/-- Scalar action of the inverse of `Representation.IsOfRealType.algEquivSelf` recovers the
endomorphism action on `V`. -/
@[simp, grind =] theorem IsOfRealType.algEquivSelf_symm_smul {ρ : Representation k G V}
    (hρ : ρ.IsOfRealType) (f : ρ.endSubalgebra) (v : V) :
    hρ.algEquivSelf.symm f • v = f.val v :=
  LinearMap.congr_fun (congrArg Subtype.val (hρ.algEquivSelf.apply_symm_apply f)) v

/-- Over a field `k`, `ρ` is of real type iff `Nonempty (k ≃ₐ[k] ρ.endSubalgebra)`. -/
theorem isOfRealType_iff_nonempty_algEquiv_self (ρ : Representation k G V) :
    ρ.IsOfRealType ↔ Nonempty (k ≃ₐ[k] ρ.endSubalgebra) :=
  ⟨fun hρ ↦ ⟨hρ.algEquivSelf⟩, fun ⟨e⟩ ↦
    (isOfRealType_iff_bijective_algebraMap ρ).mpr ((funext e.commutes) ▸ e.bijective)⟩

/-- When `ρ.endSubalgebra` is finite-dimensional over `k`, `ρ` is of real type iff
`Module.finrank k ρ.endSubalgebra = 1`. -/
theorem isOfRealType_iff_finrank_eq_one (ρ : Representation k G V)
    [FiniteDimensional k ρ.endSubalgebra] :
    ρ.IsOfRealType ↔ Module.finrank k ρ.endSubalgebra = 1 := by
  refine ⟨fun hρ ↦ by rw [← hρ.algEquivSelf.toLinearEquiv.finrank_eq, Module.finrank_self],
    fun hfin ↦ (isOfRealType_iff_bijective_algebraMap ρ).mpr ?_⟩
  have : Nontrivial ρ.endSubalgebra := Module.nontrivial_of_finrank_eq_succ hfin
  have hinj : Function.Injective (Algebra.linearMap k ρ.endSubalgebra) :=
    RingHom.injective (algebraMap k ρ.endSubalgebra)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_self, hfin])).mp hinj⟩

/-- Every one-dimensional representation over a field `k` is of real type. -/
theorem isOfRealType_of_finrank_eq_one (ρ : Representation k G V)
    [FiniteDimensional k V] (hV : Module.finrank k V = 1) : ρ.IsOfRealType := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  have : Nontrivial ρ.endSubalgebra := (nontrivial_endSubalgebra_iff ρ).mpr inferInstance
  have hle : Module.finrank k ρ.endSubalgebra ≤ 1 :=
    (Submodule.finrank_le ρ.endSubalgebra.toSubmodule).trans
      (by rw [Module.finrank_linearMap, hV, mul_one])
  have hpos : 0 < Module.finrank k ρ.endSubalgebra := Module.finrank_pos
  exact (isOfRealType_iff_finrank_eq_one ρ).mpr (by omega)

/-- Over algebraically closed `k`, every finite-dimensional irreducible `ρ` is of real type. -/
theorem IsIrreducible.isOfRealType_of_isAlgClosed (ρ : Representation k G V)
    [IsAlgClosed k] [FiniteDimensional k V] [ρ.IsIrreducible] : ρ.IsOfRealType := by
  rw [isOfRealType_iff_finrank_eq_one, ← ρ.intertwiningLinearEquivEndSubalgebra.finrank_eq]
  exact IsIrreducible.finrank_intertwiningMap_self ρ

end SchurAndRealType

/-! ### Scalar-extension descent of irreducibility and real type -/

section BaseChangeDescent

variable {k K G V W : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private noncomputable def intertwiningMapBaseChangeEquivOfField
    [CommRing K] [Algebra k K] [FiniteDimensional k V]
    (ρ : Representation k G V) (σ : Representation k G W) :
    K ⊗[k] (ρ.IntertwiningMap σ) ≃ₗ[K] (ρ.baseChange K).IntertwiningMap (σ.baseChange K) := by
  classical
  let eHom := (LinearMap.isBaseChange_baseChangeHom k K V W).equiv
  let b := Module.Free.chooseBasis k K
  let eFin := TensorProduct.equivFinsuppOfBasisLeft b (N := V →ₗ[k] W)
  let defect (g : G) := LinearMap.llcomp k V W W (σ g) - LinearMap.lcomp k W (ρ g)
  have hdef (g : G) (x : K ⊗[k] (V →ₗ[k] W)) :
      (σ.baseChange K) g ∘ₗ eHom x - eHom x ∘ₗ (ρ.baseChange K) g =
        eHom (TensorProduct.AlgebraTensorModule.lTensor K K (defect g) x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ← hx, ← hy]; abel
    | tmul a f =>
      simp only [eHom, IsBaseChange.equiv_tmul, LinearMap.baseChangeHom_apply,
        TensorProduct.AlgebraTensorModule.lTensor_tmul, defect, LinearMap.sub_apply,
        LinearMap.llcomp_apply', LinearMap.lcomp_apply', LinearMap.baseChange_sub,
        LinearMap.baseChange_comp, Representation.baseChange_apply, LinearMap.comp_smul,
        LinearMap.smul_comp]
      exact (smul_sub (A := (K ⊗[k] V) →ₗ[K] (K ⊗[k] W)) a _ _).symm
  let subInt := LinearMap.range (IntertwiningMap.toLinearMapl (ρ.baseChange K) (σ.baseChange K))
  let eTarget := LinearEquiv.ofInjective
    (IntertwiningMap.toLinearMapl (ρ.baseChange K) (σ.baseChange K))
    (IntertwiningMap.toLinearMap_injective _ _)
  let mapIncl := eHom.toLinearMap ∘ₗ
    TensorProduct.AlgebraTensorModule.lTensor K K (IntertwiningMap.toLinearMapl ρ σ)
  have hmem (z : K ⊗[k] (ρ.IntertwiningMap σ)) : mapIncl z ∈ subInt := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact subInt.add_mem hx hy
    | tmul a f =>
      exact ⟨a • IntertwiningMap.baseChange f K, by simp [mapIncl, eHom, IsBaseChange.equiv_tmul]⟩
  let fwd := eTarget.symm.toLinearMap ∘ₗ mapIncl.codRestrict subInt hmem
  have hfwd_coe (z : K ⊗[k] (ρ.IntertwiningMap σ)) : (fwd z).toLinearMap = mapIncl z := by
    change (eTarget (eTarget.symm ((mapIncl.codRestrict subInt hmem) z))).val = mapIncl z
    rw [eTarget.apply_symm_apply]; rfl
  refine LinearEquiv.ofBijective fwd ⟨fun z₁ z₂ hz ↦ ?_, fun F ↦ ?_⟩
  · have hinj : Function.Injective ((IntertwiningMap.toLinearMapl ρ σ).lTensor K) :=
      Module.Flat.lTensor_preserves_injective_linearMap _
        (IntertwiningMap.toLinearMap_injective ρ σ)
    exact hinj <| eHom.injective <|
      (hfwd_coe z₁).symm.trans ((congrArg IntertwiningMap.toLinearMap hz).trans (hfwd_coe z₂))
  · set x := eHom.symm F.toLinearMap
    have hx_def (g : G) : TensorProduct.AlgebraTensorModule.lTensor K K (defect g) x = 0 :=
      eHom.injective <| by
        rw [map_zero, ← hdef g x, eHom.apply_symm_apply, ← F.isIntertwining' g]; ext; simp
    have hcoord (i : Module.Free.ChooseBasisIndex k K) (g : G) :
        eFin x i ∘ₗ ρ g = σ g ∘ₗ eFin x i :=
      (sub_eq_zero.mp <|
        (b.lTensor_eq_zero_iff_forall_equivFinsuppOfBasisLeft (defect g) x).mp (hx_def g) i).symm
    let eFinInt := TensorProduct.equivFinsuppOfBasisLeft b (N := ρ.IntertwiningMap σ)
    let φ : Module.Free.ChooseBasisIndex k K →₀ ρ.IntertwiningMap σ :=
      { support := (eFin x).support, toFun := fun i ↦ ⟨eFin x i, hcoord i⟩
        mem_support_toFun := fun _ ↦ (Finsupp.mem_support_iff).trans
          (not_congr ⟨fun h ↦ IntertwiningMap.ext h, congrArg IntertwiningMap.toLinearMap⟩) }
    refine ⟨eFinInt.symm φ, IntertwiningMap.ext ?_⟩
    rw [hfwd_coe]; dsimp [mapIncl]; rw [← eHom.eq_symm_apply]
    refine eFin.injective (Finsupp.ext fun i ↦ ?_)
    change eFin ((IntertwiningMap.toLinearMapl ρ σ).lTensor K (eFinInt.symm φ)) i = eFin x i
    rw [Module.Basis.equivFinsuppOfBasisLeft_lTensor_apply, eFinInt.apply_symm_apply]; rfl

/-- **Scalar-extension descent of irreducibility**: for any field extension `K / k`, if
`ρ.baseChange K` is irreducible over `K`, then `ρ` is irreducible over `k`. -/
theorem isIrreducible_of_baseChange (K : Type*) [Field K] [Algebra k K]
    {ρ : Representation k G V} (hK : (ρ.baseChange K).IsIrreducible) : ρ.IsIrreducible := by
  have : (ρ.baseChange K).IsIrreducible := hK
  have : Nontrivial (K ⊗[k] V) := hK.nontrivial
  have : Nontrivial V := (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right k K).mp ‹_›
  refine ⟨fun U ↦ (eq_bot_or_eq_top ((U.subtype.baseChange K).range :
      Subrepresentation (ρ.baseChange K))).imp (fun hbot ↦ ?_) fun htop ↦ ?_⟩
  · refine Subrepresentation.toSubmodule_injective (eq_bot_iff.mpr fun v hv ↦ ?_)
    have hm : (1 : K) ⊗ₜ[k] v ∈ ((U.subtype.baseChange K).range).toSubmodule :=
      ⟨1 ⊗ₜ[k] ⟨v, hv⟩, by simp⟩
    rwa [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot,
      Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := k)] at hm
  · refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.mpr fun v ↦ ?_)
    have htop' : LinearMap.range (U.toSubmodule.subtype.baseChange K) = ⊤ := by
      simpa using congrArg Subrepresentation.toSubmodule htop
    have hm : (1 : K) ⊗ₜ[k] v ∈ LinearMap.range (U.toSubmodule.subtype.baseChange K) :=
      htop'.symm ▸ Submodule.mem_top
    rwa [LinearMap.one_tmul_mem_range_baseChange_iff, Submodule.range_subtype] at hm

/-- Scalar extension of finite-dimensional `ρ` to any nontrivial commutative `k`-algebra `K`
preserves `finrank` of the equivariant endomorphism algebra. -/
theorem finrank_endSubalgebra_baseChange (K : Type*) [CommRing K] [Nontrivial K] [Algebra k K]
    (ρ : Representation k G V) [FiniteDimensional k V] :
    Module.finrank K (ρ.baseChange K).endSubalgebra = Module.finrank k ρ.endSubalgebra := by
  rw [← (ρ.baseChange K).intertwiningLinearEquivEndSubalgebra.finrank_eq,
    ← ρ.intertwiningLinearEquivEndSubalgebra.finrank_eq,
    ← (intertwiningMapBaseChangeEquivOfField (K := K) ρ ρ).finrank_eq, Module.finrank_baseChange]

/-- **Scalar-extension descent of real type**: for any field extension `K / k` and
finite-dimensional `ρ`, if `ρ.baseChange K` is of real type over `K`, so is `ρ` over `k`. -/
theorem isOfRealType_of_baseChange (K : Type*) [Field K] [Algebra k K]
    {ρ : Representation k G V} [FiniteDimensional k V]
    (hK : (ρ.baseChange K).IsOfRealType) : ρ.IsOfRealType := by
  have : FiniteDimensional K (K ⊗[k] V) := inferInstance
  rw [isOfRealType_iff_finrank_eq_one, ← finrank_endSubalgebra_baseChange K ρ]
  exact (isOfRealType_iff_finrank_eq_one (ρ.baseChange K)).mp hK

/-- If `K / k` is an algebraically closed field extension and `ρ` is finite-dimensional with
`ρ.baseChange K` irreducible over `K`, then `ρ` is of real type over `k`. -/
theorem isOfRealType_of_baseChange_isIrreducible (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] {ρ : Representation k G V} [FiniteDimensional k V]
    (hK : (ρ.baseChange K).IsIrreducible) : ρ.IsOfRealType := by
  have : (ρ.baseChange K).IsIrreducible := hK
  have : FiniteDimensional K (K ⊗[k] V) := inferInstance
  exact isOfRealType_of_baseChange K (IsIrreducible.isOfRealType_of_isAlgClosed (ρ.baseChange K))

end BaseChangeDescent

/-! ### Equivariant general linear group and finite power matrices -/

section EquivariantGL

variable {R G V W U : Type*} [Ring R] [Monoid G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- The subgroup `GL^G(V) ≤ (V ≃ₗ[R] V)` of `G`-equivariant `R`-linear automorphisms of `ρ`. -/
def equivariantGL (ρ : Representation R G V) : Subgroup (V ≃ₗ[R] V) where
  carrier := {e : V ≃ₗ[R] V | ∀ (g : G) (v : V), e (ρ g v) = ρ g (e v)}
  mul_mem' {e₁ e₂} he₁ he₂ g v := by
    change e₁ (e₂ (ρ g v)) = ρ g (e₁ (e₂ v)); rw [he₂ g v, he₁ g (e₂ v)]
  one_mem' _ _ := rfl
  inv_mem' {e} he g v := e.injective <| by
    change e (e.symm (ρ g v)) = e (ρ g (e.symm v))
    rw [e.apply_symm_apply, he g (e.symm v), e.apply_symm_apply]

/-- Underlying set characterization of `Representation.equivariantGL`. -/
theorem equivariantGL_def (ρ : Representation R G V) :
    (ρ.equivariantGL : Set (V ≃ₗ[R] V)) =
      {e : V ≃ₗ[R] V | ∀ (g : G) (v : V), e (ρ g v) = ρ g (e v)} := (rfl)

/-- Membership characterization for `Representation.equivariantGL`. -/
@[simp, grind =] theorem mem_equivariantGL_iff {ρ : Representation R G V} {e : V ≃ₗ[R] V} :
    e ∈ ρ.equivariantGL ↔ ∀ (g : G) (v : V), e (ρ g v) = ρ g (e v) := Iff.rfl

/-- Canonical multiplicative isomorphism `ρ.equivariantGL ≃* (ρ.endSubring)ˣ`. -/
def equivariantGLMulEquivUnits (ρ : Representation R G V) :
    ρ.equivariantGL ≃* (ρ.endSubring)ˣ where
  toFun e :=
    { val := ⟨(e.val : V →ₗ[R] V), fun g ↦ LinearMap.ext (e.property g)⟩
      inv := ⟨(e.val.symm : V →ₗ[R] V),
        fun g ↦ LinearMap.ext ((ρ.equivariantGL.inv_mem e.property) g)⟩
      val_inv := Subtype.ext (LinearMap.ext e.val.apply_symm_apply)
      inv_val := Subtype.ext (LinearMap.ext e.val.symm_apply_apply) }
  invFun u :=
    ⟨{ toLinearMap := u.val.val, invFun := u.inv.val
       left_inv := fun v ↦ LinearMap.congr_fun (congrArg Subtype.val u.inv_val) v
       right_inv := fun v ↦ LinearMap.congr_fun (congrArg Subtype.val u.val_inv) v },
     fun g v ↦ LinearMap.congr_fun (u.val.property g) v⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

/-- Underlying endomorphism of `Representation.equivariantGLMulEquivUnits`. -/
@[simp, grind =] theorem coe_equivariantGLMulEquivUnits_apply (ρ : Representation R G V)
    (e : ρ.equivariantGL) :
    ((ρ.equivariantGLMulEquivUnits e : ρ.endSubring) : Module.End R V) = e.val := (rfl)

/-- Pointwise evaluation of the inverse of `Representation.equivariantGLMulEquivUnits`. -/
@[simp, grind =] theorem coe_equivariantGLMulEquivUnits_symm_apply (ρ : Representation R G V)
    (u : (ρ.endSubring)ˣ) (v : V) :
    ((ρ.equivariantGLMulEquivUnits.symm u : V ≃ₗ[R] V) : V → V) v = u.val.val v := (rfl)

section Transport

variable {ρ : Representation R G V} {σ : Representation R G W} {τ : Representation R G U}

/-- Conjugation by `e : ρ.Equiv σ` transports equivariant general linear groups isomorphically. -/
def equivariantGLMulEquivOfEquiv (e : ρ.Equiv σ) : ρ.equivariantGL ≃* σ.equivariantGL :=
  (equivariantGLMulEquivUnits ρ).trans <|
    (Units.mapEquiv (endSubringEquivOfEquiv e).toMulEquiv).trans
      (equivariantGLMulEquivUnits σ).symm

/-- Definitional expansion of `Representation.equivariantGLMulEquivOfEquiv`. -/
theorem equivariantGLMulEquivOfEquiv_def (e : ρ.Equiv σ) :
    equivariantGLMulEquivOfEquiv e =
      (equivariantGLMulEquivUnits ρ).trans
        ((Units.mapEquiv (endSubringEquivOfEquiv e).toMulEquiv).trans
          (equivariantGLMulEquivUnits σ).symm) := (rfl)

/-- Pointwise evaluation of `Representation.equivariantGLMulEquivOfEquiv`. -/
@[simp, grind =] theorem coe_equivariantGLMulEquivOfEquiv_apply (e : ρ.Equiv σ)
    (u : ρ.equivariantGL) (w : W) :
    ((equivariantGLMulEquivOfEquiv e u : W ≃ₗ[R] W) : W → W) w = e (u.val (e.symm w)) := (rfl)

/-- Pointwise evaluation of the inverse of `Representation.equivariantGLMulEquivOfEquiv`. -/
@[grind =] theorem coe_equivariantGLMulEquivOfEquiv_symm_apply (e : ρ.Equiv σ)
    (u : σ.equivariantGL) (v : V) :
    (((equivariantGLMulEquivOfEquiv e).symm u : V ≃ₗ[R] V) : V → V) v =
      e.symm (u.val (e v)) := (rfl)

/-- Transporting `Representation.equivariantGL` along `Equiv.refl` is the identity isomorphism. -/
@[simp] theorem equivariantGLMulEquivOfEquiv_refl (ρ : Representation R G V) :
    equivariantGLMulEquivOfEquiv (Equiv.refl ρ) = MulEquiv.refl ρ.equivariantGL := by ext u v; rfl

/-- Inversion formula for `Representation.equivariantGLMulEquivOfEquiv`. -/
@[simp] theorem equivariantGLMulEquivOfEquiv_symm (e : ρ.Equiv σ) :
    (equivariantGLMulEquivOfEquiv e).symm = equivariantGLMulEquivOfEquiv e.symm := by ext u v; rfl

/-- Functoriality of `Representation.equivariantGLMulEquivOfEquiv` under composition of
equivalences. -/
theorem equivariantGLMulEquivOfEquiv_trans (e₁ : ρ.Equiv σ) (e₂ : σ.Equiv τ) :
    (equivariantGLMulEquivOfEquiv e₁).trans (equivariantGLMulEquivOfEquiv e₂) =
      equivariantGLMulEquivOfEquiv (e₁.trans e₂) := by ext u x; rfl

end Transport

end EquivariantGL

section PiMatrix

section Ring

variable {R G V n : Type*} [Ring R] [Monoid G] [AddCommGroup V] [Module R V]
  [Fintype n] [DecidableEq n] (ρ : Representation R G V)

/-- Canonical ring isomorphism identifying the equivariant endomorphism subring of a finite power
`Representation.pi (fun _ : n ↦ ρ)` over any ring `R` with `Matrix n n ρ.endSubring`. -/
noncomputable def piEndSubringEquivMatrix :
    (Representation.pi fun _ : n ↦ ρ).endSubring ≃+* Matrix n n ρ.endSubring where
  toFun f := Matrix.of fun i j ↦
    ⟨LinearMap.proj i ∘ₗ f.val ∘ₗ LinearMap.single R (fun _ : n ↦ V) j, fun g ↦ by
      ext v
      have hs : (Pi.single j (ρ g v) : n → V) =
          (Representation.pi fun _ : n ↦ ρ) g (Pi.single j v) := by
        ext r; by_cases hr : r = j <;> simp [hr]
      simpa [hs] using congrFun (LinearMap.congr_fun (f.property g) (Pi.single j v)) i⟩
  invFun M :=
    ⟨LinearMap.pi fun i ↦ ∑ j : n, (M i j).val ∘ₗ LinearMap.proj j, fun g ↦
      LinearMap.ext fun x ↦ funext fun i ↦ by
        simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
          LinearMap.proj_apply, Representation.pi_apply, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ LinearMap.congr_fun ((M i j).property g) (x j)⟩
  left_inv f := Subtype.ext <| LinearMap.ext fun x ↦ funext fun i ↦ by
    simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.single_apply, Matrix.of_apply]
    conv_rhs => rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
  right_inv M := by
    ext i j v
    simp only [Matrix.of_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.pi_apply,
      LinearMap.sum_apply, LinearMap.single_apply]
    have hsum : (∑ l : n, (M i l).val ((Pi.single j v : n → V) l)) =
        ∑ l : n, if l = j then (M i l).val v else 0 :=
      Finset.sum_congr rfl fun l _ ↦ by by_cases hlj : l = j <;> simp [hlj]
    rw [hsum, Finset.sum_ite_eq']; simp
  map_mul' f₁ f₂ := by
    ext i j v
    simp only [Matrix.of_apply, Matrix.mul_apply, Subring.coe_mul, mul_apply_eq_comp,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
      AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    conv_lhs => rw [← Finset.univ_sum_single (f₂.val (Pi.single j v)), map_sum, Finset.sum_apply]
  map_add' _ _ := by ext i j v; rfl

/-- Entrywise `Module.End` formula for `Representation.piEndSubringEquivMatrix`. -/
theorem piEndSubringEquivMatrix_def (f : (Representation.pi fun _ : n ↦ ρ).endSubring) (i j : n) :
    (piEndSubringEquivMatrix ρ f i j : Module.End R V) =
      LinearMap.proj i ∘ₗ f.val ∘ₗ LinearMap.single R (fun _ : n ↦ V) j := (rfl)

/-- Pointwise entry evaluation of `Representation.piEndSubringEquivMatrix`. -/
@[simp, grind =] theorem coe_piEndSubringEquivMatrix_apply
    (f : (Representation.pi fun _ : n ↦ ρ).endSubring) (i j : n) (v : V) :
    (piEndSubringEquivMatrix ρ f i j : Module.End R V) v = f.val (Pi.single j v) i := (rfl)

/-- Coordinatewise evaluation of the inverse of `Representation.piEndSubringEquivMatrix`. -/
@[simp, grind =] theorem coe_piEndSubringEquivMatrix_symm_apply
    (M : Matrix n n ρ.endSubring) (x : n → V) (i : n) :
    ((piEndSubringEquivMatrix ρ).symm M : Module.End R (n → V)) x i =
      ∑ j : n, (M i j).val (x j) := by
  change (∑ j : n, (M i j).val ∘ₗ LinearMap.proj j) x = ∑ j : n, (M i j).val (x j)
  simp [LinearMap.sum_apply]

/-- Canonical group isomorphism identifying `(Representation.pi fun _ : n ↦ ρ).equivariantGL`
with `Matrix.GeneralLinearGroup n ρ.endSubring`. -/
noncomputable def piEquivariantGLMulEquivMatrixGL :
    (Representation.pi fun _ : n ↦ ρ).equivariantGL ≃* Matrix.GeneralLinearGroup n ρ.endSubring :=
  (equivariantGLMulEquivUnits (Representation.pi fun _ : n ↦ ρ)).trans
    (Units.mapEquiv (piEndSubringEquivMatrix ρ).toMulEquiv)

/-- Definitional expansion of `Representation.piEquivariantGLMulEquivMatrixGL`. -/
theorem piEquivariantGLMulEquivMatrixGL_def :
    piEquivariantGLMulEquivMatrixGL (n := n) ρ =
      (equivariantGLMulEquivUnits (Representation.pi fun _ : n ↦ ρ)).trans
        (Units.mapEquiv (piEndSubringEquivMatrix ρ).toMulEquiv) := (rfl)

/-- Pointwise entry evaluation of `Representation.piEquivariantGLMulEquivMatrixGL`. -/
@[simp, grind =] theorem coe_piEquivariantGLMulEquivMatrixGL_apply
    (u : (Representation.pi fun _ : n ↦ ρ).equivariantGL) (i j : n) (v : V) :
    ((piEquivariantGLMulEquivMatrixGL ρ u : Matrix n n ρ.endSubring) i j : Module.End R V) v =
      u.val (Pi.single j v) i := (rfl)

/-- Coordinatewise evaluation of the inverse of
`Representation.piEquivariantGLMulEquivMatrixGL`. -/
@[simp, grind =] theorem coe_piEquivariantGLMulEquivMatrixGL_symm_apply
    (M : Matrix.GeneralLinearGroup n ρ.endSubring) (x : n → V) (i : n) :
    (((piEquivariantGLMulEquivMatrixGL ρ).symm M :
        (n → V) ≃ₗ[R] (n → V)) : (n → V) → (n → V)) x i =
      ∑ j : n, ((M : Matrix n n ρ.endSubring) i j).val (x j) :=
  coe_piEndSubringEquivMatrix_symm_apply ρ (M : Matrix n n ρ.endSubring) x i

end Ring

section CommRing

variable {k G V n : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  [Fintype n] [DecidableEq n] (ρ : Representation k G V)

/-- Canonical `k`-algebra isomorphism between `(Representation.pi fun _ : n ↦ ρ).endSubalgebra`
and `Matrix n n ρ.endSubalgebra`. -/
noncomputable def piEndSubalgebraEquivMatrix :
    (Representation.pi fun _ : n ↦ ρ).endSubalgebra ≃ₐ[k] Matrix n n ρ.endSubalgebra where
  __ := piEndSubringEquivMatrix ρ
  map_smul' c f := by
    ext i j v
    change (c • f.val) (Pi.single j v) i =
      (c • (piEndSubringEquivMatrix ρ ⟨f.val, f.property⟩ i j).val) v
    simp [piEndSubringEquivMatrix]

/-- Entrywise `Module.End` formula for `Representation.piEndSubalgebraEquivMatrix`. -/
theorem piEndSubalgebraEquivMatrix_def
    (f : (Representation.pi fun _ : n ↦ ρ).endSubalgebra) (i j : n) :
    (piEndSubalgebraEquivMatrix ρ f i j : Module.End k V) =
      LinearMap.proj i ∘ₗ f.val ∘ₗ LinearMap.single k (fun _ : n ↦ V) j := (rfl)

/-- Pointwise entry evaluation of `Representation.piEndSubalgebraEquivMatrix`. -/
@[simp, grind =] theorem coe_piEndSubalgebraEquivMatrix_apply
    (f : (Representation.pi fun _ : n ↦ ρ).endSubalgebra) (i j : n) (v : V) :
    (piEndSubalgebraEquivMatrix ρ f i j : Module.End k V) v = f.val (Pi.single j v) i := (rfl)

/-- Coordinatewise evaluation of the inverse of `Representation.piEndSubalgebraEquivMatrix`. -/
@[simp, grind =] theorem coe_piEndSubalgebraEquivMatrix_symm_apply
    (M : Matrix n n ρ.endSubalgebra) (x : n → V) (i : n) :
    ((piEndSubalgebraEquivMatrix ρ).symm M : Module.End k (n → V)) x i =
      ∑ j : n, (M i j).val (x j) :=
  coe_piEndSubringEquivMatrix_symm_apply ρ M x i

end CommRing

end PiMatrix

/-! ### Proxy-free isotypic block decomposition -/

section IsotypicBlockDecomposition

private theorem intertwiningMap_pi_eq_zero_of_isEmpty_equiv
    {k G m₁ m₂ V₁ V₂ : Type*} [Field k] [Monoid G] [Finite m₁]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {σ₁ : Representation k G V₁} {σ₂ : Representation k G V₂}
    [σ₁.IsIrreducible] [σ₂.IsIrreducible] (hempty : IsEmpty (σ₁.Equiv σ₂))
    (f : (Representation.pi fun _ : m₁ ↦ σ₁).IntertwiningMap
      (Representation.pi fun _ : m₂ ↦ σ₂)) : f = 0 := by
  classical
  cases nonempty_fintype m₁
  refine IntertwiningMap.ext (LinearMap.ext fun x ↦ funext fun a ↦ ?_)
  change f.toLinearMap x a = 0
  rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  let fab : σ₁.IntertwiningMap σ₂ :=
    ⟨LinearMap.proj a ∘ₗ f.toLinearMap ∘ₗ LinearMap.single k (fun _ : m₁ ↦ V₁) b, fun g ↦ by
      ext w
      have hs : (Pi.single b (σ₁ g w) : m₁ → V₁) =
          (Representation.pi fun _ : m₁ ↦ σ₁) g (Pi.single b w) := by
        ext r; by_cases hr : r = b <;> simp [hr]
      simpa [hs] using congrFun (LinearMap.congr_fun (f.isIntertwining' g) (Pi.single b w)) a⟩
  have : IsEmpty (σ₁.Equiv σ₂) := hempty
  exact DFunLike.congr_fun (Subsingleton.elim fab 0) (x b)

variable {k G ι U : Type*} [Field k] [Monoid G] [AddCommGroup U] [Module k U]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {σ : ∀ i, Representation k G (W i)} [∀ i, (σ i).IsIrreducible]

/-- **Isotypic block decomposition of equivariant endomorphism algebras**: given an indexed family
`σ : ∀ i, Representation k G (W i)` of pairwise non-equivalent irreducible representations over a
field `k`, finite multiplicity index types `n i`, and an equivariant isomorphism
`e : τ.Equiv (Representation.directSum fun i ↦ Representation.pi fun _ : n i ↦ σ i)`,
`τ.endSubalgebra` is canonically isomorphic to `∀ i, Matrix (n i) (n i) (σ i).endSubalgebra`. -/
noncomputable def isotypicEndSubalgebraEquiv {τ : Representation k G U}
    (hpair : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (e : τ.Equiv (Representation.directSum fun i ↦ Representation.pi fun _ : n i ↦ σ i)) :
    τ.endSubalgebra ≃ₐ[k] ∀ i, Matrix (n i) (n i) (σ i).endSubalgebra := by
  classical
  let M : ι → Type _ := fun i ↦ n i → W i
  let π : ∀ i, Representation k G (M i) := fun i ↦ Representation.pi fun _ : n i ↦ σ i
  have hmem (i j : ι) (f : (Representation.directSum π).endSubalgebra) (g : G) :
      (DirectSum.component k ι M i ∘ₗ f.val ∘ₗ DirectSum.lof k ι M j) ∘ₗ π j g =
        π i g ∘ₗ (DirectSum.component k ι M i ∘ₗ f.val ∘ₗ DirectSum.lof k ι M j) :=
    LinearMap.ext fun x ↦ by
      simpa [Representation.directSum_apply, DirectSum.lmap_apply, ← DirectSum.apply_eq_component]
        using congrArg (DirectSum.component k ι M i)
          (LinearMap.congr_fun (f.property g) (DirectSum.lof k ι M j x))
  have hoff {i j : ι} (hij : i ≠ j) (f : (Representation.directSum π).endSubalgebra) :
      DirectSum.component k ι M i ∘ₗ f.val ∘ₗ DirectSum.lof k ι M j = 0 :=
    congrArg IntertwiningMap.toLinearMap <|
      intertwiningMap_pi_eq_zero_of_isEmpty_equiv (hpair hij.symm) ⟨_, hmem i j f⟩
  have hdiag (j : ι) (f : (Representation.directSum π).endSubalgebra) :
      f.val ∘ₗ DirectSum.lof k ι M j =
        DirectSum.lof k ι M j ∘ₗ (DirectSum.component k ι M j ∘ₗ f.val ∘ₗ DirectSum.lof k ι M j) :=
    LinearMap.ext fun x ↦ DFinsupp.ext fun r ↦ by
      by_cases hrj : r = j
      · subst hrj; simp [DirectSum.lof_eq_of, ← DirectSum.apply_eq_component]
      · have h0 := LinearMap.congr_fun (hoff hrj f) x
        simpa [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne j r _ hrj,
          ← DirectSum.apply_eq_component] using h0
  let blockAlgEquiv : (Representation.directSum π).endSubalgebra ≃ₐ[k] ∀ i, (π i).endSubalgebra :=
    { toFun := fun f i ↦ ⟨DirectSum.component k ι M i ∘ₗ f.val ∘ₗ DirectSum.lof k ι M i, hmem i i f⟩
      invFun := fun F ↦
        ⟨DirectSum.lmap fun i ↦ (F i).val, fun g ↦
          DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun x ↦ by
            simp only [LinearMap.comp_apply, Representation.directSum_apply, DirectSum.lmap_lof]
            exact congrArg (DirectSum.lof k ι M i) (LinearMap.congr_fun ((F i).property g) x)⟩
      left_inv := fun f ↦ Subtype.ext <| DirectSum.linearMap_ext k fun j ↦
        LinearMap.ext fun x ↦ by
          simpa [DirectSum.lmap_lof] using (LinearMap.congr_fun (hdiag j f) x).symm
      right_inv := fun F ↦ funext fun i ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
        change DirectSum.component k ι M i (DirectSum.lmap (fun l ↦ (F l).val)
          (DirectSum.lof k ι M i x)) = (F i).val x
        rw [DirectSum.lmap_lof, DirectSum.component.lof_self]
      map_mul' := fun f₁ f₂ ↦ funext fun i ↦ Subtype.ext <| by
        change DirectSum.component k ι M i ∘ₗ (f₁.val ∘ₗ (f₂.val ∘ₗ DirectSum.lof k ι M i)) = _
        rw [hdiag i f₂]; rfl
      map_add' := fun _ _ ↦ funext fun i ↦ Subtype.ext rfl
      map_smul' := fun c f ↦ funext fun i ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
        change DirectSum.component k ι M i (c • f.val (DirectSum.lof k ι M i x)) =
          c • DirectSum.component k ι M i (f.val (DirectSum.lof k ι M i x))
        rw [map_smul] }
  exact (endSubalgebraAlgEquivOfEquiv e).trans <|
    blockAlgEquiv.trans (AlgEquiv.piCongrRight fun i ↦ piEndSubalgebraEquivMatrix (σ i))

/-- Pointwise block-entry evaluation of `Representation.isotypicEndSubalgebraEquiv`. -/
@[simp, grind =] theorem coe_isotypicEndSubalgebraEquiv_apply [DecidableEq ι]
    {τ : Representation k G U} (hpair : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (e : τ.Equiv (Representation.directSum fun i ↦ Representation.pi fun _ : n i ↦ σ i))
    (f : τ.endSubalgebra) (i : ι) (a b : n i) (w : W i) :
    (isotypicEndSubalgebraEquiv hpair e f i a b : Module.End k (W i)) w =
      e (f.val (e.symm (DirectSum.of (fun l ↦ n l → W l) i (Pi.single b w)))) i a := by
  let M : ι → Type _ := fun l ↦ n l → W l
  change DirectSum.component k ι M i
      (e (f.val (e.symm (@DirectSum.lof k _ ι M _ _ (Classical.decEq ι) i (Pi.single b w))))) a =
    e (f.val (e.symm (DirectSum.of M i (Pi.single b w)))) i a
  rw [← DirectSum.apply_eq_component]
  have hof : @DirectSum.lof k _ ι M _ _ (Classical.decEq ι) i (Pi.single b w) =
      DirectSum.of M i (Pi.single b w) := by
    rw [@DirectSum.lof_eq_of k _ ι M _ _ (Classical.decEq ι)]; ext r c
    by_cases hir : i = r
    · subst hir; rw [@DirectSum.of_eq_same ι M _ (Classical.decEq ι), DirectSum.of_eq_same]
    · rw [@DirectSum.of_eq_of_ne ι M _ (Classical.decEq ι) i r _ (Ne.symm hir),
        DirectSum.of_eq_of_ne i r _ (Ne.symm hir)]
  rw [hof]

/-- **Isotypic block decomposition of equivariant general linear groups**: under the hypotheses of
`Representation.isotypicEndSubalgebraEquiv`, `τ.equivariantGL` is canonically isomorphic as a
group to `∀ i, Matrix.GeneralLinearGroup (n i) (σ i).endSubring`. -/
noncomputable def isotypicEquivariantGLMulEquiv {τ : Representation k G U}
    (hpair : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (e : τ.Equiv (Representation.directSum fun i ↦ Representation.pi fun _ : n i ↦ σ i)) :
    τ.equivariantGL ≃* ∀ i, Matrix.GeneralLinearGroup (n i) (σ i).endSubring :=
  (equivariantGLMulEquivUnits τ).trans <|
    (Units.mapEquiv
      { toFun := fun f : τ.endSubring ↦ (⟨f.val, f.property⟩ : τ.endSubalgebra)
        invFun := fun f ↦ ⟨f.val, f.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }).trans <|
      (Units.mapEquiv (isotypicEndSubalgebraEquiv hpair e).toMulEquiv).trans <|
        MulEquiv.piUnits.trans (MulEquiv.piCongrRight fun i ↦ Units.mapEquiv
          { toFun := fun M : Matrix (n i) (n i) (σ i).endSubalgebra ↦
              Matrix.of fun a b ↦ (⟨(M a b).val, (M a b).property⟩ : (σ i).endSubring)
            invFun := fun M ↦ Matrix.of fun a b ↦ ⟨(M a b).val, (M a b).property⟩
            left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl
            map_mul' := fun _ _ ↦ by ext; simp [Matrix.mul_apply] })

/-- Pointwise block-entry evaluation of `Representation.isotypicEquivariantGLMulEquiv`. -/
@[simp, grind =] theorem coe_isotypicEquivariantGLMulEquiv_apply [DecidableEq ι]
    {τ : Representation k G U} (hpair : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (e : τ.Equiv (Representation.directSum fun i ↦ Representation.pi fun _ : n i ↦ σ i))
    (u : τ.equivariantGL) (i : ι) (a b : n i) (w : W i) :
    (((isotypicEquivariantGLMulEquiv hpair e u i :
        Matrix (n i) (n i) (σ i).endSubring) a b : (σ i).endSubring) : Module.End k (W i)) w =
      e (u.val (e.symm (DirectSum.of (fun l ↦ n l → W l) i (Pi.single b w)))) i a := by
  change (isotypicEndSubalgebraEquiv hpair e
      ⟨(u.val : U →ₗ[k] U), fun g ↦ LinearMap.ext (u.property g)⟩ i a b : Module.End k (W i)) w = _
  exact coe_isotypicEndSubalgebraEquiv_apply hpair e _ i a b w

end IsotypicBlockDecomposition

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- The quarter-turn `ℚ`-linear endomorphism `(x, y) ↦ (-y, x)` on `ℚ × ℚ`. -/
def rotMapRat : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun p := (-p.2, p.1)
  map_add' p q := Prod.ext (neg_add p.2 q.2) rfl
  map_smul' c p := Prod.ext (smul_neg c p.2).symm rfl

/-- Pointwise evaluation of `Representation.rotMapRat`. -/
@[simp, grind =] theorem rotMapRat_apply (p : ℚ × ℚ) : rotMapRat p = (-p.2, p.1) := (rfl)

private theorem rotMapRat_pow_four : rotMapRat ^ 4 = 1 := by ext <;> simp [pow_succ]

/-- The 2-dimensional `ℚ`-linear representation of `Multiplicative (ZMod 4)` on `ℚ × ℚ` acting on
the generator `Multiplicative.ofAdd 1` by the quarter-turn `(x, y) ↦ (-y, x)`. -/
def zmodFourRotation : Representation ℚ (Multiplicative (ZMod 4)) (ℚ × ℚ) where
  toFun g := rotMapRat ^ (Multiplicative.toAdd g).val
  map_one' := rfl
  map_mul' g h := by
    change rotMapRat ^ (Multiplicative.toAdd g + Multiplicative.toAdd h).val =
      rotMapRat ^ (Multiplicative.toAdd g).val * rotMapRat ^ (Multiplicative.toAdd h).val
    rw [ZMod.val_add, ← pow_eq_pow_mod _ rotMapRat_pow_four, pow_add]

/-- Definitional expansion of `Representation.zmodFourRotation`. -/
theorem zmodFourRotation_def (g : Multiplicative (ZMod 4)) :
    zmodFourRotation g = rotMapRat ^ (Multiplicative.toAdd g).val := (rfl)

/-- Action of the generator `Multiplicative.ofAdd 1` under `Representation.zmodFourRotation`. -/
@[simp, grind =] theorem zmodFourRotation_ofAdd_one_apply (p : ℚ × ℚ) :
    zmodFourRotation (Multiplicative.ofAdd 1) p = (-p.2, p.1) := by
  change (rotMapRat ^ (1 : ℕ)) p = (-p.2, p.1)
  rw [pow_one, rotMapRat_apply]

/-- `Representation.zmodFourRotation` is irreducible over `ℚ` (`X ^ 2 + 1` has no `ℚ`-roots). -/
theorem isIrreducible_zmodFourRotation : zmodFourRotation.IsIrreducible := by
  refine ⟨fun U ↦ or_iff_not_imp_left.mpr fun hU ↦ ?_⟩
  obtain ⟨⟨a, b⟩, habU, hab0⟩ := U.toSubmodule.ne_bot_iff.mp
    (fun h ↦ hU (Subrepresentation.toSubmodule_injective h))
  have hne : a ^ 2 + b ^ 2 ≠ 0 := fun hsq ↦
    hab0 (Prod.ext (by nlinarith : a = 0) (by nlinarith : b = 0))
  let g1 : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  have hrotU : (-b, a) ∈ U.toSubmodule := by simpa [g1] using U.apply_mem_toSubmodule g1 habU
  have he1 : ((1 : ℚ), (0 : ℚ)) ∈ U.toSubmodule := by
    have hlin : (a / (a ^ 2 + b ^ 2)) • (a, b) + (-b / (a ^ 2 + b ^ 2)) • (-b, a) =
        ((1 : ℚ), (0 : ℚ)) := by
      refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      · field_simp
      · ring
    exact hlin ▸ U.toSubmodule.add_mem (U.toSubmodule.smul_mem _ habU)
      (U.toSubmodule.smul_mem _ hrotU)
  have he2 : ((0 : ℚ), (1 : ℚ)) ∈ U.toSubmodule :=
    by simpa [g1] using U.apply_mem_toSubmodule g1 he1
  refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.mpr fun ⟨x, y⟩ ↦ ?_)
  have hxy : (x, y) = x • ((1 : ℚ), (0 : ℚ)) + y • ((0 : ℚ), (1 : ℚ)) := by ext <;> simp
  exact hxy ▸ U.toSubmodule.add_mem (U.toSubmodule.smul_mem _ he1) (U.toSubmodule.smul_mem _ he2)

/-- `Representation.zmodFourRotation` is not of real type over `ℚ` since `rotMapRat` commutes with
the `Multiplicative (ZMod 4)`-action and is non-scalar. -/
theorem not_isOfRealType_zmodFourRotation : ¬ zmodFourRotation.IsOfRealType := by
  rintro ⟨_, hsurj⟩
  let rotEnd : zmodFourRotation.endSubalgebra :=
    ⟨rotMapRat, fun _ ↦ (Commute.pow_right (Commute.refl rotMapRat) _).eq⟩
  obtain ⟨c, hc⟩ := hsurj rotEnd
  have h2 := congrArg Prod.snd (LinearMap.congr_fun (congrArg Subtype.val hc) (1, 0))
  simp [rotEnd, Algebra.algebraMap_eq_smul_one] at h2

/-- Nontrivial positive witness: the trivial `ℚ`-representation of `Multiplicative (ZMod 4)` is
both irreducible and of real type. -/
theorem exists_isOfRealType_rat :
    ∃ (G V : Type) (_ : Group G) (_ : AddCommGroup V) (_ : Module ℚ V)
      (_ : Nontrivial G) (_ : Nontrivial V) (ρ : Representation ℚ G V),
      ρ.IsIrreducible ∧ ρ.IsOfRealType :=
  ⟨Multiplicative (ZMod 4), ℚ, inferInstance, inferInstance, inferInstance,
    by have : Fact (1 < 4) := ⟨by decide⟩; infer_instance, inferInstance,
    Representation.trivial ℚ (Multiplicative (ZMod 4)) ℚ,
    inferInstance, isOfRealType_of_finrank_eq_one _ (Module.finrank_self ℚ)⟩

/-- Nontrivial negative witness: `zmodFourRotation` is an irreducible `ℚ`-representation of
`Multiplicative (ZMod 4)` on `ℚ × ℚ` that is not of real type. -/
theorem exists_isIrreducible_and_not_isOfRealType_rat :
    ∃ (G V : Type) (_ : Group G) (_ : AddCommGroup V) (_ : Module ℚ V)
      (_ : Nontrivial G) (_ : Nontrivial V) (ρ : Representation ℚ G V),
      ρ.IsIrreducible ∧ ¬ ρ.IsOfRealType :=
  ⟨Multiplicative (ZMod 4), ℚ × ℚ, inferInstance, inferInstance, inferInstance,
    by have : Fact (1 < 4) := ⟨by decide⟩; infer_instance, inferInstance, zmodFourRotation,
    isIrreducible_zmodFourRotation, not_isOfRealType_zmodFourRotation⟩

end Witnesses

end Representation
