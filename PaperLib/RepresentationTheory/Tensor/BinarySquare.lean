module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RepresentationTheory.Tensor.Square

import TauCeti.Data.Fin.Basic
import TauCeti.Data.ZMod.Two
import TauCeti.RepresentationTheory.Invariants

/-!
# Binary Tensor-Square Subrepresentations and Characteristic-`2` Non-Splitting

This module studies the binary tensor square `ρ.tprod ρ` on `M ⊗[R] M` through the equivariant
flip involution `TensorProduct.comm R M M`:

1. **Characteristic-free flip eigenspace subrepresentations**: the symmetric tensor submodule
   `TauCeti.symmetricTensors R M` (`+1`-eigenspace of the flip, over any commutative semiring) and
   the antisymmetric tensor submodule `TauCeti.antisymmetricTensors R M` (`-1`-eigenspace of the
   flip, over any commutative ring) are `G`-invariant, giving subrepresentations
   `Representation.symmetricTensorsSubrep` and `Representation.antisymmetricTensorsSubrep` of
   `ρ.tprod ρ`.
2. **Splitting away from characteristic `2`**: when `Invertible (2 : R)`, the two flip eigenspaces
   are complementary in `Subrepresentation (ρ.tprod ρ)`
   (`Representation.isCompl_symmetricTensorsSubrep_antisymmetricTensorsSubrep`), are canonically
   equivalent as representations to `ρ.symmetricPower 2` and `ρ.exteriorPower 2`
   (`Representation.symmetricTensorsSubrepEquiv`, `Representation.antisymmetricTensorsSubrepEquiv`),
   and induce the direct-product decomposition `Representation.tprodSelfEquivSymmetricExterior`
   identifying `ρ.tprod ρ` with `(ρ.symmetricPower 2).prod (ρ.exteriorPower 2)`.
3. **Characteristic-`2` coincidence and modular non-splitting**: when `(2 : R) = 0` (in particular
   for `[CharP R 2]`), `symmetricTensorsSubrep` and `antisymmetricTensorsSubrep` coincide. Over
   `ZMod 2` for the cyclic group `Multiplicative (ZMod 2)` acting on `ZMod 2 × ZMod 2` by coordinate
   swap (`Representation.swapRepF2`), `(swapRepF2.tprod swapRepF2).invariants` has dimension `2`
   whereas `((swapRepF2.symmetricPower 2).prod (swapRepF2.exteriorPower 2)).invariants` has
   dimension `3`, proving `IsEmpty` of equivariant equivalences despite identical dimension `4` and
   identical characters (`Representation.char_swapRepF2_tprod_eq`).

## Main declarations

- `Representation.symmetricTensorsSubrep`, `Representation.antisymmetricTensorsSubrep`
- `Representation.isCompl_symmetricTensorsSubrep_antisymmetricTensorsSubrep`
- `Representation.symmetricTensorsSubrepEquiv`, `Representation.antisymmetricTensorsSubrepEquiv`,
  `Representation.tprodSelfEquivTensorSquare`,
  `Representation.tprodSelfEquivSymmetricExterior`
- `Representation.symmetricTensorsSubrep_eq_antisymmetricTensorsSubrep_of_two_eq_zero`,
  `Representation.symmetricTensorsSubrep_eq_antisymmetricTensorsSubrep`
- `Representation.swapRepF2`, `Representation.finrank_invariants_swapRepF2_tprod`,
  `Representation.finrank_invariants_swapRepF2_symmetricExterior`,
  `Representation.char_swapRepF2_tprod_eq`,
  `Representation.isEmpty_equiv_swapRepF2_tprod_symmetricExterior`
-/

@[expose] public section

open scoped TensorProduct

namespace Representation

/-! ### Characteristic-free flip-eigenspace subrepresentations -/

section BinarySquareSymmetric

universe u v w

variable {R : Type u} {G : Type v} {M : Type w}
  [CommSemiring R] [Monoid G] [AddCommMonoid M] [Module R M]

/-- The symmetric tensor subrepresentation of the binary tensor square `ρ.tprod ρ`, carried by the
flip-invariant submodule `TauCeti.symmetricTensors R M ≤ M ⊗[R] M`. -/
def symmetricTensorsSubrep (ρ : Representation R G M) : Subrepresentation (ρ.tprod ρ) where
  toSubmodule := TauCeti.symmetricTensors R M
  apply_mem_toSubmodule g _ hv := (ρ g).map_self_mem_symmetricTensors hv

/-- Unfolding identity for `Representation.symmetricTensorsSubrep`. -/
theorem symmetricTensorsSubrep_toSubmodule (ρ : Representation R G M) :
    ρ.symmetricTensorsSubrep.toSubmodule = TauCeti.symmetricTensors R M :=
  rfl

/-- Membership characterization for `Representation.symmetricTensorsSubrep`: a tensor lies in the
symmetric subrepresentation if and only if it is fixed by the tensor flip. -/
@[simp, grind =]
theorem mem_symmetricTensorsSubrep_iff (ρ : Representation R G M) {z : M ⊗[R] M} :
    z ∈ ρ.symmetricTensorsSubrep ↔ _root_.TensorProduct.comm R M M z = z :=
  TauCeti.mem_symmetricTensors

end BinarySquareSymmetric

section BinarySquareAntisymmetric

universe u v w

variable {R : Type u} {G : Type v} {M : Type w}
  [CommRing R] [Monoid G] [AddCommGroup M] [Module R M]

/-- The antisymmetric tensor subrepresentation of the binary tensor square `ρ.tprod ρ`, carried by
the `-1`-eigenspace `TauCeti.antisymmetricTensors R M ≤ M ⊗[R] M` of the tensor flip. -/
def antisymmetricTensorsSubrep (ρ : Representation R G M) : Subrepresentation (ρ.tprod ρ) where
  toSubmodule := TauCeti.antisymmetricTensors R M
  apply_mem_toSubmodule g _ hv := (ρ g).map_self_mem_antisymmetricTensors hv

/-- Unfolding identity for `Representation.antisymmetricTensorsSubrep`. -/
theorem antisymmetricTensorsSubrep_toSubmodule (ρ : Representation R G M) :
    ρ.antisymmetricTensorsSubrep.toSubmodule = TauCeti.antisymmetricTensors R M :=
  rfl

/-- Membership characterization for `Representation.antisymmetricTensorsSubrep`: a tensor lies in
the antisymmetric subrepresentation if and only if the tensor flip negates it. -/
@[simp, grind =]
theorem mem_antisymmetricTensorsSubrep_iff (ρ : Representation R G M) {z : M ⊗[R] M} :
    z ∈ ρ.antisymmetricTensorsSubrep ↔ _root_.TensorProduct.comm R M M z = -z :=
  TauCeti.mem_antisymmetricTensors

/-- When `2` is invertible in `R`, the symmetric and antisymmetric tensor subrepresentations are
complementary in the subrepresentation lattice `Subrepresentation (ρ.tprod ρ)`. -/
theorem isCompl_symmetricTensorsSubrep_antisymmetricTensorsSubrep [Invertible (2 : R)]
    (ρ : Representation R G M) :
    IsCompl ρ.symmetricTensorsSubrep ρ.antisymmetricTensorsSubrep :=
  Subrepresentation.isCompl_toSubmodule.mp
    (TauCeti.isCompl_symmetricTensors_antisymmetricTensors R M)

/-- When `(2 : R) = 0`, the symmetric and antisymmetric tensor subrepresentations of `ρ.tprod ρ`
coincide. -/
theorem symmetricTensorsSubrep_eq_antisymmetricTensorsSubrep_of_two_eq_zero
    (ρ : Representation R G M) (h2 : (2 : R) = 0) :
    ρ.symmetricTensorsSubrep = ρ.antisymmetricTensorsSubrep := by
  apply Subrepresentation.ext
  ext z
  rw [Subrepresentation.mem_toSubmodule, Subrepresentation.mem_toSubmodule,
    mem_symmetricTensorsSubrep_iff, mem_antisymmetricTensorsSubrep_iff]
  have hz : -z = z := by
    rw [neg_eq_iff_add_eq_zero, ← two_smul R z, h2, zero_smul]
  rw [hz]

/-- In characteristic `2`, the symmetric and antisymmetric tensor subrepresentations of `ρ.tprod ρ`
coincide. -/
@[simp]
theorem symmetricTensorsSubrep_eq_antisymmetricTensorsSubrep [CharP R 2]
    (ρ : Representation R G M) :
    ρ.symmetricTensorsSubrep = ρ.antisymmetricTensorsSubrep :=
  symmetricTensorsSubrep_eq_antisymmetricTensorsSubrep_of_two_eq_zero ρ (CharP.cast_eq_zero R 2)

end BinarySquareAntisymmetric

/-! ### Splitting away from characteristic `2` -/

section BinarySquareSplitting

universe v w

variable {R : Type} {G : Type v} {M : Type w}
  [CommRing R] [Invertible (2 : R)] [Monoid G] [AddCommGroup M] [Module R M]

/-- When `2` is invertible in `R`, `ρ.symmetricTensorsSubrep.toRepresentation` is canonically
equivalent to `ρ.symmetricPower 2`. -/
noncomputable def symmetricTensorsSubrepEquiv (ρ : Representation R G M) :
    ρ.symmetricTensorsSubrep.toRepresentation.Equiv (ρ.symmetricPower 2) :=
  .mk (TauCeti.symmetricTensorsEquivSymmetricPower R M) fun g ↦
    LinearMap.ext fun z ↦ by
      let z' : TauCeti.symmetricTensors R M := z
      have hz : (TauCeti.symmetricTensorsEquivSymmetricPower R M)
          (ρ.symmetricTensorsSubrep.toRepresentation g z) =
          (TauCeti.symmetricTensorsEquivSymmetricPower R M)
            ((ρ g).symmetricTensorsRestrict z') := by
        refine congrArg (TauCeti.symmetricTensorsEquivSymmetricPower R M) (Subtype.ext ?_)
        rw [Subrepresentation.toRepresentation_apply, LinearMap.coe_restrict_apply, tprod_apply,
          LinearMap.coe_symmetricTensorsRestrict_apply]
      simp only [LinearMap.comp_apply, symmetricPower_apply]
      exact hz.trans
        (LinearMap.symmetricTensorsEquivSymmetricPower_symmetricTensorsRestrict (ρ g) z')

/-- Underlying `R`-linear equivalence of `Representation.symmetricTensorsSubrepEquiv`. -/
@[simp]
theorem symmetricTensorsSubrepEquiv_toLinearEquiv (ρ : Representation R G M) :
    ρ.symmetricTensorsSubrepEquiv.toLinearEquiv =
      TauCeti.symmetricTensorsEquivSymmetricPower R M :=
  rfl

/-- Evaluation of `Representation.symmetricTensorsSubrepEquiv` on an element of
`ρ.symmetricTensorsSubrep`. -/
@[simp, grind =]
theorem symmetricTensorsSubrepEquiv_apply (ρ : Representation R G M)
    (z : ρ.symmetricTensorsSubrep.toSubmodule) :
    ρ.symmetricTensorsSubrepEquiv z =
      SymmetricPower.mk R (Fin 2) M
        (TauCeti.tensorProductEquivTensorSquare R M (z : M ⊗[R] M)) :=
  TauCeti.symmetricTensorsEquivSymmetricPower_apply R M z

/-- Underlying tensor formula for the inverse of `Representation.symmetricTensorsSubrepEquiv`. -/
@[simp, grind =]
theorem coe_symmetricTensorsSubrepEquiv_symm_apply (ρ : Representation R G M) (x : Sym[R]^2M) :
    ((ρ.symmetricTensorsSubrepEquiv.symm x : ρ.symmetricTensorsSubrep.toSubmodule) : M ⊗[R] M) =
      (TauCeti.tensorProductEquivTensorSquare R M).symm (SymmetricPower.toTensorSquare R M x) :=
  TauCeti.coe_symmetricTensorsEquivSymmetricPower_symm_apply R M x

/-- When `2` is invertible in `R`, `ρ.antisymmetricTensorsSubrep.toRepresentation` is canonically
equivalent to `ρ.exteriorPower 2`. -/
noncomputable def antisymmetricTensorsSubrepEquiv (ρ : Representation R G M) :
    ρ.antisymmetricTensorsSubrep.toRepresentation.Equiv (ρ.exteriorPower 2) :=
  .mk (TauCeti.antisymmetricTensorsEquivExteriorPower R M) fun g ↦
    LinearMap.ext fun z ↦ by
      let z' : TauCeti.antisymmetricTensors R M := z
      have hz : (TauCeti.antisymmetricTensorsEquivExteriorPower R M)
          (ρ.antisymmetricTensorsSubrep.toRepresentation g z) =
          (TauCeti.antisymmetricTensorsEquivExteriorPower R M)
            ((ρ g).antisymmetricTensorsRestrict z') := by
        refine congrArg (TauCeti.antisymmetricTensorsEquivExteriorPower R M) (Subtype.ext ?_)
        rw [Subrepresentation.toRepresentation_apply, LinearMap.coe_restrict_apply, tprod_apply,
          LinearMap.coe_antisymmetricTensorsRestrict_apply]
      simp only [LinearMap.comp_apply, exteriorPower_apply]
      exact hz.trans
        (LinearMap.antisymmetricTensorsEquivExteriorPower_antisymmetricTensorsRestrict (ρ g) z')

/-- Underlying `R`-linear equivalence of `Representation.antisymmetricTensorsSubrepEquiv`. -/
@[simp]
theorem antisymmetricTensorsSubrepEquiv_toLinearEquiv (ρ : Representation R G M) :
    ρ.antisymmetricTensorsSubrepEquiv.toLinearEquiv =
      TauCeti.antisymmetricTensorsEquivExteriorPower R M :=
  rfl

/-- Evaluation of `Representation.antisymmetricTensorsSubrepEquiv` on an element of
`ρ.antisymmetricTensorsSubrep`. -/
@[simp, grind =]
theorem antisymmetricTensorsSubrepEquiv_apply (ρ : Representation R G M)
    (z : ρ.antisymmetricTensorsSubrep.toSubmodule) :
    ρ.antisymmetricTensorsSubrepEquiv z =
      PiTensorProduct.lift (exteriorPower.ιMulti R 2 (M := M)).toMultilinearMap
        (TauCeti.tensorProductEquivTensorSquare R M (z : M ⊗[R] M)) :=
  TauCeti.antisymmetricTensorsEquivExteriorPower_apply R M z

/-- Underlying tensor formula for the inverse of `Representation.antisymmetricTensorsSubrepEquiv`.
-/
@[simp, grind =]
theorem coe_antisymmetricTensorsSubrepEquiv_symm_apply (ρ : Representation R G M)
    (x : ⋀[R]^2 M) :
    ((ρ.antisymmetricTensorsSubrepEquiv.symm x :
        ρ.antisymmetricTensorsSubrep.toSubmodule) : M ⊗[R] M) =
      (TauCeti.tensorProductEquivTensorSquare R M).symm (exteriorPower.toTensorSquare R M x) :=
  TauCeti.coe_antisymmetricTensorsEquivExteriorPower_symm_apply R M x

/-- Canonical equivariant equivalence between the binary tensor square `ρ.tprod ρ` and the second
tensor power `ρ.tensorPower 2` via `TauCeti.tensorProductEquivTensorSquare`. -/
noncomputable def tprodSelfEquivTensorSquare {R₀ : Type} {G₀ : Type v} {M₀ : Type w}
    [CommSemiring R₀] [Monoid G₀] [AddCommMonoid M₀] [Module R₀ M₀]
    (ρ : Representation R₀ G₀ M₀) :
    (ρ.tprod ρ).Equiv (ρ.tensorPower 2) :=
  .mk (TauCeti.tensorProductEquivTensorSquare R₀ M₀) fun g ↦ by
    simpa only [tprod_apply, tensorPower_apply] using
      TauCeti.tensorProductEquivTensorSquare_comp_map R₀ M₀ (ρ g)

/-- Underlying `R₀`-linear equivalence of `Representation.tprodSelfEquivTensorSquare`. -/
@[simp]
theorem tprodSelfEquivTensorSquare_toLinearEquiv {R₀ : Type} {G₀ : Type v} {M₀ : Type w}
    [CommSemiring R₀] [Monoid G₀] [AddCommMonoid M₀] [Module R₀ M₀]
    (ρ : Representation R₀ G₀ M₀) :
    ρ.tprodSelfEquivTensorSquare.toLinearEquiv = TauCeti.tensorProductEquivTensorSquare R₀ M₀ :=
  rfl

/-- Evaluation of `Representation.tprodSelfEquivTensorSquare` on a pure binary tensor. -/
@[simp, grind =]
theorem tprodSelfEquivTensorSquare_apply_tmul {R₀ : Type} {G₀ : Type v} {M₀ : Type w}
    [CommSemiring R₀] [Monoid G₀] [AddCommMonoid M₀] [Module R₀ M₀]
    (ρ : Representation R₀ G₀ M₀) (x y : M₀) :
    ρ.tprodSelfEquivTensorSquare (x ⊗ₜ[R₀] y) = PiTensorProduct.tprod R₀ ![x, y] :=
  TauCeti.tensorProductEquivTensorSquare_tmul R₀ M₀ x y

/-- Evaluation of the inverse of `Representation.tprodSelfEquivTensorSquare` on a pure `Fin 2`
tensor. -/
@[simp, grind =]
theorem tprodSelfEquivTensorSquare_symm_apply_tprod {R₀ : Type} {G₀ : Type v} {M₀ : Type w}
    [CommSemiring R₀] [Monoid G₀] [AddCommMonoid M₀] [Module R₀ M₀]
    (ρ : Representation R₀ G₀ M₀) (f : Fin 2 → M₀) :
    ρ.tprodSelfEquivTensorSquare.symm (PiTensorProduct.tprod R₀ f) = f 0 ⊗ₜ[R₀] f 1 :=
  TauCeti.tensorProductEquivTensorSquare_symm_tprod R₀ M₀ f

/-- When `2` is invertible in `R`, the binary tensor square `ρ.tprod ρ` decomposes equivariantly as
the direct product `(ρ.symmetricPower 2).prod (ρ.exteriorPower 2)`. -/
noncomputable def tprodSelfEquivSymmetricExterior (ρ : Representation R G M) :
    (ρ.tprod ρ).Equiv ((ρ.symmetricPower 2).prod (ρ.exteriorPower 2)) :=
  ρ.tprodSelfEquivTensorSquare.trans ρ.tensorSquareEquivSymmetricExterior

/-- Unfolding identity for `Representation.tprodSelfEquivSymmetricExterior`. -/
theorem tprodSelfEquivSymmetricExterior_def (ρ : Representation R G M) :
    ρ.tprodSelfEquivSymmetricExterior =
      ρ.tprodSelfEquivTensorSquare.trans ρ.tensorSquareEquivSymmetricExterior :=
  rfl

/-- Evaluation of `Representation.tprodSelfEquivSymmetricExterior` on a pure binary tensor. -/
@[simp, grind =]
theorem tprodSelfEquivSymmetricExterior_apply_tmul (ρ : Representation R G M) (x y : M) :
    ρ.tprodSelfEquivSymmetricExterior (x ⊗ₜ[R] y) =
      (⨂ₛ[R] i, (![x, y] : Fin 2 → M) i, exteriorPower.ιMulti R 2 ![x, y]) := by
  rw [tprodSelfEquivSymmetricExterior_def, Equiv.trans_apply,
    tprodSelfEquivTensorSquare_apply_tmul]
  change ρ.tensorSquareEquivSymmetricExterior.toLinearEquiv (PiTensorProduct.tprod R ![x, y]) = _
  rw [tensorSquareEquivSymmetricExterior_toLinearEquiv]
  exact TauCeti.tensorSquareEquivSymmetricExterior_tprod R M ![x, y]

/-- Inverse formula for `Representation.tprodSelfEquivSymmetricExterior`. -/
@[simp, grind =]
theorem tprodSelfEquivSymmetricExterior_symm_apply (ρ : Representation R G M)
    (p : Sym[R]^2M × ⋀[R]^2 M) :
    ρ.tprodSelfEquivSymmetricExterior.symm p =
      (TauCeti.tensorProductEquivTensorSquare R M).symm
        (SymmetricPower.toTensorSquare R M p.1 + exteriorPower.toTensorSquare R M p.2) := by
  change ρ.tprodSelfEquivTensorSquare.toLinearEquiv.symm
      (ρ.tensorSquareEquivSymmetricExterior.toLinearEquiv.symm p) = _
  rw [tprodSelfEquivTensorSquare_toLinearEquiv, tensorSquareEquivSymmetricExterior_toLinearEquiv,
    TauCeti.tensorSquareEquivSymmetricExterior_symm_apply]

end BinarySquareSplitting

/-! ### Coordinate-swap non-splitting over `ZMod 2` -/

section SwapRepF2

/-- The `2`-dimensional coordinate-swap representation of `Multiplicative (ZMod 2)` on
`ZMod 2 × ZMod 2` over `ZMod 2`, where `Multiplicative.ofAdd 1` acts by `(x, y) ↦ (y, x)`. -/
def swapRepF2 : Representation (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2) where
  toFun g :=
    if Multiplicative.toAdd g = 0 then LinearMap.id
    else (LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap
  map_one' := rfl
  map_mul' g h := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective h
    rw [← ofAdd_add, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
    fin_cases a <;> fin_cases b <;> ext <;> rfl

/-- Unfolding identity for `Representation.swapRepF2`. -/
theorem swapRepF2_def (g : Multiplicative (ZMod 2)) :
    swapRepF2 g =
      if Multiplicative.toAdd g = 0 then LinearMap.id
      else (LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap :=
  rfl

/-- Action of the generator `Multiplicative.ofAdd 1` under `Representation.swapRepF2`. -/
@[simp, grind =]
theorem swapRepF2_ofAdd_one_apply (p : ZMod 2 × ZMod 2) :
    swapRepF2 (Multiplicative.ofAdd (1 : ZMod 2)) p = (p.2, p.1) :=
  rfl

private lemma mem_invariants_multiplicative_zmod_two {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (τ : Representation (ZMod 2) (Multiplicative (ZMod 2)) V) {v : V} :
    v ∈ τ.invariants ↔ τ (Multiplicative.ofAdd 1) v = v := by
  rw [mem_invariants]
  refine ⟨fun h ↦ h (Multiplicative.ofAdd 1), fun h g ↦ ?_⟩
  rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
  · exact LinearMap.congr_fun τ.map_one v
  · exact h

private noncomputable def swapF2TprodEquiv :
    ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) ≃ₗ[ZMod 2]
      ((ZMod 2 × ZMod 2) ⊗[ZMod 2] (ZMod 2 × ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let coord : ((ZMod 2 × ZMod 2) ⊗[ZMod 2] (ZMod 2 × ZMod 2)) →ₗ[ZMod 2]
      ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :=
    TensorProduct.lift
      { toFun := fun p ↦
          { toFun := fun q ↦ ((p.1 * q.1, p.1 * q.2), (p.2 * q.1, p.2 * q.2))
            map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
            map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
        map_add' := fun _ _ ↦ by ext <;> simp [add_mul]
        map_smul' := fun _ _ ↦ by ext <;> simp [mul_assoc] }
  let inv : ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) →ₗ[ZMod 2]
      ((ZMod 2 × ZMod 2) ⊗[ZMod 2] (ZMod 2 × ZMod 2)) :=
    { toFun := fun r ↦
        r.1.1 • ((1, 0) ⊗ₜ (1, 0)) + r.1.2 • ((1, 0) ⊗ₜ (0, 1)) +
          r.2.1 • ((0, 1) ⊗ₜ (1, 0)) + r.2.2 • ((0, 1) ⊗ₜ (0, 1))
      map_add' := fun _ _ ↦ by simp [add_smul]; abel
      map_smul' := fun _ _ ↦ by simp [smul_add, mul_smul] }
  have hcomp : ∀ x, coord (inv x) = x := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ by
    simp [coord, inv]
  have hinj : Function.Injective inv := Function.LeftInverse.injective hcomp
  have hrank : Module.finrank (ZMod 2) ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) =
      Module.finrank (ZMod 2) ((ZMod 2 × ZMod 2) ⊗[ZMod 2] (ZMod 2 × ZMod 2)) := by
    rw [Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  exact LinearEquiv.ofBijective inv
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj⟩

private theorem swapF2TprodEquiv_apply (r : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :
    swapF2TprodEquiv r =
      r.1.1 • ((1, 0) ⊗ₜ[ZMod 2] (1, 0)) + r.1.2 • ((1, 0) ⊗ₜ[ZMod 2] (0, 1)) +
        r.2.1 • ((0, 1) ⊗ₜ[ZMod 2] (1, 0)) + r.2.2 • ((0, 1) ⊗ₜ[ZMod 2] (0, 1)) :=
  rfl

/-- The `Multiplicative (ZMod 2)`-invariant subspace of `swapRepF2.tprod swapRepF2` has dimension
`2` over `ZMod 2`. -/
theorem finrank_invariants_swapRepF2_tprod :
    Module.finrank (ZMod 2) (swapRepF2.tprod swapRepF2).invariants = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e := swapF2TprodEquiv
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hact (r : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) :
      (swapRepF2.tprod swapRepF2) σ (e r) = e ((r.2.2, r.2.1), (r.1.2, r.1.1)) := by
    rcases r with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rw [tprod_apply, swapF2TprodEquiv_apply, swapF2TprodEquiv_apply]
    simp only [map_add, map_smul, TensorProduct.map_tmul, σ, swapRepF2_ofAdd_one_apply]
    abel
  let equivInv : (swapRepF2.tprod swapRepF2).invariants ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    LinearEquiv.ofLinearMap
      { toFun := fun z ↦ (e.symm z.val).1
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
      { toFun := fun p ↦ ⟨e (p, (p.2, p.1)),
          (mem_invariants_multiplicative_zmod_two _).mpr (by rw [hact])⟩
        map_add' := fun p₁ p₂ ↦ Subtype.ext (by
          change e (p₁ + p₂, (p₁ + p₂).2, (p₁ + p₂).1) =
            e (p₁, p₁.2, p₁.1) + e (p₂, p₂.2, p₂.1)
          rw [← map_add]
          exact congrArg e rfl)
        map_smul' := fun c p ↦ Subtype.ext (by
          change e (c • p, (c • p).2, (c • p).1) = c • e (p, p.2, p.1)
          rw [← map_smul]
          exact congrArg e rfl) }
      (LinearMap.ext fun p ↦ by simp)
      (LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext <| by
        have hz' := (mem_invariants_multiplicative_zmod_two _).mp hz
        obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, rfl⟩ := e.surjective z
        rw [hact, e.injective.eq_iff] at hz'
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.id_apply,
          e.symm_apply_apply]
        exact congrArg e (by
          have h1 : d = a := congrArg (fun x ↦ x.1.1) hz'
          have h2 : c = b := congrArg (fun x ↦ x.1.2) hz'
          subst h1 h2
          rfl))
  rw [equivInv.finrank_eq, Module.finrank_prod, Module.finrank_self]

private noncomputable def swapF2SymEquiv :
    (ZMod 2 × ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] Sym[ZMod 2]^2 (ZMod 2 × ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let bV : Module.Basis (Fin 2) (ZMod 2) (ZMod 2 × ZMod 2) :=
    Module.Basis.ofEquivFun
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun f ↦ (f 0, f 1)
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  have : Module.Finite (ZMod 2) (Sym[ZMod 2]^2 (ZMod 2 × ZMod 2)) :=
    Module.Finite.of_basis (bV.symmetricPower 2)
  let mult : (Fin 2 → ZMod 2 × ZMod 2) →ₘₗ[ZMod 2] (ZMod 2 × ZMod 2 × ZMod 2) :=
    { toFun := fun f ↦
        ((f 0).1 * (f 1).1, (f 0).1 * (f 1).2 + (f 0).2 * (f 1).1, (f 0).2 * (f 1).2)
      map_update_add' := fun m i x y ↦ by
        fin_cases i <;> (ext <;> simp [Function.update] <;> ring)
      map_update_smul' := fun m i c x ↦ by
        fin_cases i <;> (ext <;> simp [Function.update] <;> ring) }
  have hperm : ∀ π : Equiv.Perm (Fin 2), mult.domDomCongr π = mult := fun π ↦ by
    apply MultilinearMap.ext
    intro f
    rcases Equiv.Perm.eq_one_or_swap_fin_two π with rfl | rfl
    · rfl
    · change mult (f ∘ Equiv.swap 0 1) = mult f
      have h0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := rfl
      have h1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := rfl
      change ((f 1).1 * (f 0).1, (f 1).1 * (f 0).2 + (f 1).2 * (f 0).1, (f 1).2 * (f 0).2) =
        ((f 0).1 * (f 1).1, (f 0).1 * (f 1).2 + (f 0).2 * (f 1).1, (f 0).2 * (f 1).2)
      refine Prod.ext (mul_comm _ _) (Prod.ext ?_ (mul_comm _ _))
      ring
  let coord := SymmetricPower.lift mult hperm
  let g₀ : Sym[ZMod 2]^2 (ZMod 2 × ZMod 2) :=
    ⨂ₛ[ZMod 2] i, (![(1, 0), (1, 0)] : Fin 2 → ZMod 2 × ZMod 2) i
  let g₁ : Sym[ZMod 2]^2 (ZMod 2 × ZMod 2) :=
    ⨂ₛ[ZMod 2] i, (![(1, 0), (0, 1)] : Fin 2 → ZMod 2 × ZMod 2) i
  let g₂ : Sym[ZMod 2]^2 (ZMod 2 × ZMod 2) :=
    ⨂ₛ[ZMod 2] i, (![(0, 1), (0, 1)] : Fin 2 → ZMod 2 × ZMod 2) i
  let inv : (ZMod 2 × ZMod 2 × ZMod 2) →ₗ[ZMod 2] Sym[ZMod 2]^2 (ZMod 2 × ZMod 2) :=
    { toFun := fun t ↦ t.1 • g₀ + t.2.1 • g₁ + t.2.2 • g₂
      map_add' := fun _ _ ↦ by simp [add_smul]; abel
      map_smul' := fun _ _ ↦ by simp [smul_add, mul_smul] }
  have hcomp : ∀ x, coord (inv x) = x := fun ⟨a, b, c⟩ ↦ by
    simp [coord, inv, g₀, g₁, g₂, mult, SymmetricPower.lift_tprod]
  have hinj : Function.Injective inv := Function.LeftInverse.injective hcomp
  have hrank : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2) =
      Module.finrank (ZMod 2) (Sym[ZMod 2]^2 (ZMod 2 × ZMod 2)) := by
    rw [SymmetricPower.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
    norm_num [Nat.multichoose]
  exact LinearEquiv.ofBijective inv
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj⟩

private theorem swapF2SymEquiv_apply (t : ZMod 2 × ZMod 2 × ZMod 2) :
    swapF2SymEquiv t =
      t.1 • (⨂ₛ[ZMod 2] i, (![(1, 0), (1, 0)] : Fin 2 → ZMod 2 × ZMod 2) i) +
        t.2.1 • (⨂ₛ[ZMod 2] i, (![(1, 0), (0, 1)] : Fin 2 → ZMod 2 × ZMod 2) i) +
        t.2.2 • (⨂ₛ[ZMod 2] i, (![(0, 1), (0, 1)] : Fin 2 → ZMod 2 × ZMod 2) i) :=
  rfl

private lemma swapRepF2_exteriorPower_two_invariants_eq_top :
    (swapRepF2.exteriorPower 2).invariants = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let w₀ : ⋀[ZMod 2]^2 (ZMod 2 × ZMod 2) :=
    exteriorPower.ιMulti (ZMod 2) 2 ![(1, 0), (0, 1)]
  have hw₀_ne : w₀ ≠ 0 := by
    have hli : LinearIndependent (ZMod 2) (![(1, 0), (0, 1)] : Fin 2 → ZMod 2 × ZMod 2) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [Fin.sum_univ_two] at hg
      have h0 : g 0 = 0 := by simpa using congrArg Prod.fst hg
      have h1 : g 1 = 0 := by simpa using congrArg Prod.snd hg
      fin_cases i <;> assumption
    exact (exteriorPower.ιMulti_ne_zero_iff ![(1, 0), (0, 1)]).mpr hli
  let spanMap : ZMod 2 →ₗ[ZMod 2] ⋀[ZMod 2]^2 (ZMod 2 × ZMod 2) :=
    LinearMap.toSpanSingleton (ZMod 2) _ w₀
  have hinj : Function.Injective spanMap := by
    intro r₁ r₂ hr
    have hr' : r₁ • w₀ = r₂ • w₀ := hr
    have hsub : (r₁ - r₂) • w₀ = 0 := by
      rw [sub_eq_add_neg, add_smul, neg_smul, hr', add_neg_cancel]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw₀_ne)
  have hrank : Module.finrank (ZMod 2) (ZMod 2) =
      Module.finrank (ZMod 2) (⋀[ZMod 2]^2 (ZMod 2 × ZMod 2)) := by
    rw [exteriorPower.finrank_eq, Module.finrank_prod, Module.finrank_self]
    rfl
  have hsurj : Function.Surjective spanMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  have hw₀_fix : (swapRepF2.exteriorPower 2) (Multiplicative.ofAdd 1) w₀ = w₀ := by
    rw [exteriorPower_apply_ιMulti]
    have hfn : swapRepF2 (Multiplicative.ofAdd 1) ∘ ![(1, 0), (0, 1)] =
        ![(1, 0), (0, 1)] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext i
      fin_cases i <;> rfl
    rw [hfn, (exteriorPower.ιMulti (ZMod 2) 2).map_swap ![(1, 0), (0, 1)] (by decide)]
    change -w₀ = w₀
    rw [neg_eq_iff_add_eq_zero, ← two_smul (ZMod 2) w₀]
    have h20 : (2 : ZMod 2) = 0 := rfl
    rw [h20, zero_smul]
  rw [eq_top_iff]
  intro z _
  obtain ⟨r, rfl⟩ := hsurj z
  rw [mem_invariants_multiplicative_zmod_two]
  change (swapRepF2.exteriorPower 2) (Multiplicative.ofAdd 1) (r • w₀) = r • w₀
  rw [map_smul, hw₀_fix]

private def prodInvariantsLinearEquiv {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ : Representation R G V) (σ : Representation R G W) :
    (ρ.prod σ).invariants ≃ₗ[R] ρ.invariants × σ.invariants where
  toFun z := (⟨z.val.1, fun g ↦ congrArg Prod.fst (z.property g)⟩,
    ⟨z.val.2, fun g ↦ congrArg Prod.snd (z.property g)⟩)
  invFun p := ⟨(p.1.val, p.2.val), fun g ↦ Prod.ext (p.1.property g) (p.2.property g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `Multiplicative (ZMod 2)`-invariant subspace of
`(swapRepF2.symmetricPower 2).prod (swapRepF2.exteriorPower 2)` has dimension `3` over `ZMod 2`. -/
theorem finrank_invariants_swapRepF2_symmetricExterior :
    Module.finrank (ZMod 2)
      ((swapRepF2.symmetricPower 2).prod (swapRepF2.exteriorPower 2)).invariants = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let eS := swapF2SymEquiv
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hactS (t : ZMod 2 × ZMod 2 × ZMod 2) :
      (swapRepF2.symmetricPower 2) σ (eS t) = eS (t.2.2, t.2.1, t.1) := by
    rcases t with ⟨a, b, c⟩
    rw [swapF2SymEquiv_apply, swapF2SymEquiv_apply]
    simp only [map_add, map_smul, symmetricPower_apply_tprod]
    have h0 : (fun i : Fin 2 ↦ swapRepF2 σ (![(1, 0), (1, 0)] i)) = ![(0, 1), (0, 1)] := by
      funext i; fin_cases i <;> rfl
    have h2 : (fun i : Fin 2 ↦ swapRepF2 σ (![(0, 1), (0, 1)] i)) = ![(1, 0), (1, 0)] := by
      funext i; fin_cases i <;> rfl
    have h1 : (⨂ₛ[ZMod 2] i, swapRepF2 σ ((![(1, 0), (0, 1)] : Fin 2 → ZMod 2 × ZMod 2) i)) =
        ⨂ₛ[ZMod 2] i, (![(1, 0), (0, 1)] : Fin 2 → ZMod 2 × ZMod 2) i := by
      have hf : (fun i : Fin 2 ↦ swapRepF2 σ (![(1, 0), (0, 1)] i)) =
          fun i ↦ (![(1, 0), (0, 1)] : Fin 2 → ZMod 2 × ZMod 2) (Equiv.swap 0 1 i) := by
        funext i; fin_cases i <;> rfl
      rw [hf, SymmetricPower.tprod_equiv (Equiv.swap 0 1)]
    rw [h0, h1, h2]
    abel
  let equivSym : (swapRepF2.symmetricPower 2).invariants ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    LinearEquiv.ofLinearMap
      { toFun := fun z ↦ ((eS.symm z.val).1, (eS.symm z.val).2.1)
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
      { toFun := fun p ↦ ⟨eS (p.1, p.2, p.1),
          (mem_invariants_multiplicative_zmod_two _).mpr (by rw [hactS])⟩
        map_add' := fun p₁ p₂ ↦ Subtype.ext (by
          change eS ((p₁ + p₂).1, (p₁ + p₂).2, (p₁ + p₂).1) =
            eS (p₁.1, p₁.2, p₁.1) + eS (p₂.1, p₂.2, p₂.1)
          rw [← map_add]
          exact congrArg eS rfl)
        map_smul' := fun c p ↦ Subtype.ext (by
          change eS ((c • p).1, (c • p).2, (c • p).1) = c • eS (p.1, p.2, p.1)
          rw [← map_smul]
          exact congrArg eS rfl) }
      (LinearMap.ext fun p ↦ by simp)
      (LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext <| by
        have hz' := (mem_invariants_multiplicative_zmod_two _).mp hz
        obtain ⟨⟨a, b, c⟩, rfl⟩ := eS.surjective z
        rw [hactS, eS.injective.eq_iff] at hz'
        have hca : c = a := congrArg Prod.fst hz'
        subst hca
        simp)
  have : FiniteDimensional (ZMod 2) (swapRepF2.symmetricPower 2).invariants :=
    Module.Finite.equiv equivSym.symm
  have hExt : Module.finrank (ZMod 2) (swapRepF2.exteriorPower 2).invariants = 1 := by
    rw [swapRepF2_exteriorPower_two_invariants_eq_top, finrank_top,
      exteriorPower.finrank_eq, Module.finrank_prod, Module.finrank_self]
    rfl
  rw [(prodInvariantsLinearEquiv _ _).finrank_eq, Module.finrank_prod,
    equivSym.finrank_eq, hExt, Module.finrank_prod, Module.finrank_self]

/-- Over `ZMod 2`, `swapRepF2.tprod swapRepF2` and
`(swapRepF2.symmetricPower 2).prod (swapRepF2.exteriorPower 2)` have identical characters. -/
theorem char_swapRepF2_tprod_eq :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (swapRepF2.tprod swapRepF2).character =
      ((swapRepF2.symmetricPower 2).prod (swapRepF2.exteriorPower 2)).character := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : FiniteDimensional (ZMod 2) (Sym[ZMod 2]^2 (ZMod 2 × ZMod 2)) :=
    Module.Finite.equiv swapF2SymEquiv
  ext g
  rw [char_tensor, Pi.mul_apply, ← sq, char_tensorSquare, char_prod]

/-- Over `ZMod 2`, the binary tensor square `swapRepF2.tprod swapRepF2` is not equivalent to
`(swapRepF2.symmetricPower 2).prod (swapRepF2.exteriorPower 2)` despite having the same dimension
`4` and the same character. -/
theorem isEmpty_equiv_swapRepF2_tprod_symmetricExterior :
    IsEmpty ((swapRepF2.tprod swapRepF2).Equiv
      ((swapRepF2.symmetricPower 2).prod (swapRepF2.exteriorPower 2))) := by
  refine ⟨fun e ↦ ?_⟩
  have h := e.invariantsLinearEquiv.finrank_eq
  rw [finrank_invariants_swapRepF2_tprod, finrank_invariants_swapRepF2_symmetricExterior] at h
  omega

end SwapRepF2

end Representation
